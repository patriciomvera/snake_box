import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s27756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026913083346157608) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 981886981401952314) (lf 1335331) (lf 1335331)) (lf 1035941177349128326) (lf 13355938164705535279146)) (node (node (lf 918828891648401546) (lf 1035947770391609434) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670217) (lf 8412697199984778100822) (lf 3288670217) (lf 3288670217)) (lf 14966989007) (lf 2023655)) (node (node (lf 86321931657363) (lf 1035911485232824344) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 6124985642184786214924) (lf 16040583343) (lf 16040583343)) (lf 122609976631495) (lf 3178801)) (node (node (lf 102814874558611) (lf 1053934679835361320) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 8191075029336124031002) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401323032608) (lf 3285391))) (node (node (node (lf 1597579) (lf 98965106786356) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 116556286296136) (lf 1351717) (lf 1351717)) (lf 99739700883462732043010058) (lf 892973)) (node (node (lf 1695883) (lf 126451891093515) (lf 1695883) (lf 1695883)) (node (lf 90068884532267569981440010) (lf 1035947769116541018) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14027440332) (lf 3514795)) (node (node (lf 47830836387863) (lf 954848889352650780) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550840499) (lf 972865489837752332) (lf 12550840499) (lf 12550840499)) (lf 119311374647448) (lf 3522875)) (node (node (lf 85837127663780156267462668) (lf 8634031084182186917932) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819325087) (lf 8191120070829955956772) (lf 12819325087) (lf 12819325087)) (lf 107598678076771388835266596) (lf 3539325))) (node (node (node (lf 1237127) (lf 963872583899070522) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 1053967664244621384) (lf 125906229502117) (lf 125906229502117)) (lf 8634058124478226456714) (lf 1076488969238724782)) (node (node (lf 5436088337) (lf 774702706844860440) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 8781316786604770230280) (lf 26941055131661) (lf 26941055131661)) (lf 14430134467) (lf 3211543)) (node (node (lf 13745439023113) (lf 774711502937882664) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148162708) (lf 972865490374623252) (lf 12148162708) (lf 12148162708)) (lf 6510321755) (lf 3244363)) (node (node (lf 2080595991) (lf 837768494790950964) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 972885283463266352) (lf 15235326147) (lf 15235326147)) (lf 131407143526567) (lf 83571943997464))) (node (node (node (lf 221195) (lf 9329115208) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 1026932873280389196) (lf 15503515811) (lf 15503515811)) (lf 114362968260748) (lf 2023635)) (node (node (lf 10134659219) (lf 8412634115505134338072) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 7674638242969750470664) (lf 7449485359) (lf 7449485359)) (lf 972894631594852500) (lf 3522845)) (node (node (lf 119307817394325) (lf 918826689403387944) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557105689) (lf 999917874464931860) (lf 3557105689) (lf 3557105689)) (lf 6510338079) (lf 3440987)) (node (node (lf 8191210140627843104918) (lf 8412697181293080428596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 999917878491463760) (lf 125908377247941) (lf 125908377247941)) (lf 843817) (lf 774704907143184412)))) (node (node (node (node (lf 155659) (lf 92368305848360) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 1035930176930496570) (lf 3422871587) (lf 3422871587)) (lf 44535120453701) (lf 131407411765419)) (node (node (lf 385035) (lf 125353654517856) (lf 385035) (lf 385035)) (node (lf 97318121824421) (lf 8486529212276024311894) (lf 97318121824421) (lf 97318121824421)) (lf 16040714443) (lf 761917)) (node (node (lf 117108525670547) (lf 774704905868115996) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 7231790286609372577804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 135804653068439) (lf 3375413)) (node (node (lf 120409073868947) (lf 837764093523214380) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155389082) (lf 8191120065332397817882) (lf 104466155389082) (lf 104466155389082)) (lf 15504023779) (lf 3482023))) (node (node (node (lf 873787397950750854) (lf 963869285364187188) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 88255274414894044227608610) (lf 1035945568885194824) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 113813212455107) (lf 1957999)) (node (node (lf 1433759) (lf 8412417942723020161048) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 125352379449440) (lf 129205167038635) (lf 129205167038635)) (lf 14027440272) (lf 3260681)) (node (node (lf 10256777031044749778950) (lf 963856090218020892) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466531) (lf 8191291194421656813580) (lf 1466531) (lf 1466531)) (lf 52232909840411) (lf 3309887)) (node (node (lf 86322065875085) (lf 8412697176895033917484) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819243169) (lf 7674638259462424887334) (lf 12819243169) (lf 12819243169)) (lf 125909249589412) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 102263642062906) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026919682631049378) (lf 128650914381896) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 44535388921925) (lf 909361)) (node (node (lf 11879456909) (lf 810731503863889944) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 972859992011096072) (lf 97318390292621) (lf 97318390292621)) (lf 8043744303020015894674) (lf 3326231)) (node (node (lf 1677910025) (lf 810740299956912168) (lf 1677910025) (lf 1677910025)) (node (lf 12819259543) (lf 8781388850795878055956) (lf 12819259543) (lf 12819259543)) (lf 6510321749) (lf 3490125)) (node (node (lf 6375596055) (lf 1026919677798449204) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8191291214212866113584) (lf 14161633475) (lf 14161633475)) (lf 131407143297191) (lf 963853892201398296))) (node (node (node (lf 1269899) (lf 1035940073810214988) (lf 1269899) (lf 1269899)) (node (lf 2751782949) (lf 963886876543598676) (lf 2751782949) (lf 2751782949)) (lf 5436465227) (lf 1728691)) (node (node (lf 10403111059) (lf 8043744270026546003992) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 972885280778911752) (lf 4228243495) (lf 4228243495)) (lf 52232641470535) (lf 3195173)) (node (node (lf 972865490711134356) (lf 8412679160297501147176) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 171527303921688) (lf 7674566193072293806102) (lf 171527303921688) (lf 171527303921688)) (lf 122610245099679) (lf 3342687)) (node (node (lf 53328528744465) (lf 8486529193584326639668) (lf 53328528744465) (lf 53328528744465)) (lf 125358554316997) (lf 827433) (lf 954848892238331932)))) (node (node (node (node (lf 548883) (lf 94567328907308) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 112156629106760) (lf 12013838499) (lf 12013838499)) (lf 44535120453641) (lf 130857655943338)) (node (node (lf 81605370723245044590002182) (lf 9329115232) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792726454291169416) (lf 1035945570093285462) (lf 792726454291169416) (lf 792726454291169416)) (lf 8781650092566125297862) (lf 210014640652350)) (node (node (lf 117110136316053) (lf 1026906483658915868) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686313) (lf 972858892767887372) (lf 11879686313) (lf 11879686313)) (lf 9076798002144061571222) (lf 3178809)) (node (node (lf 8043618171440365453450) (lf 94564443029548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124077) (lf 8781650062872800903194) (lf 4094124077) (lf 4094124077)) (lf 15772475619) (lf 3187075))) (node (node (node (lf 4630585349) (lf 1026919680415924276) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063587) (lf 1035947767908483144) (lf 99517145063587) (lf 99517145063587)) (lf 129206375243971) (lf 7449960551)) (node (node (lf 1187857) (lf 7895963151853741735960) (lf 1187857) (lf 1187857)) (node (lf 6862972516324592599178) (lf 1053967665184194660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6107603027) (lf 3195149)) (node (node (lf 118208171548823) (lf 981870488727535644) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 7674521155976508391444) (lf 1482805) (lf 1482805)) (lf 122610245066955) (lf 3162439)) (node (node (lf 87971467575436) (lf 94566053838892) (lf 87971467575436) (lf 87971467575436)) (node (lf 12752126112) (lf 999917875672891430) (lf 12752126112) (lf 12752126112)) (lf 7449927751) (lf 702645114081869848))) (node (node (node (lf 79791760605869319544422404) (lf 119856096297032) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811084653856798556166) (lf 954875279242330188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 100344827939109294114947140) (lf 1657385143260282928)) (node (node (lf 14026940553) (lf 963853888912949272) (lf 14026940553) (lf 14026940553)) (node (lf 96768634470564) (lf 6272640657369000624136) (lf 96768634470564) (lf 96768634470564)) (lf 12544308438262509879316) (lf 3244315)) (node (node (lf 10330320810210796666888) (lf 954855485617012776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16577454231) (lf 972870987932844052) (lf 16577454231) (lf 16577454231)) (lf 6241820701) (lf 3424597)) (node (node (lf 12819112095) (lf 918833286473154612) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 999917877283504190) (lf 46734412161093) (lf 46734412161093)) (lf 1071983720075411622) (lf 1026904287253135384))) (node (node (node (lf 42334217805837) (lf 116557293224020) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670247) (lf 1026937269984690260) (lf 3288670247) (lf 3288670247)) (lf 5302214727) (lf 958549)) (node (node (lf 14161240211) (lf 8412697165899917639704) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 972891877848776712) (lf 11879702695) (lf 11879702695)) (lf 12618104422856248672278) (lf 3260711)) (node (node (lf 1269787) (lf 8634058103580927934504) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 972874286601994262) (lf 34638710399003) (lf 34638710399003)) (lf 122610177917086) (lf 3514795)) (node (node (lf 10625756950164750401552) (lf 1053941276905127988) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 98531217785703672605851654) (lf 991273) (lf 85770967646236)))) (node (node (node (node (lf 1335431) (lf 94567060668460) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 116554675683400) (lf 15235080355) (lf 15235080355)) (lf 4899512329) (lf 7315742797)) (node (node (lf 1433745) (lf 125353386246244) (lf 1433745) (lf 1433745)) (node (lf 96768365985928) (lf 119854821277786) (lf 96768365985928) (lf 96768365985928)) (lf 5436448841) (lf 3252619)) (node (node (lf 954862087250813074) (lf 7822338307344378200092) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 797232803100295312) (lf 6272586616372495335436) (lf 797232803100295312) (lf 797232803100295312)) (lf 119311441764505) (lf 3309881)) (node (node (lf 18143888236557) (lf 8043699245025388494892) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009373) (lf 8191291205416773091360) (lf 4094009373) (lf 4094009373)) (lf 15772442787) (lf 3416479))) (node (node (node (lf 188423) (lf 98965107179572) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 126450683084872) (lf 125906229436579) (lf 125906229436579)) (lf 129207314800843) (lf 131407344877742)) (node (node (lf 2214731785) (lf 774702703623634968) (lf 2214731785) (lf 2214731785)) (node (lf 8633913991695749628042) (lf 5534689829625983565832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14698586323) (lf 3260687)) (node (node (lf 14429708439) (lf 8486529180390187106332) (lf 14429708439) (lf 14429708439)) (node (lf 3557072917) (lf 972862191839690772) (lf 3557072917) (lf 3557072917)) (lf 122060489244826) (lf 3293511)) (node (node (lf 2214846491) (lf 1035922480349102124) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 7674755355251759988778) (lf 5033746499) (lf 5033746499)) (lf 56631493189671) (lf 810731504870522904))) (node (node (node (lf 83572548509830) (lf 126450682888203) (lf 83572548509830) (lf 83572548509830)) (node (lf 11342766243) (lf 8412697194487219961932) (lf 11342766243) (lf 11342766243)) (lf 112713566560397) (lf 811059)) (node (node (lf 7674638256168252833928) (lf 1035911484024619032) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 972868788104249352) (lf 1433647) (lf 1433647)) (lf 117112149942421) (lf 3375389)) (node (node (lf 88520954929289) (lf 1026913080728682536) (lf 88520954929289) (lf 88520954929289)) (node (lf 135252682358934) (lf 972886381095862292) (lf 135252682358934) (lf 135252682358934)) (lf 6510338139) (lf 3424599)) (node (node (lf 14966579355) (lf 8043744285419708792884) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 999917877686157380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 843877) (lf 83571944390680))) (node (node (node (lf 112711552868493) (lf 117656804851798) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786647049) (lf 8634103163766457532500) (lf 26940786647049) (lf 26940786647049)) (lf 7449731143) (lf 8121147479)) (node (node (lf 46731190542357) (lf 83570937561112) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 5534689831825006821388) (lf 12819226795) (lf 12819226795)) (lf 135804653084887) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 92367030583336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 999917874599149590) (lf 32439015923739) (lf 32439015923739)) (lf 53332555735073) (lf 3359083)) (node (node (lf 10805813401) (lf 102262635036730) (lf 10805813401) (lf 10805813401)) (lf 127007486173379) (lf 59930564976683) (lf 810740301231980584))))) (node (node (node (node (node (lf 155653) (lf 1035920282332479528) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 102262635233338) (lf 2617548835) (lf 2617548835)) (lf 1035945575395639430) (lf 13355929156955920744490)) (node (node (lf 253969) (lf 1053962168632688730) (lf 253969) (lf 253969)) (node (lf 401449) (lf 981902374564741206) (lf 401449) (lf 401449)) (lf 16040730831) (lf 2023639)) (node (node (lf 99516071190675) (lf 1053925883742339096) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 6272559594774731063308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211661586583) (lf 3211569)) (node (node (lf 120407060603027) (lf 810742495758942252) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 8781370839695903424538) (lf 105015911211163) (lf 105015911211163)) (lf 1859683) (lf 3375473))) (node (node (node (lf 1335443) (lf 98965375221812) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 981902372551442504) (lf 29140078370853) (lf 29140078370853)) (lf 99740291179273090748661770) (lf 7315693645)) (node (node (lf 1302663) (lf 126453166309478) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 1053962167626055770) (lf 129204361732267) (lf 129204361732267)) (lf 114912791199888) (lf 3178761)) (node (node (lf 10256524826167014998022) (lf 8412670146501176623132) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170915) (lf 8191075021639542636556) (lf 12148170915) (lf 12148170915)) (lf 14564376728) (lf 3162431)) (node (node (lf 85837127663781805736230924) (lf 954857687056285740) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 8191147092427720228900) (lf 1564847) (lf 1564847)) (lf 15369781444) (lf 3359103))) (node (node (node (lf 1368199) (lf 981886982677020730) (lf 1368199) (lf 1368199)) (node (lf 810742502202319010) (lf 125352379449416) (lf 810742502202319010) (lf 810742502202319010)) (lf 8634058123378647646346) (lf 909421)) (node (node (lf 5436219409) (lf 810731500642664472) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307651620) (lf 5903633718300100444168) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14430134419) (lf 3227927)) (node (node (lf 1677910037) (lf 810740296735686696) (lf 1677910037) (lf 1677910037)) (node (lf 99517749035156) (lf 8191075026037589147668) (lf 99517749035156) (lf 99517749035156)) (lf 6241869909) (lf 3342667)) (node (node (lf 4228112411) (lf 918833285130944564) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 972886382974910512) (lf 13624729795) (lf 13624729795)) (lf 127008828350631) (lf 83567715745803))) (node (node (node (lf 352267) (lf 981896878281670732) (lf 352267) (lf 352267)) (node (lf 15503581351) (lf 8634112166567665778764) (lf 15503581351) (lf 15503581351)) (lf 112713499443340) (lf 2023603)) (node (node (lf 10403094675) (lf 918817894920978456) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 972874285662470152) (lf 3154468903) (lf 3154468903)) (lf 117112082825364) (lf 3178785)) (node (node (lf 119307280490633) (lf 918826691014000680) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120606761) (lf 1071975468502990868) (lf 8120606761) (lf 8120606761)) (lf 6376087639) (lf 3473755)) (node (node (lf 1318945) (lf 981883682867068980) (lf 1318945) (lf 1318945)) (node (lf 116561924366530) (lf 1071975472529522768) (lf 116561924366530) (lf 116561924366530)) (lf 8121016393) (lf 810733703893778460)))) (node (node (node (node (lf 286731) (lf 810742500255236140) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 1053944575440011322) (lf 6644097059) (lf 6644097059)) (lf 4899528773) (lf 129207851638955)) (node (node (lf 385055) (lf 126452897726560) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 8634103164865969160278) (lf 92919941079177) (lf 92919941079177)) (lf 14966972615) (lf 1711431637323710524)) (node (node (lf 117110136283283) (lf 8412526031313100505116) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 7305577262904345001996) (lf 97318524526761) (lf 97318524526761)) (lf 135804116066455) (lf 3391797)) (node (node (lf 6862900449933387776138) (lf 8412553061706957799468) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816283967642) (lf 972874286870429722) (lf 102816283967642) (lf 102816283967642)) (lf 15772459235) (lf 3359091))) (node (node (node (lf 872488965) (lf 981883683873701940) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 117655797940296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 120410416455883) (lf 7449960551)) (node (node (lf 1695903) (lf 702645112806801432) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 126451891093600) (lf 102816082649251) (lf 102816082649251)) (lf 14027423888) (lf 3293449)) (node (node (lf 10256777031044682629126) (lf 981870487116922908) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466515) (lf 999917873928060940) (lf 1466515) (lf 1466515)) (lf 12765570287955625001034) (lf 3350935)) (node (node (lf 88521223348365) (lf 8634058105779951190060) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564849) (lf 972874287675736102) (lf 1564849) (lf 1564849)) (lf 15369535652) (lf 3473791))) (node (node (node (lf 79790579942186610048679940) (lf 102263910498362) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 8043735291414593568844) (lf 1368103) (lf 1368103)) (lf 44535388921869) (lf 7449747505)) (node (node (lf 14026940557) (lf 837753101628162072) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 7231844327605877866504) (lf 95119232770189) (lf 95119232770189)) (lf 46734814781461) (lf 3490073)) (node (node (lf 2214797333) (lf 8633913988392851816488) (lf 2214797333) (lf 2214797333)) (node (lf 12013854871) (lf 972868788909555732) (lf 12013854871) (lf 12013854871)) (lf 6510321741) (lf 3342673)) (node (node (lf 6375858207) (lf 1035926877187407924) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 999917876343980080) (lf 15235375299) (lf 15235375299)) (lf 135805189808295) (lf 981868290710913048))) (node (node (node (lf 1400971) (lf 1053954472319729740) (lf 1400971) (lf 1400971)) (node (lf 22542605918217) (lf 981901273442500692) (lf 22542605918217) (lf 22542605918217)) (lf 5436465223) (lf 135255098540210)) (node (node (lf 12013723795) (lf 963853889584152600) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 7674737322161552801800) (lf 7449468967) (lf 7449468967)) (lf 47834326425623) (lf 3162407)) (node (node (lf 972861642219094152) (lf 963862687287787560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 171531867422744) (lf 972865490508840982) (lf 171531867422744) (lf 171531867422744)) (lf 122610177982670) (lf 3375457)) (node (node (lf 10625473221738958618640) (lf 8634103146174271488052) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1630279) (lf 8121000009) (lf 963856091224653852)))) (node (node (node (node (lf 548899) (lf 1026915282369413164) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1026932871938015304) (lf 15235063971) (lf 15235063971)) (lf 4899528713) (lf 129207784521898)) (node (node (lf 1187979) (lf 1035953267681312868) (lf 1187979) (lf 1187979)) (node (lf 96768366002340) (lf 1053959968602800214) (lf 96768366002340) (lf 96768366002340)) (lf 1712209) (lf 210014640521278)) (node (node (lf 117110136348821) (lf 1035913683047874588) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318390276241) (lf 8191020978444014092300) (lf 97318390276241) (lf 97318390276241)) (lf 9076770979996205891734) (lf 3211577)) (node (node (lf 8043618172539877081226) (lf 1035922479140896812) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124061) (lf 972867690203217952) (lf 4094124061) (lf 4094124061)) (lf 15504007363) (lf 3219847))) (node (node (node (lf 1409392645) (lf 1035926879402246196) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130211) (lf 1053962166686400584) (lf 125905424130211) (lf 125905424130211)) (lf 129207314784459) (lf 131407411994831)) (node (node (lf 1140957193) (lf 756688306724732952) (lf 1140957193) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 1053968764695822438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6107619411) (lf 3162383)) (node (node (lf 14429659287) (lf 1026906483659112476) (lf 14429659287) (lf 14429659287)) (node (lf 3557187605) (lf 972859992816402452) (lf 3557187605) (lf 3557187605)) (lf 122610245001371) (lf 3211591)) (node (node (lf 86321998758028) (lf 8486529189186280128556) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 1071975469710950438) (lf 1597507) (lf 1597507)) (lf 7449927719) (lf 756688309341978648))) (node (node (node (lf 79791760605869320014209030) (lf 9328918600) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10847144904496058220550) (lf 8043744298613848326220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 100344827939109294114947084) (lf 974947)) (node (node (lf 11879587985) (lf 981868287690866712) (lf 11879587985) (lf 11879587985)) (node (lf 96768634470540) (lf 6494001586253917896712) (lf 96768634470540) (lf 96768634470540)) (lf 102762974726246480931749908) (lf 3277083)) (node (node (lf 88520954929301) (lf 963862685005971496) (lf 88520954929301) (lf 88520954929301)) (node (lf 16577257623) (lf 972874286467776532) (lf 16577257623) (lf 16577257623)) (lf 6241755165) (lf 3473749)) (node (node (lf 14966595743) (lf 918833288083767348) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 7674737355146901635140) (lf 55530505183301) (lf 55530505183301)) (lf 1108012517094375590) (lf 1035911486239457304))) (node (node (node (lf 80999653353768227677749252) (lf 116557561659476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 1053958868151566420) (lf 2751782921) (lf 2751782921)) (lf 6375989323) (lf 958517)) (node (node (lf 7748434236364146507923) (lf 8486484142194890063896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 8191291192222633558024) (lf 12819243183) (lf 12819243183)) (lf 119311441748167) (lf 3309863)) (node (node (lf 50031738724379) (lf 981877085797302312) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064422427) (lf 7674728322658879438870) (lf 33539064422427) (lf 33539064422427)) (lf 122609909481630) (lf 3375461)) (node (node (lf 10805829789) (lf 1026922976333332538) (lf 10805829789) (lf 10805829789)) (lf 98531217821732469624815622) (lf 598057) (lf 85771236081692)))) (node (node (node (node (lf 1597575) (lf 94567329103916) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 1026937269984591944) (lf 12013887651) (lf 12013887651)) (lf 5436416009) (lf 7315742765)) (node (node (lf 1695889) (lf 125353654681700) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 8486529214475047567450) (lf 1400875) (lf 1400875)) (lf 6510223437) (lf 3318163)) (node (node (lf 954862087519248530) (lf 918820092333621276) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466419) (lf 972862191302819852) (lf 1466419) (lf 1466419)) (lf 14564376788) (lf 3359035)) (node (node (lf 15944730714125) (lf 8633995055385167888428) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 999917875270238240) (lf 1564735) (lf 1564735)) (lf 8634112179769926238370) (lf 3441021))) (node (node (node (lf 319495) (lf 98965375615028) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 128649974775880) (lf 99517413531813) (lf 99517413531813)) (lf 129207314768067) (lf 1076488969238724782)) (node (node (lf 3288473609) (lf 8043555118842196099096) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 5903624711100845686792) (lf 1417261) (lf 1417261)) (lf 14295916739) (lf 3293455)) (node (node (lf 7895918115861830975622) (lf 1026906485001322524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025196665124454420) (lf 8781343814799604269076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 122060489179290) (lf 3342663)) (node (node (lf 2214846487) (lf 1053936878858616876) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 8191264189316566958122) (lf 13356277955) (lf 13356277955)) (lf 61029808136231) (lf 810731505138958360))) (node (node (node (lf 92368641532038) (lf 126453166161992) (lf 92368641532038) (lf 92368641532038)) (node (lf 11745435815) (lf 8634058123372137234508) (lf 11745435815) (lf 11745435815)) (lf 114912724033677) (lf 679987)) (node (node (lf 1204243) (lf 83570937364504) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 8191102041038283653128) (lf 3288719403) (lf 3288719403)) (lf 119311307415701) (lf 3391773)) (node (node (lf 119307817394327) (lf 1035920280117641256) (lf 119307817394327) (lf 119307817394327)) (node (lf 135251876954262) (lf 7674755343157132083220) (lf 135251876954262) (lf 135251876954262)) (lf 53332690001999) (lf 3490135)) (node (node (lf 12819095703) (lf 963869282746941492) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 972891882009526342) (lf 117111747289283) (lf 117111747289283)) (lf 6913040457) (lf 83572212826136))) (node (node (node (lf 112711552966797) (lf 119856096346202) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751766537) (lf 1026937271326900308) (lf 2751766537) (lf 2751766537)) (lf 7449862223) (lf 974951)) (node (node (lf 29138736029701) (lf 8486529178191163850776) (lf 29138736029701) (lf 29138736029701)) (node (lf 16040452267) (lf 5682263784414951669772) (lf 16040452267) (lf 16040452267)) (lf 122610110881943) (lf 3260715)) (node (node (lf 85232590957989897410068490) (lf 8486529186987256873000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584834534455804051498) (lf 1071975468637208598) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1585320401457348688) (lf 3391851)) (node (node (lf 10805813393) (lf 918836586618650682) (lf 10805813393) (lf 10805813393)) (lf 127008023044291) (lf 61030076604459) (lf 92368037019688))))) (node (node (node (node (node (lf 286725) (lf 1053934681110429736) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8486529196882861523002) (lf 2885984291) (lf 2885984291)) (lf 1035945575865442438) (lf 131407411962059)) (node (node (lf 385041) (lf 119855828107354) (lf 385041) (lf 385041)) (node (lf 3288670217) (lf 1026938369496318038) (lf 3288670217) (lf 3288670217)) (lf 13893198023) (lf 991351)) (node (node (lf 117108257235091) (lf 8412471988117571960860) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 6493920523659648335884) (lf 1450033) (lf 1450033)) (lf 135804653068487) (lf 3244337)) (node (node (lf 120409073885339) (lf 8412526040109193527340) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454634) (lf 6272631660065350516762) (lf 104466155454634) (lf 104466155454634)) (lf 7181475939) (lf 3408241))) (node (node (node (lf 1597587) (lf 918833289358835764) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 117654187327560) (lf 55528894341157) (lf 55528894341157)) (lf 99740291233317385855918090) (lf 7315693613)) (node (node (lf 1433735) (lf 128652189565034) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 1035953265466703968) (lf 102815948431523) (lf 102815948431523)) (lf 114912791199888) (lf 3211529)) (node (node (lf 84023517438318590189256710) (lf 8634031075386093895708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 8191093036038052151308) (lf 12148170899) (lf 12148170899)) (lf 14564360344) (lf 3244351)) (node (node (lf 88521223397525) (lf 8043744281021662281772) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564831) (lf 8191210142822503530532) (lf 1564831) (lf 1564831)) (lf 15369781412) (lf 3383707))) (node (node (node (lf 1630343) (lf 1026922978950807610) (lf 1630343) (lf 1630343)) (node (lf 1026915284316102818) (lf 1053968763756265544) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8634058124478159274122) (lf 7449976913)) (node (node (lf 9731940489) (lf 810731502253277208) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238059478307602444) (lf 7231799291609604079624) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14698569923) (lf 3277079)) (node (node (lf 18143619768329) (lf 810740298346299432) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148048020) (lf 8781370836397368541204) (lf 12148048020) (lf 12148048020)) (lf 6241869901) (lf 3375437)) (node (node (lf 6375596059) (lf 981883680853655604) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 972888581998198832) (lf 14161600707) (lf 14161600707)) (lf 135805726941383) (lf 918817896196046872))) (node (node (node (lf 614411) (lf 112159514951756) (lf 614411) (lf 614411)) (node (lf 8486285992611741450374) (lf 1035940072535146572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 114362968211596) (lf 1859795)) (node (node (lf 12013707411) (lf 8412670144302153367576) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 7305793433487435923464) (lf 4228243499) (lf 4228243499)) (lf 118761551593620) (lf 3244321)) (node (node (lf 119307817394313) (lf 8412670153098246389800) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120606745) (lf 8781343815899115896854) (lf 8120606745) (lf 8120606745)) (lf 105784551419033653416149022) (lf 3490139)) (node (node (lf 18143888220177) (lf 1026919677798645812) (lf 18143888220177) (lf 18143888220177)) (node (lf 125358017388738) (lf 1071978771601277022) (lf 125358017388738) (lf 125358017388738)) (lf 991333) (lf 810733704162213916)))) (node (node (node (node (lf 548875) (lf 837764098019508268) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 954875276826345544) (lf 11208532131) (lf 11208532131)) (lf 40136939708425) (lf 130857656139978)) (node (node (lf 647199) (lf 126453166162016) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 1026938370838528086) (lf 97318121824393) (lf 97318121824393)) (lf 16040714439) (lf 7449862207)) (node (node (lf 99516339658901) (lf 810733702887145500) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 7453151215494289850380) (lf 11879702701) (lf 11879702701)) (lf 9076798002144061571270) (lf 3424565)) (node (node (lf 8043492070650799079562) (lf 837764096744439852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 8191264180520473935898) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369789635) (lf 3252619))) (node (node (node (lf 1409359877) (lf 981883684142137396) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044227608580) (lf 119853210615880) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 129206509478091) (lf 909419)) (node (node (lf 1695919) (lf 6862945483724127797272) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 128650914381920) (lf 129205167055019) (lf 129205167055019)) (lf 1728595) (lf 3326217)) (node (node (lf 10268893331) (lf 8412697168098940895260) (lf 10268893331) (lf 10268893331)) (node (lf 12550824099) (lf 1071975467966119948) (lf 12550824099) (lf 12550824099)) (lf 12765570287955625000986) (lf 3547567)) (node (node (lf 720662262378037388) (lf 981879284820557868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564833) (lf 8191246172719034187814) (lf 1564833) (lf 1564833)) (lf 1892455) (lf 3506559))) (node (node (node (lf 79791760533807327459983364) (lf 112159514787912) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 954875277631717452) (lf 56628003282983) (lf 56628003282983)) (lf 42336231399437) (lf 893009)) (node (node (lf 10805715081) (lf 918817891968155672) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 7674566185375712411656) (lf 97318390243469) (lf 97318390243469)) (lf 51132995510293) (lf 3162395)) (node (node (lf 1677893641) (lf 837761897721184296) (lf 1677893641) (lf 1677893641)) (node (lf 12819161239) (lf 8191102047635353419796) (lf 12819161239) (lf 12819161239)) (lf 6510321693) (lf 3375445)) (node (node (lf 10805829787) (lf 1053941275965325364) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 1071975470382039088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108016365720846534) (lf 981868290979348504))) (node (node (node (lf 1663115) (lf 112159515148364) (lf 1663115) (lf 1663115)) (node (lf 3288670247) (lf 8412697198885266473044) (lf 3288670247) (lf 3288670247)) (lf 6376005711) (lf 991349)) (node (node (lf 14161207443) (lf 963853891194765336) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 972886380290555912) (lf 7449600047) (lf 7449600047)) (lf 52232641372183) (lf 3211559)) (node (node (lf 972865490711134344) (lf 8412697174696010661928) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 171531867324440) (lf 8781370837496880168982) (lf 171531867324440) (lf 171531867324440)) (lf 1004422578034032798) (lf 3408225)) (node (node (lf 10625756950164884652056) (lf 1026919679140855860) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 56630687899719) (lf 6778593321) (lf 1035913685262712860)))) (node (node (node (node (lf 1138823) (lf 1035922481624170540) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 1035940071326974024) (lf 11476983971) (lf 11476983971)) (lf 5436416069) (lf 893035)) (node (node (lf 1187975) (lf 1053967666459263076) (lf 1187975) (lf 1187975)) (node (lf 92919873962120) (lf 1026940568519573594) (lf 92919873962120) (lf 92919873962120)) (lf 53331750412361) (lf 210014103650366)) (node (node (lf 810733705035423890) (lf 1053928081825792028) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879686289) (lf 8781316788803793485836) (lf 11879686289) (lf 11879686289)) (lf 9076798002144061472918) (lf 3227961)) (node (node (lf 1286173) (lf 1053936877918814252) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 7674728328156437577760) (lf 4094074925) (lf 4094074925)) (lf 15504007331) (lf 3375485))) (node (node (node (lf 2483200005) (lf 1035926879670681652) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 119854821228616) (lf 99517413499043) (lf 99517413499043)) (lf 120410416439491) (lf 131407411994799)) (node (node (lf 2214731789) (lf 8412471985918548705304) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695816810634) (lf 666609718516678668) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 5839151123) (lf 3211535)) (node (node (lf 10671546515) (lf 1053928081825988636) (lf 10671546515) (lf 10671546515)) (node (lf 4094074917) (lf 6272586620770541846548) (lf 4094074917) (lf 4094074917)) (lf 120410684874907) (lf 3227975)) (node (node (lf 87971467526284) (lf 8634103141776224976940) (lf 87971467526284) (lf 87971467526284)) (node (lf 4765294659) (lf 8191147095726255112234) (lf 4765294659) (lf 4765294659)) (lf 7986798663) (lf 756688309610414104))) (node (node (node (lf 92919001391241) (lf 125353654517832) (lf 92919001391241) (lf 92919001391241)) (node (lf 10847144907794660253702) (lf 963882476886474828) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 100344827939109294114897932) (lf 974931)) (node (node (lf 14027071633) (lf 83569326751768) (lf 14027071633) (lf 14027071633)) (node (lf 95119165653132) (lf 7453232278088559411208) (lf 95119165653132) (lf 95119165653132)) (lf 12544308438262509764628) (lf 3293467)) (node (node (lf 84122774184073) (lf 981877083783888936) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465551376534) (lf 8781442893991406600212) (lf 104465551376534) (lf 104465551376534)) (lf 1826911) (lf 3490133)) (node (node (lf 10671579287) (lf 8412670159695316156468) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 972886384317087812) (lf 55531042054213) (lf 55531042054213)) (lf 1108016365720617126) (lf 1035911486507892760))) (node (node (node (lf 95118293082253) (lf 981902375571374166) (lf 95118293082253) (lf 95118293082253)) (node (lf 335911) (lf 116556286394452) (lf 335911) (lf 335911)) (lf 7449731147) (lf 2023543)) (node (node (lf 1220629) (lf 981868289704280088) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 999917873659625480) (lf 16040468655) (lf 16040468655)) (lf 119311441748119) (lf 3326247)) (node (node (lf 50031738740763) (lf 1026913080728879144) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 8191246163922941165590) (lf 34638576115739) (lf 34638576115739)) (lf 1004422578034032798) (lf 3424613)) (node (node (lf 10805829785) (lf 1035930175722291258) (lf 10805829785) (lf 10805829785)) (lf 98531217821735768226848774) (lf 8120770601) (lf 774711504212951080)))) (node (node (node (node (lf 1204363) (lf 837768495797583924) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 1035944469373550664) (lf 15235113123) (lf 15235113123)) (lf 1663051) (lf 893029)) (node (node (lf 1302667) (lf 1053968765970890854) (lf 1302667) (lf 1302667)) (node (lf 58827831877675) (lf 8634103167064992415834) (lf 58827831877675) (lf 58827831877675)) (lf 6510223433) (lf 3350935)) (node (node (lf 954862087519273109) (lf 918820093944234012) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3959857203) (lf 6272613637970259607564) (lf 3959857203) (lf 3959857203)) (lf 119311374647448) (lf 3391803)) (node (node (lf 18143888187405) (lf 918828890037256236) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432179320012783646) (lf 1071975469308297248) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1876069) (lf 3473789))) (node (node (node (lf 581639) (lf 102263910105146) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 8053850184) (lf 125905692598437) (lf 125905692598437)) (lf 8043708269824413548682) (lf 131407344681134)) (node (node (lf 5435957257) (lf 774702705234247704) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 7674512142180183867400) (lf 26941055131685) (lf 26941055131685)) (lf 14295916691) (lf 3326223)) (node (node (lf 1253401) (lf 1035913684256079900) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 6272613642368306118676) (lf 99517816152213) (lf 99517816152213)) (lf 120410617757850) (lf 3162443)) (node (node (lf 4228128799) (lf 837768491569725492) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 8191291210914331230250) (lf 13624713411) (lf 13624713411)) (lf 65427854647335) (lf 837753102634795032))) (node (node (node (lf 92369178402950) (lf 128652189450312) (lf 92369178402950) (lf 92369178402950)) (node (lf 127005338443943) (lf 981896877006602316) (lf 127005338443943) (lf 127005338443943)) (lf 114362968260804) (lf 13651122103079349665842)) (node (node (lf 1543675923) (lf 8043699234030272217112) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 8781397851398063046664) (lf 3288719399) (lf 3288719399)) (lf 118761551708356) (lf 3440925)) (node (node (lf 119307280507017) (lf 1053934678895558696) (lf 119307280507017) (lf 119307280507017)) (node (lf 135252682260630) (lf 972891878654083092) (lf 135252682260630) (lf 135252682260630)) (lf 6510338135) (lf 3359067)) (node (node (lf 14966579351) (lf 963869284357554228) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 999917877820375110) (lf 125907840311491) (lf 125907840311491)) (lf 991335) (lf 756690508365234204))) (node (node (node (lf 774704907479523466) (lf 1026940571136852058) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 335909) (lf 1035944470581657684) (lf 335909) (lf 335909)) (lf 14027448523) (lf 974935)) (node (node (lf 46732801155093) (lf 8634103130781108699160) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 5903624713299868942348) (lf 12819226791) (lf 12819226791)) (lf 135804250415303) (lf 3457325)) (node (node (lf 102815008792731) (lf 1026913082071089192) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834534455804051482) (lf 6272613645666841002010) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1585320401457348640) (lf 3441003)) (node (node (lf 10805780625) (lf 954865383637680186) (lf 10805780625) (lf 10805780625)) (lf 127008023109831) (lf 13355938164705535475786) (lf 92368305455144))))) (node (node (node (node (node (lf 548869) (lf 92368037412904) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 1026922977675739194) (lf 2886000675) (lf 2886000675)) (lf 8486466157489704943750) (lf 131407411962027)) (node (node (lf 647185) (lf 119856096542810) (lf 647185) (lf 647185)) (node (lf 335881) (lf 117655798022230) (lf 335881) (lf 335881)) (lf 14966972619) (lf 893021)) (node (node (lf 99516339626131) (lf 756690507358601244) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703017) (lf 7010429357724455305228) (lf 3288703017) (lf 3288703017)) (lf 122609976533143) (lf 3309873)) (node (node (lf 120407194820755) (lf 810742498980167724) (lf 120407194820755) (lf 120407194820755)) (node (lf 104466155454618) (lf 6493992588950267789338) (lf 104466155454618) (lf 104466155454618)) (lf 7181492323) (lf 3457393))) (node (node (node (lf 1597603) (lf 954862086377865268) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1026938369496236104) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 99740291233317385788735498) (lf 7315497005)) (node (node (lf 1695879) (lf 702645109585575960) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 1053967664244621408) (lf 129204227498147) (lf 129204227498147)) (lf 114912791199888) (lf 3227913)) (node (node (lf 10256777027746147745798) (lf 954848890963263516) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1532083) (lf 7453250294686092181516) (lf 1532083) (lf 1532083)) (lf 1794139) (lf 3277119)) (node (node (lf 88521223397517) (lf 963864886311043116) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 1071975469576732708) (lf 12819325087) (lf 12819325087)) (lf 125909249589412) (lf 3408255))) (node (node (node (lf 1122313) (lf 1053944576715079738) (lf 1122313) (lf 1122313)) (node (lf 1026919682362613922) (lf 126451891093576) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1679437) (lf 909393)) (node (node (lf 10805715085) (lf 8412526029114077249560) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 7674521149379438624776) (lf 97318390292645) (lf 97318390292645)) (lf 14698569875) (lf 3293463)) (node (node (lf 2214797335) (lf 8412526037910170271784) (lf 2214797335) (lf 2214797335)) (node (lf 12819259559) (lf 6272631656766815633428) (lf 12819259559) (lf 12819259559)) (lf 6241869853) (lf 3457357)) (node (node (lf 4228112407) (lf 98962489540660) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 972891880533131312) (lf 15235342531) (lf 15235342531)) (lf 135805726941351) (lf 954846693215076376))) (node (node (node (lf 1155211) (lf 1026932874555457612) (lf 1155211) (lf 1155211)) (node (lf 1384489) (lf 1053954471044661324) (lf 1384489) (lf 1384489)) (lf 1695823) (lf 1859763)) (node (node (lf 14161191059) (lf 954846691940007960) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 7674728314962298044424) (lf 7449468971) (lf 7449468971)) (lf 1761367) (lf 3277089)) (node (node (lf 720660063086346376) (lf 954855488033030184) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120508441) (lf 7231844335302459260950) (lf 8120508441) (lf 8120508441)) (lf 122610245099727) (lf 3318163)) (node (node (lf 53328528777241) (lf 98964100350004) (lf 53328528777241) (lf 53328528777241)) (lf 125358554259650) (lf 827465) (lf 85771235688476)))) (node (node (node (node (lf 286739) (lf 94567328710700) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 981896874993221704) (lf 11476967587) (lf 11476967587)) (lf 5436416071) (lf 130857656139946)) (node (node (lf 647215) (lf 9060679776) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 8634112172065223917654) (lf 97318121808009) (lf 97318121808009)) (lf 16040845519) (lf 210014640652382)) (node (node (lf 117108525703317) (lf 837755300651417628) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702697) (lf 7674512144379207122956) (lf 11879702697) (lf 11879702697)) (lf 8191327264458147414166) (lf 3522869)) (node (node (lf 8043618172539944263818) (lf 918828887084433452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124085) (lf 999917874867585050) (lf 4094124085) (lf 4094124085)) (lf 15369789603) (lf 3449251))) (node (node (node (lf 2483101701) (lf 98965375418420) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552483) (lf 1026940568519524424) (lf 95119098552483) (lf 95119098552483)) (lf 120410282221763) (lf 909415)) (node (node (lf 7600842271574581133446) (lf 756688305114120216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167022243) (lf 1035953266674679908) (lf 129205167022243) (lf 129205167022243)) (lf 5839167571) (lf 3178765)) (node (node (lf 10671562903) (lf 8486484144393913319452) (lf 10671562903) (lf 10671562903)) (node (lf 12550824083) (lf 5903633724897170210836) (lf 12550824083) (lf 12550824083)) (lf 12765561280206010400794) (lf 3227973)) (node (node (lf 87971467575444) (lf 1026915279752134700) (lf 87971467575444) (lf 87971467575444)) (node (lf 1450145) (lf 8191291208715307974694) (lf 1450145) (lf 1450145)) (lf 6913024071) (lf 9060286475))) (node (node (node (lf 79791760605864921497911300) (lf 116557561364552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10846892702916925472774) (lf 8412670172889455689804) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 44535388872717) (lf 663601)) (node (node (lf 11879456905) (lf 954846689523990552) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 972865489569316872) (lf 792728653582860428) (lf 792728653582860428)) (lf 12544308438262509879364) (lf 3195163)) (node (node (lf 2214797321) (lf 918826688061177896) (lf 2214797321) (lf 2214797321)) (node (lf 16577454247) (lf 8781397857995132813332) (lf 16577454247) (lf 16577454247)) (lf 6241820749) (lf 3391829)) (node (node (lf 10805829783) (lf 98964100153396) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 8191291221909447508030) (lf 1613893) (lf 1613893)) (lf 1108016365720846502) (lf 83572212629528))) (node (node (node (lf 1155085) (lf 1026937272601968724) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 981901275053113428) (lf 26940786663433) (lf 26940786663433)) (lf 7449747535) (lf 958565)) (node (node (lf 12013756563) (lf 981868288093667352) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8191246156226359771144) (lf 11879702699) (lf 11879702699)) (lf 12618104422856248672326) (lf 3227943)) (node (node (lf 972865490711117960) (lf 8486484150990983086120) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1531963) (lf 6272631657866327261206) (lf 1531963) (lf 1531963)) (lf 122610177982622) (lf 3490145)) (node (node (lf 10625756950164884619280) (lf 1035926878395613236) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 98530627489893313900199942) (lf 991305) (lf 1035913685531148316)))) (node (node (node (node (lf 1204359) (lf 1053936880133685292) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 112158239719496) (lf 12013854883) (lf 12013854883)) (lf 44535120437257) (lf 7315742821)) (node (node (lf 1302673) (lf 125352379449351) (lf 1302673) (lf 1302673)) (node (lf 96768366002312) (lf 1035947767908532314) (lf 96768366002312) (lf 96768366002312)) (lf 53331750395977) (lf 3187075)) (node (node (lf 954848893111279762) (lf 85769960620060) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879653521) (lf 6051225687487578062860) (lf 11879653521) (lf 11879653521)) (lf 9076798001593970114710) (lf 3277113)) (node (node (lf 18143888236565) (lf 94566053642284) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074909) (lf 972885282389524512) (lf 4094074909) (lf 4094074909)) (lf 15772442819) (lf 3391869))) (node (node (node (lf 73735) (lf 1053941278180196404) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 125351037239368) (lf 125905692565667) (lf 125905692565667)) (lf 129206509461699) (lf 131407344877774)) (node (node (lf 3288473613) (lf 756688308335345688) (lf 3288473613) (lf 3288473613)) (node (lf 8633913990596238000266) (lf 5460866824533992112136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14430150867) (lf 3244303)) (node (node (lf 14429642899) (lf 85769960816668) (lf 14429642899) (lf 14429642899)) (node (lf 4094074901) (lf 7453178241490100633620) (lf 4094074901) (lf 4094074901)) (lf 122060489244874) (lf 3260743)) (node (node (lf 1302559) (lf 1026915281094344748) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 8191246174918057443370) (lf 5033730115) (lf 5033730115)) (lf 6912794663) (lf 774702708119928856))) (node (node (node (lf 756688309946753158) (lf 126452897726536) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 10847144907794593103878) (lf 981896875395989580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912724082885) (lf 811091)) (node (node (lf 14027202705) (lf 1026904284635660312) (lf 14027202705) (lf 14027202705)) (node (lf 96768634421388) (lf 7674593206973476683784) (lf 96768634421388) (lf 96768634421388)) (lf 119311307530437) (lf 3326235)) (node (node (lf 119307280507029) (lf 92365419773992) (lf 119307280507029) (lf 119307280507029)) (node (lf 135252682358950) (lf 8781505944386189901844) (lf 135252682358950) (lf 135252682358950)) (lf 53332690034775) (lf 3359063)) (node (node (lf 12819095707) (lf 954862085102796852) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 972891881875308612) (lf 55531042086981) (lf 55531042086981)) (lf 9076870067985174806694) (lf 1053925885017407512))) (node (node (node (lf 112710479126669) (lf 1035945571099918422) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751782921) (lf 8486529211176512684116) (lf 2751782921) (lf 2751782921)) (lf 6375989319) (lf 991351)) (node (node (lf 29139004497941) (lf 1026904284635856920) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 1071975467697684488) (lf 11745452199) (lf 11745452199)) (lf 122610110881991) (lf 3162411)) (node (node (lf 85231410240267290920763402) (lf 1053934678895755304) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8191291199919214952470) (lf 34638576050203) (lf 34638576050203)) (lf 53332689952801) (lf 3457381)) (node (node (lf 88521223381137) (lf 1053944574500208698) (lf 88521223381137) (lf 88521223381137)) (lf 98531217821735768159698950) (lf 1925227) (lf 810740300963545128)))) (node (node (node (node (lf 1335435) (lf 837768496066019380) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1053958868151468104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 58829979623499) (lf 893005)) (node (node (lf 1433739) (lf 126452897874022) (lf 1433739) (lf 1433739)) (node (lf 90068884478223274941366282) (lf 1026940569861783642) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 101553310987325458780586000) (lf 3482023)) (node (node (lf 1237015) (lf 8043735265026314502172) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 7453205258689818394636) (lf 1482931) (lf 1482931)) (lf 119311374647448) (lf 3473723)) (node (node (lf 85837127663781805736280084) (lf 8412670155297269645356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 8191102056431446442020) (lf 1564859) (lf 1564859)) (lf 6778560549) (lf 3506557))) (node (node (node (lf 1122439) (lf 954865384644313146) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 1035953265466703944) (lf 125906229469349) (lf 125906229469349)) (lf 8634004080183119200394) (lf 131407076245678)) (node (node (lf 3288604689) (lf 8412490000317058220056) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350187) (lf 972858892499451912) (lf 33538393350187) (lf 33538393350187)) (lf 14698602707) (lf 3162391)) (node (node (lf 18143619768341) (lf 1053928082765594652) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148162724) (lf 7453205263087864905748) (lf 12148162724) (lf 12148162724)) (lf 999919527894007962) (lf 3195211)) (node (node (lf 6375612447) (lf 8412553066105004310580) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 999917875941326890) (lf 14161584323) (lf 14161584323)) (lf 131407143526599) (lf 837753102903230488))) (node (node (node (lf 106507) (lf 9060679752) (lf 106507) (lf 106507)) (node (lf 15503532199) (lf 112158239883340) (lf 15503532199) (lf 15503532199)) (lf 936861435992506508) (lf 2023651)) (node (node (lf 1812127763) (lf 918817893310365720) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 972870987127537672) (lf 4228259887) (lf 4228259887)) (lf 118761551708308) (lf 3490077)) (node (node (lf 88520954912905) (lf 92367030386728) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989973884518550) (lf 8191291198819703324692) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 6510338127) (lf 3391835)) (node (node (lf 14966841503) (lf 981883681256456244) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 972891882277961802) (lf 125908377182403) (lf 125908377182403)) (lf 843849) (lf 756690508633669660))) (node (node (node (lf 918820095555379338) (lf 1035947770123173978) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 2751766537) (lf 1053958869091172436) (lf 2751766537) (lf 2751766537)) (lf 14027448519) (lf 16577781975)) (node (node (lf 46732801187861) (lf 1026904285978066968) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 6051198665889813790732) (lf 16040452263) (lf 16040452263)) (lf 119311441649815) (lf 3522861)) (node (node (lf 120407194837147) (lf 1035920281325846568) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584825526706189451290) (lf 972865490777276442) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12986944728738600452128) (lf 3457387)) (node (node (lf 725166411895472272) (lf 963872582892437562) (lf 725166411895472272) (lf 725166411895472272)) (lf 963883583311200390) (lf 13355938164705535475754) (lf 918826692289069096))))))
set_option maxRecDepth 524288 in
private def p27756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a69ac59700511bf63c486fc967f162c3094b1f963e06640cb8b0c963f2c7c0cd8b3e9a670b7c698c0bf06111bde37b829e99cf070c01d8ce69a5f005c0128400880f01142034c9384de324a392ccbb0e4934b62b8857319eb12fc29e4ced81aa1292394c7670e51324e05d8cf68ddf0ba401d81c319ea1bbc64946f399da1bca377c6ef0f1a1c923a1c72b0e851b363c886cc9a57037409f81229a5301a40ec8d1c80b700fc02d4d27839e02ba692c48f1a11348e1068244980301ac60042578076095a35cc0cd00b1024635c80909a43035c68fc47f015d347606b8d1b890202ba68cc4ed14a5345e0318cce9a2b1cc4351469b806e019434d8d028e671b3c3994c49989207ba67ec3b919f9344e01b814f04e6012c002824e996732cc0484d1185c6324a687c5531805343606b8cb89a171ccc39fc7930e7d32e603582ef015d110603684408d6700dc04886b30f221a8c027800519f11cd60488cb902491ade04886b30d6e1e443c686a30e6a013400383ee888b01b42224d0980860bc40574d078386018406f8cce9a0711a401b83b91a05341601b8d0388220fc2680cd010121327e64f80909a031adc353804e8d7b1af40484cff806e05140924cfd8bf6109a34cc0370d31338e0a28ce299f71acc0484cf9992e094267bc149194533d61bb839c99e7051405c826f05ba328a678c037006210640264ca3806e1c0c3b386f3049e003c0028ca28e0700dc35586c70e0532ce65982548e4f1e043934ca5812232940f74cef8082077427d813a8e5f1e34397473b8e561cea676c7670da933ae10782428d6b1ad40484ce999a607aa673c0df024533962a084b30aae14b238ec7990e39338e01b80b9037607ac0918c4999761b9203ec06701920b3403e475f8f321d7a35dc6bb01211d3e3cc874e8def1bdc624830899c3097c1ab4cdf8cfa15743494cdd890602ba66dc48f0ae133663c886f699af081c2dd825699ab1e343774cd38dca1a9e3c686a699a305140f54ccf8072024465c812a8e371e9438d4c038cba1a2c601878a999b1e8c3494cc78cda32043d1c68b18061e8a65bc0630076081c663829f0dda1be63c986f8996732dc37746eb8076331a34ec06700f91a6e39d80910d3a1af234bc6eb0de61a5c34d86a30e7232ca665c6b701211a6604886b30d6e1a5c34c86a30e6a32ce659804e99931e3439a4cc7840e0942662c3b909da0fda661c03901760a040a486c381221acc35b86970d321a8c36187038096000c09146b180e60c2435887930e0533060368cbf88fa02ba65eccb9012132d665a809099771e343614cb98d8632de3c686b6996b1ae462081228e0f1a6c3834cb3800e0fc235fc7910d7d32c601c802f01720514648c04b0122324435146d38f021b4a64acc950dd532be0e0812280b300fc02c4cad8f221baa02bc03f00ad1b3e3c986ce8e631e443984cab81221b3c3c986b4993f327c35d4ca9807609b412781eb0dd61e443714ca783d60244652cc910dc5063e034818e8d8b1b143c086f09947048c0258ca18d7e32563c886a2986b01ac64a422780da30d201ac339006a089a64fc24f193b1a6c3794c9b85fa0d6a64cc7a70ef71e643bd4c978de6024434d86ba992b0be415a419380d2064a649c207049d064e07481928e030c24048870119231e44359405d807e01723c3c04305fa0834132469f8d3e1e1a647c0270485323611f833e991701a40c94c89842e08643354c8780aa05b2642c13306b5320e0b9819e990319dc349470b8f321c2a63fc10d18e70c7c1a0457f8d1615fc639879698fb18b45f14c7b987200a263cc321068131de2bd8c758e9e31ce3cc876c98e3043c0d74c3b896e14643a8c10f09bd1c363458c3b0e191b7636e86cb8f1e1d42350c6a10d9531be3a6875d8f4a1d723abc7a50ead31b61c38389065a0aca635c78f0e1931a601180250b35319e0fd80770361319617c82b098c70bdc1594c6187c21172255c43308b91286250809b0955317e33884af099d317601283e298b70844107838a98b30e1c1c5806b041e0be41594c578a0e14040794c55807e033c147805698a70cf407281148a2b0f0c28a4c5180da12141e18444989f054c626c0e10229312e578840f15d931263c88700988f025c04d85708e471e443914c45813602ac0ff415f807e03340af805898871cdc620c7810d8930fe190833e987b0284053802898771e3c3cd4c398422084c3354c37808a12141ff4c35890e1112619c48f015d30c607384c8985f197c3328510985b074c2b64c2b804a0efc1e0811b067a19aa614c5590afd309e06681cf02b207fa612c0cd007e059402c4c2381c2045a610c4810951307e01f80cf051e016a60ec103046a00a260dc2f50c7d145603684850879143e28a86610a1d306624084a9012e15c260bc1d303fd303603683bd1819305623f856f808a0eec200456b8ade02ac2b54c1388fe12a2608c03f01a2016a607c1d3090215c2606c45708fa10f2605c47f07fd302611c8028980f151420f86190a563016345875d18071e943ca4c0185f60ad25ffc21505612ff630c841f0c012fee1618bf98d161bf43c4879c97ef19a4330825f06b52fd6334866103aa075c1ac4bf38a8a107c2974bf18a8214b25f7c7a50f452fb6078818c97d712ec25e802897d315042ab84b30a552f9e24c849d14bd) (q (ReplayFast.packedGroup 6 0x1cd2723cdfd0889391603284730e79390e17481cb19950b2606482c9010139060eb8383031538fe33d86909c7b034c0e880ae9c77034c0e980ae9c7312342024e3785de0b1c71ac20f056138ce0128e2517d6045a718c4bf1b8138be2c285a08897112c2248b089b2b36541f74e2d81aa031c58746af88d6104435783f4969f0b741708b4e9c571dbc3ce4e2980d60be40574e2781ba037c57d473580721cd2712c5931c471a043354e218136026431e4e1f862a01e4169429f85b6081415e829e9c3b11e42d883f09c3713dc24584049be312146f84cbd837632f40944e198706319270bc5ff1c2b0e6c14d83849c271d943d687630eee18b42fe8e118ca61a3a707c39f064e0e12706c07b0369382e70589490bd227b2705c5f10bca251a704cbef0d1d381e25784d09c0712bc7014e058ede1eb2701ccdf09a2380636587a89bff04341a04dfd897e14e26fdc0e3031537e631686909bef1b6c3b64df58cca168a6f9c4b909b937c61e184009bdf01ec16b4ded9bd213526f5c45911430ef41f1485990b222826f4c7550f39379e2ac85410af9379625c84de9bc70c841c546018c2a18026f0c4b909c5377e1f084e29bbb04cc6edc6830a2d376618f8dca9baf1a0c1ac4dd5847e0d126e9c6650b460efc1f14dd1896e137a6e7c4330a7937361f085a89b971a0c09983588c0318b43004dc98b1618326e3c4330a6d21662f788589b8b1d3c2ae876d0af5370e34181330a3214426e0c1850a7136fe2c780289b7b1b2c2684dbb847635ea6dcc58f0b1a00a26dbc7670f2936d6249857a9b6712e429b452f8a8614ba6d8c113068536be2c585a49b5b1e5418e871b06fd36ae18e837e8a5f12c42974da980761ce46648c9d1996002c1284da780ce031c0574da598ce02bc03381b09b470ee4209878f87e21abe68a804e816b074c06a8d1a80e700e42768791188604aa019c033007202d4039878f0d7e1aba039c19d00e5368616f839c9b3f00c405d82850832013a6cec5910c19366e16f8d998d761ca41ce4d97806210341f88d959a2a01326c9c567097e14da6c8c1d501d2062a6c7c5910c7936360de8ce89b17071c0914d8981c607340d2818a9a6b018401d82e90386327a2e2c5991a6916fe2df85c50cd5361e1e383c50cd5361639d83ee9b0732541284ce799ce1b141274d8184e634426bfccd707c535f624684009af70c7c19f4d798916101a386c70d067535de02081db015d35d62c585a29a4f01046934d738c26199c109858b0682091a619c1df186535c608b811d01ca0cfa6b7c63f0c7a35b62c886129ad7033c02c4d3783b6010469b4d6999ae0f9a6b3c48f1a9d35961dd83fe9ac70d441a4866a98670c046194d61995e357e36282549abb12042b94d219a4234426adc47f094535661dd84f707fd355e1dd83e29aab009c1f24d538e7a1af4351873b009e001c1f74d5189da04aa6a7c3010c7d35360838d4b846200a262dcc5b04853526273856c9a8f184c2c58599049135161dd84069a8730e41244d41891a15ba695c3b507e13486378871706d1344e1808d07891a02ba682c02301d60d041244cff8d7e32ba67ec0c500b533ee35380528d630b0416d806300be00143584cf9829a012a679cca10095335e1e083bf0cd533160258ca1195d32de3ce8cb38ede15ea3a4c4510e921e72654c145195d0d7609d868306ad0d561aa866306b91bde05f8ca88d630b6c37b405f80be1ac2658c03b19f11e9601d8cb28f4302e4689469b88e21a6a34bc03d0d2d1e7e0dd8cb08f33019467e479785d2341a3c9c03d19ad1e462398cc48f1f06ec695478d808a34823c4c1bb19fd1e060dd8cf28eff11ac682477985c632da027c037009d012e01b804a80a300dc028404d806e0132029c03700a5168633785a082ef01840bb424f8076093a14fc063053d05e6030817882f701840bd43f3807a0fca1f8c03d07e101ce02f80728847019421143ef807a0fba1fbc03d07ed0fd601e83f484a700ec12942518076094212ac03b04a904ae01c812a824b00e409241278072049a094c0390251048e01c812288430194210442580ca109219dc6730675135633884d489a719c426944d18ce21342150c0630541109e0328426899f19c426747598f1e1d623bac78f0ee91dc63cc87968db71e6436d47158f1a1c5239ec79119f51cb63c8873c8e431cb4390470f8e5a1c3a37fc72d0dfd1b8639686e08edf1dc43b747658ee21d923adc7710eb51d563b887548e931dc43a446df8ee21b7a3bbc7890efd1d1e3c487468ed31e243bb465d8f4a19723b3c7a50ef11cae39587688e971cac3a547198ece1c6238bc7810e2d1b9e3c086e68dd31e4c374468b8f421a2a3cec79f0d151e5e3cb868a8f2b1e54345479b8f3a1a2a3c5c79b0d1519763c5865c99d302e401b8ce89a7f0ddc0e182e50739344601d8d10995f037c01c8cae9a7b031402b4c6380d6318a632c06b18c9302e0228c0a9a770354610443d80da10f2040c067010110fe036843e888701b422142658086099215cc06b05710ac603582b0856701ac15942b580d60ad25ffc06b17fd0ade03582b688030114200407f80ce01fa09dc04102752fb60348bec831b01a40c6418b80d2062a0c8c0690321100e0228402880b011420243ff808a0ffa61bc3c3186d34e606280589a6f0c0466e4ce999d2) (ReplayFast.packedGroup 6 0x17a6c6c14f1b193aee05e8eba99ef09cc67b43d9876e0f6238fc3910e3d390e01d8e429c9b120472646af817a1aba2b7c5190add01ce0e4807299cf0ba467346b1816e1ac2649c2dd19251a6e05e869a99070e4c6414cf9805a33e2770c4131dc1384e3168e129d4b07147524e3d85e638f279dc1d30ae51e6623887988f270b9c3c94791807a1e42614c54118513bee2348efa9deb076477a4eed83b23bb20a9c1cf02a538be30b8e2e9e73152470348138c4e204a5ffc2f717fd3cde220843f09720ef42714f358b761a5a799c1850a753cc60c285390cd20e2a797c48f05f602ba6acc48b1ab13cb624d857a9e5706147824f29864e0d5a35bc6b7000200346ca4f278e7a00341f7478f8f1e094a792c0bb0d2d3c8e0a4827301ba00b479181230116020c64ac255192a012a791c02d04e61b1c6208c9d0d5209540428cf89e4332840264f1f8cd20d6a78ec321070d1a5e3c786969e37080c134824e9d2f123c0ef857096ff081c74b4a058bca17745024b21872e0e644c34197832e2c845bf4f19965e2b240a18abe9e1f179c7874f178d061a042014f158bce177c2f78aae9e2718bc3168a4492b71a042c485cc8bc317842ee85f112b517864af85e1148d3c4646d8c4b8bba2362105cc4b0826082a4accf0f148617c44ac4f0f8be617bc4be4f0d8bb2179c2f28a46947f290c2ee8a3e9e171b140944f09818a01fa783c20f04893c1625c85389e0707646fd4c838a8e320a780c66b19ae3bfe2ca80289dfb0eec6054efb876e11242104c63842a318a77cc2e90f493bde0a780b900953bd624385330ae13bce2cb84310c1918e6036804106a60d2c644866b079600a231bc637015a18e2599cabf02922cca757c5bb1d5d3bc62a184b1099d38ae71585809ddf149c2b64eed8a66063258dc1bb017e1cd20cbc19d032e2c6a287c041008a143c05380a31bca15c2775c1c909da04925e9c41908362f4a774c2dd0f493b9e2d18aeb8cca138a573c045007e2b965738ae5082a2baa573c40f15cd3b9602280410cca197c28b4ee3817609bc16e873d0e6a1a8c001804a9dc310645ea4edf840e32c2375c2e30dd515be341856e9d6706147594edd8a861f1a105c41b17b5082610582090cb92b9e2058ae6912716242d245eb8bc617ac4494edb8cca197c28945d58e7e1bb22e8c5d50cbe17426efc4b71bbd3b6633b868e9daf10cc3064ed585d232f2769c07b08c939260e08e488f1f004c002878e9587010401f8ac29da31a8c39883ee9d9f011401f840f08362bba766c045008200fc577814916e9365e1da8d969d97011402084b70a253b260ff8b409d8f00fc57a4d8f8ba6363c2ea4ac3965e2b0c0a58ab9828e2ae2561c041165e00fc55dcac302862aea597c14f029a05245974ec584ae1b140954ec39c121daa760c185035d31de63b84ce96d3010c020831f06b52b36020803f16d22b1c0a38acc96d3053c0a48b689d7f16242e94ebd851a015a75dc6a90e6e10441f7800700993ae6304860b0b9936860de8da09d6f0b7465846978d2e094275ac2b91d670c9c1c34eb184063abe17582508e5f137408c43d988d2112421083d90e5e1d02756cc3d08013aae04d80990c813aa622c8ea7877a10f2653c1bd194d3a96294817a9d47070406f812a9d43071c06e814302453a7e2608e9d879619aa74dc09501263a661de802882a7054c09d4e9785c6095a74ac1c702553a4e2158d9292171ddc3b148c7918e242c45480fd1245242e07b80ff11c9231e463890b01f22752228c62708a13a4625b8e8f8d0619aa746c1330d063a2e25f85371be2145a744c1d11c51384e30a85591c26195c32a85fd19321a3a709c5590c2a384c73f44cb8cae132c2d04e038a92380a741c3991d053a1e04081b09d0b10cc23148a19142168a741c62700e211563cd874708a93a06341850c9cff15042ac852a9cfb01ec1694d6d80da01ac6b64e7b914617844044e7980ce01ac16a4e7780ce01ac12082d49cd7019c0358e6a9cd308ec1674d839b06013a72fc0a1012601b40338e68970f01b4034853a970b126c65b4b7d9c5615f259ec06700d2397a3f4c6270fd12cd6333833e902f01b40358613112a201441b823f0b49204e036806b0c4618644098b3f102d2c762a9854710c52c5e34586e1034121ae14e882780d62cd4413819903362cf2413cb3500ce01ac581819716391fa6036806b0c36189443547c7896213423ddc06d00d22df23d8c7b10fd21eec07f87c68fd303e407b88268f631ec43f280fd0fd10b06033806b00d22c5c5c282c1170d2df625c853c8e3f186c14e837f0bfe1ddc38f4b3580ce01ac0348b1916fa067459a4e758eee17fa6d1c4711b4539ce6db85fe9ce30e441bd4e6f80da01ac30a861f0c3a21ae4358b3f10cd39b630a8621102d39ae11d82d49cd312a42304e678a9a05cc732c4b109a21d343ae8e638ab214b2730c06d00d233d272fc1f90361397603380690361396e0338069036539660508093095136f66de878a9bd337a42674b2183362c8272bc2f7042a0992678ccf11cab32840914e5385e2083414482648adf04cc25b84dd0a22144c245856e86f7186c14e87950e360dea728c21b043a19aa727c66b043a0e2a5f4cbe90aae1d7c3b6857c9c9b15cc04b84a69a1711c41dc83f71a16109a725c475077216ec1fb4e4981be))) (q (q (ReplayFast.packedGroup 6 0x23741ca8fff0ca622ee709841f1339194e45d876d0ed61dec5f7862d0d1e1a54329839b0bfe168c14d8fd691bb15642a086730f361e543ce877717de1d743b788bb11ba266e316868f0d2a194c32a839b0bfe2fc414d8fba91bb1504339879d0ede15647968a66917736d46304883917a110445d88dd1106266630a899a9107118c30a888291bb4064231899b0c363f1245dc8bd13221a2654788dd0d120e544d589990c5a126c52989a518760d9445d4a538aba3e4c76c48dd8ce6402c31688dd1db21e9c3b8854b0bde283a46ec6770ce615741b288dd0a96126c3cd87950d3e2fbc3288691060a0e6c7a28e2a91bb294c61d88dc951f2a3c1ca8ce11f8b384c2f7841f131d33866708a8f8ab21504339879517de3b6431685590a8219cc3ca875d198e0e6c5f785591eb63eb4707817118c6339479486830d022a3a7cbc10f1f892646220901a9107220c4c84ce1872a3fda54bc68119c122f645e8a991c1e318c5fe86810bba2a5a5fec39f1e512fce2d186650b1e16347cb84e2917b3f8c45e8ff917fa0f847f188bd0c2a19cc5f983e11fe93ee62c785891d592ff67f188bd08823ee47fc86150ce63fd45f9c79b0f2a1ddc5f7875d14be18b420f8bfd202a17f414d839b0cae0e240b88bf29ff30e544d84fb988c63ee40d48ee69f73168c7dc85aa9b6f120c254499180ce3eb470781a91242138c1558bea917b185445e83e11b6e0e542f789909b6f185433983651b6e0c9c52a4db791be383c1cf810f03f206d416483b094ab107c2a28db70f361e5414d877717de405c1c248bd94aa0e541b28ff91179295633b84410ce6406c1b2901d0f361e543bb8bef0c5a3b6434885630736383c14d8c6317fa3ca43418a54a03b15147fc88dea037118c80ccfad1c1e0e7c0d3892105de0ec27f1caad0bde28ea7dec5d30b9e31b624683fe888702a40ef8c6c8883383c7f184411f7a110a7f1c3e100363eb470781811242026405682ab088a0f242548fe2a02f0e6c80a4fef864e3fba80ac62d0bfa194c3485013873e3ebe70786831f5d404634786470af5403e25f8e8ea01b1a34328500b8bde28ca229c49b00e2114a804c1711f59401e62c85a89e0300a41968f00a00b1a047d950038c4226ea800c5890b453e367c68ab09c131e5433d862f0aba38227ffc3951375266e30f862113351d663ac87609ffb17942f78a409ff7188430e89b49ff3383c1cf810f18c6138c3308f289fef17bc4ca4a5b8a96150452d4a818ab22a0252cc54b0a8229627facff50a8a150452f4ff59532152c52e4ff3872a24227f8c10f0a453fbe7d783849fdb1a042ca866a9fd72a7c2a08aa89fd3032434e4fe78ac615645434fe592622a642a38936926315042a689309fb719943308fda9fc701b401483bd08ca06a42714fe187160e1c17c82b29fbf196c2d04fdd864e3a427edc2610bad3f662b18a849faf199c1c24fcd8f161686635877506763f342d04fcf89723f3a7eac54d0fe13f4e2c782330b493f4633f866a9f9f13741de83e49f9b0f3c07a84e29f97279c2a6890c923b3f2c48e854b126d3f2e2a9854d14bd3d363408f0092433d34159491f923e15042a38920923f29ac2a6891e9f9312c47e3c4af150524ae2a8892a9f8b07e40da4f4d8b1e3d32311c62307ae37a2495c5430a9224aa7e1c7a71f81300e3d68fc086671e746018755066613427e0c6310cf61a3a7dfc4b11bd13ea61cf825f1f51295e2a1854f0a92295a7dec0ad004e0aca7ddc17107113e8e2768b129d7b033c75e4f7d8aba1a3a6dfcdbf0b493cc67d1842b030a3cc429c86650cd231641c385a905f2116415981b11efa00647444fb98cce31627dbc3271f6b1a041ad45358a6a19aa6f4c6711bd13ece707839f1f5d3df603b81b11efa06ca7d8c63113dd3ebe6318f289d3b0f2474e4f6b9ed60cea7d6c327073e0e1a7d5c39f1f531a04794491b8cc214e248cc91b1f5224642a589209f5315342a98a4c9237153c2a4855112353e9e11e82d09f4b0f2c2cd4f099bb63a040998524968b0a6478482d696772cec5a2819916293e8e26381890a713e861938e249f3f15745be4f9d8786121421f4aaf8cee19ec5574f9b88fa12a27ccc67f0bad3e5e08480289f2b19f42b18ccc9f2738142bd4f91888a11f423248fd86ca23f27c7c02508892a062ae8a809f1b17942f38a489f1719b433789ec9f1319b433988389f0f009408c4f858046322a7bdc2211f05006e00d8f7a9f070c4416b4f81898200a27bfc4d5099e0ce42654f639ec6279a7bec1f702313dee05384449ef319fc2864f7389120bec7b94f77843a083c2d24f758d020d5a7b9c2b9004e11127b2cf650ec13dc61e785a29edf0d647b6c1d501d206327b5c65b09a13da606a84a89ecf122431e4f658d960cdc2684f639c26278a7b0c171070d3d7e24e8e2a9ebb0c4411e82d69eb719ec317868e9eb30a5c16382949eaf0ba467b4e7f896239fa7aac029065e31be261866a8a5f12c42978c6f099d3d4e070835a9ea3130c09b8dda9b570e3c6d54f4f862a0b5a301c77d0c053d3610785a89e970f5462f4f498bde27327a3c66d0ce2275a65ec039197936de30a8db69e8b078c1d84f43842a0bdc15c4f4181c6046a79fc7670c0136b61c78dac9e7b18745584e8385f618f26dbcdb70c0134162a98e82816f0384682405f816e) (ReplayFast.packedGroup 6 0x321419389bb0a92388c4d68fad02e2316c3b187650eee1eb44419005137133860c2838b043a009c1c383a11c6212fc2b3853d0556319c21f4c858eb2152452b87730cde388c64289f1154632661ca87950eba402462d4c858ee61614707829b18c632147d681711c1e0a6c2a489e318b61d8c3bb85ff1f563ec2642c66f0a920e543ca87670b0a18b42ff4c0587fa175a601c68319092b9e2f38a3c94db130471247738c4a185c4dd47598cde29d43b989a314ae275c1ca8fad0eb2404c5344a57864226ac6ff8e0f073e318c7f78683117528ce64c85fe934305c452b47738c4a185c4d0475982e206145198a6e8cbb12cc3ac852c899b161433784af0cba1dcc3848e2f099a0cea4d5c0231355278625c8442935327841ca89a88cab38442ff43858ab215041c2838b073605c4666865517e1296e24d8e2a94ab18547fd4a3b9d8615f2519c541180a3392474c5590aba23a24bbc5850bfd25c67278fe0888706146e0853d08863e42485c5490a8229b23d4c79b0b0a39d23acc75909e11d16243856c8ca3122474e84448c4f242c2fe4601808a341a267cd87080d11462888513091615c2159c09b0ae5006e00d82b3030a3852220c4c118110ace00d8321191a0acc2288441146617d44b8444188a20acc00d8321191a110426789770bea28ea267c7610bde287a228c2b3088229fc5248aa308a22ab2159c2b3099e006c2f78321191a17c44aa44cf856628d400d8321191a17cc4b942bf898219aa159c01b0642323422082b3057e0c842f7895706ce37fc46a42bf8ec217bc2f889508567006c15982bf111e1ea215fc01b0642323422082bf08a217cc4b34451899e006a15fc85f0f510ace00d83210882270c31382b314be26c451e8a7507a219c420f84990c5a295430084510ca21d1415f8f3e8567110415989a514a10ace1908a5b05661db252dc55914b612742bd4a5b934a285a3d4c32119c2060446e8a5b0b4616941ee8c088ec31564258854906422b9c3b087a918b632040b8839b1e392b9e3658c02899f15642a4832111ba33840b88c5b0ec21d7c365876d1de215ec1e784170926168c5738a5a856712c43a7875f099e0acc62d4c039806134270ac32118b230fa6e2c75d0a5932ce6e28c5e980703d41a0478598b61e0e3b28c028c031e143c1877b17de180470a9014939b32cc4e64e23830a3eb2535c487087d295e07a81ae949712fc7de49c394ae292a159c171079e270c803401b803611047078c631f5a06040be839f1e520d54341813b03f20ec417782b2924312c47b28c5a856724841598a4d804e0f8a525ca4d0a9615045254a4d949a15145354ce1938631642d24a198b12388a506ca0d0a96286262dc4b11cc5296e2c7858d14b513e61ee85a8865b163c11985a88037397c62d801b1386168c2d283dd18b20cb419783ab09f1316e00d89c318b6169200dc06900363b942d183dd19c13b960c0817d030a01a42c7858d187a3b9452d49c38cce163c7f043898a92150c54c432d870e0e24796832d13853cc654c84b114e9006e00d818508823cc422185730142029c2158f930a7a0f7433484c700523ddc1c54443813a110a7c9c48108561172798cf311e653e4624385729ec712bc6f44ce199c2383a7a4c03f008205b2796c069002a2fca297c5430a5d22de45b85f311b53cae19783848557006410f82ab015d385e2a08a6e8037006c1ee83271c1e2374670cf771387385c52d48dd80d2007c7f048bb9f5a0e7c0be813b06a9006e00d858d0b45006e46e806700ee006c22e84a9014e22ea00dc8dd00ce006c45dca5b0b1e168a27cc03f00860a5a220c9d909f2110425c8f2b030a14f424388ba8883110427c83e1138526462c3862b0bfd1a2626e8ff109c513e6220899109721eec795818509ba138c29e84430226121c2b984f709f21a247f086670b4e090c6708f01139e17744e54f018bde177c4f74ce18ba6173412e863c996717bc4f849d98642271e0898340938b15742ac89d89323110465984b709c6044c4c889c399c23d244e385ef138626944e24ee58ae23b92659ccb3021e37d46304e17814a0aca659c4e51966148a709c5ef0be2250a6dac5ef1395271e2f789c699c327c44f189d3083e3d8a659c1f9203206d2630c52309b92fce1c3838900d60cba5c2c06900d60e2252dc32f005226ae0c08fe09337026c2b64999935a33944d3432f865a0cbc01448dd9f22118a220c4410972061429e8f2b090e22ec3dd84430ae6137427c8689064e3f8245ec54b170922ee1f083bd087d1a26196858f0cd5110622083e1133211041f088bd0ce61a244d584a1117623744cd854b0f3a1dbc24d857b0aba266c2a583df079e1154715806f03c606c40da80690302136426d862d17c618dc4428a830cfe3c024cdc3e114b922ee1f0867313360e5445d499b8ab215043cd87950eee2fbc3ae899a93571a2422083e1117a296c4d58aa2951f1e742ae8cb2935719cc2ac8fff0f3a1dbc79683e114cd1a2622083e10d1222f24d2c41f1c25263e2f7898e9107161c3188e171c7d110644184410ca7185480146278c4e186430d899c8c4f26ec3138a668883220c329844111bb0e544d644418ca6220c45e867308822a8c31688dd0aba19f434787a71fea1dc246ed01315051106220846300ce22145f94653910622f422085410ab2)) (q (ReplayFast.packedGroup 6 0x25da48fc92b123d3dce3048f729f1719cc7c5415381c2054a719c0271c653b5601d8ed4996b00e465a4d9b837a366a6b9c2c71ae51bde16e86f69a0f06ec6835013882e00c4026500b8de21aa475dc04b000a09426cac1451d76104462087890022000c6ca4e4980c23922804c57b1c0a1a4a803c315061a02ba802cc5d022d400e11e88929fff08ec19f4ffb81aa337236ec23b187d13462a384b101f2134436e8c829ff30bd471d4ff7861e0ec2533c6150c3e299a7a7c0751e9d12462488f990ad53fc63078bff0bad3fbe71f83189dc3019c0368462953b3b8454e8ae89fcf04dc2898ad30a213f8e09b835a9fbf2f742098af4996715246594fd7936a27927e6c12d06b53f1e330866301e53f161f085a29f8716247e0c68104be3ef2062c0c501013efe2c683df0b453eee1dd85a29f6316ac2d2858d07c53ebe2a18fbe9f57199c32f83589f2b096410f45578cee155a7c9c5c70cd5284629b853d1b2607640574a0d941a15242a78a109f231a042e94a4f8d022fac5274f85897212f46454f778b1e08dc2d24f65836a3d860d880e302313d1e1958c8a933f3f9c4cf8a989cc3398454280289e7f00a40c08bf29e67322c0518028857f1a0c15f4f2d841a300a6d6c29d1b593b960da81b1020e3b92794c31f1c493c5e14e82c29dff0f7c25d84e298df19fc6374ee580d200a21c5c06900d60e2a771cee314ea152c5284ee38a92153c52f4749892e15243a44ec39f0a0ac274cc06d1d313a764da900e9d1f33d46ae853a9ceb15242c04e638aaa37f2727c58d07ba168a525c661149519560c186549c7f0bbc17a860e9c6322846e44e1585de0ac2708c1d5027537fe10782b6842308441214b33966605340a18ac89b8b075c6454dc18046090a683c0dd024933ae17c82b899c319a41a04c9986b60d5c642c1db0275110655189e50881266e04b899a98b719cc7a345578cfa155a5f8c1331806375c59ac2fd04c92b9e7c8853c95a7122c2004aa7885e1172551c31f1d1d0d761ae8354953b102c5764a85898e060c5428a8b94d614f2542c5370a7210fc0c18c3c819303247e38a6e950702bc53cc56902fe14e24a8c9511c06255a4f5cc09064a27aa52bc681149f26d43354a3386b627c6076866a93d7041c1a049e58d0631ba4f0cb350b492766083802893ab162c3098ceb0b490c961918325005126d6194832b005126be17f82649357069c0d4816e935300ec771499f8aba2a0a4b8c15b1d120d52490ccdf150523f634184c3065619aa47bcbeb0052042426f46958d2a38fc5508559155523be03d846091d704cc1aa48e98cd20d5a46ec6731b5922ee02c8290910723a4477856311d51ade01e86b68f0b05fc29e47738272376a3b0c287050609d456940e581ca039c335475986560d5a32ac4c70a7118c603a831505a506160c2853c8aaf19ec54844cd8776100a221c059052d0e8634085ce870b352c19f417d87ae05f2164c395044a1332155cdc50f2905f61ea8a16819312c42598a6880370c9c1558631003605f45548a5713ca032461d836511ed032600d863102fa0aac44189ab111215ac7078c6301910aae318817d00360aac53885431c462a52155c3270c6205f400d82ab20262a12155c63102fa006c7118a9515522a9c4d7861b0cda158c4b8839514ae27920bec631003605f415585410a922a741c28a7885570c9c00d863102fa0e844f582c915620aac5458c3b11f90aae00d863102fa26d41d089eb072a0b241c28a9d156219b42ab82aa874327641644385864e220a164d013003618c40be8ab114f219b44da8a8b0aba0c9c7118a9d0ec227ac1ca82ab94aa25c20bec327073e3ebc7078c630556220c4d588dd0ad603267d6817d17fa1a043308e0f073e22ec1aa810f03f2010427181b507620bbc16480c907b6116c22c80af0c6e3c5c24842ab91ba0e14318801b0caa15242a5890b149e0614519844318b20e1c7f0838b18ce198433283a118c60aac2158f330bba123c24585cd14ed195680983850c62006c7118a571c1e318c52a8a811f5a2ff434081710cda19543ac877312e217745444773872a24844cf475993aa1e144f4465593522a6c3b88fc2870b0c9c318801b136e1dcc4f683950ce6186c3ac8883153e3fac2ac87710f361e543d387770eba0e1414d862d0ca91dce19087728c630c9c2f2863115cd271e33f866b1333164c77f497189661e747ca876507363d842964883946627823c1cfed00511dee1ed84e28ee7271c3ac47638cb614b2318c5e50ec61d644418783096e15043b9866f0ab21eb431881710ef608941ca878b0f3a1d945518bf08ef7179c4cb46318ee619bc1c3838b12e20e6c14d86750cfe1a4c66687a7072a1dec4dd89b90c6225da3d6c5e7139d1e0e44185410a4e1d643b987630cde383c7d68c6302e22ff433086810ab21e0c3d6876513322fc411283950cae196c7e647ad8f5a1e741ca89bb1f8226e23c1c55913e227744f7878319c92a8e32b8fde9107404c4414a3391ba061462c8fe10716318c67048838eb21dcc4f08aa3150616142ae8e0f0536318c5fe8681154218c45198fc08ec7271c2f2875980361d6453d8671156226dc30d8aa90a92388c54f8a57193227b23acc3270ec626c452b89e7072a2ab43b987590cde388c1c487710f2a1e9c3b38883200a2aaa3b1c7730eb2) (ReplayFast.packedGroup 6 0x3f4486504f8bb229f2826c1f902dd412e48080fd13dd0d7e340835ea0930c7414e837ea08f0aa41578244a08b0c4c16b504389ee30da298c3c90a621112820c0e5005140fe1ab835b03b628cc748813a9e0714f478185369e2f0e4478b503d8482224a81dc23d0b4940e606681fea06f0f8426e4fd79fae00a27fcc48f1ff140d624784871b393d364da8f4ca06712dc818c6830266144a6e1c4b71b8531d676e8c75185140be07180e70a7140b6174825491d319844744f3588f23cd2815c2fb057140a623f8404a04f19c42a887709fef03446058021015e016c1d18ff6a04b2c4459c81991681408e811897b8be217942ee897aa047408c4af85e712f9408e2f985e0a023226c40d822510753b360178ecca0170a140294fb7805e01327acc3010c792b260a3814f15913cb6137900a9e4b008c6324f2380420f92767ce5105613b3613c804a9d8f0e6c7a24e8380560132708c41d0a6d380e0ec818a9573052c0f18b2f157137de1a683b09ac300941f24c49837631226a8c1bb028e312662481228e03018c16d82bd0e0134d62d182469a4303a47084d1b890a0f0c2034d01851a016a65fcda907e22fce006801319612fa618882d0977f34e4148498f931e26725dbc5d3136a300a5d6c3250052040c1a045d38b260fec2e94b75863e3cb45f84a6b822631ca1e5c6650a7214f41e58a6a923719a43318510910b097c1aa487f83ea21e61d283b090ef08fc6bd4875887614da420c1f9076120fe1c9877090671db43d390108f5319bc3d4482b80822fcc074802890530b74792481d839a01a406a8cbe8fdb07340c547eb806e34023f1c24318f231923eec0d1007e077c68d47cb80d60bdc057476b88e20ee41f7421d856a0ac410e860c8ceb07246a8457d8c123a0a275c58b0c1d0826020803f107d067e05d804e814b02940bbc141008a010c80f85d30bde1ef2052c879014a05dc09e852282ef029c05185730282222c02180410fb205dc07a883906aa0d6c1cd8669064e337c70188490f4e21c45d6871d021e14e456d87f102e622120bbc7d91116010c020803f02ce078c81181f90fe215342be876b17de337c1cd8354814b029c051857311160294020803f02d601140218b33204a3b1c5ee8bb116f22d842db8f22814b005c05281190236010401f8b68814b05040cf9027014a20a443c887501ea010c020803f06ca1f241aa8bfd021e05b41cd88410fd6078c6408c830db61e9a052c19f204e029c05185730282010c02080171d8e029444281770fb2043c3f8818d171e05cc5fe884882ef05245bc40a58cea3b1c05180450086010400b8bdd17622de42db80a5032a04540c6813d171e32bc3638c9d06c635841298085000a3312052c043176201045bc804517ba16dc33a8ec71f12029405180170032082408a818d027a2e3c0e080df195e1b0436386cf193a05dc5bf836f177e0d8c64982b10fba0c445e5420980822de4763810f041205140dd836319c6000c67442099116010c5d8804116f201145ee84eb1d8e2e6c0d281ab171e2cac059820906ca1f2a349c2e90739082633e854117d215f4238876b17de082434983631a6919d6763804116f219d43f1810f205519d641580a3002e06540c68b8f02e63eb440e419f814e028c2b98017097214e433a8ec7033e20cc0208b790ea206943f687b8833f3b1c25c8539111601040cf88770fe21d440d28b790fb21fb60a28b9a833f3b1c25c853902e203d4020803f002e1fb40ca854d072e04540b681e3033e37dc2be47ed80862ec40228bdd0b6e12e429c80a30082005c43f875103163edc3f6487f80822de400b8115034a06a45cd8b2b028a06ec015836319d121de00b88768ceb12e405380a30ae614e444580170aba20a433a8877832a20ce5d681148ceb12e42ae87eb0ea240941b29022896b037425a84f082830504341887716ea029c0518573111619d43408aef07361ef42f18ecf10fe150480447bd8bba215a0a0c141123605c443b883316ea19d40218041175a0d541cd839f0d260d943d387bd0e3a2b6a5d6c0a3008200fc00b8aef073e062c41fc1f9021e059a0a0c91b02e2029c34180a30ae621dc419888b0cea010401f80170d020504577839b073e1a4c0c587a703f21c740b38adb01ea2104701883e828301140218041007e005c08c851f17622de457a8bdd16c205042db87d29237029c34180a30ae6246a577c04300820d5256dc31d071e0df243bc8770aba222a43bc6830d0221dc2ee8b749067222c3418829014e028c2b9855d10662b6c76687b895b704f40218045175a00fc5778041003209cc3fb8d2106aa2edc1cf8f5918c920ce44586831052157405380a30ae6010c01f883320522b6a815c1490f7120ce2db8681106540a6209882096eb2dd441c4cd3817207ac669804ca04f222c2ae855910e940962ae87c896eb1a0c5ba50238aba21e25bac0a7014615cc445887910be2dd41f68681113d2dd62ae8ecd0aba01140218041007e2dd45778bad04e60d541b6839b073e1c4466f88490d7e32b43d38caf1a221c746d54b6983f205b2447c68316d1222e447888b204301140218f91203f010c020901d8cce197c1ad488f8bba223a80dc29b05a140663408b68a02f2bac2d4501585f6394475a4d078b9226ba5f4c54117d104fe09f8d0692ef01ec231492b8c2e)))) (q (q (ReplayFast.packedGroup 6 0xc1432485ff0cb20dec1bf839b02e621043f344d39126216a253c543109d114e0cd85ef101d107e2c487e70b46213c1e784b101fe134a160c6b10c4e129c00a8b3d20c62174141838b109a107c407819b0afe149c33682c10dbe1e6c3a387e708a6214a36fcb1d0fcd1ac60cd86270be217743fe900310b5189e2f7819a894f0054167c11118e50a0e29d828285830b041cb862685831f941cc880a85071b7c0cd40158336019c03482cf094e1efc83180150d620a0c4168837058217c42ee81ad0ff220d43f28589104e40ec14e880a85070054167819b05060b0436fc5ef10a10a0e3df8e770d62418c25382cf033617c42ee86df05051ac600a82cf0d62378c42182c118e51ac600a87bf20c6129c16780a1013e019c034882d103e20dc3dd82c11d821ec43f286b1104e17ec31e8b3a802b1c2400a819b1bc617bc41e4015802a1c2625385ec802b0b3c00a87bf0b3a066c73b85f11baa019c03481ad0fbe1fd443587088dbf162473b806700d206b42ce8893102e08fc3ef886b0fe90a0e0338069035a1fbc44e886b1029005636f84a7059e066c00a80670042007400f85ef0506208c08987e68dbf03d43df9063033619b400e81950a8e0e4c0b98115022e39dc736838b0be21e7436f8c8303421f343e280710f6d1f361c581e70f9a01c443b87fe8f9b39dc40847bf833617940cd85ef10a91d4e14e806d00ce01ac0348071164e2c6420f8173108d065e0cb90248e13201483188008d6301b40338069163e2cda313c3950fc1129e167819b0bde177425385f100ce01a40d88331003a04543f3906300d2209c1b28fad0fae1ed43ea87bf0b120a7481d87b687170f8477042cf859e0e2c2f6853b033617942f885ef0bba189c3e883650335189e83187fd10b6217442885890c2a168c81d83cf07c2203c4278625872a3eba2f6c19b0bde208a253c19b0bca18921c5c2cf0a76078c0cd866d0d62189c1c587090bda129c1c785e51cde222452d88668bdb0b3c313870900ce3d740cd85f10bd91c260cd80670bca17c44188f5d0ff1189e0348fad0afe14ec358819b059e078c38486270ea60d943e747538cda1dc43b683650f9a1f1424d8c288e131ac4336882f104a202c40f849b072238aa358c6b110ca150443146b18a8a152c43d4627871e0e54406462586ca1f422f6c3650f6915fe3f48813131d129e0cd85e510890b3e18f8c73013a024c0ff81131af6007c16784a7048a03d429d81e30336028404f806d00ce007403583ad06ba35bc12f861110d2118424985e510fa222463a886e894f21dc0cd84a70bde1ff2253c5f103350b3e0cd8e771cd60b3c2f88800859f17940cdc19b0a76221a160c7bb002a019c010801d003e0a0e08b8ee50231066e0cd84a7107615fc44a419b80d23eb440d889103361fcc14182cf10760e5472e806d00d6212c18e8e5b01ea17b419d87090e3641244528d47075e0b022f6c84b1122066c3f98283059e20ec339881b0a82404483188a50c3636b2167c54118e603d40898e6510e50a0e0cd87f311220e2c42582cf094e206c1c88c731af603d4089822110e619c476e87530eaa1bf42f6906310ee2294404861b05063c5a2f6c81b0a82226c312879c894f39dc735906a859f066c3f98e5d0716212c41d88910142024c036806b0bda0b3c2bf881b053a397c43684a7083e126c5dc457f8c4e1f6c188836110110b3e2f685f703361fcc1c5884b10760e3c18e867311221504033806b0afe39f41678a671cb6088407a870c8aff17b404e81e31076149c05085710716212c40d829d0c360e3c33988910a8201ac2ac857f0c9e2ed22f6c19b013a0e2c29388910142019c00f88a520c617b440485710ab2223444a86b120220924592488d909601ac00f83a9062240441248ba106ee2e92358c8a520c601ac00f8895202209245d086b11745066e29386270fb62244050809d0126019c00e8069032a079c0ff85710ab22c8c5c0819b02e62d0c4258de30229189e72f886d15ba1eec4438891111a028403680210c4e21841ff8497096e146426e83e520c6229420f8bde8c4f024c6ad4619883e1864313852a95bb22345c48021003a007c56e85911d592e2629d88a50142027c31e8873110e12c44488559014202742b886710716212c5c48b8d18ee21b25c6c06d00d6301c20f837317752e26036806b00d22e245c885fb171931de2a4806d00ce11847708493079e31da451c6630cce1732446c88d0142027c451868104be363a696c25f052d2f4e2098bd28bdb418c2f6889a9147228c2ef8860911b39ec446895b20c6028404f863c912b019c03582d2911b226c2f3886091032bfc2cf8b0890d321a444085d910cd22062ec8889112a269443e4869911a227444089a510d10e2e193838a95bb01b4035861295a32b442fd8adc8a7701b4034853b0142027403680691a5941ae835889aa0db136c1f3506b901217b62f688609bc701ac0348de28e671e443998ea495d70f845758dcca0d300942628e038a7a380c29b4937924e152449b49238a9a1524491506783f2043c706506587b610bc231506380d601b459f50618b1e08dc6e65047a08e30fa82fc5d7186e183282ec577037e07ba1ebc3d713ad274e216860c87af0f5c4e9505b8a6630b282cccfd183e0b4a82bc2a91c1d4156351804aa0a703140b75051924e) (q (ReplayFast.packedGroup 6 0x20945874205840a08842e48b0b0b5a02c404d802f082609fc0278da30d461a945868cd904d61ba458282bd053e08ac2fb88810c9e0ef45878457087d09ae06b8b0f04d611ac2378b0b0b922c52135c0d315fa035c58780b10136025c01785ad00c609ac58586af09ce2c8c1728b07069a2be4276886c93e303ac4f84b23806e1e7c39e8b1f95f206f458ec34d160d09ae06b8b0f005e106c41685ad0d4632b41358b010b92209a135c20505c609ac1284843819e2adc01780d315fa035c58780b1013206ec0a28b1d1602210c234846b163e2c3458582651a36099c273804b19421962421c0b1019e2adc0698afd163a2c040a281bb005e018c04d809910862c2c591826504ce012c3cf86a305ca1afc5838129068e0d3c27384ce9087034c57e80cf156e05140dd8063006e035c58780b1082236542768fb716261a8c353873d10fa0b9c4218b069647009c04d8400963f11a4235846d161a2c2c58985011a352c760dd82e319ed2c6607789e5004a17046be8d671ea12b7635f834d15f205240944acf83be182429e8574957733dc5804ab98bee0ae252dc011002604943628250931f1cdc39c8c41193a04940078250910f00fc06780ae90270d344098af88f431e845898b1102b62bf40df8cad02b204f401b80b1110e2c1c1a68b0104e6014c35486e7131e1cf4005824e931f06fc058809b012e02544398b0f0aee07ba443c1bf0e460564096813d006e02c404b88a5110e2c1406b8b0f0aee07bc372828719f52296030808900022bec1ce8cd3113b0dbc44dc19503151e8644d8b1102b632b420883ed161e035c58282810f420ec244dcb1302b200dc058889b08222c3c71680d715fa227458281bf161a0194722888705ba212e4258b06913b226c206841116122c3c22b84a0913704cc0ac81fd15fa06fc09e80b10136025c04a86b711362c3c06b88731bee2c0244dc57714492246058809500a63edc1398aff1602083474c474b808e034c0b38159026604f4058809b093e359458583b90ca1127e06b8b0f01a62bf4058809b012e2c242259013082e1a8c356872d0e963bec24f85270aee22362b68b128f430d343d08b01169e0952443c1bd05be1cf2328c413050e0fc468a80528a6b0d3458382ff06960d4c0ac812d025e010409e806d091202bc0588b1102b62bf44448b03042a182444386511d6a170429a4889837a018c1728091194e1c9c0ca8d3f073a2bec1b7818a910f1824755487d80c60b94665487b88d211b42378b0d16262c540368ff90fea2c120acc159156e021c0478467026604f443d8b0f08d611a42378b0b161a2c546b28d1b161216b42e4901316021a8c1398cad04a921ee0ac8ab7010e023c2338133025e04f44058b0b08ee21b62b98b129017359481483ff161216b43408d8700620d2c5808273192905660ae81588f430d345808133025e010409e815b02ba1bdc57e8ab716261e8423b847310d91e8658981bf04e602e424188730f42202c586487385ba0b8c5828d0d16051e8603281bf017200ec72286bb0d4632743d0480b89060c0403680af01ae2c1416e880b10df16b431f46f7890615ca0acc13302b221bc58786f7160e0d241a88873161611e44048301162921ce6c38c0a90df04cc235846910db2c2c435cc3716191bde37b80d102dd1bde0b78afd026604b40978041027a02342338ff7161611c423b8479161a2c4c58a806d015e0bfc17d82f516022c0c582820704da1bdc37781951dda2bea434c15b19dd219e66b802890cb010c766804b15fe0834018802919ae2c22431c13d19de2c42427c1b7037606e457c8afb02ba13ec074813a90970d345804847891e18f2422c1dd0275210e6b38b1490771f8457c48378b6e0fc241acc331f4520c6106828b04c9202623b8809162520be3258b14905b02f402748278c8e2c52412c64f1609208e1d48b06903f104440dcab7102f30945884815850e0142409c147195d204601d86bd19621d0c0098426901b018c76f480b84aa1e94656800120a9030e06182eb04de104479a480988e211ac5868b0f00da1f72402cb0f0b5a0b7440086b308d611b45858b130fea2bf43c08af90a0e30da400c0010016360a3ffc06508d21aca3fccc9315f11fd669d864f161d1fce6b38b0703863bd457d47ef960e0eb457e47e98c962c123f2c4fb16211f860ae8b108fbf307c1348afe8fb71a3458347d7802a191c3248b0f160a0bcc3c647d189fe2c423e7c5bb076a11e41fb47cd8a0e1f163468b128f7f01d40da47b7821e37ea3a8c4df0ea237ea34ac69515d210445eb4695881210345784691822e31ca282c6910cee1a5227ec4fd09e619aa280c5010a0a32223d8cacf02922daa3a3c0b919a1142e285866a8e1326d46eb46df8d061442358c5c91c71113e0a7814916cd11362278b5b089a2c3a227c44f08922c3232cc1450251189e0e7813a8bff0ed470e45ed891a341c2e48027080d15fe099851a89a706ec09444a79cae394c16a44538ae214ec057441f81de062a1bfce011de10dee5978ab915750b0645083e8850712dc7e8419b8226396a00ac7bf20c6066c00a85ef10b9005683186b11cda0b041418015033619b42f785dd08a6129c1bd883d1bc617b459e83950f3a1d5420f885a86f7066c2f785dd09a6088414180150cda0e4414e87950f361c6c3b386fd1e2e) (ReplayFast.packedGroup 6 0x11ac5c08b0703ae2bec13e81471c9109f600f8b0105ba2c1440d8b0f11622bf423580c11b2a2adc00f8b01183e2bfc134827c9703206c58788b115fa11ac060801f16020ba42db800e9163206c587846b003e2c0440b81cd03a6074455b8afb16262c1c05e84ed0f2d22b66508052906b07440ed8afd028a2be204ece510571007e04e801f15fa205c0e7879f156d007e04e801f03c620d455b828d028e2be40ed83b0906b053c04e481b8156025c2544501817e02ec1d3c81b15f904d63468b1281bf02ec766409d803e097c09a8ab7013a0a2458280bb074e1a8c6cf900b1612106c20980df161d0e9e00f809d05121afc1d38878813b04d455b801f04be2e9457f802f0a021a8c35f838d013914060258051017a10642098b0f1612037e60a8b0a813b04d435f83a715fa037c57c8139025e02721d3c1cf039a2be46578afa871b07440ed81d715fa140457c4135803e205c146887881471014585409d8a462c4200fc01f17422ada00fc01f039e2bf40a7809d003e073c57e80b9174a012c35486e7003e073c57e81dd16262e940db8139025e22c42ae81ee813b007c05480a3013a00bc0188aff161208341328681069604d4433421782922ada092c14715f9007e04b805b15f22adc0928af9003e2c42092c14915fa074458381d316262e940928b810d19049657e81d1160e073457d8ba5042e0854581838d06ee07d4456401f956e2e9405c8145074e2c545c0820d15fe00bc02586a30d7e037c0db81d7003e389c09243a7956e051405c81b7043220d40008003005e32d457f82e105ce037c58283a7160520d60a28ba5017206dc41a804b0012395241ac835006e2e940db80b9198a324457d82ed03ae2c1a5dac02f15fd2e96133809700b62e425d1c2671743025c02d4b91850e2ada5c0cd071616025c5c08057156e2e3620988ae970304bc57c8b8d09da2c4c0ef81d315fa2e0406f4b8d815204bc57c82650b5a06dc09486c918821cec3548b81156e104c028800707e52e062d7887e906b053c57e81cf0f3f052457c421988f211ec23a8b0b1626410c58641e189da0fd206fcab7050e037c58a8ab7017206dc0f08aff005e33140258afb0d46076435f8b130cb2139c27686b11615078606f8b15156e02e458382191616104c0f0805316261a8c0ec86bf0a0332a457d40df956e02e406f8afb03b21f14583421983c61724102ce530761078605c81b7012e02a420984ed08ee1adc16f82e5160a2c0c14482c70631037e41a80df161611e45c040df83c6047c0b881e100c220d40558629156e037c0138219041a08542808aff080e09fc2e5879f191211d41028b0c81bf037c41a8b8108de11d45878b0d078606dc05580a3002a2adc6788b09182a3a644da85c3171327941ff4b8181be01845b3c1b7196920d6055809701462adc04282e705da0b845818b07160a3a240ed81d715fa2be457d8145074e2bfc017827f19890e9e1d38e368def35945844531808a005405782f3168508163078530803f0854581820d15fe007c00c86f70b92081441a8b0a8def0854581820d15fe139c013801f00322d6c58584ed1626123c61981df10863cec37b80d896b71234203482785ce2c5416d8b05040a210a366c0150d9a2c1c047808505b2035c684878d090611f45858b15161a16c41dc85af156e1f761a68af902921942366c2df05da1b32370c2db05ce1b365828b1501ae120c68445b5882609dc2db878e8b5f033c680437581a6349a1b8c82708d600bc20d882d0d461cc4244848f161a2c4c1dc8d030ed613b427485b50b5e139c5888af9015600bc20d882d0d521b9c351872d0d9a19341b8815b0db22bf21b8cab50276348406d834d15f63a9458381c30a520dc41ba81791a1e108236cc0bd029e4172264c043069619ac66b80ed17d613222bcc28d0fd109f62db820304a61b8437841eb84fa07ac583881715fa051c0dd857916021b643788c410252048c27384ed16ce389a36cc2031d5e3c6c1298b1505b2120c4374579902e2bf40a381bb05fa00543ee8b1309da04a436386c90e321cec1b685dd0bde0fd20f5cb5b161e09f401e881715fa06ec0a3846b01822e04580839b07d61b8439b8b890d8e32ec39487190dca21f41b6836903de07ac58183350aee15e410a82f7034205c4030809105be0bb45828b15051a26bc2e38eb50b5a3ae4586840f07720fc20d0c1a10db22fbc38d8dab073a0bb476c4b89902e2bf40dd803d0252048c27680091c4e2c4c048806903b20b7c1768b05162a033c69246e1902e2bf4060814703762ad462086e70e2e32bc0f781eb06d215e41cb81a10dc219343454b81840609a4174824f0de233546208b6b999600240914b5b902e2bf40a381bb16b62c04101826905d2093c67386f115f6310409484e709da2d9e58981d91ab92d6e068839b102e34041d84b4f89ce15ca346c68d16292d0e3248b04967b191c5874b3b8c922c5259bc48d104d2cbe6af8128964f1064592c40107762c22591c5c90c7d2c7e00a85b70b662c2c6898b14801f071c01c800b1996333c66a800f04ad002e004800b1d892c7603182071d6e099c137805b156d220616c82f11602081c357c2570d8a3a8a352cb15013211bc23d8b0f18422c4a15ec4a9161d0a7e0dd8b1e84d72c7457c42058136025c04c8093040a2adc06888870457))) (q (q (ReplayFast.packedGroup 6 0xb960e88b0d090a0cbc1738b030c1600941958b8883a30cbc2b2808b010a0b6406d8023083a0cac1728b07069a074457c86d1162a0b9c1708b03160a38dc57f8d9d04ca16bc1338ab7029200bc67981228da300942e48b5b09862c6407942e586560cbc2b2802505da0b9458a8b030b92181c154c9e516b507461b785650116036c1a68af905522adc40b8afd028e048c36086cf03a212342458b1516260b9c7528b0307062bea0e8c565004a00740e88b150b9210022f6c017003a034468f42a98aca0d341958025003a007c1548b0f0dc211fc581838301e6130c1ff42a9811615941a68af901b605240918c410d5231e420e802505522c542e48d7c85530cbc011862905ce372458182a9115a09245da432f8aca0cbc58a82e716063d0c176839f160d0cbe06d832f090612342478489161e2c2c5898b0d081e17b457c84ed0cea310c3b545ed8aca03a40768353069a2c1c80a85ec8c830cac074834d070d18ee0398af8865f1594047808505b2009400b801d0046007c057832f05722c0c16d82e5160a2c1c44380d3156e2bf431d85ad0b8217245858a57069a1f740a7828701e22be40038cc515f50cbe00e82d9002e1594012832f0da2190436bc5c11f251b46012836f0aca0b6406d801f01da131c07884c315f2111457d8b0d0c8216b42e48b0b0e6622322b2c2d916020bac58a86d10c7a2c041718b0305d22c1c41b8383004a007400b832f0da20bac58a8023003e181c2b28b130dae130c7aa850901e51b5e56784c70ae9159658082e316060bac58a8609161a17dc1748b07106e0e0c57d836f05ba2c1400e86d1002e38f457e8b6b161e023c04580db004a15dc2948ea50dae1d0c39584270aca0ee42738c6d161520de58082dd160a007c00e82d90da20ba45838017015e0b8c5818023062a3192368c01716022dac58782e316060b7458282e9160e0bac58a808505b2036c011848f16261b441d482b906562bf4303857714660d446a88af88da30bac58a8489161a123458583b9091e2c4c00b8b6b161e0b8c58182e9160e023c06d836f07062bec75286d11992103c41b4b6b85d62c5400f848310e51b8637082e316012d9e24486051c8d283e1948fdb1fd91abe17584ed0b761aba44dc46f08f211d45878b0b161a01b43c6484f828a06ec06d80031c4e226c674436984ce007c00a8369062e34222f6c2e516050da624683711615068635487170dce1a8c39181c7028a363436c836d06d207bc2a68335034100460e380390182051442788ad0d461a9c39886bf0cb2048c2738009002220ec58a85ed161611ac3bf887d0b5a22c672b8b02915b0304434c41b0099213e0e38039018200040038003005e048c57f86c91976394c39d85ad0efe2c2c2e48b15107711bc1768cca906b21a4588419f84de067a359c48d003e0bd400a8886874f2c041018b0b1d5e1bc437a8c9d18821cec1d386b3162613b441d46b396022c2c1018eaf0de2310466a847905d604f401d881715fa093458780c1162205744278b6b15f10e9e23c82eb0b7600ec40b8afd07ee003400883a71626093458780c10d7612564278b10874f04f4775883a871b0bd466e427d8dea32b439d86a307e2001c028426986e22bfa126c0d11841074600f82d905c2221c58241319e1640b2044cc9d16fd007e0db801f1602206c58780c10262074455b881715fa022458981dd03be076457c8b0715f6389c1748061049a32d424a8c48849b074455b8097071902260e88ab7012e0e3440d8b0f03a22adc40b8afd0aee11b4060801f160200ec0db808915f2076c0ea8b0715f60ba40308ca48113206c587846d03a22adc40b8afd018209f4585801f160202ac12681d7160e0ba404485ad080a37c42738b0d00ca32f2126c01f1602074455b824d05ba2c1460f8aff04062bec40d8b0f102e2bf42bb846d04fa2c2c0db80ab195e09a436386c9193a1cac12985ad080a37c42738b0d0a521592126cafb00c2389c40d8b0f08da03045b341d18262206c20d8b0e8263206c587813108d22c342368b1304fa2c2c8218b108263206c58780c103a22bf40988b0703b62be40a381df162615dc0eb8e27189104c640d8b0f018204c41268089156d0e3609e80588113007c580881b161e030404481b705d22e8c3d2408990362c3c060827d1616007c58080ab00ca01840448b0d15f60f0c0ea81d715f22c1c00784e707fd09360e88afd10362c3c060824d00c200040048afb03aa075c57c8b07028a3c846c5424d90362c3c0608131003e2c040db82770d660ba41c641d190362c3c060801f160206dc40b81cf03a22adc57c8f57160d030605e80c1074d04c62d6824d156e205c57e827d1616206c587801f160202ac04b8401080a37c41dd83c509ce2c3422f805900ca112c09e813115f23b5458381d703be2bec29f8b130a52283a126c5ad04fa2c2c00f8b01036e02ac12684011be20eec5868b0900ca00c413987ea849b007c58082e9049a0e365838835115a0e3213ec01f160209f457c81db160e0ba440d8b0f039e2bf406088b1156e10442358ba10b762e0458a4ba184e61a5a5c0c0ab015221ba458c27d15f22c440ae8b8084fb206c587846b003e2c040db88b115fa030413e84ed1626077c0ec8b0715f6389c1748061196a04f40a28ab71703025c02c427d90362c3c4588afd0182) (ReplayFast.packedGroup 6 0x2fe01e8b010a1200f458080bf065e2c0c233803b01d22bec03081d102f22c2c2458b13038a1aec64e8d1082f30794587803d160202fc1978b03040e119c01d80e915f601840e880db156a11d458a848f09122c4c58681c50a52103c1dc809119961af465886d319921d0c2dc85bd1d4a05e43b5842708420dcc1bc84e90bf2343a23ac20708ce03a457d81d11d5e16ec37a880d0e76071423a8b130772121c58641e5817e0cbc5818467013604d4583803d160203a457d81d1003a11fc69b848116162c5458985bb038a203205fc135160e00f458080e901da03042bc8b0f090211f429f8509017e2adc05d80b9160a06b61d48afc817f2bec0608b0f08fa2c342408b130a5211fc58a8817035a174440b8afd017e2c1458080c1161e11fc58585bb125e25bc0f2828f11e60e9c57f450984e22c1413987df156d0cbe233803d160203a457d81d1065e07140dc8b1315fa123c2458481102e2c545858b0f156e16ec40f8ba0865f119c09a8b07007a2c0401d80e915f601840e880910d76332c35e86d3193a33243a18227162a0cbc242847d16162c3c2dd847500263abc13883ab160911d604d877f156e1f8402c432f81d22bec03081d108ce00f4580803b01221b4c35e8743044e2c546658cc90136036c0118b0d065e0ae41b78ea51626122c2408b0b161e16ec6818ab7025a0162197cb0d162a119c03081d100761af43a18ccb199217dc6e4832f0a522c4c245848116162c3c2dd83b907e21264211432f88ce00942138425076e111c1f28b08844f119c06d8023091a123c2448b0b16262c342948ea507720cba09ac03d160200ec0748afb00c203ac0e880db00460e6c0e182270af21904369813508ce123424784890d7a2c2c5898b0d0e8614a475283b906ee11d421341358c821b4c113857901d22bec0e1839b007a2c0403080ed01d6074400e8023003e1b842d685bf161615d437d8b03026a14242fb860916262c3423b852910211bee0e181d101b600941038377101a1bac0bd84710dda149c58686f9088a17dc1504575803e09c413b8b05110e2ada284c1350c0e1824335853d0a1215d2370c63f044d142e5ad8b670a151b462838b5a8c83089c2bc80e915f6070c01e8b010076018407680eb03a2009404886d116261904235846916162c3428385bf1a35190601280eb01da089c0748afb038601840e8803d160200ec2bc8091003a005c00f8467015e1b4458986f10736008c5878d1d01a22c1455b826f0c822c2c2388b0d0c7e16b43758b030c1204d2368c477161619062df8d7c8af3005c00e801f016203040578483161d089e00b801d003e2c5411380b1018215e405744758bee04d45814227962a03a457d81c3007a2c0401d806103a2089c23a86bb19963274664864109ce1f3458585bb07ee004c12b46418f8a00f4580803b01d22bec03081d1038611d435d8c9d004a35e458585bb1df23c6c138827315fe2c142e5cc1f156d11d607580e908f611e423a8b1316162c3462b8d1a844f1a041134407803e15ca113cb1501d22bec0e1839b007a2c0401d806101da03ac0e880db004a008c3358591026a2c0c1038377080e0a842fd8b0d0b960244369817b0a4e089c3e245cb81d603a4012847b08de11e45898b0f1616315c605440780c2074406d86fb0df21b4c35a817b08f211d42938b0b18a22c3209ac387057100f60748afb00c203b407581d106a604b41a6866b160e070c2038b0b007a04d412f86d70b222c543208f4308f22c0c1bb85cb0d931aec328c7291a7d172e7a18b03002e007400f80b1018202bc02b8b0f08fa2adc58682870bf6252a09ac34d160e005c00e801f0b9602c406080af161e120c24081348b97008c1328407161600f40748afb069a2c1c0e180eb01da0d4c335806103a2172c58a8651161e11ac35d8729038607440118d3f073a2c0c1b78607205519460748afb069a2c1c2038b0b004609942e58b15002e007400f8ffb090602bc06b8df68b97099c01e81c300c2074400b801d0046007c23c86bb0e521c1c2b28b0f0af202bc71680d715fa2c146988da1057634fc1b782b1160515e658784810f89159623c82670af22adc20885b10d31101e1a68b0701d603b41a9866b026e00942e18b5b080e2c5424587c48897170c2e5866a865f109c1b78ab885cb1f94589422b81a208aa154c01f0cea04ac5a78b1283d72c3c71680d701a22bf45828ab7028a104c80541d185522c540e88b0b065e159404780db003a007c19581eb0b5a170431986d713ca03b42638af90aea2c4c33a80730d922c3439d860903c22c0c20786e1161d07ae19582a9162a0744585832f0bee1594047808b010a0b6406d8025002e0074011826504ce0b9458282db05be2c0c58386070c120d341a7866b161a2be45f580f107722bec3288ab7102e0a2c57e8aff1b5e204c360873f03d60f9c211844b161d19460a4812318821aa4209805285cb007c729828d15fe2adc1b486cd161d0aa60e88b0b065e1594047808505b2008c31482ed05c22c1c58282a9161a0ee41a68af91b3a09941468ab7029216c432842a9865e0b9c581860b05c22c141768b070c5207442b2808505b2008c195834d069e19ac57c80f115f617341328e5304ce0a3457f8ab7005e052466241d1865e15940e88b0d05520b9458a42a9804a1724302832b0551)) (q (ReplayFast.packedGroup 6 0x2c1c0bc8b0b01b600f457c86751976002c58081c909da00e40e88ccf10fa2c0c17b81890d19002e1138b0502f22c2c1bb8b150b76070c01e8af9039213b40e880db00e6002c66741c382f22c2c01e8af901b60bbc58181c30ce90dde1138b05007a2be40e48179161613b40e880db05ea15e4667818980922bec012802300c6019458181891619089e01e8af9039205e458584ed03a2036c2808227156e205c57e83ef162a0ddc213c1470e690dde011806300ca2c0c58683770c1240aa1f7c501007a2be40e48179161613b40e885bb04e202fa1bbc04915f605e4585803d15f2036c1b78383160e19d43928da0844f140411341898912182415c81890889089e01e8af903a2072467b40bf9b522fcc1fb4049817e012458a8473160200f457c81c103a2007400f82f50af2089c4438cf7156d089e0248b15007a2be40e0806102f22c2c01c81d108ce122424784830d7a2c345898b0f0e760ee4276840f07dd02fe58280bf08e62c040bc8b0b007a2be400b801d003e089c583842708ce11ac4048377015d109e582850100922c5401e8af9038201840bc850a844f02fc2808049162a11cc580803d15f207040308179161600e40e88017003a008c00f84e90d6a1e5c298853f0d9e1cfc27384ed16060dbc5898227057202bc2fb8609161a0ee42138527133513a60bc8b0b007a2be400b801d003e119c23580af161e03441bbce2d156e1e0457e40bf8a02012458a803d15f207040bc8b0b01b6007c18082fb160e2c0c1bb80bf0a6205ec23b852719b62c4a024cb43009202b40bc8b0b08e62c042dd803d15f2070406d801f05de0bcc5818b07040e22041bb86af09ce1e4c58986ed0d9e3bbc0bd404982f22c2c2398b010b7601cc0bc8b0b08f200f457c81c103a2018401c86bd0e761aec64e8473160216ec06d8cb50f4a095c138801304062c141f88aff0092172a039c179161600f457c80db002e007400f80b1018202bc587848108fa2c4c0398b0c88e705e4585803d15f2036c00b801d003e11cc05880c10a022c3c58282f11a120e3468e847d162a2c4c58685b100e511ce0b885b908e60bdc17e8b030a622c1a239c4e9162a018401e8af90382074401c817108e616e40488c4102f22c2c06d8023003e09941958565199e19d40798b0f09ce2c4c26384810ad913a6030803d15f207040e8803902e216e40488c4102f22c2c06d84e88b7305e4585803d002e007400f846708f211dc58a8b1305fe02bc19580f3098e130c4cd453f807a2be403081c103a200e46cc4531807a2be403081c103a200e4364447382e205e4585803d15f2005c00e801f08e60bfc2bc853108ce11ac0578b0f1c5a07ac0688afd0d462adc35f8ca88a6300f40bc817108e60bfc2bc8af903820184285cb0b0072074406d8091188213a633a8b13091e0aa2239cfc71146173433280f2842f11fc587417982f2122c589803d15f2119c0e4847f161e030406d81d1090a2c340328cb5027a026c02c821682f300f457c81d1004a007c1ff840109ce16b42398b0f02f22adc40b85ed01a22bf402d80590376099c12e813d165e2c020bcc179160a00941ff84c309ce100401e8af901b62c4427b8b13039204ac62081490a0216b401e8af903a23cb4580844b0b9203bc58a8afb08f639220bcc473161e005c00e801f02f2035c3c6838d0d4911ce01283ff08e611d658984f7162111ce0608025080216b41ff84c309ce00f457c81d101b607242368ccf00c2002c57d8b0101de112a210c373009d0de6137819f06e7001412741e584ee20043d24179807a2be406d802502f20bc417982ef16022c1c58183ff0802139c2d68e9503871b145bf4179807a2be40e880db002e007400f80af0f1a221c05880d3161e2adc57e81450376048c65a8c4100021aa443440eb8896100205fc6510da900f60e880db004a03a407580ed15f6018401e80bf03862c5417a830105f60bfc5828b0716062c042808377007607940bc8b0b0da22c4c2858b0d1d4a11cc6554179807a070c58a82f5160a0bfc580826d05f62c0c688803d03862c5417f8b01007603a457d8301160e0bec5818377040e0bd45828501017e02b403081d101b600943768cd50df21b3c66582a102f611c42fb817883cb00f40e18b1505fe2c0417d8b03040e0bd4582850106022c1c05680e915f603b407581d10b5a16fc58582710df61bcc12841c3807a192458282ef05e22c0c58081c30dda07942d68b7e83cb070c376803d0c922c141788b0105de2c0c0f287931615079601e80ad1a5d070e0748afb007a192458282f3160e0bbc581837705e22c0410380bf015a074406d80250df21b3c150817b0bee17ec0bcc527088a2c3209ac031164902fe01e80ad013203a457d8017003a07140dc81c316262bf45838c33102e38f417e8b15156e2c1458080bf1616030c15e40bf803e14c201ec01f007a2c2c0f28b15026a1f5c583403d83ca2c540bc801d002e007c05f80af016200f458080e915f601840e885bb08f20dcc57e81b90f490dce05888171c5a0cbe40f8f35156d079605f863f01d603b409a8b07065e0dcc58685ad0b7e079458543738c0a0d44335432f817e18f20f2c179003a005c00f80bf015e02c401e8b0101d22bec0e8847103ca06e457e88171c5a207c34b8ab683cb01843d24179817e007401e85751601) (ReplayFast.packedGroup 6 0x1ce00f8d070fae2c52024cc8b15f500f62098e1c8073035c1c64013956e021c046808f0072005400f801305ea347201cc0431575004e55b8b0500722c0401e8b0715fa2adc009808d08ce007c2b985710092139c3418527097e389c57d86590d821b1c36787290e0e05ec69f836f16063b3c15d82811a6501262338ef5161a11c45918b0a807b2bf455b80391602119c01e8ef5161a11c458585c91a9d00f600f84670ae6139c0a280870016389c3c48c41068e0d3c354828110c900e6043808d011e33da009c2ff0f022c02005c1791616012457d800b08ee11c45898ef51619002e0248afb007a2be40e880db002e007400f800b1626004c04480b5162a062424780af00722c3c7168d2901a22bf45828ab7028a2c6a01cc08900162c4c05a8b15031201cc009803d15f2074406d803915fa06ec2134039816a2c540058b1301222c040bc8b0b03a2005c00e88171ff2207c55b8b0500721ce439d8c9d0d5a0de201cc17916160244580881f003a005c05a8b1500162c4c7fc8b0501de205c55b88290b5a00f457c81d10072004c04480730312354c3b587f3161903be05a8b1501222c040058b13002e007413380ef15fa205c7fc8ab704de2c12077c089016a2c540c4800b162601cc0098179161600f457c81d101b606ec6ca80ef0e6902d60058b13011201cc009804915f605e4585803d15f2074406d8017003a007c05a8b051a522c3c0908267024a2bf40dd8d95156e221c067848700ae2c3409e80650e690496044800b162602d45828013007a2be40488b0100e607440bc8b0b0b76003c41141218112002c589801700922bec05a8b051a522c3c0bc8b0b01222c042dd8073002600f457c81d1017e06ec57e8817065d02d60bc8b0b01222c042dd800b162602240398013007a2be40e88017003a09c405f81bb15fa205c05a8ab701862c3a044c01301222c040bc8b0b007a2be40e881210112049458a85bb001e2c1c17982f9160a2c0c138864b0dd62c3c37a873b1c961f3c5868c0d161102260098091160205e4585803d15f2036c0418501160a0bd4177812b162a2c0c36385bb01110496009803d15f2074406d830105f62c1c58181c71a2d0486009800b1626012457d803d15f2074406d8533161a01940908125162a0c0458381c7199d0496090804915f6002c5898533161a149c0098091160205e4585803d15f207442dd800f1a162c1c2fd82f916050486009800b162600f457c80db0106140458282f505de04ac58a8b030d821cfc090401381222c040058b1302f22c2c00f84e7002614040398b05015a0bd4177856d162a2c0c2dd8b7f0baa0482009c179161600f457c84e701222c040058b1303a2005c00e801303762bf440b8377156e2c5409280b5161e207c1398f34824b02b479d4013807a2be4273800b1626074406d812700262c540c48377024a32d2009c12701222c040058b1300922bec0bc8b0b007a2be401c81d101b6005c2dd81c3199632d43d28cc919aa04f41388257160a004c1018d2907e22bfc587841118aa2ada0e1c00b1626012457d8017003a007c0328b0d090e14cc4cd80ae824f002c589804915f6007c056812700ca070c5864127824e2c1404c8091160200f457c803903a2036c6658cb519aa04f41138b1505f62c0c688826704de015c55b422782f22c2c0e885bb04e20952093c091160205e4585803d15f200e40e882f505de2c5458185bb00c6325c5bf40ef827a017455b409180162c4c04882f716060bfc58a806303a20bc45828501007a2be401c82fd160e071c35e8743024202b406d801f01de2bf46a484268243012457d81791616149c2998799161903be04882f71606018c0e882f1160a140401e8af900720bf458381c70d7a1d0c17f8b15015a002c589804915f605e458580ef09ce089c6168b0d0a4e1e62077c09105e22c14280803d15f20bf458381c705ee2c0c03182ff162a02640058b1300922bec0e880db0e6a04f460b87e90306303c587409180162c4c0248afb007a2be40e880db003e01cc04880ef162a06242478ccf038e2c1c58c857281df0244077800b162601cc0bc8b0b007a2be406d83ef156e36542088afd024216b41fa87371882052409341eb8292014a090c3ef156e05e45858017003a008c13282670fd2394c1348e3a812303bc0058b1300e6012457d8179161600f457c81d10046139c0f5812101222c541f78ab7028a2bf41138b0d00ca1a6c2b285ad04c9024601e8af903d604840058b1300e605e4585803903a2036c0c4848f0122310415443ef8b5e1fa20f5c03d15f2139c0058b1300e6074406d81eb196a06ec0e387ee86ef123c79d4227890e416a0f5c00b1626012457d801f00ca2c3424381c38a6615b2077c00b162601cc0248afb02f22c2c01e8af90072074400b801d003e2c3c05a848115fa02bc0dd80d1156e051407784e70ada14cc58680650e7a1a8c0f540ef80162c4c0248afb02f22c2c01e8af903a2036c39a86b700ca10345868b090a663032039c017003a007c05880c1015e1204587400b80162c040e182fd007a2be40e48179161613b40248afb01e203bc0e880db00e6333c031806516062c341c18f430c160d3c335407382f22c2c2bc80728387002c58081791616005c00e801f038602c40608501161e2c141c682f100e72c542d880728387))))) (q (q (q (ReplayFast.packedGroup 6 0x2c543248038810b18ac2508447084501460288b0f008600e400f8015015e120c59d40518c9e00e601c8b04809f1044416403d8926105c22683b7105a18ac351872d084500e601d8ab7003e005401e85ad0456013c580804303c2394c57f8051161616c458a80390269014601d8ab704ae085a027c03d002a007c2d985b7162a2c2c17a8600807b00f401d8ab7008a2c2c2098857204200f601d8ab7050e021458a801500762adc00f804f00a22c042e882eb04ee32e40578b03007a0bcc03186eb160e335465686a3010e014c09e808f15f22c440e3821903c9021e01d8ab708322c245888d590432390c5894051809e021458a8015003e342423380511616228c0608b0f08fa12043668b0d162600ec55b8065082609a434c8091010d030601d8ab70826005400580c104fe2bfc106868110ce2c2413880310e761ab4416405185e2005400f824c809f005401d8ab7003e013c58081e105e2394c57f805104fe2c2c3c68257161d0a3e644826484ff00ec55b802f1b462c3423e813586e22c3a027c085162a005401d8ab7003e0bac13b8cb9015e2c0c01e86eb195a1a8c0278b0b08f2080a027c03b156e2c9c01d8ab7026a013a13bc2eb002a00ec55b801f015a119c0288203161609363c68b3c8407104c34b40518076014455b4085802a00ec55b801f00720bd458780af0182119c246848916162c346818739193a080c1158da3005e2bfc7298085160108ae01d8ab704ee09fc5808e5315fd080e00f801500722c3c01d8ab709122c342468b0b1a061cec3568739193a123c5898467083603040428b010b8e080c143804e840700ec55b800b000600c40178b0915fe0834433834b0c75021601d85b5156d00ee01d805b019e08aa01dc313160a033c01d80c1161e304c1338313160a0a3c57f828d1602007c00a803f007603045878039162a16cc75886f10e4e020c04280cf102e002c1018cb9110e2c0c1798b070dde0e7457d836f036a062a101cb0b04ce0c4c582828f15fe0a34580801f002a00fc01d80c1161e00e458a85b31d621bd439d800b08fa12045868b131c961e442738af9074e04ea01dc313160a0a3c57f828d1602080c0678267002a00fc00f824d110e119c01d8b6b05d60ba45878b15160e1acc1548b1f16162c3420783b907e21ce464e82528077005400f8313160a09344438467051a2c04133881715fa00fc01d8b1500721acc2478b0f16162c4c20785b7037e32fa01dc015003e0c4c582824d110e119c1468b0100760a3c57f8267102e2bf42d98eb119aa0b6466581bf092a2c4a16ccb010b6618a40328859161a12142e8424d86262c141468b0104ce205c57e82d905ea0bcc1778b15160e2c0c2d981bd101a11bc23d824d161d070e0e1818a8627193c58780d10c9236dc58a424d849a2c4a17cc7d116150aa624482f5110d09f63e8813a84e311ac2048d2a81132c2c58082dd0182119c3258b150912123c5868b13081e02242db8cbe811306fc0e48afd15f2205c0448ab70ed61ce439d8c9d0d5a1082135c1bf15f909a60e481cb04d5095e59b801503c1089e70d8b1083c3007c0c48d0883a3053c05c80370016007c0e88b0505e2222444d81e1162a2c3c235846908da2c445858b0d1626172427b8d1a83c3035c00f8467002a34220e8c3051d8d070e1b78da083432c0c5828f4505b6018c0a7829f03c61404023800b069a0d3c1a381a115f2059c66181c310ca1ed412f87d48387119c00f86a30d521afc373812903de139c2ad886c835b2c14140814f053e1404005801f00d63b1c583834d069e0d1c57c88650d460e7c35f884f02450686140814f053e14041a68af90e061c642ee836c8313034c57e814f01ae2c3c0698afd053e394c57f80370162002c00f827f0836014c35186a90d4e1c8c373818915f20d3458386d9114a2c44589883b19de2c540ac836910fa22c20c4c0b101ae2c3c20d8e5315fe09fc02986a30d7e034c57e802f108632bc5818afb0342395c10a8b07062638620bdc29f03dd05e6249826f05ba14042d687ff100a2c32098cc15161104ae2c585a8824f2c0c7208afa824b1fe455b4121890603be06b84a881230d343ed40898016007c27380910275021e00a8501160a0304587801f008e00f43c68b0b0826021c0428af90f3e02242768b131a3a010c1438b010b6e09f412a40898f3e2be400a8501160a0304587801f008e00f43c68b0b0826021c041808501122c4c68e848100862c042ba85b714b6263c1f840898f3e2be400a8501160a0304587801f008e00f43c68b0b0826021c077808903c2010c2db8b0081df104c39b873b18821ab47758003102901462808b0501720ebc57e403d956e140458280c1161e02c405682f505e20bbc58a8b01160616cc13b86eb0dea1cec0288b0b007a0ee41da8b0d016b2c2422b84a280a32adc2808b0505ea2c541798b0701722bf4028808f0123056c588408f8016007c3e6813a80a32be42808b0505e22c0413b82f5162a16cc1778b030dd632b435186f118820bcc58380c1161e020c0a481311b16139c001805108323bf45844089803e02c40608b0f002a1404582838d162a1e340578b0b08fa00f41dc8b0c80e70bc41a68af9029201cc58582650b5a007c1da8089162a226c6cb80b9035902262d68043003e022400a8039161d0226060846b0fb9) (q (ReplayFast.packedGroup 6 0x2c1201ec20d10cd00e6007801180762adc0038af901a6062457e825f00210036003824b06a9001e007803b156e001c0698afd029e00f4580803b156e09cc01e8b01001a32b46888b0300721a0c007800701320c540288ecf09ea2c42028c03d16020034391800f000e034c57e836f073e2c1c0de8692807b00e4099800d0e46003c00380d315fa00ec55b8189069a0a7c12f8b07007a0dbc1ce82ed162a17241438b8d161500f601d8ab7001e001c0698afd069a2c1c0e88b030312098418a8e14801b003c00380d7161e034c57e8039162213ec5898577001a2c0437180b100762adc0a7817a801b1a8c01d8ab704e6003c00380d315fa035c5878039016200ec55b8b1109fe2c2c208814f00a5001e01c82f9000e1a8c582803d16020b7401c84e7162216dc27d800d1625001e582803d160200e427382e505ba00ec55b826f001e11dc02881bf15fa38b440f804f06f2001c6c286f480a3003c0588090807b2c1401c84e7001e02c4049803b156e00dc0058683069a0d2c58382df05020144585803d0d462194431814f16262bf423b82691c5a207c6a98001009d00f60288b0b00762adc582800b007a0d3458382df0072139c00780b1006e1cc42098b1119de2c4c23b82691e4d01461a580390d06003c04d85031b0e03aa01ec1330071003623b8731001e02c401d8ab7006e0fd41fb8411001a38b4135873c8073003c058809300762adc005801f027604f401c8b0b007a2c140288b0106a60d2c14088650d461e84007809b080d014601c8b0b0b6e00f458282dd00762adc13780391616002c00f813b02b2003c0588202807b00e4585800b003e04ec0ac813d001e02c401d8ab701ae2c3c208803d160e0d34580827300a61a8c656878f001e026c04c85bb10de2c5201ec0391616002c00f813b02b200f458085b7001e02c401d8ab705d2034c57e81bd01ae2c3c20881e4807b003c0698afd037a00e4585803b156e035c58784110016007c09d8159027a02c401b81890b5a365c3a58b09161a224429a86a30d4e2c5439188a5107500e6005801f0276056409e800f013600ec55b8b11016a359401c80d9093e21aa01cc00b003e04ec09e800f0162026c04a803b156e035c4058b0510e60b7c425400f80720224585800f161e02fc042800f161e023c0448b0b008a00e40288b0105ba00ec55b826f003e030c3518cad1a22093c12a8b03000a16b40358d1b1a8a02bc5868b0905f600f458a40c3810a003c5878089161600ec55b803900a22c0413780490ded02160448b0b0fa20224585808515f2072423a4085810a2c0c035800f161e022458580450072007c06180af05f620ba061c03901122c2c0078b0f017f12344174085801e2c3c0478089161600e40288b0105ba00ec55b826f0a0200dc031880d199616b4353804916120eec6be882e809300c420b882c801f023c0448b0b008a00e40288b0105ba00ec55b826f0a0200dc00f847f001e005405782fb1606018c0248ccb101a1a9c2d68d9f0261012600780891616011423f801f002a02bc18080be801f0224585847f008a00ec55b803900a22c04137801f010a02fc7148b03001e1d0466a8d10801f0224585847f009216b420083b3001e2c3458a801f008a021405f8e29160617ec0478423088e356a060c1bb15f901260078b0d162a0224585847f003e011404280bf1c522c0c2fd80511602081c047803905ba00ec55b826f00161bac37686f90e7e0a841b784a5088e10942938175009102160078b0d00ca030401c805116020b74280800f161a019401d8ab7006e023c35e8743162a0224585847f0b5a10041d980848183023c01c805116020b7401d8ab704de14043d240bf960e11fc00f81c703962be458985070ae5003e0448b0b1be216b458a80bf160e02245858c37011e00e4280805116020b74273800f0f9a2be205fc08916160f0c23f808f008a00e40288b010a02007c7148b03181637c42d68b1d162213fc8218af903922c4a047cb1108ce023c589846d0579023e10c8b15011e2be40448b0b007200ec6ac84f7161202fc58787f5002502fe01d8ab7011a0224585803900a22c042348417161a05e468d408f81122c2c005801f02b209f2044c00b003e02fc046808f0112139c0ac813a817f00ec55b80390a02014458082dd04de16dc10140b582b604ea044c08f008202d42388477161a022458940b58072014458082dd00762adc1378501012316dc05f408981122c3c240803b156e007c6608091081a02d2048c03900a22c0416e803b156e09bc2808f35162a0bec2db8b030dd61bd4656873b0d460fcc003819e811f00e40288b0100760492044c3eb0072014458082dd00762adc1378501003e030c044841108d62c5434b85ad011e2c0c03582fb015e010457c80910f5e00dc66587eb19aa0dca048c1c701822c1a047c051160200ec55b803904de0b74235850108221a5c2d680c3162a0fac044800b011e2c1c180809101822be46bb806915f607140dc8b13106a2bf2060c1c91ace2c4a048c0511602081c031846b00762adc01c82dd04de140401b8c9e811f0144580820700c611ac01d8ab700720b741378501006e327c235803b156e104401c805116020b7413785010016007c0e38af9049e1bd465686a3033e014c003813d0276139c6c24087844e2c4a028c05105fe) (ReplayFast.packedGroup 6 0x322419383c31e6501ce03981a500c60234291804a80e702340718063031a06440e683270116012a031c07301c60d54031818d0322073419383b106b21a047298d7b0229018e03981a51dea0d541d881a901c601b4021805100c6096414480291d3235ec1e1872f1bb6148a031c35505e201447d580910632025c031409180da010c253868104c2295c74c8f291f420f0c2d185cd048e3dcc16a408d86aa028c0d2809080e701cc04680a386aa023c048cebd0761023e0e69038811b01cc1aa8089811207ec02c408987620a3469e81b480e701cc04380650115021e7d580ab039a021c0448191064e022e6eb8522811301440da8ea909c61492043c32b13ca148a039c073010a021c441808b011206dc0e68af516f22f645b08b9b01ba02e4678408b88ce122423e848504161f0c57a8b7917a22f945b08be101ba071c17680bd196902261aa804301120c9c707835905ee08543e5868104ca0c5c1d88da703f620740c68465004a10f2044c085010e3eac645832b06b2168c3408d1b1fbe0022043c1d90e8901ce039808580a21a0c6eb8511064e0cac0ec8c8a80e730341de83cf02e201b420e83550086014426f89b506b21a0468d820b11a614bc467406380c61a041ac8065864e3d1a031ce571c1e322c011802504ca26bc056860f0889014e622857280a319843348358809b1a5420b8aec807b010c01e404b95921ec2024c5191ba100ee30a899080730404706403783be15ca018c4330c2500be7ea888a803f24dc2a8854d14e9004e0148beb0ef500461c48e1714e9003e22e846301961a72006c6670cbe0d5a005c5291a3100267868a3e800f18dc31f84890c25000e2168d9c8003007c5808013000e2be401d8ab700062bf40a28001001e02c4005800d160a0b6c16f800916062c1c58582150826402c01886a319fe2bea006c01f160200040038af9001e0254049803b156e002c0c48011160e00bc581882705ce2bfc58a820d0512171c1a3800c805f0044583801f1602004c0038af900762adc0018afd028a003c058800b042a00c457d8cc5005e2bfc14482c70fc5004600780d7161e007c0088b00806339043df8e18803f000c000800b05d20b8c5838b03003e2bec0da8e40803f001c57c8001001e02545b58b0f002600ec55b800315fa05140588caf18821aa420d8052802700ec5c840038002003c01d8ab701a62c1416e82df16022c1c009827900062bfa009c001001e034c58282df160e0b8458a82dd1602022c0038af900762adc0048b0b00261a8c56e84e709da0ddc5894013801e38b401d8ab701a62c140048b0b0822001c57c80b103d5002600082df160e0b8458a82dd1602022c0038af9001e02c404d809300762adc00585c9068e0d3c267814909ce219456e86a280030004046800715f2003c058809b0132024c01d8ab700122c0400980d315fa05142ba8ca2802700040048b010026124c0078095007621ec06c4013800e2be4007803b156e2c3c71680d715fa1e04582400980262c2c046800715f2003c058803b156e002457f801f161e38b406b8afd160a051476686a30d7e04a427380310d622c52018c00f003e2c3c06b8b42803f004c585846d08de2c4c58a85c9044d00260098b0b001e002400f828904be00c457e8e2d08da021a018c03b156e06b40d0401f801e02640098b0b041a09942e48b1504322c42009c00715f2003c01d846b08f211dc5878e2d162a004c5894009841a003c04c803b156e099c1328009050a2c12004c00f0132007c06b889b161e2c5423585c91615000e0078099041a099c1328681012a024c01d8ab700160d1c4338281161201cc5824001801e0254049803b156e002c00480011602000c1338347069e0a0413d8b0515fe0834006c03d00e62c22001c00715f200ec55b8149000e2be401880c1001e38b40048001160200340018824806300240008b01001a001c57c800f016200ec55b80370d850036007800b00c601845818afb042a390470c83ad0f7d000601d8ab7000e2be40a485090012001c57c800f016200ec55b8037156a003458280010d461aa435580490dce1c1c57e830903761d1c0f786210e7a15341cc8061162d0006284800f016200ec55b804b007200040184049995a1afc0038af9001e00ec55b800b03f6360465781268073003c0038af903762bf471681c9162602c401d8ab72026014c584881f161635645884031801a2c14284800715f2003c058809b00762adc01b873d199632444d486a319aa0014273805304a20fb42d680a2801b001c57c800f016200ec55b80d315fa06ec67b4003800e2be400780d315fa06ec06b8b0f0162026c01d8ab7006e1cf464886a3000600c40298735161210442738d6516150026583800d160200e40048b090016018c581821500ca2c3474d800e801300e40048001000e2be40e3800f016200ec55b8049160a035c0698b0f15fa105c0a28e550099012601c806115f600240038af9038e003c01d8ab70016007c0248e2d15fa05140918ce30d8e065439481c28093001c57c803b156e012435f81490245012601d8ab70d460a040244039800e2be40e3800f016200ec55b80370e7a332c3718cbb0072001c57c81c7001e02c401d8ab7006e002c00f8b0f1c5a035c57e8b051952366c57d889d0e8d00e60038af9038e00ec55b80391986))) (q (q (ReplayFast.packedGroup 6 0x1a2c63586ff05860a6c08880f5033e383c424411182ee02544038043007e0a5400c823f1f1201040b381f907e2217a00cc177028202544038311008600fc14a80191132092442f8141012a201c188881907ee1fc41cc866f0c42010401f83f102ce03d4088817b10e10fc60a08095100e0c4440c87f1073218840f1888b005e3d7a140c24113c105de0bb826d812a35ec80c83f30f7907c604a88070fee0d943d940879116010401f87d9093a021a0a0c141012a17bc021803f052e1fea0a0c03f0086025414b8806812b222c0a0885f014e02540218041095212740f883ab06a907c61f88043007e2ea41398ae082830d9c20581410086010401f81f10a3605b4136828104e62bbc1d48baa83e3102c1b18043011217d44104141881e05043e48363203e07c43dc4141881a14640a0850e881f102c273840d859e0292205c5f50f8110263ec85dd0fa50f0e08983c31b6109b601f804315b23d241368ae307522bba0f8c0430082081c55141ed8752012a041c1f1010607b21f8c043007e0a041f843f7808200fc0fc83f6880f044c27144018bb2227a0a0c1110281072e2a181ca87ef04340b343f5808200fc09e852500950fce2f18803047e17aa1f8c26d15ad0fbe020803f089e2b140a38aca82f715440bd43eb9dae19946e343c587220e4c48443c38cd2137a1dbc60d0c260bec767439d87c23b9a1c6c58f041a16921b7c025002e31cc6a68d7a80672ca45bb8b9900662d7a1b4c6470c9e2f3217ec5e713f10be67fe8f8c8517271417e89de848f091c2f28958848f3c3c4ac85e912bd002e01f820d0516016c02e80930132026c418800b0b86091c1dd89b5057e0ffa123c681012600fc1b7831f1b0e2eb2005c28b00b600fc1068c1f01a20da4049809910621704123831f057e1a041b9805d073a266c04b8c7f0cd62fb45f58cfd18e6058c17c8c2b071a117c00585a31e1e0edc1dcc64f17c10ede4cf821f0ab217947ec400b80162dc21cec28b048e0e7402e4247807e0834145805b0126026441883690b82307c068824706de0edc121868105ce33f41d8834705a609ac2308d7e876f0f7c52743b597ba103c5f043a7869604cc1b984c8873b055463943698516016c04c8831007e01740498368871b01b433583c905f101a60348bf506e60362005cbc317822f2c5e28bc71716112400543898d06144c76d8669057d0e06337867114f50de65f584e2857f0afc7eb43778d020c7c1ac43738cd60dc626384c500510dbe12385891a690da6340820d12b61734123859317590d4e26c8c30867715142c3862b0c310cbe4f3819f140507061c9838f121906ee2918fce837306ec5b681b916c906ee0e081bb17050c565ff8c3506ad0c4e26380f2860301ac79742ff83ae0e0420f42fd8ac6276a0b9c173185d0be601f9040830f061c2b48dfc85ef2f8c3248bc6854f0a9c2cc8f9485db05142eb42eb8c5209fa174c4b700921464138828d07761372173c0cd00b50b964da80290b323a420acc55902b10b8e012811a82e72b4c76d415982e6151c0ac42d9813e26d416c42e1845e00a216dcc5d02350b663418c9b0e1103e616c905101f203dc4eb42d991ce22ac07f88c8858f280c2a6890e833b409c3b6867107a2125c0a68581033a1152162c43308c10af66b084e28283050476542ab89f636446fe42a98cc619a404e42a18bca17bc4f9839312210a7e33386630cd239447a1902b0b9d0a3e2f7899e851b04140144285825a3d3205ac32b016909fe33e8f7c84fb10bc834427b8c363c5a13cc02315090936332824c824f00fc093408b8cfe022a13bc155189902ce0598e8284e31464819426f8cfe174a135c4890af9075602187ca819706ac065419383aa064a134c0211c65095e338874884a312fc508424f865628ca126c4c51495092e2c68fb884570ca47f6422787760f14271421f944615745164219877a11641f242178706025c04c8dc51d86038c3df4215881617fa103c6611e3d013634a804d17a9080e084899883df3e746d941eb8aba4022029c1d300a507962c48ebf0b9a0bfc42341e184c2087a0efc6711b7907462a381730555072e25887c7134214b20e4c3990c421e2a026c04d17b5071e1888fa6838718b43178ab2837f10bc1ee8462836f19fc28941ad942210e45414071873201c42a98bf905890686309860d05f618fa0a4c4db0291067e18e838f067506561ac835b05fa0a3a0c8c31f088106261cf83271b9505e6339854901fa05e4339854901fa1c320bdc3d5029905e632d8dbc82eb00342e7415b853a36aa0accc810f4e1c743af876306f9053e1cc8393131905363388dec82933e1c1f341459b0e0ffa09ac023022d04c60838998825318b44954127819a3a22027c04f08d63b4201dc29d0075039e0738f80824b07f464340eb84b60e8c47540e9863e3ca43c140dd9b7209042d440d981c60632065c0c700fd030e2ac8a3a80133c5400440c1804e0ac415b82fb1de502fe01182448173185c3d440b5873e3eb40748358814712dc25d8fc081230c941a1408d8b4e199c1a1408b8b260fec2e64089863e300a042c025022901ce4b5836113b9018e0398063010a2ccc1aa8089014502160428522810f021c598814d158d021e0a18149157902160398dd7010a021c032407380da01441aa80e31dea01cc3418dd71bb6) (ReplayFast.packedGroup 6 0x14be1c68c028a5b162434080150a1a16243408015149a0f8c28d83bb1d7e002c615801702d514a67df84b708a5149e2c48681002a23f427e803d1d7d14367df8fbd04c208521f8c68107c6374c292826f01160fec1f8850c8a230e5c07f81de8a1f31a447e450b9a420d52284c28b16c1141e7ec8a948a033c1424384ec82ff07cc0bf8e8689eb12fc53c421d843a1842277c05b02cd13b625c8f0289d312fc2b487728517220c1b2828a8567025c15944b5897219aa10ac38508a506f62a4855d0cda1e543ce8ccd16fa2fbc3ab8755037a09fc70384af18be12d427784f10246310c10a412f825e0d52264cc311e32220a262c35b063e04ec070834089630e1426f84dd07b60a321c1c32707060e1a23bcd6908b90fc62e485c1036e04e41a5900f19b50e9e33285031f210dbe0878012862712e46a140418bca010217ac327073e3dbc7d641358d2204d409b838885e7042c01442a1862e0ec20bac68105e60bd40ba424d86563f32104c3f91f21010602084c882ef060c18941318d0231fc18f801518e60dbc6bd825f04120fc2020c2a1002a17c4020831f02ee25ec6398a6b01ea04c433b89650a920e9c4b4900f12da15641268edc874f15241d3424d8e9e20ca0bbc2a1008231fc18f85dd0cda0054639836f1b7635ec07a83f1022609344d98a770c4211dc5448683098219dc2588391140a05dc00d44b1898215246de8771096220cc54d85551d3e14da23bc5490cf20e9e703874f08ed093618f868104be08261ab826f190a0d6a020c0410bde0e9a020c24700820a8400481f90bde097c27486850412289c12689c9071e1312126c0150a9615042a48a13145e286c126810f045606bc0c18012898b157433684c489d3097c340801508cd0de60848378808317c41508327073e3eb4759817109d225ec4b686810a821a140208359116a047c09985590cba25a2274cfad02e20e7c75983270bba3ea44f48a9b0a82156433b85dd06ca20cc47d875f1b96339454442a1854213a42f889750bba3ea455244e9854217c42ee84e9120a3ea449c44e985420c9c00a847b12f61a042748c3f18f20e7c7d68e0f06b2038c1078f6d06e203a2274c6850a9a17c4193866d0082382c45a8397073e372c4b4855d098b20cc276877088f73ea400444778aba20ca150c2470bde2444004825f0d0217bc34284e90cda00542648a4108f60a84104854d09ea1dc451387a704de37e4262839b11d611da262c31f18e63d4c26244e9848e002426485ef0412244427a8a2704be09bc2c88681002a13a44e4836508ce235a27ac54d0d0a19b427a44fb849e326227ac55d106620fc276c64d0c86294a274c24f0989133e20582be899317bc51b44c5881235ea253c9230aa224ca234c4c108d1128e0718116893f244c1cb89ca82b30e4c0ac44978876183210fc21f0ab2158c5124495853a04a223cc311177e3e0a15ec6330c6a02ba136ce51056d063623c826d137903665f6818d01b20af2249c10f03f206d40d780c50326059a181c25b06051236112819e890b0c5c18780ae8903042c25b846888fb40bc08a447b8c3a18545204479871e0e544c4447794860e9e1d388d688eb3f3c6d94473852a35ac1494209841227e2051c66501450bb6332866905d911c609a8342874f0d944e44017802e0e9a1bcc01706f10c0600b83008713005c1c44069802e01a21b9c01706e50dc600b8370857f005c15f42e9802e0ba2172c01705c911be00b8c7a85c3005c170428d802e0a3216cc01705b10a1600b82848407005c10141ad802e06b2048c0170121037600b80dc81cf005c073446b802e2662234c017138d04c600b813088cf005c5db40e9802e03a222cc01710cd004e00b801288ab005c3844453802e295a227c0171b71113600b84528893005c7954447802e401a222c0171ff5110600b8bac884f005c7304425802e3cfa128c01704a1108e00b8e988843005c74e4417802e27aa0c8c0170321103e00b88f6864b005c192440d802e25c2205c0171369102600b8d4a8803005c6df4269802e09a21fbc0171c510fd600b8da687e7005c6d243f1802e35321f7c01718650f2e00b8c1c8743005c60440af802e02ba014c01700510e1600b8bea870734841ac4305802e01ec7068ed312ee20740d942d5863e0512161c5911fe109b61c8838f130508262f289f283e301ec16a41ed8bae1454306418f886600c430885911acd05f6510817d148505ee00b837110ea00a20bbc1110cd505063dd83cb0223005c2e240a78a323792052c017070902561ed84dc810f0e0c0c74045802e2762021c261074101064be8365128d00fe070813a803327c409d401782ee00fc00b81110226025200bc0a50282217c00c87d9014e01140218041002e021c1aa82070d0604441d485130232136c1f780ef082a2b32043c087012b00643ec8141075e0fd2043c85f007e050400c80a7022603bc043403f807e025480f817a812b005c00c8115012905ee0218019008a3e44204411180321f6404ac1410086010404a8ac2807f00fc43b901904da100444c409587520d5201fc09500321ecc0a08043008200fc0f8888f06aa148c0f6402f895e077a00cc177003200bc10488710a92222a017c01902ee00ba00cc1770282025440383111032010c01f8295003208fc41c83951f12188411083050f16)) (q (ReplayFast.packedGroup 6 0x4dc53684088a1b29cc2a689248a1315042a6892c89670c9425944bd8cd212f425d80a486d308f4188829885ef0da417b4471847211c20bfc09702fd12ce220802301490746259856303a106560ca8a548a0f05bc070816c8a0b2a0428344e98cca15dc22744c985fe075c6fd8340867f0c9419f4191832226fc1c88984808b0c940228340817f0cfc1a080bf022d11c61918470894f248c2538a70884b060421283ad035d0e261f08388818f031c16943c382263bfc1e184df097a0e82179c5891f89023600a808d1baa32341ef832305e5127e5e98ae488b7146425b8095051a01221f8c32506670bcc1a0429f8c2a18844ca41db8aa214420cbc3991f3d065611d86dd067e0a7c5f44191871e0e544c54187841a099201ec58900790616072811682ef162475f83bb1f7903c625b8015008101c633381948087130c2b240418456010a00bc071030a005c0208877030e17746da408d847e0232038c365032e17bc2ee8331030a005c020866d002a076c1e783e107be102c7e18a2911b2285430f8071021e0644078812d02ee28e410f88bc83230cc41ca838f032101c630f85ef0bba19b424f89130666162c6d7903b0442264c682864f00e10cce30f85dd0bde19b4789845a83b7065c2f785dd0662061400b80410cda00541f881db06661a220edcd75200228a4789849f03b6285422dc1bd14710fc629985a30b123c420cbc5ef0bba061400b8041032e0d942b788d8873b05c40ad4389873a16ac0848578866712ec119c4bd01e106f62a587a304fd061e2c481971f7e3f020c2c041002e06141f885dd0bde08ca0c2c365030a17bc2ee83f1143906160c2838f072a17bc2ee8331002e01040c38f110323127c4c9838913e906361cf83b0830f1a0412f900317fa06320c2c187002e06f40c8867700823f4c2c5903b1aea0f3c6d7858b0bde177400a8a29132618841998faf0a9e15445188a15122610cc01883711dae061417d8e348323010400b858b1aea1a0412f8ebf0776093c0c841bd87e2061c2ee86770bde28a45228615037a28e21f8c01700821a0412f8ebf0b12061c7dd8fc087130e7c1888840866712bc1998de90b063dc2199c66d06650dfe1b8853686e701ec7ae43539f7603c20c3c041002e065c0c385ef0bba005c020823390ee272a0c3c3650082005c0cb81d30bde061c62541db8c2a187c53141d38d0600542c58d750aea40ec7e980f1084611641df8327076d061e0208017030e08f411f8133032e074c11983cf0b463eac1cd81db0bba17bc51c8559146108ce2ee85ef139628c450e89930afa18920e9c041002e061c11e823f032e04cc34181d31f560e6c0ed85551d15076e2ee85ef139628e450e89930afa15241ca8cc683a712fc00b8041030e08cc00a8421057e168c1dd8f0909d2159c00a80eb015e015418b81fd05420d1c14b4187802e01047e985a50b1a00540cb81331f5600a42d586830cce35fc1cd83cf030e17742f78f13143a28c41bf8504830f010409980170b4a199c601825b1f5600547498187015e01541d58298832f162412f826f11fa064600a80f19fa600a201ec0150a19005e00b803c81db0554103408d802a169c046858d0b1e0bca05ec65f0cce19940ca80e1027602a40ed856c807b17bc2f040178082005401e8f77002e010e7df8196802f06440208589007a168c81e80430d02146c00b805d017a0f747c383bb19ae116c4ad8ebf04160d2c3148b3311a2233446a849b14a502f60c8851b008200f400b805d0b1240f47098f7700861a0400a80290816114c072837301da03c42b58b330a12220c5c78b7915ea2f8401680bd06c6331200bc1910a3600f402085890b4a168c7bb8681002a074c1ee83bb0a5a3afc005801716d1074e0c8851b0082162401e85a51eee1a0400a81d2832301042c480150a5200f402085890b463ddc00a819107e208461ee84ce832304cc01e80410b1216947bb8681002a06441c483fb03a700a42058568832301042c4803d0b4a1a0400a84670016098c09985a3207a3ddc47e85270052108c3348327068e0eec0458ddd091e35bc71b819102ce074c0fe81d483232104171403d83220c7c01e80410b121a0400a8d7b04720dcc50c85b119ae0d4c6394191807a01042c486810992323c1088fbc807b010401e8589002a06446bd403d89920104340803d1d7e08461308242807b13246478dc10082162434080150b620844229803d0a06081a2d8d00100811326449804088b717bc50641978b120852021c041008630442c485a31eee16c4340801510361284254845b07c20f7406a840b00520dcc60c85b30a4a0afc22980e50032051407884c9035e3c640cb8fdf114d16ce340812d01ca059a021c043008116c623f848312b5010e2c48681002a12842d1889307ba010c1d080e518e5010e25088930b12168c22b824313aa010c2d7ce211b6d15f6522861b132515e67df80150b46199432f846e8aef042427145758b1623f20cccb2b171e06645cd456d8b1e0994006412f874a04ba2b4c12d06b6002c0b5c0e502d515963418fe68ab701fc16945539af631cc08583a0871b199c1c6454587c237d481b438d8cbe0e322a1c3a10b1a064229fc015080316ac1ee84008a6b05ac1738168871b0d6c1ac838d166914ce00a85319f7e0f841ce85a30b1e0a320b9c58d02e5) (ReplayFast.packedGroup 6 0xae01585910b6502ce0348567006e0a2411f8069098a0022034cd7b006e01a411f8d2d001101a601b828901660ea4639833d00d102ce28d8037051205bc19e83ab00d308fc7ba8008806f00dc02e8037005635ec1738c1f0016016c1d880930132026c06882b30a360e6c1238d75050208e42208025077a0eec034817b1ade104407a80b30b6a087c13a8bb081670a3c1da4069841201ac7838111080238c201bc037005636bc1234037806e01a40598c79022e038c1d68f1c816701a401b8de3005607f40fa8c790206054c0b08111048e09046ba80d30b6e035c6e482ad015e18cc0c3839f06a901a60348121006d01a601b818d1bc600ac63c81030222037411c8d75074216dc59f82ad00d202ca06ec0370056411c7074007800e183a059c2411aea0c642db809b034101a663c83211e521a040348fac806f00dc28d802b0166091c14082390b16034c0e480d79aea162c59f84eb186e0b04244843308ae30b4105821f07722f2a069c0d31fdd02ce0158c730206091c14082391aea16dc59f8dc905f60ac201bc02b0a360664059804b048e0a0411c858b1aea035c1d884c918ca2cfc2758c371bd60b04244803108ae00dc06e40d7805635d41e7858b1c6e38fc59f8319186e0b0406b80310416247c45c88a711a2233c31083991ec5066628d802b02de141c0b6833d03320ec41a8824720c60a042008dd30121066628d8507005638dc0cc90630b16100411d41999c6e05bc28381991a460914013859903a238fc0038208833338dc11a830d033209761048c1b000e165c61e4199867a35b40cc82ee8477228459f42098c1e1844036811083a31a047de41c981760ac20ccc5911ada0f2c1e48612828b2f5c20d8ae881bb220c1058199114d024661c866b08de1634122408d90ba213441e880f0fce1d4c428402b805627840a2407d86222d12015c02b011a146c03e80dd047e08ec00b8381156226ec49f8a9314fe29247a586cb039101f603e8d7a811b02340158091187e0d1414c80f50622005c49f8a9314fe282c329856c812300ac046823f05f102360158091002e0232048c0911af5051601582f8812300ac04880170b4e2922048cc73020603d4015831f0a36074434082f9047216240488a19028a12b4034820b18b2245450f829f0a0227da0e8cd7b0056090417c419787260742015c017005506561f184a102eb0eec105412198e6128c7d640bb813202a40ff409189423964200404d81760b7418487050d4e335475d402b9af600ac29080b3009a0a0411f83c30ca601746ff88b700962b245998117004a1484622856902ea0ffc143820b15be265c14e89f8809b00ac290804d00b2307c0688e2105ed01360158091016614840258ac91666045c01283e7048e002411d81950702148400f804d032d02ce18f8340812316c446d402b824208fc28d802b00fb0b9c02d8c1f013603441d88f5905ed00ae28d81210472024411f8281027a0cc401581e303fa1a741d781750ec201f40c389af015a0dac0e18f69080a1c5c5968af704161aa40594175803e259c483895f128225e433883991ebd01f61d68c7302a60dda015c239047e141c0b6802b07620d446fb82d50ec23afc2c1895e8057141c11c823f027a0cc403e836b0e2e1aa40ba81c31ca618dc5968bb3173a2bdc01582731ded05d6140868102ea0b5418c8e2112b50486123823b0ca60e0400f820903c6065c090815f18e504860fe81f50a36005400484b302420a5c12e80af07f22a7410583bd077e34ec29b899f1fbd04861878289015e0fe42e8812104150826004820908ff002c639831f0d0205541ad42098a36091c0b682091bee0a5a104c247061e0c5c14480090a360054259816f067a141c2358f7502da08246bb40ef88fe03ba026cc450ad20ffc02644c5863e1a041ab83a5063e1a0426241979456245c4cb8197147905166c38c3d02890b5618f82d51b0e30f22c9c2870b2516de2db84228b2709d42c945b7877a08e41f3402d805a00ac00045b592a2254a2c9cad115a90c961ed83248a23199c2c985108b6731cc348868101c916c62f388fe8b4f17cc2c1c5df12fd15f64768a8703ce24a22bcc29d13450d0661183408aef170c1ad456d895e14062a8839303bd0246329809114cd023652482f90be602342808980811b17cc04689808ad331147b445679ae20d122b2c44f08163a422b1c38b07c213a22a3c4b908e20ef429e450d864e09f420542ef9c4a07c62358452813b37bc0f882ef013913e6217818300510d0e1c58aeb1b9a041422740dd8a1a15242a88934812339dc1208091020603741ee833e812309041a180910cce13e2048c2411cee02420fbc1f70f7d14ce54a85471265100672783a108010c96192834088e312e45458f04878711c41908c7909463f82084c109089d0bc6769842311dd05ce2c4817282eb0bc40ba41d783360f0a043c1d7010d09e60128278870319b41c0452d89761dea233c68308cd030e2a080c28823083c3f1425787a2095a0d6c4bf0359013e208804e8a533e143a84527970a20aa06ece7701b911265c28448882f105c19f4501847e35c46ea42a98dba0aa2276c07920890aa6188823b05a23d0c7ff823b052234e402c8e6901320aa221fc4ed087e02ac6fd85008a23165419944819bc60c842408c7888130c7c340825f06b6)))) (q (q (ReplayFast.packedGroup 6 0xaf430641998c4218744db409f8b32027a0c2c6210c3a22fa0bac099117505ce7cd8462813f044404f806b0411059653f857913f900161148005045905663cd814d1bd21da4265414f8b2e030606080a0817f026404d863e813f18dc0888607013e02fa0a2c0c502ca06d2098c43b07990486090813114f5050671782f8826b1274659413187a20f54530412187a60f54528406797ce019a08bc52d0186380c21a8f36821724042ec88fe820f187c30e8a6082072aac2ae8a90800f165c00340c3804a030a06ecfc903bd035e13e853b0051001e1588006818710ec70140bf8b2e082461e863e816f070c5f240a18862184a049cae70a71024621c8d92811313d406e825080d30ebc0d8404581862a7a015c4290799007600e802b1af6002c044805d00b221dc04980b6803b35ec0158683003a29ac63f831f00d209046b48045012602842548145017d011618f802b003a35ec0348241008a29b40044069803a31cc083802b14d631fc6bd806910ee150c04f80a120c618f404980a10952048429282f680d300745358c7f0122024c05084a90a4a01a405fc8610bca2152048c31f00561a0c00e8c73020e35ec05f80911a4619941ad850301a73e4400440bf805635ec05bc4090011011619f8235008901a60ba8068811b35b4074401d9af600741208dbb048d00760158c731af6007405b80d30d060c7c5ba80d7017e0d04046818481af12dc0858c3901220e2c12240d3816e00ac341831f1af6007443b823101ae35a40698ee10d0635a415f8fa5001d034e0158683063e21dc6b48c73001e397c6f880d30269035e05b88771af608c4015831f18e60074748810b01ae3e942cd83db001d035e72f8110817f0c7c6918089017d02de18f8d7b003a00ac05b8e5f01ad02de18f8d7b0056074469182451f6a0e9c11540b3878a053c487408d8a4a05ca036c847032900760158683063e31cc6bd84a1011a361c00e806d01662dd45698525030a0d0461740b3805612846bd8c73011a0074036831f0d06361c0598dd90112040c1cd839f041a112c01484bf09e6044c430883d0fce214c0ac885081670c7c0c283410aed01b618f86831b0e12dc748810b187211bc1258ead00d601b479180b3089616fc7da84ff00d21ff42c9885c803b0c7c01586831b0e31cc6bd88771b7608c40e88ead15a6007408584c3016e072436f408d98e635ec01581d703de2dd408b84a103ae35ec01581ef16ea31cc0988683063e12dc748810b187205042a1824120c602320a0cd7b00562dd4341831f028202ec13283ad06ad05066bd824518e6042c0158683063e08141cf8787099205041d581990ec204444aa894f12ae26944ae4205840a0d5a0f7c02b063e31cc6bd8a6d03de0224081820d002a00a20f7c117063e29b42508e91090202cc288843f0262214442e884d134a214a0ebc87703a2002208bc117003a04d20e8cd7b0056005420441c98a4a13f41e384408263127c098820a8337044c2f0419980d6024c2ad41358a4a04d20cac67f08d6175a0c6c525123505d60ba83e6828b05142928068830f13dc0f74145896e101a098c4db2009044e1058d5700d1043649d8a9f140e134453d40e98b22034206bc2390b1203466378469005102f675381a081671644141402b98e602cc015810d00ba35ec11f80d1001102ce05980d70a3502ce01580b3017a03a41ee8e5f082d03a601580b3017a044c1f38021004a0efc07480088227066c0898324817b02cc01580bd03ae31746bd823f07c6374c010819501d2178205ec3e91e463554089838509bd02ce01580b3026231cc43b85a30b1202f2098c02b048e04c400440e380ee12a2059c10d209902965f38c7d120501a60a2841508322bc2033ca17093628f201bc8cd09362352015c02b059e00dc02c805d012612f429184df0216019c01383230149019e01582cf006e016404983f100560b3c01b805d00b2024c25e852309ba0f7c26f831f04d2002201bcd7b00ce00dc015823f046201a40718f2280d300dc0158067046202cc0c3829700d20b3c1f88597004a31cc18f826908b20d3c1d88c45034102ce03683bd07e1019e6bd803700d200ac1678231030e0634033806d097a3182033c2971aea06640108067012602842018463094a127c059419998e6042c25e83f102220f34358860c831b00dc6968187806e0c3c144823100d200ac1678c73098a042c0c38e3704b9061e7d6839f0a15058624e849911bd00de01b8d7a82a730dc71c8dc8806f01a40158037048e418c1ef8552806f00ac03482cf1aea054c69184c5059e148c01b4153863e31cc034802b059e08d406b80370b2235b4134821481bb10d405740d184be1312059c8550bb2216a034cd7b00d2034406e802b00d202cc01b84cd204608e42a283df09420fc4105808d8f76378c0464037859e00dc81180bd0b4501a601580691a5a0b3c14484c480d300ac06e80b302a6091c11c83df07c201a41f880a10f76378c1ff820b0119054e80082468243024c04f8318816702cc6bd40e387b6397c1f8406989423bf42d7806881bb00ac06bc2cf0a4502ce120802b059e0aa4123406987b6397c4518332806f3384270402b9af600dc11f8009005601a4059803681a701b421884b2816708fc23f800880d302cc01b80690531034611f800880d300dc11f800900d2) (q (ReplayFast.packedGroup 6 0x1e542058333083a2fbc3ae8a97095a14ac1cd89211531028e0118035002e3c340698271009312840338288806b0a1400b813d04ce0db43888cad0e261ba4011859d01460c440538009009214b415d82670b5a1a0412f824d058a0b84014856b133e08041298b4d006a2e7a053c87f04ce128403380090b5a1a0412f8fa9024a09340c580a7022f15ac4cf8baf17920b7412a40a78972045c23840a3802e16741428023014e00242ce821f0cde1a0412f8fa9049a02cc1628fe50f361da40f0822102820f3c05141e18d02097c126852d081600a418a81e0814f008c00b806709421674004868104be3ea4144824d025e029c0c580c4850b16741428009009214b42c88fc0850b008c14280170b3a12840338009062221fc82b813d04ce0db438b86a90d02097c2c88125054a267c11a856b16be02c402a8cf915e50a1601184a1002e1674033828500120a2609e826706da1c4465685ad04be3ea40978289133e15ac5d7902d1a22094c5e78bbd04023192142c59d014e0024138c68104be3ea42c8812f0549092611782a684270f6c26c840b050a02220aec585044a1a1c25c8f03058e107418e829d0b42180a018cdc71dae00c46e782b303b20c02069c30b04e20fec14640a38146138a062c4b90125008e2ce810f004607dc0fc831120ce06bc43c8841073e0e8c7c280af09c635846aa83e51b8a0f0411382b51ac6123c0b3806b19d60b4400580d28047043c00e859d018a14b40ae82490046084c12582c10011057608780c50a5a102c154859d02ba092c09680890011057608781f9035e060c1b7825905260eac0ae40c5803a167406283bd0541031608781f91f2e0314134c269062e02020aec15d05290f0e50189e7063a0df20aec15d06a90ef6087833f1bc106161b28184869b052c6f3433d918a0d9c4a24169829e0cca044c25f1f690086075830b02d204040148249011200820b4c30b026607e414f8169028a092407584f51d26022405742a9821e0aa42588de50046092a150cf9703f2124c040839f0541092e087852d03f206bc0098259025e322c707824b00350c2e194833c84c30ca41308c02858b12e40d5832705dd063625b88fd0786114a079c22f075a1ae418580f3031a0b82079c52d0142069475a40d58696335a043c895045e02ec622863f010e03cc03c80d508ca11841de8423031b04dc22a40f3988a02ec3418c171a4e06341ac4087988a02ec44a822f073e0e940ff83f51c3e03540668ceb052e3bcc1a6834705c2130c07982c5010d0f4e1d683d3026e313c29682e087a71a0c1ac845518a614b21e8c6830086114426080288797058417043c584be09bc239840b078a0b821e4c259045e0a4a185c25b06160a5a076c4dd01da13920d6c1ad0042109a1e3c1f305610e0e1cf8382878b04dc7da43c3822a14b21dcc25f08f1049607581330a3209c46e1812507fa11321dac40b1fc50e9e7d48ceb07310e866e28161005107de08781f68733097c34083b1110a1d64313439384be11e42918e5f012a1a041bf825f05c20e14205875909be3ed41d2803e871b164410a42359ada0af411a438b823605ba1c3c235057a13b405082e0870316bc7b3845e83e3097c2058fb4835712e413e81f0814302841ed84310596118a088c31102223e0c7a782d1079a06ac21b887907ee0ec21bfc0230652096464c437980f63d84706420d841a18321bbc22f06f20b820bdc65502f50dae03d83451ec90d46056842d06a208721afc1b5036204046e24351885a120c22e434f9f1e322a10cc4f51d2612120e4cc8b0362319c10c81c8868b07ec0f983111cfa0a8c057842d12ee23bc2228ef307cd0d062b88cdb13a50cfe6aa8248867b096460143338b22114a198c36311850c964e8836312c10c8e1b288e086430af4307431f84be22143ac88448113015418b82988043008404440c38972030a021c02500850c6661d868883c316540f040a18b2e028204ac4bb012906762a7819c85f716241c642f9803a350a0bdcb8702f507ae33e81ea842f085c04342ed88fa379216acd6d206a111a167c133188e376a020c7bb09720102160c7bb0972114a15bc4891f31026e04d8e2105d90ad6211837e85631a0c09b84c308a104ae831812b0aea0ab2157cdf31bc20a3429140718cca01c2156c3df0ac90aa608781f920a63e5a12ec4b904b90a9625c823f09690a7e0fc816e81cb039408d416f82de15fc0b34241848237820f0c32903c10a3e06880290cd20fec28b421b8d0230d463182b7056a3004136821b015a283c1af850305d90a2625b85190d0604cc2284287899a082a0a2c16302890a0e1b2894285030e7c6754275871a1692139cf4319d60d5a134c2911bee059a12ec5290125092e1cf82af0a4e0d520eec1dd1e0909160f98878821339e408483df048a0a9416883ab08910916207802909b61092084c5a90212405a120c085087d08fe20f8092847701d415e806a8473098427d42358b22417a118c6210c3e2672116c5090a6508a649f854d1559087e30a8f3c82fb24242a689b082c30dc4217853d0a6e1e140d48d5d08c10486090817c806f058401b42098a160e1a098c3710261030608880c1005101ae104806b0222125c014420d891e0682102c42f001d07be455854d11f1077e74984330341075e2a7862283a337c46a0860c8393) (ReplayFast.packedGroup 6 0x4ec25b83c50b22358c3418091076e3a5c28a8dda811f005c0078031012e04ec786868304be023c1d881ff019a0a5a061c37b0215025e018859d001212e47d480c3066500c600f800f002e1674018809702860e7c1d183a5075a0024340825f0b22093c81f8c8b0cd20ca420583f3035e03040e480a107f204420a1c017001e007c04b83a50062050c786415d865209220a1c68104be1644127903f06520d24250813b051e15c42438e970916124209dc56b133e1284033852317c1025e2ce809702760914188800904be3ea447481688277025c786868104be164444288e90eb200640ab82e4812f00c4786868104be3ea44428759032604ec04b81f3048a06c418880808277164409d808f076207ec15e81ec812316441db85150585023e2c88317090a0af460240318972023c0188333045614b40ab8160811f023c337859d0c3a1e5438d8009074a0e6c71184b90d02097c2c8903f0636078400e80c5014a05c431483c306fa27fc0de89fa811f12e404884330f0a023c018409181220914188817e81231674004808f89721a0412f809d045622143ac8091090a07741d8823b03f6349c15182d2803f003c00b81c1011e007a03bc25f1f6a0bfc442401f80223b8c00f8e2300ee0c4473e8def048a3d0c117817d05020ae41b88355015a050c09b84a905e101de00f80111c463b8c00e815d0d0612fc749821909ea05d40f783a300ee02ba0f7c3b10c6e07ec1368303015d05d627a8e9302fa02bc1d1817482fb007403bcc6703f601dc0c18119036905d612f8219076207ec221415d803e0044711801d0292413c2a489e7155a280c4d88a87063a155c164414984be02741d280d7014b097c0a48681014a175a0a4c665203a050e6908092814b30dc0f880a481af3d642478489014b14dc32a813b040d027612f8681110a0c7c4748d210a71023e0e0800f002e02940478fe5013a035c1888e7d1bde08bc079c28101e60ec209fc28104be3ea4442800d205613fc7cc40d79fca02742ce8009002712dc2ce80b7027e167412f84b70d06007417c8175002502de12f84b7003a0c3c11580e1002712dc11580130292080c22983fb079a3d9c7cc40138d0614b41da8012813b148c4cf856b01c20dfc3408637016d023e0e080a5001e007400b859d013a07bc0a08143062200741e483c50a1e035c1cf8fad0762023c1e9829882871a0c00b8fcb045212e42ce8fb304da0c4c0be82c7044a057414e8de5168e0aac0a18b6e8283050429182ed0566014c02c804a813b12e471182510d060864138807b013a39f4832822f081609ca138c683003a0c4c004825384321a0c25c8e2304be08ac14880e11a72309402c81b1036a0ec404c81830406358c03642518972148c070822b001102960078017123a3fd4711859d014a061c0dd8213878a00220c3c1871be635541dd842683771a0c00e831304f2002412f81bb0522016471081948377097c27a8317061e0eac2428251001a0ada052c4b90282148c34481bb08ea37942a38785056601646c485731aba012c24780a511b5070600780170382167400e80111dc6007c04fc36b016500c60b1809f006102ce711814f07ce02ca0e0c017001e0702100caab0a9629920e0c1c11e1907c624585728383167412f86810b2240fc33481c103e20ccc0abc59107f610c40ab41f184be1a042c8903f0cd23fd40f0c3c503bb16447d48681076e10ec19941c184be1a042c8903f065219a4127801d0a46137426f838d022a108c04a83bb1fea11d42eb87850c6615ca0b1c1df013f373c0c1809e82af0f6c1e641419a420774062413f8456038604a840e81130cac0708088801f005400740ef8bb227ba007c0ef001d029e1cb80a6822f07044e08397121d03be78680171f52007417e838f0f5903b6076898707222702076c395071e2632071c9cf13f2265c48b822501fe067a007cf0d0106003a036c0c100520a3c1fd806c81470fa4250812100ce2dcc0a6813f1ce9020e12f8466801f3c340418017027a099c1b687110d7e003c2ce868104be093401180e3014619bc30e87950f162fbc3ab86cb0bce03b2051c311003e00440fc807b1bde06d411783ca81073c340078017027a099c1b687150dca1c4435f801d0cde1674340851b0332038c04187950f162fbc3ab86cb01da3d2c1ea80a313b903b651e8a2b19be3ce4257855d0cfa3a842784083827a16742a8801f0a9207e44f38a3d1362020c1ea822517262e5c17c83bf07cd038e2f38a2081a7005c011c4a107d2146c01140b39d0a0d4407184aa814719bc0a6833902b1013631781bc806b19bc3cd878b0ed21b2c2ec8a7d1efe27ba011c12100ce2f5a007c035002e04f4133836d0e2232b4011859d001e01340048311003a34b40b18277012a07c2026c009062221fc08282670b5a1a0412f8fa901a611ac15284a100ce045a024c2bb027a099c2d6868104be08d4250806700aa2bcc5d7804d1791003e01a8023001e0124786810501a611ac05183a304be1a0407780b31a5a058c07640b39fd202ca077c3db1f8102ce1c085d7186e03bc22f40a384be2214474815704261372024c023006a005c2ce8009020a1a0412f8fa901a611ac09782a50091003e01a8023002e028c2ce81990cde003c78640a78bb224f2007c1051f52034c10982c50166053c0078fe5133e))) (q (q (ReplayFast.packedGroup 6 0xd64bc854d120d00be4bc854912cd00b65908ff280470c9c1c18e0f073e1a0472b8208803f273c1b088da8037279c1b088f8801f12dc11582e8800f05cc2504003874a04e41aa4001802a007400b87ad0006001c00d8017071e00041cf82fc80030e5c19b838f066a0c4415d800f04ce005c1d882fd064e3eb47d481cd038618dc0538181034a069c1ae8b5516ae2d2400082df0016017c0168ac08037007400b87ad000e005c82b8003071e0bf2003c003003a005c0768fa901de005c1ca85d91371000e0118003000e007c007801d002e167400d8311048a087c0178fa9008e088402780770cde1e2c3ba84cb01ea00740ac81d7079e00d41eb80fd11c500d603d830512ee00d40d980ad069d01de2ce821f0cde1e543b3878b0eea1e743b788e714ea275c53f862d029603ec2c28e2f0bfa16046f38f5f07b1013e110866f0f1631ac00e804f00a219bc3c58c6b0f3a1d5400e814d1dba3dac1e783d7006a278a028c9d7033e27f2023c3111bde004a017c003002e007c2ce821f000e003c017801d00ee413a01ace7d00f637bc4bb820f09f206ca017c01d0069006e0118003000e007c007801d002e19bc2ce8a5500361e543b38f0d005e011c02880fd139a270424a898680a3240c46584951181011e0b2812914fd00be00d859d14aa19bc3c58c6b0f3a1d5400e8051005e3ce4023404f803a022408c40478b3a004c26a8edd07aa28d40ba8a2a805f275c4fe848d1345008e003801d001e0474001801f002e19bc2ce821f01f2008c15d83110f3a1a8478685251a5a011c12f85ad04ce2d2c5a982dd04aa1bc466a87170e0a0db469881511682047c1d688848047000c003801f001e005c7868fa9003a149407c811d005e059410d8b508007001c00780170b3a008c0018013003a027a001c007001e005c2ce80030027149409083e900ce12845eb40038046007c0038013002e003c00e866f0b3a0dac0cc879d0ede000c027807711ce29bc1a68a7480ef176482540039f5216440a7852500ee0e941588c8b18ce0af4190800307ed01de12f868308160d5a027c01f000e008c00b859d003a003c1b5859d033200d682780ef0cde1e2c635879d0eaa00d42cf8f6a8047004c003800f003a005c2ce811d004603e40478091009e009e1d283a30622415c25f801d023a1a0c2198e931b9e02bc6c8841f09da01dc1ad8087004d024604790570622007407c84bf023a1a0c03683b1188a33b4292806716b9023e2ce847b003a03e425f811d0d06013c2198dc700da380c792818e80db373c6e38d9103b2107c1ac406186563f8a011c007003a003c08e8013003e005c07c8023009f1494018c06709422d72011c01d01f21a0c17a811d00463c342c88525168223f4031802f062205741d88879068203a41a4828e805f19bc2ce81990f16053463583d501c5008e00e80f9023a139c2fb8267188a008c2d6825f0b2214947b48b5d169623f401782bb08f21de435c82e116a22afc1d983fb059600b40278b58805f1a0c17a859111fa1fb459c806104be2d2c6228f6916ba16b405d81e3003a099c337859d03321e2c635805116fa0714236802f110a309c1ba8296805f0e941d481ff16a602c47744023988a02ec00e80f90d060bd408e863f1de6008c188808705320b4409384ed1a4e1152011c66f0b3a0664827821d0f3a1e2c20e80ef0eca31ac0288e7f11ea26b411281788027005c003859d0046003c003802f002600742ce809e805f005c00780070a3e007407c811d00622d04031857d003e1874017406391ce29d40f389268063003c62280bb000e005c009859d00a6008c1f583af075a0e6431f4013800e003c28f801f002e19bc2ce80130ad6267c0188b9b0276032400e836b03321e743aa875b0eca018c4738a69028e19f42784063839603740a588f48063004c4cf866f0b3a04ec0f1834503320ebc1d6839900c5004e28f801d023a03e42b5800d933e2d82003c01f002e001c0068e0f1f520a6c0e180b91566176c524400d800e003c00b80131e1a00c4040825f0d020f1400683a3011e3ed480e8329065601b2047c08f0101003612f801d001a0632040c68106fe148c04a83850052022426f40319e1a00c41e2803104be020425b801d09c6022408a4081803a167419f8472806304ec00e82410a8e364403b8f0c8027001c00780311e1a167404080b7002639f46f7822f027e0382040c68106fe148c070403180623c32032c2d305ae083c140405986aa0ec47a181a705a500c6007801700620e941228885062204e40bf813a8063001c00b800f006204ec1e2825f0d020164047835b203a0ca41958065075a06c41478c470101023e25b813706920bba02cc4b704be1a04442800d0eb2064c22983fb032a388402c808100d234b2018c59d0062061c1e281ba8063097c05280d70139001e007800700623ea478640638ee22df43d38f5b155501464f389b1044a0cba018cf0d0d02097c2c8824f207e19a419480c10726055c17083b8804f353c10e84ed0016030a003c031001e005c04b808f01560e940038fad1f523db47d580630341001e04883a5015602a400e863f000e0c4443c81cf00a23eac30680bd087a02142714007815602a431f821d087a009c0034091874a221409c813a811f025c018859d011e03647d6408f812e003c00b808f1e1a) (ReplayFast.packedGroup 6 0x19c2508ee32006054c6ba8bdb079e011c04483ed1479001600b80030012400c0248637038600c428d8003001208f45d38021027a099c15d8001062201541b68bcd0e261c4438b86e90d7e1aa400280df06722bdc5b1815502be046c7a08b7b0372036c09140498006002411e8dae808f291c53e8135155500c60108003001208f41a181c7062208f47bb8daf00fa0a044204009801200c406940098062000c0108049021e07dc18881f9108231c41cf8047063235846aa83e5084637141e082271b660fbc004868104be175a024c02100060c4443f800100623e2c004868104be3ea4126818b018a15ac282804f002e0122018c021000600c402ac07b062207e44208f831c1a06c41cf822f02020e82018c00300420c4443f8f8b006201540048fa9009e3ea4340825f049a062c049807717ee23a404d83a31aee10ac747847680ab0c4443f80090d02097c126823503fa01541c54031800600847c5803100121a0412f8fa9049a06ac027c001002e2a3449d8a07043e065c54f4031862221fc004868104be09341c3402f838e02d415c4021800600bc0188021047a005c8018311038e11e409d824504b2096c711837101260ae40c1858b009e00a2018c003005e0dcc010402f80060004188802f00120e641cd801714c22aa454680670a9607aa017c0030622148c0108e7d1bde083c070836b074e0022010c021005e147c08e801701f200c2017c021000600bc7ae80170a4604ec17682b300fd00be0108017000200bc09d40218042000c18882bb00c63d7469c836880c7047428f82670002231c0048b530b5a097c1cc8b4b074a0b7412a8cd50e0a0c2469880b11d910086010800307260022029ce4f005101360e1863716c500ee28f811d01f22d8479c805300c62d0200dc01b12f100d603988ec8007005c001401f86ce0a0a008c331115d000e00180110076257c00f818913f2265c4e78395044619cc0008a430c4200d41838bfb053a29242c585e101e2023a01dc0170006265c4e783950022257c1118673145600045218a3d060e188401a877117f61e6c3d3829b0dfa383c4fc827b14920bac2754035800600045218a3d0a9a15242a5891714420e2450b4011802e000c51e8003139e000c04a80810006265c01a80950d06291c0e98a4900223ecc4fc40118b0e19ec31783950c4219cc18e803b053a1c7c3be87771ce605c463587ab0022398c34740358006273c04b80030ce6265c51580810c420e545238e09009a15042a48a17146a00d45104097800602560008a4281230cf41b183651165023e6d789d51aea023c45040218a460082047c05f0a5e090a006c0f9023a0032043c0ff1ccd00d625c802107c2148c1968319040a0aba017c14111fd000e2f98002805b12e42918df3206e010402e84a1050d003e007856e8007000c016801712f100b600b800300022aa404085df1555000e0008003005a15042a5801712fa00d4017897312c60f8425c85630b561a246478420805b005c0018949128218841ca8673093a2a3c4b5868b0e4200044be85df12fe16240168967196e15542ac8973097e403c193894d010e258c7088256810f12fc6e38dfd073a2602016c941072a1884339849d151e25ac000897d0bbe03c44bf4003800600b400b85490a9a150404080870bbe2a8449e820114fa13d46ef83e10ac61084553842f037e06a474740118a961504008893114ba377c1f084e901ea16a47ee8221033e2802043c5490a9a15042ef8aa1127a080453e84b907c21a22016c003010200b4780408184be1624340824f06a63e42016c0170102000c24e802d0c42194c11889b90b16077c4d68559010d00b60018081093a023c2aa802d0ab2177c7468aa0805b15542ac809101da00b41ca8e2313590246339849d0f1638ac3458c6b0e42177c4dc89011542079c0a584bf127a14dc7118df1141237f4784819f02e208840ad812b1565023e3398087196e0e544dc4081802e12740408621011d0206339849d011e0e54040408f937202244d34081996e177c0814021812a08cc81b40038002000c00b89ec80070004040808f0a8215342a4854b013a097c0018091024a0082048c6830002025c0488365115223c4472831304a502760408001013a15bc010c90b0042129a04ec54b0a921534000809701220d942ee88fa812300047f58a7b04e224ea047c08109ce3e2c00080091f52097c0c88003011e04f40998c0311d604945fb831b0736000404880170331024624e85ef0f3a32dc4db8a0706da29ec3b785550ab239c43888a9f15621afc6e380a2811f127404785ef0f3a1e6c345889711fe281c3b7869f0e1e1c842bd85810aaa15642b0855f029607a454f819f1bfa05c446e8adb0e024032047c185033102060008081011e1524004868104be0934048801714f5024612f812f1f521a0404884b906260974062822b0f6e062c1b781f91f2e05141344091845a092c52c408f9f161274048808f1f52064404e8621151d027600b89b6811f024424e808f0c420e54547408f811226ca040c001011e152c00480970102242c25380b30291025e1918a60811f00047c5849d00123ea40c8808f0c4232dc2ae80918bde2a32047c8bf06ca26da044c55d010f15ec7028f5a80ef19a411f405f87ba102a027c43b041a05ea000c0010b3a091a023cbf51f09)) (q (ReplayFast.packedGroup 6 0xbcc72783790a4a00d421083c680130004002800300ba3ddc003802f0a4a010c0148e4f0089001e0018005001a008434085890012146c00381f90022224c2d18dd307c605dc1dd800b12b605b41a586d6802307e401240078012146c00280210b121a0400680030002001c25080190b4601746e981771432044c1a5804b00210066002800d0006000401086810b12002400384a10a3607cc0fd80570032168c62e811902262ccc008c01111b5001e03d8f6500f607cc0fd83ad075e00646f78359046e0cac02f800705e1002600280210b1200340018001001207e40878f9718e23bfc67e89ab08a6085426b802c80130084002800d0006000400d8523008200242b58023094204ec5f08037093a007a011d06101c10086002800d00060004010851b004607e401284a103f23ddc0138cfd00b6033c0da81b10c6202fc4208065020201ac10b402783f2066c012ce4f007200d2011c51b00ba011403d8f6500f607cc1d683af1cfa395c1aa8d21007e06ca010cf771f7e103c0148523020a04b40fc81f709dd004e2058030801f0f7402f8030801b000c002800f0046009c0158023001a003c00280010006004c09985890d0600942d5803b19fa002c02d8c1f05a60084475828100520a3c1fd8131188d00ee2c4804f09820fec17183cd1e1240c40b7848703ea07f4223855b03aa1032012c2db18ba1a0c1f1842309820fec784889308ce022c0f282630016123c6b9816f10fe07f42264013801e001401585890046003434180030a4a00cc267802509820fec7408513079a121c09c8d630c72111c2eb83b104d6004a019c5250d0631746bf80291ba60fec137834b0a2500ae011800f000a000c0138023001a1a0c0078003000a000401d8021005604cc4758071040e3ec445080330236168c1dd8ddd041a0a04023905902cd00ae0008023001e128402e85250335008e006800f00060014000802300920984011804d0312008c2c4804f09820fec171827d00560b3c784805b0ae207d40b7404f8b12102c068404d8b12017c0684049800600142c4852511fa012411b853e8093162447e80d1005219a4286805f07f600ac0db8f79027215c2011c0231eee393c2058bf0804714947278043006900360078003000a00340118027949a00b2011c00d000a009c2c48681001e000428d802300920b8c2d18681077614d406a8ebe809303940008029025a14d2006c00500063ddc0028027001e146c00680530b121a04096824d02d6002c449400d800a16243408e4f081608e4002851b0b12114c01484c70ad6005c00640478752004a01dce5704ca0264186855a804f009c0078005000200ec2c682e30a36393c2d285351ba601141738c1f1ac60ec2022c4a1033500ee013800f000600140008f770a36100c01a812d04ea00ec0228c1100b6307c05f82f6808b0eb40b6403b86aa0994729800b015a0ec47b4820b0bc100d67bb80288067102c1f1802d006300a4096824d166a0d62013c00f000a00040138e4f0047005c48c801b0a3e316c08e8023006a045c07c855d00762d843a687551c9a2fbc3ce8b5d0c8a09fa013c11d0a3a100c02e801701f22d6455f84130bc1003e00180050002009c007802f0b1212dc22980851dfd00be7bb8fbf005204dc01082d904c9009e002802f00060014013800105763ddc7df8531051a00a4096803109de059c1598cfd0066005c08185df0bc100ce2508033007b005c0334031875a0ebc1aa8e57002500ae1fc802a805b163c11b85a8804f00140008027008200b40a08f10805f1a0401e4027800a148c2a280170275006e048801a8027031c2ad40098516267a002c2470003005c00180050002400c34181c70012004c099830b01d606242b782b90b1615d46ba81d107c6108c260820d0a2d004e0048311047a071c80184a100ce11e412c825b002609147a781ad004e149402183d1089e0d2c15f40278256042415c4013847a11e412d8259002603e4292811d16b9004e7ae81c7062208f4341812b005e0ae414082ad05ea0ec40658de08013071c004830b01d6062400982b8801308f41888def200611e412c825b001203e46b88525009a004e2c582111ae9002611e83111bde1a0c6ef812b005e0452000c00509ce099c00080091552041c4f68a610936009c018893b002604f409981f906da128409083e90e222dcc5ca86bf09a500c653d8aa9072e0674521402780060014007821280431a0c03040098002000c18880051f162aa44f68009004221fc18580eb0312009c03d81f9108239f4041835f19d612fc0b14027940e29ec49d8087153e3a4c13e80af00f2387c15c83e71d0900860008003000a3e2c55489ed001229ec18888ff004201ec6f7836b04423d9410f8ab103c605e4316838f140e3ea47118aaf008900860008aa9001223fc53d8549062224ec1cb8021043e2ac40ed81790c5a195c110901b1ce500860008aa911fe24ec0f3868320ae043401384bf00d90026004830b08b500260008a43062223fc004893b1bde39f411780f3062237bc11780e101420b941bb840b20da04dc6eb83ad1c19002624e854d072e079c07b8f5f0b02087c3b690570db61c2c50381a3033e01bc7bd4005802e001400180091456400c2ef8a90800b00c40018009000a146c00b80670942400c01081c30c6e2f8a010c51b002e) (ReplayFast.packedGroup 3 0x2a00740078007000a000c000800902660bec00685a508ce002c7bb8c3b0d060a7c26780e707f63c240f28011011a0b541a38840801f001c0048003000a3ddc0008bf10cd2003461d813305f6168c34185a500260eec784800f11420c9c1e781f90022083400b8d9319ea111c02c8065074601d40d640179e1215541108133059e016c0b380f50032006c00b8aab15323cc419d8aac80370c9452f4019938600f42bd876d0e161d3c26a801700a1004643f81d9059a01a2004c003000a3ddc003800d001216242d1801111fa0ab401940118b12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27756 : (runProg 6 (evenMask 217) (s27756,get4 s27756 0) p27756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h56 h63 h64 h66 h91 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4168,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5564 u124 124),Z811,Z811⟩,(R Z1814 u100 100),(R Z2743 u61 61)⟩,⟨⟨(R Z296 u66 66),Z4632,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u28 Z987 28),Z5790,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2012 71),(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z467,(R Z4896 u124 124),Z467,Z467⟩,⟨(R u71 Z1175 71),Z6888,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2226,Z3545⟩,⟨⟨Z631,(R Z5188 u124 124),Z631,Z631⟩,⟨Z1485,Z7304,Z1485,Z1485⟩,(R (R Z2480 u44 44) u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4266 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5670 u100 100) u124 124),Z864,Z864⟩,Z1893,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z326 71),(R Z4703 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1049,(R Z5830 u124 124),Z1049,Z1049⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3337⟩,⟨⟨Z500,(R Z5014 u112 112),Z500,Z500⟩,⟨(R u121 Z1268 121),(R Z6942 u44 44),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2292 u100 100) u124 124),Z3596⟩,⟨⟨Z677,Z5273,Z677,Z677⟩,⟨(R u96 Z1582 96),Z7509,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2585,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4386,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z5694 u100 100),Z908,Z908⟩,Z1921,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z343 7),(R Z4782 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,Z6747,Z1079,Z1079⟩,(R u121 Z2123 121),Z3424⟩,⟨⟨Z548,(R Z5071 u124 124),Z548,Z548⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z7078 u44 44),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u62 Z2351 62),Z3665⟩,⟨⟨(R u7 Z716 7),(R Z5338 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z7708 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2652,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4508 u100 100) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z958 91),(R Z5741 u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,(R (R Z1974 u110 110) u118 118),(R u121 Z2956 121)⟩,⟨⟨(R u65 Z415 65),Z4853,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z6834,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2186 u122 122),Z3458⟩,⟨⟨Z585,(R Z5141 u112 112),Z585,Z585⟩,⟨(R u28 Z1408 28),(R Z7167 u44 44),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u63 Z2411 63),Z3737⟩,⟨⟨Z754,Z5391,Z754,Z754⟩,⟨Z1755,(R Z7843 u44 44),Z1755,Z1755⟩,(R u56 (R u52 Z2673 52) 56),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4184 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z5579 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1819,Z2761⟩,⟨⟨(R u7 Z309 7),(R Z4652 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z997,Z5802,Z997,Z997⟩,(R u71 Z2019 71),(R u62 Z3193 62)⟩,⟨⟨Z473,(R Z4935 u124 124),Z473,Z473⟩,⟨(R Z1203 u32 32),Z6893,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2234,Z3563⟩,⟨⟨Z644,(R Z5223 u100 100),Z644,Z644⟩,⟨(R (R Z1497 u94 94) u125 125),Z7340,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2535 121),Z3830⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4278,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z886,(R Z5675 u100 100),Z886,Z886⟩,Z1898,Z2825⟩,⟨⟨(R u71 Z330 71),Z4745,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1058,(R (R Z5841 u112 112) u124 124),Z1058,Z1058⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3355⟩,⟨⟨(R Z518 u27 27),(R Z5027 u124 124),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7028,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2310,Z3611⟩,⟨⟨Z683,Z5286,Z683,Z683⟩,⟨(R u96 Z1640 96),Z7583,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R (R Z2611 u118 118) u122 122),Z3883⟩⟩,⟨⟨⟨Z161,(R Z4414 u124 124),Z161,Z161⟩,⟨(R Z915 u66 66),(R (R Z5703 u100 100) u124 124),(R Z915 u66 66),(R Z915 u66 66)⟩,Z1925,(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨(R u71 Z363 71),(R Z4797 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,(R Z6760 u44 44),Z1105,Z1105⟩,Z2131,Z3430⟩,⟨⟨(R u28 Z554 28),(R Z5086 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u91 Z1379 91),Z7094,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u62 Z2360 62),Z3677⟩,⟨⟨(R u7 Z723 7),(R Z5357 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z7724,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2658,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4536,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z972 28),(R Z5759 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u7 Z1981 7),(R u121 Z2963 121)⟩,⟨⟨(R u65 Z424 65),Z4868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z6859 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2200,Z3489⟩,⟨⟨(R Z595 u92 92),Z5159,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),Z7197,(R (R u28 (R Z1415 u27 27) 28) u32 32),(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩,Z2440,Z3757⟩,⟨⟨Z776,Z5403,Z776,Z776⟩,(R (R Z1764 u66 66) u100 100),(R u56 (R u52 Z2679 52) 56),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4228 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5656 u100 100) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1825,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z317 7),(R (R Z4668 u112 112) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1017 u92 92),(R Z5809 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2024,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z482,(R Z4996 u100 100),Z482,Z482⟩,⟨(R u96 Z1219 96),(R Z6897 u44 44),(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2238,Z3581⟩,⟨⟨Z650,(R (R Z5251 u100 100) u112 112),Z650,Z650⟩,⟨(R u62 Z1509 62),Z7396,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u121 Z2544 121),Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4292,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z892,(R Z5682 u100 100),Z892,Z892⟩,Z1903,(R u63 Z2836 63)⟩,⟨⟨Z334,Z4759,Z334,Z334⟩,⟨Z1070,(R Z5858 u124 124),Z1070,Z1070⟩,(R u57 Z2089 57),Z3373⟩,⟨⟨Z526,(R Z5034 u124 124),Z526,Z526⟩,⟨Z1288,Z7048,Z1288,Z1288⟩,Z2332,Z3642⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5296 u112 112) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z7627 u44 44),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R u52 Z2619 52),Z3976⟩⟩,⟨⟨⟨Z165,(R Z4484 u100 100),Z165,Z165⟩,⟨Z940,(R Z5715 u124 124),Z940,Z940⟩,Z1945,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4840 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6806,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R Z2159 u44 44),Z3445⟩,⟨⟨(R Z568 u44 44),(R Z5128 u100 100),(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R u91 Z1386 91),(R Z7114 u44 44),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u62 Z2367 62),Z3710⟩,⟨⟨(R u71 Z739 71),(R Z5366 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R Z7791 u44 44),Z1723,Z1723⟩,(R Z2662 u116 116),Z4028⟩⟩,⟨⟨⟨Z267,(R Z4582 u124 124),Z267,Z267⟩,⟨(R u52 Z977 52),(R Z5768 u112 112),(R u52 Z977 52),(R u52 Z977 52)⟩,(R u7 Z1990 7),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z431 65),Z4877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z6874 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2212 u44 44),Z3503⟩,⟨⟨Z599,Z5168,Z599,Z599⟩,⟨Z1450,(R Z7244 u44 44),Z1450,Z1450⟩,(R (R Z2451 u112 112) u127 127),Z3763⟩,⟨⟨(R Z784 u32 32),(R Z5413 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,Z1788,(R u56 (R u52 Z2684 52) 56),(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4246 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R Z5665 u100 100) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u52 Z1834 52),(R u62 Z2780 62)⟩,⟨⟨(R u71 Z321 71),(R Z4686 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5821 u112 112) u124 124),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u56 Z2042 56),Z3322⟩,⟨⟨(R Z490 u66 66),Z5002,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R Z1231 u120 120),Z6920,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2272,Z3586⟩,⟨⟨Z654,Z5260,Z654,Z654⟩,⟨(R u62 Z1520 62),Z7480,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2551 121),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,(R (R Z5688 u100 100) u112 112),Z899,Z899⟩,Z1911,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u7 Z339 7),(R Z4772 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1075,Z6731,Z1075,Z1075⟩,(R u121 Z2115 121),Z3386⟩,⟨⟨(R u91 Z538 91),Z5042,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u28 Z1302 28),(R Z7064 u44 44),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2344 u110 110) u125 125),Z3649⟩,⟨⟨(R u7 Z707 7),(R Z5305 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z7673,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2629,Z3986⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4495 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u91 Z945 91),Z5726,(R u91 Z945 91),(R u91 Z945 91)⟩,Z1957,(R u57 Z2946 57)⟩,⟨⟨Z386,(R Z4844 u100 100),Z386,Z386⟩,⟨Z1129,(R Z6814 u44 44),Z1129,Z1129⟩,Z2171,Z3451⟩,⟨⟨Z577,(R Z5132 u100 100),Z577,Z577⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z7154 u44 44),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,(R u63 Z2404 63),Z3719⟩,⟨⟨(R u71 Z746 71),Z5382,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R Z7812 u44 44),Z1734,Z1734⟩,(R u56 (R u52 Z2667 52) 56),(R Z4042 u124 124)⟩⟩,⟨⟨⟨Z289,(R Z4614 u124 124),Z289,Z289⟩,⟨Z982,Z5775,Z982,Z982⟩,(R u7 Z1996 7),(R u57 Z3021 57)⟩,⟨⟨Z453,(R (R Z4887 u112 112) u124 124),Z453,Z453⟩,⟨(R u71 Z1169 71),Z6884,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2221,Z3519⟩,⟨⟨Z621,(R (R Z5176 u112 112) u124 124),Z621,Z621⟩,⟨Z1464,(R Z7287 u44 44),Z1464,Z1464⟩,Z2469,Z3801⟩,⟨⟨(R u96 Z796 96),(R (R Z5530 u100 100) u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,Z1803,Z2729,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4170,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5570 u112 112) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1815 u100 100),(R Z2744 u61 61)⟩,⟨⟨(R u7 Z304 7),Z4634,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5794 u124 124),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R u71 Z2013 71),(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨Z469,(R Z4899 u124 124),Z469,Z469⟩,⟨Z1177,Z6889,Z1177,Z1177⟩,Z2230,Z3546⟩,⟨⟨Z632,(R Z5196 u100 100),Z632,Z632⟩,⟨Z1487,Z7306,Z1487,Z1487⟩,Z2507,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4268 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R Z5672 u100 100),Z875,Z875⟩,Z1894,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z327 71),(R Z4704 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,(R Z5833 u124 124),Z1053,Z1053⟩,(R (R Z2078 u100 100) u112 112),Z3351⟩,⟨⟨(R Z514 u27 27),Z5015,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1270 121),Z6943,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3606⟩,⟨⟨Z678,(R Z5275 u124 124),Z678,Z678⟩,⟨(R u96 (R u91 Z1584 91) 96),Z7519,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4392,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z911 u66 66),(R (R Z5696 u100 100) u124 124),(R Z911 u66 66),(R Z911 u66 66)⟩,Z1922,(R u56 (R u52 Z2879 52) 56)⟩,⟨⟨(R u7 Z344 7),(R Z4787 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1098,Z6749,Z1098,Z1098⟩,(R u121 Z2125 121),Z3425⟩,⟨⟨(R u28 Z549 28),(R Z5076 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7079,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u62 Z2354 62),Z3670⟩,⟨⟨(R u7 Z719 7),(R Z5352 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z7714 u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2655,(R Z4003 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4524,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z961 91),Z5743,(R u91 Z961 91),(R u91 Z961 91)⟩,(R (R Z1975 u110 110) u118 118),(R u121 Z2957 121)⟩,⟨⟨(R u65 Z418 65),(R Z4857 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R Z6835 u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2187 u110 110) u122 122),Z3469⟩,⟨⟨Z587,(R Z5146 u124 124),Z587,Z587⟩,⟨(R u28 Z1409 28),(R Z7169 u44 44),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u63 Z2413 63),Z3738⟩,⟨⟨Z758,(R Z5395 u124 124),Z758,Z758⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z7845 u44 44),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R u52 Z2674 52),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4192,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z5582 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u52 Z1821 52),Z2764⟩,⟨⟨(R u7 Z314 7),(R Z4654 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z999,Z5803,Z999,Z999⟩,(R u71 Z2021 71),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨Z1209,Z6894,Z1209,Z1209⟩,Z2235,Z3564⟩,⟨⟨Z646,Z5229,Z646,Z646⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7349 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2538 121),Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4282,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,(R (R Z5678 u100 100) u124 124),Z887,Z887⟩,Z1899,(R u56 Z2826 56)⟩,⟨⟨(R u71 Z331 71),(R Z4749 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1060,(R (R Z5845 u112 112) u124 124),Z1060,Z1060⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3357⟩,⟨⟨(R Z519 u27 27),(R Z5029 u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7031 u44 44),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2316 u61 61),Z3613⟩,⟨⟨Z689,Z5288,Z689,Z689⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7584 u44 44),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3884⟩⟩,⟨⟨⟨Z162,(R Z4416 u124 124),Z162,Z162⟩,⟨Z917,Z5709,Z917,Z917⟩,Z1928,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z364 71),(R Z4824 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,Z6785,Z1108,Z1108⟩,Z2145,Z3437⟩,⟨⟨(R u28 Z558 28),Z5111,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u91 Z1381 91),(R Z7103 u44 44),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u62 Z2362 62),Z3696⟩,⟨⟨(R u7 Z725 7),(R Z5358 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z7727 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2659,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4540,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,(R Z5761 u112 112),Z973,Z973⟩,(R u7 Z1984 7),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z427 65),(R Z4869 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z6864,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2204,Z3498⟩,⟨⟨(R Z596 u92 92),(R Z5163 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R Z7198 u44 44),(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,(R (R Z2448 u112 112) u127 127),Z3758⟩,⟨⟨(R Z779 u32 32),Z5404,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1765,(R u52 Z2680 52),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4232,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5657 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u52 Z1828 52),(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z318 71),Z4674,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5812 u124 124),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z2030,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z485,(R Z4997 u100 100),Z485,Z485⟩,⟨Z1220,Z6898,Z1220,Z1220⟩,Z2239,Z3582⟩,⟨⟨Z651,(R Z5253 u100 100),Z651,Z651⟩,⟨(R u62 Z1510 62),(R Z7407 u44 44),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u121 Z2547 121),Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z894,(R Z5683 u100 100),Z894,Z894⟩,Z1905,Z2863⟩,⟨⟨(R u7 Z335 7),(R Z4761 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1072,(R Z5864 u124 124),Z1072,Z1072⟩,(R u57 Z2095 57),Z3382⟩,⟨⟨(R u91 Z529 91),(R Z5036 u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u28 Z1291 28),(R Z7049 u44 44),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2336,Z3644⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5298,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1659,(R Z7629 u44 44),Z1659,Z1659⟩,(R u52 Z2620 52),Z3978⟩⟩,⟨⟨⟨Z166,(R (R Z4488 u100 100) u112 112),Z166,Z166⟩,⟨(R Z941 u27 27),Z5717,(R Z941 u27 27),(R Z941 u27 27)⟩,Z1948,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z368 71),(R Z4841 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6807,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2161,Z3446⟩,⟨⟨Z573,(R Z5129 u100 100),Z573,Z573⟩,⟨(R u91 Z1387 91),(R Z7124 u44 44),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u62 Z2368 62),Z3712⟩,⟨⟨(R u71 Z740 71),(R Z5371 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,Z7798,Z1724,Z1724⟩,(R Z2663 u116 116),Z4030⟩⟩,⟨⟨⟨Z268,(R Z4584 u124 124),Z268,Z268⟩,⟨(R u28 Z978 28),(R Z5770 u112 112),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u7 Z1992 7),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z436,Z4878,Z436,Z436⟩,⟨(R u71 Z1163 71),Z6875,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2217,Z3505⟩,⟨⟨Z609,(R Z5170 u124 124),Z609,Z609⟩,⟨Z1455,Z7267,Z1455,Z1455⟩,(R (R Z2452 u112 112) u127 127),Z3775⟩,⟨⟨(R u96 Z787 96),(R Z5526 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,Z1789,(R u56 (R u52 Z2685 52) 56),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4248 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5666 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u52 Z1837 52),(R u62 Z2781 62)⟩,⟨⟨(R u71 Z322 71),(R Z4688 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,Z5823,Z1023,Z1023⟩,(R u56 Z2044 56),Z3326⟩,⟨⟨(R Z491 u66 66),(R Z5005 u112 112),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1235,(R Z6928 u44 44),Z1235,Z1235⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3589⟩,⟨⟨Z657,Z5264,Z657,Z657⟩,⟨Z1553,(R Z7483 u44 44),Z1553,Z1553⟩,Z2556,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4308 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z901,(R (R Z5689 u100 100) u112 112),Z901,Z901⟩,Z1914,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z340 7),Z4776,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,Z6733,Z1076,Z1076⟩,(R u121 Z2117 121),Z3388⟩,⟨⟨Z541,(R Z5045 u124 124),Z541,Z541⟩,⟨Z1313,Z7067,Z1313,Z1313⟩,(R (R Z2345 u110 110) u125 125),Z3651⟩,⟨⟨(R u7 Z710 7),(R Z5308 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z7675,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2632,Z3988⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4496 u100 100),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u91 Z948 91),Z5728,(R u91 Z948 91),(R u91 Z948 91)⟩,Z1963,(R u57 Z2947 57)⟩,⟨⟨Z387,(R (R Z4847 u100 100) u124 124),Z387,Z387⟩,⟨(R u7 Z1132 7),Z6815,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2177,Z3452⟩,⟨⟨Z579,(R Z5133 u100 100),Z579,Z579⟩,⟨(R (R u91 Z1391 91) u92 92),Z7158,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,Z2406,Z3722⟩,⟨⟨(R u71 Z748 71),(R Z5383 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z7823 u44 44),Z1743,Z1743⟩,(R u52 Z2669 52),(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z293,(R Z4624 u112 112),Z293,Z293⟩,⟨(R u28 Z984 28),(R Z5777 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u7 Z1997 7),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z454,Z4889,Z454,Z454⟩,⟨(R u71 Z1171 71),Z6885,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2222,Z3522⟩,⟨⟨Z625,Z5178,Z625,Z625⟩,⟨(R Z1469 u61 61),(R Z7289 u44 44),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2475 u44 44) u64 64),Z3803⟩,⟨⟨(R u96 Z798 96),(R Z5540 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,Z1805,Z2735,(R Z4142 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4176,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5572,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1816 u100 100),Z2757⟩,⟨⟨(R u7 Z305 7),(R Z4642 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u52 Z989 52),(R Z5796 u112 112),(R u52 Z989 52),(R u52 Z989 52)⟩,(R u71 Z2016 71),(R u52 (R u28 Z3080 28) 52)⟩,⟨⟨Z470,Z4915,Z470,Z470⟩,⟨Z1182,Z6890,Z1182,Z1182⟩,Z2232,Z3547⟩,⟨⟨Z635,Z5202,Z635,Z635⟩,⟨(R (R Z1495 u94 94) u125 125),Z7308,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2512 57),Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4272,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R (R Z5673 u100 100) u112 112),Z882,Z882⟩,Z1895,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z328 71),(R Z4716 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R Z5838 u112 112),Z1054,Z1054⟩,(R (R Z2079 u100 100) u120 120),Z3352⟩,⟨⟨Z515,Z5017,Z515,Z515⟩,⟨(R u121 Z1271 121),Z6956,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3609⟩,⟨⟨Z679,Z5277,Z679,Z679⟩,⟨(R u96 (R u91 Z1585 91) 96),Z7536,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4400,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z913 u66 66),(R Z5698 u100 100),(R Z913 u66 66),(R Z913 u66 66)⟩,Z1923,(R u56 Z2881 56)⟩,⟨⟨(R u71 Z361 71),(R Z4792 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1102,Z6756,Z1102,Z1102⟩,(R u121 Z2126 121),Z3427⟩,⟨⟨Z551,(R Z5081 u112 112),Z551,Z551⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7081,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u62 Z2356 62),Z3671⟩,⟨⟨(R u7 Z720 7),(R Z5355 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z7719 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2656,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4528 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z966,(R Z5745 u124 124),Z966,Z966⟩,(R (R Z1976 u110 110) u118 118),(R u121 Z2961 121)⟩,⟨⟨(R u65 Z421 65),Z4862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z6856,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2188 u110 110) u122 122),Z3471⟩,⟨⟨Z590,Z5151,Z590,Z590⟩,⟨(R u28 Z1410 28),Z7187,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2423,Z3739⟩,⟨⟨Z769,(R Z5397 u112 112),Z769,Z769⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z7850 u44 44),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R u56 (R u52 Z2677 52) 56),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4200,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z5653 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1822,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z4656 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1002,(R Z5805 u124 124),Z1002,Z1002⟩,(R u71 Z2022 71),(R u63 Z3231 63)⟩,⟨⟨Z478,(R Z4950 u124 124),Z478,Z478⟩,⟨(R u96 Z1210 96),Z6895,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2236,Z3566⟩,⟨⟨Z647,(R Z5233 u124 124),Z647,Z647⟩,⟨(R Z1499 u125 125),Z7385,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2541 121),Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4284,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z890,(R (R Z5680 u100 100) u112 112),Z890,Z890⟩,Z1900,(R u63 (R u56 Z2827 56) 63)⟩,⟨⟨(R u71 Z332 71),Z4754,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1064,(R (R Z5848 u112 112) u124 124),Z1064,Z1064⟩,Z2083,Z3359⟩,⟨⟨(R u91 Z522 91),Z5030,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 Z1279 121),(R Z7033 u44 44),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2318 u61 61),Z3620⟩,⟨⟨(R Z699 u94 94),(R Z5290 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7615,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,Z2613,Z3885⟩⟩,⟨⟨⟨Z163,(R Z4472 u100 100),Z163,Z163⟩,⟨Z924,(R Z5710 u112 112),Z924,Z924⟩,Z1931,(R u56 (R u52 Z2890 52) 56)⟩,⟨⟨(R u71 Z365 71),(R Z4838 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,Z6788,Z1114,Z1114⟩,Z2154,Z3441⟩,⟨⟨(R u28 Z560 28),(R Z5113 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u91 Z1384 91),Z7104,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u62 Z2364 62),Z3707⟩,⟨⟨(R u71 Z733 71),(R Z5359 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,(R Z7729 u44 44),Z1706,Z1706⟩,(R Z2660 u116 116),Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4548 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z975 28),Z5762,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1986 7),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z428 65),(R Z4874 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R Z6865 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2207,Z3500⟩,⟨⟨(R Z597 u92 92),Z5166,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),Z7201,(R (R u28 (R Z1419 u27 27) 28) u32 32),(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩,(R Z2449 u112 112),Z3759⟩,⟨⟨(R Z781 u32 32),(R Z5406 u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,Z1773,(R u52 Z2682 52),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4236,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z5658 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u52 Z1830 52),(R u62 (R u56 Z2774 56) 62)⟩,⟨⟨(R u71 Z319 71),Z4680,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5817 u112 112),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2035,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z487 u66 66),(R Z4998 u100 100),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u96 Z1222 96),Z6900,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2240,Z3583⟩,⟨⟨Z652,(R Z5254 u100 100),Z652,Z652⟩,⟨(R u62 Z1518 62),Z7463,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u121 Z2548 121),Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4296,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,(R (R Z5685 u100 100) u124 124),Z895,Z895⟩,Z1908,Z2864⟩,⟨⟨(R u7 Z336 7),Z4762,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1073,Z6029,Z1073,Z1073⟩,(R u57 Z2099 57),Z3384⟩,⟨⟨(R u91 Z531 91),(R Z5038 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u28 Z1299 28),Z7056,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2339,Z3645⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5299,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z7640,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2621 52),Z3980⟩⟩,⟨⟨⟨Z184,(R Z4492 u100 100),Z184,Z184⟩,⟨(R Z942 u27 27),(R Z5718 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,Z1950,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4842 u100 100) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6812,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z2162 u44 44),Z3447⟩,⟨⟨Z574,(R Z5130 u100 100),Z574,Z574⟩,⟨(R (R u91 Z1388 91) u92 92),Z7127,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,Z2401,Z3713⟩,⟨⟨(R u71 Z742 71),Z5376,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R Z7799 u44 44),Z1726,Z1726⟩,(R Z2664 u116 116),Z4032⟩⟩,⟨⟨⟨Z287,Z4590,Z287,Z287⟩,⟨(R u52 (R u28 Z979 28) 52),(R (R Z5772 u112 112) u124 124),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,(R u7 Z1993 7),Z3018⟩,⟨⟨Z440,(R Z4881 u124 124),Z440,Z440⟩,⟨(R u71 Z1165 71),(R Z6878 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2219,Z3506⟩,⟨⟨Z615,(R Z5172 u112 112),Z615,Z615⟩,⟨Z1459,Z7275,Z1459,Z1459⟩,(R Z2453 u127 127),Z3778⟩,⟨⟨(R u96 Z790 96),(R Z5527 u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,Z1790,(R u52 Z2686 52),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R Z5667 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1871,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R u71 Z324 71),Z4696,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1032,Z5824,Z1032,Z1032⟩,(R u56 Z2047 56),Z3328⟩,⟨⟨(R Z492 u66 66),(R Z5010 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u57 Z1242 57),Z6934,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2290 u100 100) u112 112),Z3591⟩,⟨⟨Z663,(R Z5266 u124 124),Z663,Z663⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z7485 u44 44),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,Z2560,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4376 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,(R (R (R Z5691 u100 100) u112 112) u124 124),Z903,Z903⟩,Z1919,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u7 Z341 7),(R Z4777 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,Z6743,Z1077,Z1077⟩,(R u121 Z2119 121),Z3390⟩,⟨⟨Z546,(R Z5049 u124 124),Z546,Z546⟩,⟨Z1322,Z7070,Z1322,Z1322⟩,(R (R Z2346 u110 110) u125 125),Z3661⟩,⟨⟨(R u7 Z713 7),(R Z5328 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z7679,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2633,Z3994⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4500 u100 100),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z950,(R Z5730 u124 124),Z950,Z950⟩,(R (R Z1971 u110 110) u118 118),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u1 Z389 1),Z4851,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z6817,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2183 u110 110) u122 122),Z3454⟩,⟨⟨Z581,(R Z5134 u100 100),Z581,Z581⟩,⟨(R (R u91 Z1392 91) u92 92),(R Z7163 u44 44),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,(R u63 Z2407 63),Z3733⟩,⟨⟨(R u71 Z749 71),(R Z5388 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z7827 u44 44),Z1744,Z1744⟩,(R u56 (R u52 Z2671 52) 56),Z4050⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4628,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5781 u124 124),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,(R u71 Z2007 71),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z456,Z4890,Z456,Z456⟩,⟨(R u71 Z1172 71),Z6886,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2223,Z3531⟩,⟨⟨Z628,(R Z5181 u124 124),Z628,Z628⟩,⟨(R Z1470 u61 61),Z7295,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R Z2477 u44 44) u64 64),Z3805⟩,⟨⟨(R u96 Z801 96),(R Z5549 u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,Z1808,(R Z2740 u61 61),(R Z4144 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z5575 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1817,Z2758⟩,⟨⟨(R u7 Z306 7),(R Z4644 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R Z5800 u112 112) u124 124),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R u71 Z2018 71),(R u62 Z3191 62)⟩,⟨⟨Z472,(R Z4919 u124 124),Z472,Z472⟩,⟨(R u56 Z1195 56),Z6892,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2233,Z3550⟩,⟨⟨Z638,(R Z5206 u124 124),Z638,Z638⟩,⟨(R (R Z1496 u94 94) u125 125),Z7309,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2518 57),Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4276,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z885,(R Z5674 u100 100),Z885,Z885⟩,Z1897,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z329 71),(R Z4739 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,(R Z5839 u112 112),Z1056,Z1056⟩,(R (R Z2080 u112 112) u120 120),Z3353⟩,⟨⟨(R Z517 u27 27),(R Z5019 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6976,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2295,Z3610⟩,⟨⟨Z680,(R Z5283 u124 124),Z680,Z680⟩,⟨(R u91 Z1591 91),(R Z7563 u44 44),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2610 u116 116) u122 122),Z3882⟩⟩,⟨⟨⟨Z141,Z4408,Z141,Z141⟩,⟨(R Z914 u66 66),(R (R Z5700 u100 100) u124 124),(R Z914 u66 66),(R Z914 u66 66)⟩,Z1924,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨(R u71 Z362 71),Z4793,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,Z6759,Z1103,Z1103⟩,(R u121 Z2128 121),Z3428⟩,⟨⟨(R u28 Z552 28),Z5082,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u91 Z1378 91),Z7083,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u62 Z2358 62),Z3675⟩,⟨⟨(R u7 Z722 7),(R (R Z5356 u100 100) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z7723 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2657,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4532,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z970,(R Z5748 u124 124),Z970,Z970⟩,Z1977,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z422 65),(R Z4866 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z6858,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2189,Z3472⟩,⟨⟨(R Z593 u92 92),(R Z5155 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1414 28),Z7194,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2438,Z3756⟩,⟨⟨Z771,(R (R Z5401 u112 112) u124 124),Z771,Z771⟩,(R (R Z1762 u66 66) u100 100),(R u56 (R u52 Z2678 52) 56),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4208 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5655 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u52 Z1824 52),(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z4666 u112 112) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1008,Z5807,Z1008,Z1008⟩,(R u71 Z2023 71),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z479,(R Z4977 u124 124),Z479,Z479⟩,⟨(R u96 Z1213 96),Z6896,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2237,Z3570⟩,⟨⟨Z649,(R Z5247 u100 100),Z649,Z649⟩,⟨(R u62 Z1507 62),(R Z7392 u44 44),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u121 Z2542 121),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4288 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z891,(R Z5681 u100 100),Z891,Z891⟩,Z1902,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨(R u71 Z333 71),(R Z4756 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1067,(R Z5855 u124 124),Z1067,Z1067⟩,(R u57 Z2086 57),Z3372⟩,⟨⟨(R u91 Z525 91),Z5031,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 Z1280 121),Z7038,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2320 u61 61),Z3635⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5292 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7624,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u52 Z2616 52),(R Z3927 u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4476 u100 100),Z164,Z164⟩,⟨(R Z938 u27 27),Z5711,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1937,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨(R u71 Z366 71),(R Z4839 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1123 u94 94),(R Z6789 u44 44),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2157 u44 44),Z3443⟩,⟨⟨(R u28 Z563 28),(R Z5127 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u91 Z1385 91),Z7106,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u62 Z2365 62),Z3708⟩,⟨⟨(R u71 Z736 71),(R (R Z5361 u100 100) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z7788,Z1712,Z1712⟩,(R Z2661 u116 116),(R Z4024 u112 112)⟩⟩,⟨⟨⟨Z247,Z4568,Z247,Z247⟩,⟨Z976,(R Z5766 u124 124),Z976,Z976⟩,(R u7 Z1987 7),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z430 65),(R Z4876 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z6866,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2210 u44 44),Z3501⟩,⟨⟨(R Z598 u92 92),Z5167,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1447,Z7203,Z1447,Z1447⟩,(R (R Z2450 u112 112) u127 127),Z3762⟩,⟨⟨(R Z783 u32 32),(R Z5410 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,Z1787,(R u56 (R u52 Z2683 52) 56),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4240,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R Z5661 u100 100) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1831,(R u62 Z2777 62)⟩,⟨⟨(R u71 Z320 71),(R Z4685 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5818 u112 112),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2041,Z3318⟩,⟨⟨(R Z488 u66 66),(R (R Z5000 u100 100) u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u96 Z1225 96),Z6918,(R u96 Z1225 96),(R u96 Z1225 96)⟩,Z2241,Z3585⟩,⟨⟨Z653,(R (R Z5256 u100 100) u124 124),Z653,Z653⟩,⟨(R u62 Z1519 62),(R Z7464 u44 44),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u121 Z2550 121),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4300,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R (R Z5687 u100 100) u112 112),Z897,Z897⟩,Z1909,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u7 Z337 7),(R Z4766 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1074,Z6713,Z1074,Z1074⟩,(R u121 Z2112 121),Z3385⟩,⟨⟨(R u91 Z535 91),(R (R Z5040 u112 112) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u28 Z1300 28),Z7062,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R Z2342 u110 110) u125 125),Z3647⟩,⟨⟨Z705,(R Z5301 u124 124),Z705,Z705⟩,⟨(R u1 Z1666 1),Z7670,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2623 52),Z3984⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4494 u100 100),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z943 u27 27),(R Z5725 u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,Z1951,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z370 71),(R Z4843 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6813,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2164,Z3449⟩,⟨⟨Z576,(R (R Z5131 u100 100) u112 112),Z576,Z576⟩,⟨(R (R u91 Z1389 91) u92 92),Z7144,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,Z2402,Z3716⟩,⟨⟨(R u71 Z745 71),(R Z5380 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z7808 u44 44),Z1729,Z1729⟩,Z2665,Z4036⟩⟩,⟨⟨⟨Z288,Z4602,Z288,Z288⟩,⟨(R u52 Z980 52),Z5774,(R u52 Z980 52),(R u52 Z980 52)⟩,(R u7 Z1995 7),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z452,(R Z4883 u112 112),Z452,Z452⟩,⟨(R u71 Z1167 71),(R Z6880 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2220,Z3517⟩,⟨⟨Z620,(R Z5174 u112 112),Z620,Z620⟩,⟨Z1461,Z7284,Z1461,Z1461⟩,Z2463,Z3780⟩,⟨⟨Z795,(R Z5528 u100 100),Z795,Z795⟩,Z1791,Z2719,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4260,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R Z5668 u100 100),Z859,Z859⟩,Z1879,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u71 Z325 71),(R Z4702 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1046,(R Z5826 u124 124),Z1046,Z1046⟩,Z2052,Z3335⟩,⟨⟨Z493,Z5013,Z493,Z493⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6940,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R (R Z2291 u112 112) u124 124),Z3594⟩,⟨⟨Z675,Z5271,Z675,Z675⟩,⟨(R u96 (R u91 Z1580 91) 96),Z7498,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u52 Z2576 52),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4382,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,(R Z5693 u100 100),Z905,Z905⟩,Z1920,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z342 7),Z4778,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1078,(R Z6744 u44 44),Z1078,Z1078⟩,(R u121 Z2121 121),Z3422⟩,⟨⟨Z547,(R Z5052 u124 124),Z547,Z547⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7076,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R Z2347 u125 125),Z3663⟩,⟨⟨(R u7 Z714 7),Z5334,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z7682 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2651,Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4506 u100 100) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z952 91),(R (R Z5736 u112 112) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,(R Z1973 u118 118),(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),(R Z4852 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),(R Z6825 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2185 u110 110) u122 122),Z3456⟩,⟨⟨Z583,(R (R Z5136 u100 100) u124 124),Z583,Z583⟩,⟨(R u91 Z1393 91),Z7164,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u63 Z2409 63),Z3735⟩,⟨⟨(R u71 Z751 71),(R Z5390 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z7833 u44 44),Z1746,Z1746⟩,(R u56 (R u52 Z2672 52) 56),Z4052⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4630,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u52 Z986 52),(R Z5784 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,(R u71 Z2010 71),(R u121 Z3058 121)⟩,⟨⟨Z459,(R Z4892 u124 124),Z459,Z459⟩,⟨(R u71 Z1174 71),Z6887,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2224,Z3534⟩,⟨⟨Z629,(R Z5185 u124 124),Z629,Z629⟩,⟨(R Z1472 u61 61),(R Z7303 u44 44),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2478 u64 64),Z3806⟩,⟨⟨(R Z806 u112 112),(R Z5557 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,(R Z1813 u100 100),(R Z2741 u61 61),Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27756 ok27756)
