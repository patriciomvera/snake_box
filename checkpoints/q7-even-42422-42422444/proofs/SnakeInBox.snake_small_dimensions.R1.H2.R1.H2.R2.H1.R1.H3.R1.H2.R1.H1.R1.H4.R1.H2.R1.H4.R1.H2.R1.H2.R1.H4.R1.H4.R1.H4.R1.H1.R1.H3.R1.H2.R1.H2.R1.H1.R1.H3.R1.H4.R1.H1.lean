import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s41710 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3293515) (lf 8191327221019652587528) (lf 286725)) (node (lf 1026915284114751620) (lf 8043591149838238384156) (lf 8781623057767711047736) (lf 1026915284114751620)) (node (lf 13758931077) (lf 8265006138411358617658) (lf 13758931077) (lf 13758931077)) (node (lf 15101305041) (lf 1130534357749841932) (lf 15101305041) (lf 15101305041))) (node (node (lf 42334217805837) (lf 810733704162213916) (lf 1071939182068416532) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 7527082324569524437036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082885) (lf 8486511185782886891584) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 1103489671851704356) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 981884783653765174) (lf 6789149499130388987926) (lf 12013723795)) (node (lf 101716973740197) (lf 7822239241346715402292) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 8412697199984778100822) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 1130514569493037112) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 117657073172566) (lf 7969930278730879074340) (lf 1279038238836817932)) (node (lf 1126004372998078618) (lf 8412553067204515938358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867454570708) (lf 126452293779558) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326235) (lf 936823494652624904) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3490135) (lf 1071933684510261260) (lf 1335431)) (node (lf 3825524773) (lf 7084387479601361141788) (lf 8781623070961850581072) (lf 3825524773)) (node (lf 15503909063) (lf 954865383100809274) (lf 15503909063) (lf 15503909063)) (node (lf 1603336999258325028) (lf 138002668584980) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 810742499986800684) (lf 882796790993436692) (lf 253969)) (node (lf 11879702695) (lf 819749698637578284) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 8486457149184428113996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040706222) (lf 1130504672680280102) (lf 16040706222) (lf 16040706222))) (node (node (lf 118209782210711) (lf 954865381221548043) (lf 7969822184643240591382) (lf 118209782210711)) (node (lf 101717107957911) (lf 8412580087702768582708) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587159) (lf 1026938371241181270) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523735135) (lf 1130525565012131902) (lf 8523735135) (lf 8523735135))) (node (node (lf 1826975) (lf 123152416636939) (lf 8781478932684030279718) (lf 1826975)) (node (lf 96114251527134608856825886) (lf 8412634131997808754742) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9224362949183415074970) (lf 1103472077786349576) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244331) (lf 8191029983444245594120) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 7969732107153134878732) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1613961) (lf 1008908578226700346) (lf 1613961) (lf 1613961)) (node (lf 13208400238163494748198) (lf 1130511268676403222) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695883) (lf 837768496066019380) (lf 891813885987192852) (lf 1695883)) (node (lf 62126769446957) (lf 8486421102795223040044) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 1035940072937799756) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 1130500274902138922) (lf 2007267) (lf 2007267))) (node (node (lf 1261038683465875464) (lf 102263910547514) (lf 6493992588950267789338) (lf 1261038683465875464)) (node (lf 9076653868811560468630) (lf 954862084565925940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 1026940570264436826) (lf 122609976631495) (lf 122609976631495)) (node (lf 3219847) (lf 1130534361642156102) (lf 3219847) (lf 3219847))) (node (node (lf 123158188507292) (lf 126453166243942) (lf 8191183124523274141738) (lf 123158188507292)) (node (lf 4362592305) (lf 963870382929657910) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701915) (lf 1103492968507588616) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 7674584199774221926408) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3342703) (lf 7453340366678639755276) (lf 1630343)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 102263038017594) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 1130511268944838682) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187981) (lf 98963563118603) (lf 999917870841004052) (lf 1187981)) (node (lf 12550840499) (lf 1008900882987483180) (lf 12550840499) (lf 12550840499)) (node (lf 15101206733) (lf 1008922871877861460) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 1103490772168654896) (lf 2007253) (lf 2007253))) (node (node (lf 102815008792731) (lf 981901276328181844) (lf 7010528450110397169700) (lf 102815008792731)) (node (lf 136901614297269) (lf 9150611980239078457396) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288983) (lf 123152819372128) (lf 6510288983) (lf 6510288983)) (node (lf 3260687) (lf 6124949611188743929864) (lf 3260687) (lf 3260687))) (node (node (lf 15235113123) (lf 9060728944) (lf 7674701319752812838968) (lf 15235113123)) (node (lf 14161600707) (lf 1026920778115612726) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973774) (lf 1130493675819008012) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326271) (lf 7010591485112017682440) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 738667307118788620) (lf 548875)) (node (lf 3691307043) (lf 810733702350274588) (lf 7674755366246876266558) (lf 3691307043)) (node (lf 125908377247941) (lf 864793390553235514) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 134701180551188) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017453136398098442) (lf 837755301926486044) (lf 765702099425329172) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 9150395803058917769260) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1026926275673751616) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 1130514568150859812) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 945853788618670227) (lf 1026920779659116598) (lf 7969741119849947774998) (lf 945853788618670227)) (node (lf 134152768102564) (lf 819754095341912116) (lf 134152768102564) (lf 134152768102564)) (node (lf 1531272257522516036) (lf 9150566962934502342742) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130777) (lf 1103503966845255736) (lf 16712130777) (lf 16712130777))) (node (node (lf 14832345229) (lf 1117010364661170262) (lf 6789167522324991524902) (lf 14832345229)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 136347495825514) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473693) (lf 5682272789415183171592) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3473755) (lf 6493929530858903093260) (lf 1597579)) (node (lf 3825524745) (lf 837755300114546716) (lf 3825524745) (lf 3825524745)) (node (lf 1630405) (lf 8412679170193105797178) (lf 1630405) (lf 1630405)) (node (lf 130307497681061) (lf 1130488178931875862) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 385035) (lf 954857688331354156) (lf 972868784883023892) (lf 385035)) (node (lf 12819226795) (lf 8412553061706957799468) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 8486466156383682871372) (lf 6376005711) (lf 6376005711)) (node (lf 7584210993) (lf 1130511269750145062) (lf 7584210993) (lf 7584210993))) (node (node (lf 963870386419851398) (lf 981886979388424203) (lf 7453340372176197894166) (lf 963870386419851398)) (node (lf 135802102669479) (lf 9150449850652492824628) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470535) (lf 117655261233238) (lf 52232641470535) (lf 52232641470535)) (node (lf 1040505) (lf 1103492972534120516) (lf 1040505) (lf 1040505))) (node (node (lf 12819095703) (lf 1117015862219309152) (lf 7969849215037097885734) (lf 12819095703)) (node (lf 106115691405487) (lf 918834387998048310) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853197) (lf 1103475376321282056) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 6493947543058389352456) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3424615) (lf 7969741114352389636108) (lf 13221568645)) (node (lf 102816082665643) (lf 9150539909450900865052) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777801) (lf 1026922976736215098) (lf 1777801) (lf 1777801)) (node (lf 16577847527) (lf 1103496267982045206) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433759) (lf 963869282075574283) (lf 936853181466918932) (lf 1433759)) (node (lf 106114751783085) (lf 9150539918246993887276) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 112158642667596) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 1130512369530224682) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 105561572507659) (lf 7010528444612839030810) (lf 1269787)) (node (lf 66524279136309) (lf 8265105214304626065460) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 119854284488794) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 1130534361910591562) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 126453166358630) (lf 7674674293757002055728) (lf 2617548835)) (node (lf 12953526449) (lf 8265123229802647207990) (lf 12953526449) (lf 12953526449)) (node (lf 69825364451407) (lf 1103500665089097736) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424567) (lf 6789149491433807593480) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79174032212100) (lf 3424627) (lf 693636807732150292) (lf 79174032212100)) (node (lf 1351106279510409228) (lf 1026906485403975708) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8043708269824413548682) (lf 918839885556187200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040037) (lf 1130522264061280282) (lf 2040037) (lf 2040037))) (node (node (lf 11879456905) (lf 98964502642699) (lf 7010456384819777716246) (lf 11879456905)) (node (lf 12282388643) (lf 1026915281496997932) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1026937270790029396) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1103496269726875696) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073885339) (lf 116555346771979) (lf 6789194542823244169252) (lf 120409073885339)) (node (lf 1116998273120780468) (lf 98963563561012) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8120901717) (lf 123153758945376) (lf 8120901717) (lf 8120901717)) (node (lf 3227927) (lf 7969624018563054534664) (lf 3227927) (lf 3227927))) (node (node (lf 6778363941) (lf 136348502573176) (lf 7453367412465659838520) (lf 6778363941)) (node (lf 8338874188302428700867) (lf 1035927977370370102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926440472734) (lf 1103478675124649996) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195205) (lf 7969822176946659196936) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 828739301008375820) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7084369465202851627036) (lf 7674755370644922777670) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8486421110491804434490) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 138000118136852) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479093893) (lf 981870490002604060) (lf 882795691481792532) (lf 112710479093893)) (node (lf 7449485359) (lf 7527091331768779194412) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 1035933475868033088) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438324303) (lf 1130525563267301412) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5704687637) (lf 100064887128118) (lf 7969759134248457289750) (lf 5704687637)) (node (lf 31339772698647) (lf 7527109350565335220276) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785989) (lf 1008923971389489238) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056411) (lf 1103489673596534846) (lf 2056411) (lf 2056411))) (node (node (lf 4228112411) (lf 119856096428122) (lf 7969786164642314584102) (lf 4228112411)) (node (lf 69823350956063) (lf 7896071254737473241142) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350219) (lf 1103458883646619656) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227943) (lf 6493929528659879837704) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 6125012663782550487052) (lf 7158066364012550996100)) (node (lf 3825606665) (lf 864776898818342940) (lf 3825606665) (lf 3825606665)) (node (lf 14027382921) (lf 963872583295090746) (lf 14027382921) (lf 14027382921)) (node (lf 130307497435301) (lf 1130494776001740822) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723245044590002182) (lf 94565113888779) (lf 972870983906312212) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 837764097147093036) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 1008918473831350348) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 1103496269055787046) (lf 974931) (lf 974931))) (node (node (lf 5972877333) (lf 1035930178205564986) (lf 8781505945485701529622) (lf 5972877333)) (node (lf 105015642742935) (lf 9150503893848021368884) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 1117010363788755030) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991345) (lf 1130525565414785092) (lf 991345) (lf 991345))) (node (node (lf 15100797085) (lf 125351439925259) (lf 7969885243834116915238) (lf 15100797085)) (node (lf 7084410014100092207262) (lf 954863183674900534) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101304989) (lf 1103483072902791176) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 7969687068957837836296) (lf 3522861) (lf 3522861)))) (node (node (node (lf 882795696314450053) (lf 3441003) (lf 6789194529629104635916) (lf 882795696314450053)) (node (lf 783720904639398026) (lf 8412679153700431380508) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 50032947060803) (lf 1035930175990972474) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577781927) (lf 1130525562327777302) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 1008905281637974068) (lf 936856480001851412) (lf 1187857)) (node (lf 97318457409680) (lf 8265123224305089069100) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192781) (lf 8412679184486756958292) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 1130525563669954602) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 112157702848523) (lf 7674674281662374150170) (lf 50031738724379)) (node (lf 8120639543) (lf 963869284760207412) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 1117012562812010586) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178765) (lf 1130534362313244752) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 136348770959466) (lf 7453340386469849055280) (lf 11208532131)) (node (lf 5033730115) (lf 8412724203990356328502) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424395685918) (lf 1103512759717183496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473723) (lf 7969741112153366380552) (lf 3473723) (lf 3473723)))) (node (node (node (lf 352267) (lf 3375481) (lf 792716001010696212) (lf 352267)) (node (lf 95119232770189) (lf 85769424027676) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982089117834) (lf 954868682575216704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830516477995) (lf 1130494776941264932) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14027202705) (lf 918834388870463542) (lf 6493992586751244533782) (lf 14027202705)) (node (lf 6863008549520194945170) (lf 1116987273641803820) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 1035944470984310868) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 1130525564072607792) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618172539944263818) (lf 1117009265149542484) (lf 7010591500505180471332) (lf 8043618172539944263818)) (node (lf 1531963) (lf 98964503134260) (lf 1531963) (lf 1531963)) (node (lf 136903762043093) (lf 1035953267077333092) (lf 136903762043093) (lf 136903762043093)) (node (lf 3408153) (lf 747672307484491784) (lf 3408153) (lf 3408153))) (node (node (lf 125905692565667) (lf 6862963500321660567580) (lf 8191246182614638837816) (lf 125905692565667)) (node (lf 11953940561512599404548) (lf 100064014712886) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510338137) (lf 1103486371706159116) (lf 6510338137) (lf 6510338137)) (node (lf 3227975) (lf 7969849198544423469064) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 909804095509004300) (lf 1335429)) (node (lf 1035927981061849222) (lf 8486322014807327686684) (lf 8191291226307494019142) (lf 1035927981061849222)) (node (lf 12027736550504854511622) (lf 918836587021303866) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1035953273856082082) (lf 138001057775636) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7526974222789667537028) (lf 1035913685531148316) (lf 999889283538255892) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 8412535047308448284716) (lf 4228243495) (lf 4228243495)) (node (lf 8117504253868195217548) (lf 1116998268758130752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361574202983892762670) (lf 1130496976098770982) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5838725143) (lf 100064618856502) (lf 7010591492808599076886) (lf 5838725143)) (node (lf 93696104730989123407855654) (lf 837768493851426868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 8486529212276024311894) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007277) (lf 1130514569895690302) (lf 2007277) (lf 2007277))) (node (node (lf 6375858207) (lf 119855223881735) (lf 7453313359374526644262) (lf 6375858207)) (node (lf 69823216705567) (lf 8486367065097252634678) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410684874907) (lf 1103464381204840456) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408169) (lf 7305586267904576503816) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 7969687071156861091852) (lf 2483101701)) (node (lf 1400875) (lf 918820094346887196) (lf 1400875) (lf 1400875)) (node (lf 1712325) (lf 981886980462428218) (lf 1712325) (lf 1712325)) (node (lf 65428391780423) (lf 1103483073842315286) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 972874282441244692) (lf 1433745)) (node (lf 7583703087) (lf 864785693569187884) (lf 7583703087) (lf 7583703087)) (node (lf 14027448523) (lf 1026932872340865100) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 1103503965637296166) (lf 679987) (lf 679987))) (node (node (lf 3825377289) (lf 102262098051083) (lf 8191327228716233981974) (lf 3825377289)) (node (lf 9076653869361651925158) (lf 8265096207105371308084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 1008926170815397978) (lf 122610110881943) (lf 122610110881943)) (node (lf 925761) (lf 1103496271203270726) (lf 925761) (lf 925761))) (node (node (lf 15101075613) (lf 125352782102539) (lf 7453277332776530870314) (lf 15101075613)) (node (lf 864796144030826654) (lf 8043744286519220420662) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8265136760400524181660) (lf 1103489669972656136) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375413) (lf 6789140484234552836104) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3162479) (lf 7231952416195958210572) (lf 581639)) (node (lf 1417261) (lf 8265123215508996046876) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 102262098444346) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 1130496975293464602) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 1035926879402246196) (lf 972888576092618772) (lf 3288473609)) (node (lf 3691421747) (lf 8412724198492798189612) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078771728) (lf 981901274516242516) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1728691) (lf 1103486374122078256) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 963886877550231636) (lf 6789149506826970382372) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 1008905280094470196) (lf 8120639541) (lf 8120639541)) (node (lf 53332287348821) (lf 1026943868799320160) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326221) (lf 1130534363252768862) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 136348502524016) (lf 8781623053369664536624) (lf 11476983971)) (node (lf 13624713411) (lf 9150593966940080570422) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 1103464381473275916) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211583) (lf 6789194527430081380360) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1400971) (lf 3219847) (lf 909809593067159572) (lf 1400971)) (node (lf 130304007577765) (lf 1116978477951549468) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 963875881829974080) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 1103483074781839396) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812127763) (lf 963870384875814966) (lf 7969732112650693017622) (lf 1812127763)) (node (lf 1387139475112869908) (lf 1116987274044571692) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 1117009263874408532) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 1130507972423172152) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 981902375839809622) (lf 7231979450987862016036) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 7822257256844736544822) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101272277) (lf 125352782200932) (lf 15101272277) (lf 15101272277)) (node (lf 3195163) (lf 855758700151996424) (lf 3195163) (lf 3195163))) (node (node (lf 125905692565637) (lf 6715425576528734748700) (lf 7969930289725995352120) (lf 125905692565637)) (node (lf 125907840311491) (lf 7527136375461634375738) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179345) (lf 1130514566540247052) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162443) (lf 7969885227341442498568) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 8781623031379431981064) (lf 548869)) (node (lf 1026919682161262724) (lf 8412526031313100505116) (lf 8781650079365475319864) (lf 1026919682161262724)) (node (lf 15369674949) (lf 8412580091001303466042) (lf 15369674949) (lf 15369674949)) (node (lf 15101272273) (lf 134700240912404) (lf 15101272273) (lf 15101272273))) (node (node (lf 80999653353768227677749252) (lf 819740903148535836) (lf 747682203089190932) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 7822230229749414133804) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082829) (lf 1008911877164236864) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307430383788) (lf 1103490771363348516) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 7010510428015306260502) (lf 14161207443)) (node (lf 1098979476296319140) (lf 7896026217641687826484) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8043744303020015894674) (lf 8486484176279750525014) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 1103496270263746616) (lf 16577650871) (lf 16577650871))) (node (node (lf 156132597465100) (lf 117655261069319) (lf 8191291207615796346916) (lf 156132597465100)) (node (lf 1126004372998013082) (lf 8486340043499488362550) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1794139) (lf 1117019159479058534) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 972852292208459784) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3359067) (lf 6051207673089068548108) (lf 1597575)) (node (lf 2617548809) (lf 7527109337371195686940) (lf 2617548809) (lf 2617548809)) (node (lf 8486466157489704943750) (lf 9150539925943575281722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603336999258325028) (lf 134704670638100) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385041) (lf 810742500255236140) (lf 891803990382395412) (lf 385041)) (node (lf 12819243183) (lf 7084387488397454164012) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 954875278705459276) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1103486373450989606) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 819742003734659206) (lf 954865384912748602) (lf 8191183113528157863958) (lf 819742003734659206)) (node (lf 105015777091751) (lf 8486367063997741006900) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 1035945569153761366) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735103) (lf 1130534361105285182) (lf 8523735103) (lf 8523735103))) (node (node (lf 10671579287) (lf 123154362925152) (lf 7231979452087373643814) (lf 10671579287)) (node (lf 96114251527134608588390430) (lf 8486421108292781178934) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9224371956382669815962) (lf 1130493675550572552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260715) (lf 8781325793804024987656) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 8191093036038052151308) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 8486457122796149047324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777873) (lf 1008908578629353530) (lf 1777873) (lf 1777873)) (node (lf 16040911075) (lf 1103490770423824406) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302663) (lf 918833289358835764) (lf 936849882931986452) (lf 1302663)) (node (lf 4362477585) (lf 8412670155297269645356) (lf 4362477585) (lf 4362477585)) (node (lf 14966972619) (lf 112157703094348) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1130504672948715562) (lf 2007251) (lf 2007251))) (node (node (lf 1261056277933637652) (lf 105562176880704) (lf 7969732114849716273178) (lf 1261056277933637652)) (node (lf 1515577) (lf 9150539922645040398388) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 1035947768177016922) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 1130517869235929162) (lf 3227907) (lf 3227907))) (node (node (lf 123158188507280) (lf 1117019160754192486) (lf 7010591507102250238000) (lf 123158188507280)) (node (lf 106115691389105) (lf 963870383332311094) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701911) (lf 1130514566271811592) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 7969732104954111623176) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3482023) (lf 7674701295563557027852) (lf 1122313)) (node (lf 1351106279510458404) (lf 1008892086894460956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416455883) (lf 1116994970625966138) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711999717) (lf 1130512368456482842) (lf 16711999717) (lf 16711999717))) (node (node (lf 11879456909) (lf 98965375549492) (lf 1071975465952673812) (lf 11879456909)) (node (lf 12148170915) (lf 8486529189186280128556) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 1008922872280514644) (lf 14027432081) (lf 14027432081)) (node (lf 2007221) (lf 1130512369932877872) (lf 2007221) (lf 2007221))) (node (node (lf 120407194837147) (lf 1008922873824018516) (lf 7453250307880231714852) (lf 120407194837147)) (node (lf 136902151184567) (lf 1026919679543509044) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901719) (lf 1117015860944126048) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 6272523563778688778248) (lf 3293455) (lf 3293455))) (node (node (lf 8338730055520019054755) (lf 8456634379) (lf 7969849224932702535736) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 9150611981338590085174) (lf 15235342531) (lf 15235342531)) (node (lf 8265145767599913156766) (lf 1103473177566429196) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3350935) (lf 7305739390291907379208) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 747674506507747340) (lf 286739)) (node (lf 6912532515) (lf 9150395794262824747036) (lf 7969930293024530235454) (lf 6912532515)) (node (lf 125907840311429) (lf 864793391492759610) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 137999715434516) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293082253) (lf 954848892238331932) (lf 792723697592205332) (lf 95118293082253)) (node (lf 3288719403) (lf 810742499382820908) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 1026926276613275712) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574823) (lf 1103496268921569316) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3557007381) (lf 1035927978913873974) (lf 8191102048734865047574) (lf 3557007381)) (node (lf 1499191) (lf 819754095744565300) (lf 1499191) (lf 1499191)) (node (lf 1531272257522515988) (lf 981902374967394390) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130745) (lf 1130525564609478712) (lf 16712130745) (lf 16712130745))) (node (node (lf 120956816408716) (lf 117656200593419) (lf 8781415882289246978086) (lf 120956816408716)) (node (lf 35738356244535) (lf 837769594705231926) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275482) (lf 8456634474) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 6051207670890045292552) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3490139) (lf 6789077436038792790028) (lf 1335443)) (node (lf 3825606693) (lf 9150422815860589019164) (lf 3825606693) (lf 3825606693)) (node (lf 13356277897) (lf 963872581952913466) (lf 13356277897) (lf 13356277897)) (node (lf 15906676933) (lf 1103472078725873686) (lf 15906676933) (lf 15906676933))) (node (node (lf 647179) (lf 981879286095626284) (lf 999890383049900052) (lf 647179)) (node (lf 16040452267) (lf 837764095804915756) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 9150548943038434689100) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 1103490771497566246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551422750854) (lf 981886982677020730) (lf 7674701301061115166742) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 864790092957876276) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427317907527) (lf 117656200757334) (lf 65427317907527) (lf 65427317907527)) (node (lf 1040497) (lf 1130514570298343492) (lf 1040497) (lf 1040497))) (node (node (lf 14966579351) (lf 123154363039840) (lf 8191210143922015158310) (lf 14966579351)) (node (lf 106115691405471) (lf 8043735279319965663286) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853149) (lf 1130496974085505032) (lf 14832853149) (lf 14832853149)) (node (lf 3440941) (lf 6789095448238279049224) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 7010528436916257636364) (lf 11074117765)) (node (lf 102815948431523) (lf 954848891365916700) (lf 102815948431523) (lf 102815948431523)) (node (lf 972891882010476680) (lf 1026922977138868282) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16040911047) (lf 1130517865746268182) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695903) (lf 963869285632622644) (lf 972881979022753812) (lf 1695903)) (node (lf 106114751766673) (lf 8412679162496524402732) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 1117004866230616140) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 1130514568553513002) (lf 2023635) (lf 2023635))) (node (node (lf 32437673631771) (lf 981896878281670732) (lf 7010555466210603302938) (lf 32437673631771)) (node (lf 4362543159) (lf 8412679166894570913844) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 119855224012890) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 1130522267685158992) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 7517061131) (lf 7969822198936891752496) (lf 2885984291)) (node (lf 106115624272048) (lf 981884781439172662) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825364451359) (lf 1130522262853320712) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359035) (lf 7010510420318724866056) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3473779) (lf 738672804676943892) (lf 1138699)) (node (lf 97318390292645) (lf 1035913683316555804) (lf 97318390292645) (lf 97318390292645)) (node (lf 927853687049044106) (lf 8412670166292385923136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16644882660) (lf 1130525562596212762) (lf 16644882660) (lf 16644882660))) (node (node (lf 14026940553) (lf 837769590141796359) (lf 8191048005539336503318) (lf 14026940553)) (node (lf 12282388627) (lf 1035922479409578028) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 9150611997831264501844) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 1130517867491098672) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 116557293158484) (lf 7010555471708161441828) (lf 120409073868947)) (node (lf 136351858475188) (lf 1116991671688314932) (lf 136351858475188) (lf 136351858475188)) (node (lf 8120967257) (lf 1117015861346893920) (lf 8120967257) (lf 8120967257)) (node (lf 3277079) (lf 675614712372822024) (lf 3277079) (lf 3277079))) (node (node (lf 6778429477) (lf 136347898544139) (lf 7674728341350577111096) (lf 6778429477)) (node (lf 1613893) (lf 1035927978309894198) (lf 1613893) (lf 1613893)) (node (lf 1004422578034032798) (lf 1130500272888872972) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227973) (lf 8191183105831576469512) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 855760899175251980) (lf 1106053)) (node (lf 127005875298467) (lf 7822239228152575868956) (lf 8191264204709729747014) (lf 127005875298467)) (node (lf 56630687883331) (lf 918836585679126586) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789603) (lf 134701985955860) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552835717) (lf 1008892084880637963) (lf 891802890870751252) (lf 112711552835717)) (node (lf 3154468903) (lf 7822239236948668891180) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 105560633327680) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 1103512761596231716) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 100064618741814) (lf 6789194535126662774806) (lf 46732801187861)) (node (lf 34638307680295) (lf 7822257255745224917044) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 1008923971792142422) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056379) (lf 1130511271360757822) (lf 2056379) (lf 2056379))) (node (node (lf 6375596059) (lf 119854284357643) (lf 7010591501604692099110) (lf 6375596059)) (node (lf 34638576148527) (lf 8043645207327418089526) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 1130480481410842632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 6789077433839769534472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3318163) (lf 6272586616372495335436) (lf 1089541)) (node (lf 1333096279248781348) (lf 8486421093999130017820) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1777863) (lf 8265123232001670463546) (lf 1777863) (lf 1777863)) (node (lf 9003074083391570215076) (lf 1130496975025029142) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187979) (lf 94567328989228) (lf 828759092217905172) (lf 1187979)) (node (lf 8781505959783715651750) (lf 8043645201829859950636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989319) (lf 1008918474234003532) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 1130517866820010022) (lf 974899) (lf 974899))) (node (node (lf 3825393673) (lf 102263641948218) (lf 7674728322658879438870) (lf 3825393673)) (node (lf 135802505322647) (lf 918833288486420532) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 8412724223781565628506) (lf 119311441748167) (lf 119311441748167)) (node (lf 991329) (lf 1103512763743715396) (lf 991329) (lf 991329))) (node (node (lf 15101075615) (lf 125351842578443) (lf 7969930279830390702118) (lf 15101075615)) (node (lf 864796144299327662) (lf 954863184077553718) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832804045) (lf 1130504670667014152) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 6125057697579801018376) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3457387) (lf 7010555458514021908492) (lf 73735)) (node (lf 837765199746654346) (lf 8486466129995403804700) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979623499) (lf 1035930176393625658) (lf 58829979623499) (lf 58829979623499)) (node (lf 15503777959) (lf 1130534358420930582) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957193) (lf 1008905281906409524) (lf 1071964470836232212) (lf 1140957193)) (node (lf 105564995960976) (lf 8486484153190006341676) (lf 105564995960976) (lf 105564995960976)) (node (lf 12396644407632502292496) (lf 963886876006727764) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056371) (lf 1130534359763107882) (lf 2056371) (lf 2056371))) (node (node (lf 50031738740763) (lf 112159515082828) (lf 8191210137324945391642) (lf 50031738740763)) (node (lf 4362543157) (lf 8265123228703135580212) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 8486529217773582450784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195149) (lf 1130525566756962392) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 9060728938) (lf 8191210149419573297200) (lf 11476967587)) (node (lf 5033746499) (lf 8486511180285328752694) (lf 5033746499) (lf 5033746499)) (node (lf 105785658223678075989245982) (lf 1130534357481406472) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506491) (lf 6494019600652427411464) (lf 3506491) (lf 3506491)))) (node (node (node (lf 614411) (lf 3408249) (lf 828744798566531092) (lf 614411)) (node (lf 130303739125925) (lf 85770363551772) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 8043744292016778559552) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098570) (lf 1130496975964553252) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1204243) (lf 954863185621057590) (lf 6789140491931134230550) (lf 1204243)) (node (lf 1482805) (lf 94566456573996) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 116555749605460) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 1103512762401538096) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618171440365453450) (lf 116557293273172) (lf 7305739405685070168100) (lf 8043618171440365453450)) (node (lf 34638576115739) (lf 1116991672091082804) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272279) (lf 125351842627684) (lf 15101272279) (lf 15101272279)) (node (lf 3490073) (lf 765686706262409224) (lf 3490073) (lf 3490073))) (node (node (lf 125906229436579) (lf 7527046286976412385308) (lf 8781541992974418231352) (lf 125906229436579)) (node (lf 13758931139) (lf 1116992771199991862) (lf 13758931139) (lf 13758931139)) (node (lf 6510338129) (lf 1130507969470382092) (lf 6510338129) (lf 6510338129)) (node (lf 3260743) (lf 8781505937789120135176) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 936825693675880460) (lf 1597573)) (node (lf 1035927981531652230) (lf 819740901605031964) (lf 8781587036667273412678) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 8043735281518988918842) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 138001460477972) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 85769423388683) (lf 1071946878649925652) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 819749697295401004) (lf 7449468967) (lf 7449468967)) (node (lf 8707800064226900869260) (lf 105561572900928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040902862) (lf 1103478676869480486) (lf 16040902862) (lf 16040902862))) (node (node (lf 5838921751) (lf 100064014286859) (lf 7231952421693516349462) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 837768494254080052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854716100) (lf 1026938369899003990) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2007261) (lf 1103496270666399806) (lf 2007261) (lf 2007261))) (node (node (lf 1302683) (lf 119855828156506) (lf 7674674288259443916838) (lf 1302683)) (node (lf 69823216672799) (lf 864791191127326774) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956933029675210) (lf 1130485978969063432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457321) (lf 7453160220494521352200) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 8781343810401557757964) (lf 4630585349)) (node (lf 58827831877675) (lf 7896161312436369653788) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027366537) (lf 981886980865081402) (lf 14027366537) (lf 14027366537)) (node (lf 61029808136231) (lf 1130504671606538262) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 94566456066059) (lf 999895880608120852) (lf 1695889)) (node (lf 4362477613) (lf 864785693971841068) (lf 4362477613) (lf 4362477613)) (node (lf 14027448519) (lf 1026932872743518284) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 1130525563401519142) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5972860937) (lf 102263910432826) (lf 8781623039076013375510) (lf 5972860937)) (node (lf 9076653869361651925142) (lf 8412670159695316156468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 9150593986731289870426) (lf 135804250415303) (lf 135804250415303)) (node (lf 794689) (lf 1130517868967493702) (lf 794689) (lf 794689))) (node (node (lf 15101075601) (lf 126452897759334) (lf 7674638261661448142890) (lf 15101075601)) (node (lf 860289795624386718) (lf 8265105215404137693238) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 7010501413119470108680) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3244399) (lf 7453313345080875483148) (lf 1122439)) (node (lf 26941055131685) (lf 981870488190664732) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1116994970223198266) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 1130500273828397082) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 1035926879670681652) (lf 1071967769371164692) (lf 5435957257)) (node (lf 3959857203) (lf 1008900881645305900) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 981901275455766612) (lf 14027448525) (lf 14027448525)) (node (lf 9224480056518695862450) (lf 1130507971886301232) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897477251082) (lf 963886874261880843) (lf 7010510435711887654948) (lf 85232590957989897477251082)) (node (lf 532537) (lf 9150593965840568942644) (lf 532537) (lf 532537)) (node (lf 66526426882133) (lf 1035951066711900256) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 630578715964833800) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 136347495825419) (lf 7231979461982978293816) (lf 12013854883)) (node (lf 14161584323) (lf 1008906380545622070) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162911) (lf 1130485979237498892) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 7010555456314998652936) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1663115) (lf 3416479) (lf 936831191234035732) (lf 1663115)) (node (lf 130304007577741) (lf 6715425585324827770924) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 981890278997311552) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164155175485482) (lf 1130504672546062372) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3422773267) (lf 963870381587218443) (lf 8191093041535610290198) (lf 3422773267)) (node (lf 11363446580124630417428) (lf 6863008549512073887796) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698602707) (lf 116556689178708) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 1103489673193881656) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279038238836817932) (lf 1008923970718318603) (lf 7969849213937586257956) (lf 1279038238836817932)) (node (lf 1414162721943142426) (lf 7896044233139708969014) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930389) (lf 1117018060370149476) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 882780298318872584) (lf 3244315) (lf 3244315))) (node (node (lf 125906229436549) (lf 7527082315773431414812) (lf 8191291218610912624696) (lf 125906229436549)) (node (lf 125908377182403) (lf 7822284280641524072506) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321433) (lf 1130517865075179532) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 8781541966586139164680) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 675616911396077580) (lf 155659)) (node (lf 1026919682631049348) (lf 8486313007608072929308) (lf 7969885257028256448574) (lf 1026919682631049348)) (node (lf 14295801989) (lf 8486367067296275890234) (lf 14295801989) (lf 14295801989)) (node (lf 1013431976714764496) (lf 137998775795732) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000833945388945089052676) (lf 819740897712504843) (lf 792718200033984532) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 7896017206044386557996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793849541) (lf 1008911878103760960) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 1130512369127571492) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 7453232285785140805654) (lf 12013756563)) (node (lf 134152768102578) (lf 8264961099116549947444) (lf 134152768102578) (lf 134152768102578)) (node (lf 1744981) (lf 981902373625217110) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1130517868027969592) (lf 2039929) (lf 2039929))) (node (node (lf 10537361549) (lf 117656804786262) (lf 8191327236412815376420) (lf 10537361549)) (node (lf 1126002723126591642) (lf 837769593363054646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909905947) (lf 126452293828710) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 999873890375335944) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3391835) (lf 6124994649384040972300) (lf 1204363)) (node (lf 3825606695) (lf 8486340029205837201436) (lf 3825606695) (lf 3825606695)) (node (lf 14027382981) (lf 954865384040333370) (lf 14027382981) (lf 14027382981)) (node (lf 195719848296484) (lf 138003608223764) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 647185) (lf 837764092583575559) (lf 909818389160312852) (lf 647185)) (node (lf 16040468655) (lf 7527109346167288709164) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 1130507971215212582) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 963857191810515078) (lf 963872584167505978) (lf 8781478923887937257494) (lf 963857191810515078)) (node (lf 105015777091735) (lf 864790091615698996) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 1035945569556414550) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523604031) (lf 1103490773510832196) (lf 8523604031) (lf 8523604031))) (node (node (lf 12819095707) (lf 123152819290123) (lf 7305766428382346068006) (lf 12819095707)) (node (lf 96114251522628260181950494) (lf 918834387058524214) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305051) (lf 1103473177297993736) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 6051225685288554807304) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 6789149493632830849036) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 954848890023739420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564335753) (lf 1008908579568877626) (lf 14564335753) (lf 14564335753)) (node (lf 15504007367) (lf 1130512368188047382) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433735) (lf 954862086377865268) (lf 972878680487821332) (lf 1433735)) (node (lf 7583834161) (lf 8486457131592242069548) (lf 7583834161) (lf 7583834161)) (node (lf 16040714443) (lf 112158642618444) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1130507971483648042) (lf 2007219) (lf 2007219))) (node (node (lf 10330573028832359645192) (lf 105560632983563) (lf 6789149501329412243482) (lf 10330573028832359645192)) (node (lf 3825655861) (lf 954862085505450036) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 1035947768579670106) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 1130522267282505802) (lf 3252619) (lf 3252619))) (node (node (lf 123158188490896) (lf 126452897923174) (lf 7305739412282139934768) (lf 123158188490896)) (node (lf 12953575609) (lf 9150548930943806783542) (lf 12953575609) (lf 12953575609)) (node (lf 53332690001951) (lf 1103496267042521096) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359031) (lf 8781388844198808289288) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73733) (lf 3359091) (lf 7674737324360576057356) (lf 73733)) (node (lf 1351106279510458380) (lf 8486529180390187106332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410282221763) (lf 8486421113790339317824) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892581) (lf 1130514567479771162) (lf 1892581) (lf 1892581))) (node (node (lf 14026940557) (lf 1116991672963498036) (lf 6051225692985136201750) (lf 14026940557)) (node (lf 12148170899) (lf 1026915280557473836) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 9150593983432754987092) (lf 15101206673) (lf 15101206673)) (node (lf 8523817079) (lf 1103492971191943216) (lf 8523817079) (lf 8523817079))) (node (node (lf 102814874558611) (lf 1008922874092453972) (lf 7969759141945038684196) (lf 102814874558611)) (node (lf 136902151184565) (lf 1035926877858742324) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526963769429) (lf 123153758896224) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 6493884492663606050824) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 9329164400) (lf 8191210153817619808312) (lf 1351717)) (node (lf 14161633475) (lf 1026920779055136822) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973726) (lf 1130494775330652172) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3547567) (lf 7453313342881852227592) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 765688905285664780) (lf 548883)) (node (lf 3691372583) (lf 810733703289798684) (lf 8191327250706466537534) (lf 3691372583)) (node (lf 125908377182341) (lf 8043699252721969889338) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 134701314785300) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479126669) (lf 963856087935844363) (lf 828752495148040212) (lf 112710479126669)) (node (lf 3288719399) (lf 6863008545114027376684) (lf 3288719399) (lf 3288719399)) (node (lf 130305886871693) (lf 1035933474525855808) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 1130517866685792292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704491029) (lf 100064618692662) (lf 8781397859094644441110) (lf 5704491029)) (node (lf 34638441930791) (lf 819754096684089396) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531270608053633044) (lf 8412724221582542372950) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16711884985) (lf 1103512762938409016) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302559) (lf 117657073336406) (lf 6789194543922755797030) (lf 1302559)) (node (lf 69823350956091) (lf 7527136373262611120182) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224209946) (lf 136347898544234) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 6124994647185017716744) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3539291) (lf 7969669056758351577100) (lf 1597587)) (node (lf 3288637449) (lf 837755301054070812) (lf 3288637449) (lf 3288637449)) (node (lf 14564335815) (lf 963872582355566650) (lf 14564335815) (lf 14564335815)) (node (lf 15906676901) (lf 1130493676490096662) (lf 15906676901) (lf 15906676901))) (node (node (lf 385031) (lf 1008900883859898412) (lf 1071947978161569812) (lf 385031)) (node (lf 12819226791) (lf 837764096207568940) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 8486484170782192386124) (lf 5302214727) (lf 5302214727)) (node (lf 7583965233) (lf 1130512369261789222) (lf 7583965233) (lf 7583965233))) (node (node (lf 1543675913) (lf 1008908580441292858) (lf 7969849206241004863510) (lf 1543675913)) (node (lf 105015642841239) (lf 7896125296833490157620) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 1117010363386036310) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040481) (lf 1103496271069052996) (lf 1040481) (lf 1040481))) (node (node (lf 14966841503) (lf 123153758814219) (lf 8781505954281794551846) (lf 14966841503)) (node (lf 105015911309487) (lf 8412670160794827784246) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305045) (lf 1103478674856214536) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 7305604282303086018568) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 7453250294686092181516) (lf 13221601413)) (node (lf 102816082649251) (lf 8043744272225569259548) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 9150611983537613340730) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1103500666028621846) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695919) (lf 981883680853491723) (lf 1071961172301299732) (lf 1695919)) (node (lf 864788446912544912) (lf 8486466138791496826924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8781650092566125297862) (lf 8043744303011894837332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 1130517867088445482) (lf 2023603) (lf 2023603))) (node (node (lf 32437539397651) (lf 1026932871938015243) (lf 8781442897289941483546) (lf 32437539397651)) (node (lf 466999) (lf 8486466143189543338036) (lf 466999) (lf 466999)) (node (lf 8191327264458147414166) (lf 1117012562409291866) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 1130525566220091472) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 9329049706) (lf 8781478938181588418608) (lf 2886000675)) (node (lf 1597507) (lf 981884781841825846) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 1103503963624030216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 7305658325498614562824) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106507) (lf 3506547) (lf 747680004065902612) (lf 106507)) (node (lf 97318390292621) (lf 1035913683719208988) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982156300426) (lf 954868681635692608) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030076801099) (lf 1130534358689366042) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1450129) (lf 837769595577647158) (lf 6125057705276382412822) (lf 1450129)) (node (lf 12550824099) (lf 1035922479812231212) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1026937271729553492) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 1103500667773452336) (lf 8523800679) (lf 8523800679))) (node (node (lf 6862900449933387776138) (lf 116555749425163) (lf 7305703376888051138596) (lf 6862900449933387776138)) (node (lf 136352328261814) (lf 98964503085108) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622509781) (lf 1035953265735155812) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293463) (lf 693629111150739464) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 136348771008632) (lf 8191237175415384080440) (lf 55528894341157)) (node (lf 55531042086981) (lf 100063075188790) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 1103483073171226636) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 8781478916191355863048) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 882782497342128140) (lf 1138821)) (node (lf 819750800901554310) (lf 7896026204447548293148) (lf 8781560015069509140550) (lf 819750800901554310)) (node (lf 12027664488512300269574) (lf 918836586081779770) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007363) (lf 138000520839188) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552966797) (lf 1008892087766876188) (lf 936838887815544852) (lf 112711552966797)) (node (lf 4228243499) (lf 7896026213243641315372) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 1116998268758081600) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332567638062) (lf 1130534359360454692) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 100064887177270) (lf 7674638250666331865110) (lf 1237015)) (node (lf 34638307581975) (lf 8043618184630142189620) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854716114) (lf 9150593984532266614870) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2056429) (lf 1103490773108179006) (lf 2056429) (lf 2056429))) (node (node (lf 4228112407) (lf 119856096477274) (lf 7231952430489609371686) (lf 4228112407)) (node (lf 69823216705591) (lf 8265006136212335362102) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 134699301371912) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 7010438362724686807048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3342687) (lf 7305604284502109274124) (lf 872488965)) (node (lf 1333096278577676296) (lf 918820093407363100) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 14564253833) (lf 8412697184591615311930) (lf 14564253833) (lf 14564253833)) (node (lf 1892455) (lf 1103478675795738646) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 94565516541963) (lf 909823886718533652) (lf 1187975)) (node (lf 1450033) (lf 8412580083304722071596) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1008918475173527628) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1103500667102363686) (lf 811091) (lf 811091))) (node (node (lf 5972877321) (lf 102263910383674) (lf 7969903249436533407766) (lf 5972877321)) (node (lf 135801968320663) (lf 7896161325630509187124) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 8486511200076538052698) (lf 119311441748119) (lf 119311441748119)) (node (lf 991297) (lf 1130534361507938372) (lf 991297) (lf 991297))) (node (node (lf 12953297041) (lf 125353654616164) (lf 8781623047872106397734) (lf 12953297041)) (node (lf 864796144299327646) (lf 9150539923744552026166) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832803997) (lf 1103486371437723656) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 6272631650169745866760) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3506539) (lf 7969786150348663422988) (lf 188423)) (node (lf 837764100167843978) (lf 963856089681149980) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 58829174300739) (lf 9150620990736868098106) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407143526599) (lf 1130493676758532122) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 1026919677798285323) (lf 999907975236206612) (lf 3288473613)) (node (lf 105564995944592) (lf 981879283881033772) (lf 105564995944592) (lf 105564995944592)) (node (lf 12396716465226540220432) (lf 9150548947436481200212) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859795) (lf 1103483075587145776) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 1117004867103031372) (lf 6272640672762163413028) (lf 50031738707987)) (node (lf 466997) (lf 981883683269722164) (lf 466997) (lf 466997)) (node (lf 9076798001593970114710) (lf 1026943867859796064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 1103512765085892696) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 8456585227) (lf 8781541988576371720240) (lf 12013838499)) (node (lf 6644359235) (lf 1008906379203444790) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195735) (lf 134699569807372) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 7969759126551875895304) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155211) (lf 3449251) (lf 855766396733407252) (lf 1155211)) (node (lf 130303739125901) (lf 1116978477548830748) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 8412679173491640680512) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098538) (lf 1103478676735262756) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1543675923) (lf 954863182198259723) (lf 7010501420816051503126) (lf 1543675923)) (node (lf 31339638464533) (lf 1116987273641852972) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698586323) (lf 1117009263874359380) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 1130534360165761072) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 116556688949259) (lf 7969822192339821985828) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 7084387493895012302902) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 125352782151780) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522841) (lf 792708304429285384) (lf 3522841) (lf 3522841))) (node (node (lf 99517413499013) (lf 7822194192156302082076) (lf 7674755362948341383224) (lf 99517413499013)) (node (lf 14295802051) (lf 100064014762038) (lf 14295802051) (lf 14295802051)) (node (lf 123710025212113) (lf 1103490769752735756) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293511) (lf 7969876220142187741192) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 972854491231715340) (lf 1138823)) (node (lf 8486322024707295297670) (lf 9150404801462079504412) (lf 8781650087062056714310) (lf 8486322024707295297670)) (node (lf 14430036163) (lf 8412670162993851039802) (lf 14430036163) (lf 14430036163)) (node (lf 195719848542276) (lf 138001997414420) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7527046286980976582794) (lf 1116978478823964700) (lf 792724797103849492) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 819749697698054188) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132620) (lf 1116998269160849472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040902830) (lf 1130500274633703462) (lf 16040902830) (lf 16040902830))) (node (node (lf 84023517546408279781031942) (lf 100064887291958) (lf 7453313350578433622038) (lf 84023517546408279781031942)) (node (lf 93696104703966975552176150) (lf 837768495193604148) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 1026938370301657174) (lf 1761367) (lf 1761367)) (node (lf 1941725) (lf 1130517868430622782) (lf 1941725) (lf 1941725))) (node (node (lf 1302679) (lf 119856096591962) (lf 7969822193439333613606) (lf 1302679)) (node (lf 96111964126363120197550110) (lf 864791191529979958) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956933029675162) (lf 1103466580228128776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522857) (lf 7674521149379438624776) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 7010501415318493364236) (lf 1409392645)) (node (lf 32438747488291) (lf 8043735265026314502172) (lf 32438747488291) (lf 32438747488291)) (node (lf 1777861) (lf 981886981804605498) (lf 1777861) (lf 1777861)) (node (lf 13208400242012121219142) (lf 1130507970141470742) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302667) (lf 819754097288069172) (lf 855785088431357972) (lf 1302667)) (node (lf 3288702993) (lf 864785694911365164) (lf 3288702993) (lf 3288702993)) (node (lf 14966989007) (lf 1026932873683042380) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 1130534359494672422) (lf 2023669) (lf 2023669))) (node (node (lf 5973155861) (lf 1116994971498381370) (lf 6125057707475405668378) (lf 5973155861)) (node (lf 9076626847213796245654) (lf 8486457135990288580660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1008926171754922074) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 1130525565549002822) (lf 3187075) (lf 3187075))) (node (node (lf 105563720745104) (lf 126452897808486) (lf 7969786166841337839658) (lf 105563720745104)) (node (lf 1581121) (lf 8412679167994082541622) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 1103490769484300296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 7305649318299359805448) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3285391) (lf 7674674273965792755724) (lf 1237127)) (node (lf 26941055131661) (lf 981870489130188828) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 102263037968442) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 1130504671874973722) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436219409) (lf 98965375500340) (lf 972891874627551252) (lf 5436219409)) (node (lf 3959873587) (lf 1008900882047959084) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 8412724220483030745172) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040053) (lf 1103489672657010736) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897410068490) (lf 963886877818667092) (lf 7305658340891777351716) (lf 85232590957989897410068490)) (node (lf 991289) (lf 1008905281033994292) (lf 991289) (lf 991289)) (node (lf 5973401685) (lf 1035951067114553440) (lf 5973401685) (lf 5973401685)) (node (lf 3211535) (lf 5534653800828964536328) (lf 3211535) (lf 3211535))) (node (node (lf 15235080355) (lf 136348770959472) (lf 7305766438277950718008) (lf 15235080355)) (node (lf 15235326147) (lf 8486529194683838267446) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 1130488178260787212) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277119) (lf 7305703361494888349704) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155085) (lf 3383707) (lf 972859988789870612) (lf 1155085)) (node (lf 130303739076749) (lf 6862999537914772619308) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104460) (lf 981890279399964736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676941) (lf 1103486373316771876) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570256915) (lf 963870385144250422) (lf 8781388851895389683734) (lf 5570256915)) (node (lf 1387137825643986964) (lf 7084369478396991160372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 1117009264277127252) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 1103490772705525816) (lf 16712130743) (lf 16712130743))) (node (node (lf 156132597514260) (lf 1026938371845161046) (lf 8191237164420267802660) (lf 156132597514260)) (node (lf 105015911211163) (lf 8043618185729653817398) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 126451354255462) (lf 16711885013) (lf 16711885013)) (node (lf 3277083) (lf 891787497707831304) (lf 3277083) (lf 3277083))) (node (node (lf 810742502000967812) (lf 7822230220953321111580) (lf 8781587028970692018232) (lf 810742502000967812)) (node (lf 14295867589) (lf 7896071256936496496698) (lf 14295867589) (lf 14295867589)) (node (lf 15101321425) (lf 1130525561656688652) (lf 15101321425) (lf 15101321425)) (node (lf 3244363) (lf 7969903241739952013320) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286731) (lf 3490125) (lf 693631310173995020) (lf 286731)) (node (lf 1368103) (lf 810733701947621404) (lf 8191246185913173721150) (lf 1368103)) (node (lf 15369543813) (lf 864793390150582330) (lf 15369543813) (lf 15369543813)) (node (lf 1859683) (lf 137999044263956) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 819740903416971292) (lf 747687700647411732) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 810742498443296812) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871749) (lf 8486529200181396406336) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929895) (lf 1103492970386636836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161240211) (lf 1008906381418037302) (lf 7674593214670058078230) (lf 14161240211)) (node (lf 134152566751396) (lf 8412535051706494795828) (lf 134152566751396) (lf 134152566751396)) (node (lf 48933972254741) (lf 981902374027870294) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264353848) (lf 1103500668310323256) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14832345243) (lf 117655261069323) (lf 8781623046772594769956) (lf 14832345243)) (node (lf 9224227823600260169882) (lf 837769593765707830) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909840411) (lf 1117019159881777254) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 1071931485487005704) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3440987) (lf 6272568601973985820684) (lf 1335435)) (node (lf 3288653833) (lf 837755299711893532) (lf 3288653833) (lf 3288653833)) (node (lf 14564253893) (lf 8043744288718243676218) (lf 14564253893) (lf 14564253893)) (node (lf 15906676963) (lf 138004682096660) (lf 15906676963) (lf 15906676963))) (node (node (lf 253963) (lf 918828887084204043) (lf 936839987327189012) (lf 253963)) (node (lf 11745452199) (lf 8043618180232095678508) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 8412679180088710447180) (lf 5436465223) (lf 5436465223)) (node (lf 7584211025) (lf 1103489671985922086) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870385950048390) (lf 981886982408585274) (lf 7305766419586253045782) (lf 963870385950048390)) (node (lf 101717107859607) (lf 864790092018352180) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1035945570495938646) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 1130512371275055172) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579355) (lf 1117015860944044043) (lf 7453340380972290916390) (lf 14966579355)) (node (lf 106115691405495) (lf 9150503894947532996662) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853205) (lf 1130494775062216712) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 6125012661583527231496) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3408231) (lf 7453232280287582666764) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 954848890426392604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712265) (lf 8486529196882861523002) (lf 1712265) (lf 1712265)) (node (lf 15504007335) (lf 1130514567211335702) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695879) (lf 963869285364187188) (lf 999900278654697492) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 954857686519414828) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972615) (lf 1117004865827897420) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 1130511270018580522) (lf 2056439) (lf 2056439))) (node (node (lf 1261056277933621256) (lf 105562176995392) (lf 7305658335394219212826) (lf 1261056277933621256)) (node (lf 3825655861) (lf 8043744285419708792884) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 1035947769519194202) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 1130525565817438282) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 126452293746699) (lf 7453313364872084783152) (lf 1335331)) (node (lf 12953575601) (lf 963870384271835190) (lf 12953575601) (lf 12953575601)) (node (lf 69825364451415) (lf 1130517864806744072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 6494001586253917896712) (lf 3408183) (lf 3408183)))) (node (node (node (lf 139273) (lf 3391859) (lf 8191264172823892541452) (lf 139273)) (node (lf 1351104630041640972) (lf 9150611967044938924060) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981897982156300482) (lf 918839884616663104) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2040039) (lf 1130517866014703642) (lf 2040039) (lf 2040039))) (node (node (lf 1187977) (lf 98965107228724) (lf 6125012669280108625942) (lf 1187977)) (node (lf 12550856883) (lf 9150611975841031946284) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322190992) (lf 1008922873220038740) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 1130514568956166192) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 1035944471588290644) (lf 8781415881189735350308) (lf 120407060603027)) (node (lf 105565532897460) (lf 1035926878798266420) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288981) (lf 1117015860944175200) (lf 6510288981) (lf 6510288981)) (node (lf 3162391) (lf 7453115184498247565320) (lf 3162391) (lf 3162391))) (node (node (lf 3557138469) (lf 136347898544135) (lf 8781505964177399201848) (lf 3557138469)) (node (lf 15235375299) (lf 1035927976967716918) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708908190) (lf 1130496974353940492) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178821) (lf 7674674271766769500168) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 792710503452540940) (lf 548899)) (node (lf 6912663591) (lf 6863008536317934354460) (lf 8781623061066245931070) (lf 6912663591)) (node (lf 8412670172895966150788) (lf 8412634134196832010298) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 137999849668628) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552868493) (lf 963856091493089308) (lf 855774093314916372) (lf 112711552868493)) (node (lf 4228259887) (lf 7084369473998944649260) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 1035933474928508992) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 1103500666968145956) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3556941829) (lf 100062672109579) (lf 6494019608349008805910) (lf 3556941829)) (node (lf 34638441930775) (lf 7084387492795500675124) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522401300) (lf 8486511197877514797142) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 1130534360702631992) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2080595991) (lf 1008926169741606923) (lf 7305703377987562766374) (lf 2080595991)) (node (lf 69823350956087) (lf 7822284278442500816950) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558295504352788506) (lf 136347898544240) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 6272568599774962565128) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3211615) (lf 6051225687487578062860) (lf 1597603)) (node (lf 3825508361) (lf 8486367050803601473564) (lf 3825508361) (lf 3825508361)) (node (lf 1712327) (lf 9150548933142830039098) (lf 1712327) (lf 1712327)) (node (lf 15369543845) (lf 1103473178237517846) (lf 15369543845) (lf 15369543845))) (node (node (lf 647199) (lf 1026915279751708683) (lf 792726996127137812) (lf 647199)) (node (lf 16040452263) (lf 9150422824656682041388) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 8486511192379956658252) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 1130514568285077542) (lf 974947) (lf 974947))) (node (node (lf 3825393685) (lf 1035930177937129530) (lf 8191210135125922136086) (lf 3825393685)) (node (lf 100617327796375) (lf 8486421107193269551156) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 117656200806486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040449) (lf 1103503967650562116) (lf 1040449) (lf 1040449))) (node (node (lf 12953313437) (lf 1035953267681312868) (lf 7969876236634862157862) (lf 12953313437)) (node (lf 105015911309471) (lf 8486457137089800208438) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 1130500272620437512) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 7453178234893030866952) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 7969759128750899150860) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 8265105201110486532124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033081294923) (lf 1026922978078392378) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 1130522263792844822) (lf 16577781959) (lf 16577781959))) (node (node (lf 7600842271574581133446) (lf 981883684142137396) (lf 909834881834975252) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 9150548925446248644652) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 1130522265135022122) (lf 2056419) (lf 2056419))) (node (node (lf 50029725442067) (lf 112157300195339) (lf 7231952423892539605018) (lf 50029725442067)) (node (lf 8120639543) (lf 9150548929844295155764) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 119855224062042) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1103512764549021776) (lf 3514795) (lf 3514795))) (node (node (lf 6644097059) (lf 136347495776267) (lf 7231979457584931782704) (lf 6644097059)) (node (lf 4765294659) (lf 981884782781349942) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664121374) (lf 1130525561388253192) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440955) (lf 7674593206973476683784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 221195) (lf 3252619) (lf 765694402843820052) (lf 221195)) (node (lf 130304007577771) (lf 1035913684658733084) (lf 130304007577771) (lf 130304007577771)) (node (lf 981896882577490058) (lf 9150539929242110165056) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076604459) (lf 1103473179177041956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1712273) (lf 864791188308672523) (lf 6272631657866327261206) (lf 1712273)) (node (lf 12550824083) (lf 94565517049900) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 1035944470044786772) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 1130522265537675312) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043492070650799079562) (lf 116557561593940) (lf 7969786163542802956324) (lf 8043492070650799079562)) (node (lf 136352328261812) (lf 1116991671688364084) (lf 136352328261812) (lf 136352328261812)) (node (lf 14564384981) (lf 1035953266137808996) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 738665108095533064) (lf 3326231) (lf 3326231))) (node (node (lf 99517413499043) (lf 6641602571436743295004) (lf 8781532985775163473976) (lf 99517413499043)) (node (lf 11953868503918561476612) (lf 1116992771199942710) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018385) (lf 1130504670935449612) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 7674701293364533772296) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 891789696731086860) (lf 1204357)) (node (lf 1035923583015338118) (lf 8412535038512355262492) (lf 7969930297422576746566) (lf 1035923583015338118)) (node (lf 12027736546106338197510) (lf 9150503897146556252218) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 134702522892308) (lf 15504007331) (lf 15504007331))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 972867685371379732) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 8043600165833586163756) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132676) (lf 105561572851776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332299202606) (lf 1103475378334548006) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3691241495) (lf 1116992772475125814) (lf 7969786155846221561878) (lf 3691241495)) (node (lf 65425170161703) (lf 8486340042399976734772) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098997070630109380) (lf 1008923972731666518) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056413) (lf 1130512370872401982) (lf 2056413) (lf 2056413))) (node (node (lf 6375596055) (lf 1117012563684425818) (lf 7305739406784581795878) (lf 6375596055)) (node (lf 69823216705583) (lf 8412580088802280210486) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245001371) (lf 137997836255240) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 7231799291609604079624) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 7453178237092054122508) (lf 1409359877)) (node (lf 1333096279248764936) (lf 9150503880653881835548) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 1630345) (lf 8486484160886587736122) (lf 1630345) (lf 1630345)) (node (lf 61029808365639) (lf 1130500273559961622) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1302673) (lf 94567329038380) (lf 936845484885409812) (lf 1302673)) (node (lf 3288719405) (lf 8486367059599694495788) (lf 3288719405) (lf 3288719405)) (node (lf 7449862223) (lf 8486529206778466173004) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1130522264866586662) (lf 811059) (lf 811059))) (node (node (lf 5973155863) (lf 102262098051079) (lf 7969930271034297679894) (lf 5973155863)) (node (lf 7010591510958326464662) (lf 8043735278220454035508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1008926170412744794) (lf 122610110881991) (lf 122610110881991)) (node (lf 925793) (lf 1130514570432561222) (lf 925793) (lf 925793))) (node (node (lf 15100780689) (lf 1117018061242564708) (lf 7010555475006696325162) (lf 15100780689)) (node (lf 864796144299262110) (lf 954863185017077814) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832738461) (lf 1130507969201946632) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 6493992579054663139336) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3539307) (lf 7010591487311040937996) (lf 319495)) (node (lf 837765199679471754) (lf 9150548916650155622428) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979639883) (lf 1035930177333149754) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 1130494776270176282) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 1026919680415924276) (lf 936859778536783892) (lf 5435957261)) (node (lf 1466419) (lf 981879284283686956) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487312) (lf 963886876946251860) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 1130504673351368752) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 112158642372619) (lf 6494001601647080685604) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 1008905279691817012) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 9150612004428334268512) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 1130534362850115672) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 9329164394) (lf 7969930285327948841008) (lf 15235063971)) (node (lf 13356277955) (lf 1008906379606097974) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 137998104690700) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162431) (lf 8781415865796572561416) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1269899) (lf 3187075) (lf 891795194289242132) (lf 1269899)) (node (lf 97318390243469) (lf 85770363600924) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 963875880890449984) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545428901930) (lf 1130500274499485732) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812111379) (lf 954863185889493046) (lf 7231862349700968775702) (lf 1812111379)) (node (lf 1387139475112869924) (lf 94566456623148) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 116556689129556) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 1103486374658949176) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 981902372551442443) (lf 8781478931584518651940) (lf 1286173)) (node (lf 1414164371814629418) (lf 7527109351664846848054) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711885015) (lf 1117018059967430756) (lf 16711885015) (lf 16711885015)) (node (lf 3162395) (lf 828737101985120264) (lf 3162395) (lf 3162395))) (node (node (lf 125906229502117) (lf 8412490002516081475612) (lf 8191264197013148352568) (lf 125906229502117)) (node (lf 15369543875) (lf 1116992771602710582) (lf 15369543875) (lf 15369543875)) (node (lf 15101321437) (lf 1130512367516958732) (lf 15101321437) (lf 15101321437)) (node (lf 3342663) (lf 7674737322161552801800) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 999876089398591500) (lf 1204359)) (node (lf 3288653861) (lf 819740902544556060) (lf 8191291228506517274698) (lf 3288653861)) (node (lf 14430101703) (lf 954865382698156090) (lf 14430101703) (lf 14430101703)) (node (lf 195719848542244) (lf 138002265882644) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 7527046286980775231620) (lf 85770362912779) (lf 828753594659684372) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 8707854107422429315212) (lf 8412670172889455689804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 1103483074916057126) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 118209782145171) (lf 918836587893719098) (lf 7674674279463350894614) (lf 118209782145171)) (node (lf 101717107957927) (lf 8043645206227906461748) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 9150611998930776129622) (lf 48934106587207) (lf 48934106587207)) (node (lf 137455329968348) (lf 1130522266477199422) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1564831) (lf 1035951068658057312) (lf 8191183122324250886182) (lf 1564831)) (node (lf 96114251527134608856891438) (lf 864791192469504054) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 9224371956933029609626) (lf 1130488177992351752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195179) (lf 7969669054559328321544) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 7453223273088327909388) (lf 2483134469)) (node (lf 58827831894059) (lf 8265096193911231774748) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564237449) (lf 8412724206189379584058) (lf 14564237449) (lf 14564237449)) (node (lf 13208400242012121219110) (lf 1103489670912180246) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433739) (lf 819754097556504628) (lf 882806686598234132) (lf 1433739)) (node (lf 7583703085) (lf 8043699245025388494892) (lf 7583703085) (lf 7583703085)) (node (lf 16040730831) (lf 1035940071998275660) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 1103478677137915946) (lf 2056437) (lf 2056437))) (node (node (lf 5973155849) (lf 102263642112058) (lf 6272631660065350516762) (lf 5973155849)) (node (lf 9076653869361651826838) (lf 954862084163272756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1026940569324912730) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 1103512763877933126) (lf 3195139) (lf 3195139))) (node (node (lf 123155906789520) (lf 126451354222603) (lf 8781442906086034505770) (lf 123155906789520)) (node (lf 35738356228145) (lf 8486466144289054965814) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332690034767) (lf 1130512367248523272) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473717) (lf 7453223270889304653832) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3309935) (lf 8781478918390379118604) (lf 1368199)) (node (lf 24741897609229) (lf 1008892085954936860) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385855918090) (lf 1116994970223247418) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143297191) (lf 1130507970409906202) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940489) (lf 98965107114036) (lf 1071971067906097172) (lf 9731940489)) (node (lf 12282405043) (lf 9150593961442522431532) (lf 12282405043) (lf 12282405043)) (node (lf 15101206735) (lf 8486511196778003169364) (lf 15101206735) (lf 15101206735)) (node (lf 2007269) (lf 1130511270421233712) (lf 2007269) (lf 2007269))) (node (node (lf 87421711769747) (lf 981901273039798283) (lf 7969741127546529169444) (lf 87421711769747)) (node (lf 106115288719541) (lf 1026919678603984948) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769431) (lf 1035951068054077536) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 6051162634893771505672) (lf 3244303) (lf 3244303))) (node (node (lf 12013887651) (lf 8456634375) (lf 7453340390867895566392) (lf 12013887651)) (node (lf 13624729795) (lf 1026920777712959542) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099679) (lf 1103472078054785036) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309887) (lf 7969786148149640167432) (lf 3309887) (lf 3309887)))) (node (node (node (lf 24740152582149) (lf 810733698323546123) (lf 999881586956746772) (lf 24740152582149)) (node (lf 792728653582860428) (lf 7084360466799689891884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495237412451287052) (lf 981890280339488832) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676909) (lf 1130507971080994852) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 981884780365135883) (lf 6494001593950499291158) (lf 10403111059)) (node (lf 1387139475112755220) (lf 7527091336166825705524) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134419) (lf 8265123247394833252438) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1130512370469748792) (lf 16577781975) (lf 16577781975))) (node (node (lf 156132597514252) (lf 1035945571099918422) (lf 8191246171619522560036) (lf 156132597514252)) (node (lf 1126004372998078634) (lf 8264979114614571089974) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711950553) (lf 1117019159479009382) (lf 16711950553) (lf 16711950553)) (node (lf 3293467) (lf 909801896485748744) (lf 3293467) (lf 3293467))) (node (node (lf 1026919682631049378) (lf 7896017197248293535772) (lf 8191327247407931654200) (lf 1026919682631049378)) (node (lf 15369609413) (lf 8043645209526441345082) (lf 15369609413) (lf 15369609413)) (node (lf 15101305049) (lf 1103512759985618956) (lf 15101305049) (lf 15101305049)) (node (lf 3260747) (lf 7969930263337716285448) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p41710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ba400b802b036a0c1403481fd261239ea986c05f261a08c498d8d9f1caa039c0239332a61b1b4c35f92ab25d2005c01581b5060a01a40fe930926194c7698582ad0e26067c1dd833126394c4e03d84b9019d4c2e15692e4a5fb0ab402f930b03a24c4c0cf92fca65721bc3b453238ed221bc3af52fd855a038498581d1009601d497e805f11421c4c1db83bb019e0ef41858331260a4c8c12c9327042e4cc4999933d1c6e4cac76b533d8522128c02f865300d24cbc02a80f92676036411880b11dfe1d6c3af873d0e8a1ecc3b482c7023a1aac2968f05097a3c2a99dc05509461c4436886c71b7e36ac99c84b9097a49446e185551b9e19bc2968d04a6730a449928dc7266f02c435593358ec60b1c3dbc74b0f6d4cce72e8e5b046201a46cf5331a64201a4997818f1cba08c46cf532f9c7608c46cd532d831e064c728532b80d204cc6d753298cde391a993c06f00e23962992c0dd01b2371a991c1d100961b4c35f830503f94c2e0cf930aa643396c0c78e36a63f39640c78e32a63b38dc76b812f1c294c360978e0a8ecf21dc3b3530b855a1c4c1dd8323261a0114985531b9cba08ac72d531980be01a298bc52d02394c56156805f26270c8c10a531190ba1df2987c0691b854c36156805f0e260eec19180e100d24c2e9848e771cf608c46d15309a61236bc1178ed6a61308b41158db2a60f04bc70852ff833e033a97ec713260d228638a871311424bf403a92ff25c20ab49768281260f076412b53038c6a106a980c1eb1a194b8697f8e9525fa4b8475e82231ba6011492952ffa6064bfc6e98e2726023c3c09683251ca54c160c292e8a6074bfc6e9871307660f1478793018272389a97fd2fd0096016c9708068a5fb228497dd2ed25ed4be643c8778a5ef1c543898283050e01e415492aea5c3228438a8713016602dc05c83b70596038414192c3850e4abe0e9825691434b3c76988a125da3bd412e8e0101c24b3c76992ed1dea228412e8e0104b63a5495792c31e1e389c025813925c14916239871124de12242418f411e6a3d4402c84a7079e4bcc7ac84c30bce17ac2f6851d24894bd643b87eca5e7129c02c819301621d6c3af873d0e8a20243f884d30b7a1052978c77925df21e43ae52ed833e1c4c15192eb878e0eda974c7130e224b9e03b8170a5871b4c363805d00be0cf496152afa55e4b96389819f078a0eda971c0df00d14b2e0d292aaa55f1c4c96592cf1da622841518ef504b63a5412e8e01064a394c02592aea5c301a46e947938ed621743c952af9c4e495495752b5833e0eda957c12d1ba54a0638992ca91431c4c0cf92e3255e22841af92c325c20eea450d2e3255e0f0c77a819f256a4a0438981ff1d2a07ac10f88a11d7a4b8419183baa55f4ad49408f0f25ca07fc74a81eb045e08ac4508dd31dea4b8495752e58da61afc18252e181724b82971c19f0e260edc05c80c525c30ab41518ebd1dea089c10f8dd31d2a4b7e0238068a5bb04a4218854aa5b721f443252cf8e2601e496752d9890611b292fc07b24bd4b5e3a58794a5ab0114034484f90f6213a969c32502454b463ca80b10e961d8a964c7130e224b22967c2a904a5081691c8f5883ff07fc00c8204a59b1c4c19292cb878a0eca964c0ff02e94b1e38884b3095e4b167a0926f1e914b0e38980c3018a0eea960d2bd1d294afe02f82ad257b074410a52bb80be0ab40e88216a5731c5436786bf008e012431952b5876a4ad295bc01b005e07f2959c3b525654ad633492b395f24ac63958af4a55f03a416852ad81ce01a2955c7130e224aa603b8174876b1ca43988af687670ed406483b2a54f1b841fe85b30a254a5694a87caa54b076c0ee86daa54705440be47bb90f61eea950c6e305be0c1294fc0cd0bd14a7637e86dd06c61c3a94dc2c515c94a6636e84f30ae214523e2c87d0f894a5e10791b2a52b21f43dc529389da142a948c11b063521a643486ba902b1e1c3b9c87510291d3e3a78772a51f2044411c87d10454a36408881d90fa2072945c10b05f14a26389838107060bb4128528785f24a163c387bd90ea1ef2941c72b15d14a06574872b15c949fe015802d0c3149f637b8561023614ba93dc2a704a149e62758508a4ef07540e98384a4eb0e041c2807903a60aa412852738a8e1504084527180b603a4034455387be154a937c07b09820f7c23843858e260e12936c28f058e0e843d987d790ee1f5a935c0bb019606fa934c7f324cf21743b5464f8c8a193c36d52658182031c018526383aa075c36d526180f6373c92fc4c308e149763408ae4a4b7039c0ce81bca1c3132c06750d58b5e127283fd0e120fe149c86a52598342178a92bc0e7033a06fa92ac0e724a7016c03452518b0648e491d524f8b5e12820e2c71318c507060e280b703814936340871ea4971c4c62e524981da491e1e482d2a48b105426992438fda490643b8808a47f0a94351455380f61304234454d8aa61b2c2a6523d8c021c7a91dcdc30b0e373a2f2c1a1037e17dc38f448180f60f6424045e18bca032c2f05239834217f425e85e68903120425c8468a46f1a0436886c3246b16dc38f523390e620ee43d883aa4631b443618681245f16bc38f522d88a6163a272c4df09ca033a915c10702dd48a627b84f90061489e0ec82a7043948962de84f10b11488e107834b0465) (ReplayFast.packedGroup 6 0xcec9d3c30516114e963998d64a747325c39a8d8ca593068c96453a185ba0e541bc539985624bf625f86a0a4a339643378e64814f0ad492887b311421b3c36380a7044a08c46d3844725fa3aca053c2b524a21ecc45080a71d42089c6d986cf0d8e111c78292fd886e1aac33092fca4a3029c158939927423a8410f82271cf649446d953a1844a08ac1188e711b4e49460239250a73f395c1128e5ca47748ec6cf539985624e3e326869ca71312fc067531785160a3474c48b38996179a055c0551da23b244598197262d029e15a80a7015601aa9c2c4b3095e4e629bfc5c71ca14cde38981a9064a0eea969c0df26ad498615886a0a4a3016c03480bb0d412b5602e81a925a5029e05380ab85624b92053c0ab031a029c02d8ad5255631ee00b92ac95ab063492a93510f430f1407381bc8b970b6c9c740a78156029c0c6828d00ae4b3c388871318f62b545558af3044e4e4c0a985cb1b56367c0e692ab048600ac00b802d01e61e8410092611b2e21bc3178dc30e8636ec1e88043002131ee05588a1259e4b3497280bf019a31ec1138daa98f719bc113818d0e22366c6e1818f08e2367c01692aa81570ad40554aef81624bbc3cf4741a7124dfc6f3473d8bf2154215ec7111d9649bc76440ab80d6228499b92cd05221c4c388819f25ca0f1405c80bf019a0aa41d981bd061605dc05582bd25ee0254982846d0e7a1d0406c93251b56367c928866f058631ea3a0d32727091cf69938e651c8e370c07c80d90e8102ae38880a5015612ac25884b7096a1d2c577873d0ea21d147a192391e8d1d16388846d270e11cc01a8084857b1c4c1e283b306164b9415480cd017e015c1488711057a1134238938b005a4b2c99380b10ebe1d143c882271b561d2c9cdc1cd0c76084215ec2bd044e370a98fc86f0f210af60bb8713078a0ecc18592e5055203340cf92cd00ae0a44039939b260a4c7c33782bd270b089c6cd8d9f01f21d0215ec71101b24c946cf9251057a2b523a0c0570e2202c4991875d044e14743a08d9f0bd61de491d8158a63f38cc4599385263d4e6e039805705224e54058875d0e821e7c9cd8073052207343378227048609746c9539b9c6638440968daaa72b036406a8d92a727087c1138da2a713098412e8e72a66f016c0cf83c501ce06f40349351002e4aaa577c05705221d6c05884b1096a089c3a5c7111b8649bc6df406ba59a1ecc035938911421c44718874b031a063c0cb8e571d764b9403b92ab260a48e406682a9005a4bdc6f28eb31d3211c412e86ab1d5e19bc577406b8e2601ac03780711cae3a640d29336a713034406c8da700b64e523a5c7b31c624e2402a88a1272e0a44389871101621d8c3a5885f27363a640cf92e5078a02e406683b306164c8c28e93930bd63ab40e18ebb24de14947578eb70cde180c75986ab0d2a171c6a4539d8cde3aba9cdc71300f20aa4129825725ee006401081d31ce208b49718da6a72f1c449cb53999d5e49bc7565397895612dc75992391d754c8e02a80b1264604729cac0d901aa369c96a8de4a71303cc07c9388a7271c4428e852d0bd63aea9c8c0dd01614e3e17b929506f14e3643e87caa717036406a932525b2364a9c4d2cb1cad4e1e388807b24de11b46fb84831e754c7e0398711263e3964058875d0ebe1d043a287790ed2056408e85870a3a17ac7685385a59e034406e80d901aa3b346d58de7033e0f14022807501364e0e27081c2a6631c4472e93311e154e062928d04a6ff096c6f05331a6624ba29bec7130da61b1c0cf92e5067a0eea9bdceaf0c763cda9bcc8790ea54dde75992d91bc94dd63888e571cca18ec9378e62a6e714f430253718e22037491c8eb2a6df1ca462d536d9e764ce47a6536b9bee4ce46fe53698c3e4b6e35d92db10711c863908d4aa6cf03949b2c04b012d4d8e3c7936190f21e7a99cc4c726714d7e3448d46a6bb054c629535b816202149acc75b10ee1d429abc075008a025a9aac71318ae1a2462853538e261c446a28c5302a229b29a8c717269f01140c552d989724b629a6c4b1096a3cda3a6c7f701621d343b2534b8e8a4d263af80b0a68f02c420b875f268b21bc3f853438f2a20cc3fa534180ae0164756533f898617aa99ec1c704ad4b6603a871125b14cee1e9852d08354ce6388932ea66f4aac15493358056095a999c71306160c441d983c51dad4cc60dc85e6a65f151c2f5531d8e2212c425a930b9dce49bc77153078cde0f4c2c38460a59301dc96452fd95da2bbc3478af69bdf49bc79e47b3a5fa4bdc96782ad0e264c2c3d98ec3033e0eec19893071c6522ce07980f9259639623d9d31d11424bf498592f7259e0ab4389819f076e0eec18583310f6637bc4598ddaa5bf039c96f531b81ba12ac99b530da66a02c2459c12f1bad1ece3d98e3b00be4cbc11580e725be38b23d9c25d077a01c402f8055261a063c07c87b3046208ac45980ef01ce4c3e99c84ab1b8d22ce12e83bd00e24c6c067801500f622cc337930ea637063c02a84a3025e4c6c99d84bb26714c6e03480471c151ece02a80d504ba0ef414b807126364cc406784a301621d6c3af873d0e8a1ecc3b482c7023a1aac78284bd09763c2c2968efea6631c4405d80ef03763c142f386ab1e162bdc56b85c115b94c6e03d88b30cde3c02986c05f0da61afc9868e5d2556)) (q (ReplayFast.packedGroup 6 0x4b47144a458e2e1afc3688c2b148a15f428a4c2b80b62cfe38b818b26a24b8a58cc6bf0da607941838b0902e21c4c58c8b6d164a2ec41c6836f1cbe0c9471481310e1a39a2584c171176230ac6cf8b3f1caa0f2472d821f1cae0c9c714813116112cfe6158d9f02e22a6c59f4c4183b20a9c12b4b3f967e4952615c171176204b4714832707922f0672b82271cb52cfe38b86bf0da2013c02585190316281e5228b3f021a281a522c10b022229125d8ce5d027204f46cf8b09889239a254dc6bf0da60d7c18247498f4a0044419874893a739443938e5292670a8410a490f846624363df87cb90c61e6a0b8c90f0f9624cc48693b3278a1c540b88e072592066c95593051c0a00ac6eb830f062a386470783c9042a0a9c70a8a9b1c2105c649987cb072a275c48693b3278a1c4438989d32592066c955930502e200ac00b81b500d20d3458483c91b6604b49e54b098e2a2c246cd8e37044e08b47188e2d042a0a9c10c866505060802584c715025a0c546c98daf1b4e08541538dab15370a0c12e8a9a93a724cc3e583950e2e1afc3688b0919ee14542b789d31762046c0ce8e2896131f2c49993b3278a0e545848111021a2db4539836503724e946c64bb18f9624cc486812913a6046c7144b098d7e1b4c1828e5d068a2db2487c90f12221c445e58bf10f9624cc48693b3278a1c4c5848e072592066c9558e0502e200ac09981b91c322f541e485c11c2a389411385e71c1e033410a4b098f9624cc4878bf1121a4ecc9e2812d027204ec9e583c9161238a47348e5b033a089c09181291cae00ac29c82190c9a4eea584c9110e222f2c5f887132592066c9558e3702e200ac11381b91c622f5410a85c1019a179c728490f96121f2c4998bf107320e5c48887111796243c9d993c50e26367c6cb92c903364aac9828d9b02e203cc6c981b917aa04bc2e08db31b9e0f242f385e11b5e128c28e80d526452c2649987cb01ce243438b86bf0da61b44034804700924ae4183851917be2c245d881eb0222382a4e9cbc1072a34aa486c9d3072a2432513c19d024524ce9408c5b1c521f2c9d993c50e2e1afc38887130da2381c6158e6b035624cc62085e10a7214547348567183d24ce3898933144e307c9b78128944f1c4c0dc8a269857316c70387110e2630e492587cb27664f142e385c1185631049b781b9183e289e0868a26a6df1c5c35f86d1277d316e9408713126a492c3e587112592316c0b880c90196069c72887271c9f1a847294c5ba5024b24389924b0e2e1afc3688c5b0a2a4dbc38887131872492c2b8857b185617849bf4c5ba5924a047028713170a1f2c60f8c5b061a393c0888b189c9f4a049e5871324961f2c9d9939f2789316e3898c1f25924a0470289330f964ecc9e286bf0e221b4c36386d11c62044458c8305060e0d940e88c5b042a08642b4819b0372033472785810bce10842aa539f86ca4dba998c2a125794a0638989350e22492c3e593b3278a4a040cd817103721cb462052818f961c4c5c28315061e24cc9d993c51cba395c1e493c3055e4f6a5cdc22d1ca91f2e38987cb170a2e6c1a692811cbe3be41b383c90e262c6438a8edb27c2066c9828e7f050e079c55552818f961c4c5c2834d07664cc40d283bb055a0a8c940939f27c63b5c10f8e7aa6630f1472e4b9b8d7e1b4c18286bf0da60c1c94093dc8f974edc9ea8b9b0f960f149ea86bf0da64e9c3e593b727aa2e6c38993a917de0d549e58e5d022a06949e883bb019a4cc29d4c72917e11f2e9ea8e5f0f964ea41aa8ef88f974f349ea87cb16124f4c9ec47cb86864f349ea8bf105b60de43e5887d0f720be43948bef0e1a04c478f53d58e264f549ef83b327b94f7e9ea93df273e0d3477c539f8e264bb40cf83bb055a4f949cf8e5aa7cb067c97686bf0da64b2c98283050056005c97b81fca7c70d3475053e180ee1c4438a8713056a066c0ba8171260a00ac00f8017036a07f403482831b6e095c11382a71d494f7e9ea83c527bb4f349e9d3d31c3501ae0358e9ca7ab1afc369830727a94f6e326821aa7b31b4c35f8306a7af194c10d53d5869a4f52412c87b10494f569ea86f105ba1ca49eb83790f961f3c43e88750f721f2417b831903d6083c9ec872b1b114f663958d7d0cc635ca9ebd3d516d31cac5b453d5a7aa4ec69d88d8ca7a74f4c09680471b6d4f5616e834d276e325c35f86d30e260de43e5887d0f724f5477c8e5d034a0eec18282ad05462db47508ed7043e0bda9eac7170d7e1b441b28b6d05f2044467b870d0a294ede9db8713077a0ecc1ad8ef9279a045472f86c70da20db49ea85bb02361cbc695854f0aea1cec6b253d580ee1c443898f21034e05d400b8e1b27a704b492a8db6a7a31c445e58bf10d8e1b442dd85c10b8e2f545e085750a9d4f3e3b180b0a79b397c9648e3ca79738ec9648e5c902721ec40953c985b60be29e3c2db06f14ee612b8ec4a7670ef438993b92766492a9e2c71327794f0e7368e5b0e221c4c92587271cd648e473393c18d5631629dfc56d0a294ef69dc8c0695371c4c54d8aaaa77739b43938e6a95372bcc1ca8a9aa7734ee41c58395192d4ee65f8838d17354ede3978bf0a76b1ce46c553b3871e2e129d8c7311b154ebe16d82f6a75b3c642588f22a75701dc389825504a600ac06492aaa7534b2435f86d30d8e) (q (ReplayFast.packedGroup 6 0x1b1c1a0819b1cae032c05e87110e26095c01781d308e239c4757858718fe2f3c1878ea1079208b474e54158d423af2a09cbeb0d122fa2a08c3750739503e06580c90d414ee606480bd0e26071c0e693b8a81b14742f685e0a81718d435254099da64c5474a52818336032411382232502396aa03c29505163b6aa02c0cb019212b42588f3d1eb2197e32f86a4a80719bc7a353858e224e12a00c29d1da54ffe762830f1d854ff678c830f1e014c0e06580c9018602f43888f1924de11c478b802f079a14b4981821ca57b032406192bca5830c2c06480c325814fee31a8216a7f30e8c9fbc3bd05a54fd606580c927e7193435253f1896e4b1a9f7c7110e262f3c1c68b7ca7db1c9c1d153eb90ba1f729f3c0b701920b4a76bc25905992c6638884af0966391c9378e4488ab03440698ddd07922c6207ac6bf0e221b4c363871300ce0d7407a82270446115473d8ed7262a3b0c9f380bf018a032406682a3054a3be419c8f0f192a38ec9e5812306ea00ac00b802d08e20c1478081fd0cde0b249f4d3b3180d4f9e98a8ec30526073402986d30d8e4bb40768ef906724f9c64a8e3aa5df004405892ef0e7d4f9e03886bf0da6045402e819d2796048c0c883750056009400b80cf060a128c0fe80b104b24f963b182410f4b20cc3d2445581ea088c113845505120a6414992af27ca4bb473f53e5a62a4f8e9768ec4a55f1c4c73b8ec100f24aba22ac0f50e0a11523edc1cd0fb60e741d183750e4e28e473647db8fb61f7c43788330f221d8c10880b10c6a12dc91f92c6a59b4b34736531583a64c529f0c29f0d414f663f8841498b701740d5853902491156111822700ca019c35f86d30d8e115497683c901da0dbc1b68341259206740de83070e2e316a966c3751da5115673b84551db64b34511ce37025a385222ac0530e2e1c4c1c48e15027604b47778e3700ba4b240ce8e5b03224f6422a807903a6095412b82710172062c9f04455a592396c70a87170e2a1c4c76093bf039a11546f5818b02f210f42218edf09423bac23d8a2288ab38549648e5b01ee01bc388807501c24f8c0ab877b0ef21df4437887910ba1d0c3ae87a3002202c412383cd094611542388ee6a7c7067402e817727c306f40df835f0ae604a29ecc0f707121c4c1b7836b077a0c2c9ec8deb01c24f749df839702ee043408581bf0af22c4a9ecc19101ee01bc1c4871302f20e5c9df807903a6095412b82590556020c77a8753263a4f621cbc19100de0e5a3f5c86f0fd54f7e14f8e98a7a31f8c3fb535b87860b4a754c0750e2609b41294a39854a1a8207ac35d1d421c1407a4397873a055c3ef88330efd03d6707812d1c624b2472b92cd1d4a0644037813b1d6e019403380530e2e1c5438980f51bca062c0bc843d08863aa42508eb308f64d6c51c839714454d6e21e84331d523ab423d84a726b54f169ac80b081eb383c0968e312592395c9668ea5032201bc09d8eb701ea019c02993c51d3a08b41478e7127a20dbc1b583bd06164f7474c8375073a110c21987df1d663ab441984a7279d4f76025827127a7074c0fe53d180964b34752828f01c24b2472b819100de06749e881f704e23a641ba93d3037a070c0bb86030bf6055c7598ebb0ef212a49ecc87927ab1d7405853d3a592395c037805d06be04a428e853d0a723ab475d84b301621d7c437866b0fe218d420c53d181c201d49648e57259a3a940c8806f033a01743898097013605dc23993d103860d7c0918129005614f429c82551d5a3aec74c84b325e30dd405892f102ad4f462f686030bf63acc75d84a9278702c49e184d2a78b038435f86d307920dbc58c8306a78749043ad40f581ee03d472b92c91c614efe76083751db54e8e03c8c40a62b1c4c03c826b04a94c260e893149c171ca46bc4c95825a3862592c37504812bce2de8d589573017c9984a9b80e209022e5c5cb02e2291496480770da61b1c38a819b260a4bec19d834118820a0c3cdc0ed07924ae22e5ca4525922ae459285cb148a05c435f86d30f36382c0fe8af3060a2a6c1b08c949c174b2436986c700560744965834095e71ca42e5479b80ee1c443898017033605d22e5c1710d7e1b4c2e58b6d060a2a6c1b093a28b9729140cd92ab00564c143898c5d15724b2403b81710da61b1c1798e0b15e64eec2e593e50675172e16d86d30d8e1c541a185cb05ee0e243df834110c6081c620879b05060ad41194e0b83364aac00b802b259209640fe8b259c5a04b47054ab9948a01dc35f86d303ca2ae40cd92ab260a00ac18393bb16da079c5794ab98e52079452292c900ee05c403186bf0da6066c955930500560c1c9848b2503ce4eec5798af10e5e0d8c55c53bb8e2a1c4c143828516d70a7c12b4b2582e22db45b583630e5e2c92984c6d30d8e0cec9769308992b1cbc64a4c418e2631023e6c87b0f99381e42e87a2948b291470353b78c9a0abc34e53a987920cea9d3c3c906714e96150939f81da0b4a9bfc80f26df1f8c3ac53658f4a20cc3ab52b985420b4a940ce55192f038c13b82cc97631cac64b4b0980ea038c13b9364948b2ec45228e551612367c67bc04724a92c265228e55161205c438b812d1c5206741938e57044e396c07681bd18b7062c58cc27705a9291658481710d7e1b4c0f2830716320bd472e836f148a367c1118e57064e) (ReplayFast.packedGroup 6 0x3c8aa2bd3a31d8a3b2432f9400a8ab0af42588ed2a84b5004a1254058196032438886a127e23cf4a02942aa58b1c44962544f8e223c5c790926f0b0e3c62a18c2bd0b0e3b42983c19b084a4e8c993818d00a65064a1893071cda3964a2782970161514e3378f18a86b1a2461d5307a60e50d4a0c8411084a4e8c38886c70da2067c0d092bd1d8a3c8ca298e3d0aaa14b478c866f0b0e3412a12cec5052e3c8a983d435286250640cd842527464c9c0c68053022a06a4a128ec51e460a5c058875d10f21feca2993071e31514e0cd842527464c9ca18818d00a650d4a0c8f231d8a0a5c05880cb0192030c05e87112865274e99387110e26514c61e815d01f2274aa29d2cd06ea38cc76887270a5a174aa28d2490675513ea189419084a032c06480c3017a1c44a1e9433a86611c2a26c25905a1512e239846ca86f11cc2695435833610949d19327286206340299419280202c43b0885d106250d4a1e944b1da650dc765544ba83250d4a1e819b084a4e8c9939431031a014ca0080b10eba21e43cf8375289a090412c944aa89b5064a1a943d06ea066c21293a3264e50c40c68053280202c43b0885d0fba1f6c05b80c90186071c9d19401042a0c2c9fb839ca8971f6ca24c0b7288f0324168544584360b3418583bd0739510e00c8216a8831b442dd86c7082215543888713187a30c42c3943f8a5a391aa1ec4252746066ca1dc5cb2873494473644618cde1182a1bc18d033a06847198ed10a5a1c9c2c385d2a8030a54a005435a86250640cd842527464c9c0c680cb0192030c05e80530e2211c4a1b8ed3053a50d2a1bd431033610949d19327031a03240618053052a50d605894338ebe21bc3f883cd005e014c9fd8416a863506425a84b303423d62a16c4711d954af60d0819f1e411f6e21287db257a3b6c9fa87b2a57b10949d187db1d82066c72d8375019603243888713257a3b8c9378ee70cbe3bd4a14c66f0e463172981c29506ea0034007815d08b2091a95ec19b0fb6396c21293a31d820dd49fa92bd1de94b060178214a57b104436387130da206740d08e370aaa3bc45cdc52d0e4e30c23edc42527ea066c21293a3264e014c38887b3282a2e6c0d08e5f1e463b14790819d1c7a03e43ed9302973750a421293a30f6650549608b9b096250b25cdc1a1084a1ecc9d1941528524b040cd9327031a014c058876110ba1f745cd87270b7e3b441ba839d06164af41168e909737066c21293a3264e1ecca0a818d00a602c43b0885d0fba0674a1483a1173638cc1ba8e289737066c21293a3264e1ecca0a818d00a602c43b0885d0fba50a41d1830b07422e6c963c12d1c212e6e0cd842506ea4af45cd52c1833610949d19327031a014c96681a11eb24b1c058876110ba1f741ce822d258150a6029819b084a1ecc9d19415078250a2a16c711096e50b2a17c25b156150b625a81a11bdd50ae9378f46a8534e8c99387110342397c7918ec51e42067471e80f9260619bc2c3872f1a954c0e0c68e4f01621d7c43787f10e223c64981926f06163c5ca13c52d26454d369a68f41095a3d22a12cf21035638f2a10c75b0161506e96c8f18a8334fd42125415a80e0a3c76253ef8c963b8a727c711095e12cc78c926f1e2d3906720829b053a3a92720cebd05323c8a6f7cdef1e8d2c663888ec51d961c9c2c38d4691df18ec20b44558cde30e2212c19d084a032405e87131c621154719825703a6088c7164455884a032c0648e4f084a38c40d08e511632066c714871108aa391c3edc5870e4319bc390445588aa066c714806f019602f4029871124de11c472283cd07b218ec720803b082e1fbc43c873f002203dc7024455819202f438981c7039a095c71944258da61b1c08a9415084a506c1c48341062a0a640cd818d0196014c114822704464fbc2df8e5d1cb639541e4931508aa23bc3ed8e58a7df088c1138229062a0684a0c93ef1e160f247785419819250641ba92af1cf60f245c98b9f02a2170450881b1172939ee76193151cf55066388871328322df2a0dd415283608a41138ef91db60f24a1054238cde3b12212c425077a505408a80c9044e4df4a10c0b701920b4c76d541f90f6507643386baa8370454064937c884b0ef4a0a81150da61b1c1c48341084a06849f7c0b70192089c1698ef0a50307341ba8259048116fe0d08e6a884b4ecc18a93ef05320ef408a819b0196032436387130da216ec2df84250e4e0e342e38e6d16f61a943258554884b066c3888715084a149429685bd1cd2398c5ed926f0c0639942298ba925024352212c5bb022a066c38b87110d8e1c543688bc70aaa49bc732845317524a0424f8425093916fe08a85bb27de063438886c70da201bc07c858728320e340a88a1f03622f6c2de85bf178e4c8c2a7855501b649bc2168f42a83316ec08a86c70e261b445c585c10b8e2dfc5bd85730a9d505608a819b0196032405e87110da61b1c38986d11cae4df40d083411d4a3aeca0a94170b0e3abc93784711d5a1554017852d04ae3a641ba8b7b071e30c2a0bc7110e264fbc1c5838f1879505606480cb282e50525c9c7110e262e4c63f839517fd505e0d08ebb019204549be8ea50da61b1c1a0819b1cae1c4438986d10e4e505c74c8375171630f42c38eaf023649bc2aa8c30a82f068475d80c9022a4df475287270da6)))) (q (q (ReplayFast.packedGroup 6 0x3e406d84a901621d6c3ae875f10ee21e443788090ef21e7c3f881570d423d0c25480db0182031c05d84c91e6e4c1c97282409737161c3888e4f173601ec262802308e151d697e805d003a2e6c14a946f28ea1a82a3bc4a901b6014c26c85bd083151d603785871e86036c0c98053095202c43af886f0fe21d7443c879f0ef21d6c43b880900ba028c06080bb09923cdc983824125ca055c079800d28cb10549fdc51d02494c1e02981c7001e073420b93fb1d5d4b960bb87170e2a09649728097013a013424b52e59e8612a438b87150e2612746fc8081183217042694b9b8b0e393ca2d8b9b0579393e3898ecb0fb701e40aacc410fb500760aa801d1c9e0ac4a328f209c9f3944a328f2125ca04cc785401d82a2054c0378053003a4c1c267947505120a9415882ab27fe3b147278edb01a600d412e93c50105510601180cea60f007403787170e221c54a20807b098a11b42388473079a0f64250807d28ea0a2415893ff260e513aa3ad46f288300742c3815528ba3c6415892e5285b04cc780401d8b0e1c4438983752882008400e8023018a031c12b942c82ab028c389815528ca3c841589337077651ce1988ebb04523c2aa38d2ed1de1519638983751da201e462082ab047b095c75d81d304463a420aac05d28820554a2782b128e1055602e94410b0e05540a8815300de014c38884b328ca51cc26784bf27324ffc78c80d3006a01ec236847108e60f3404287550ea621bc43c87430eba004411e80b0a8e7161c02e94410e2e1c4438a946d00f61314236847108e60f341ec84a100fa51c414482b127024ffaa38c58728da51be26286a0a8db028c3898f1905624cdc1dd8f01066208a47575465a8ca12fca0c92611d89519602e80a30e2e1c4438a946500f61314236945b08e23b141ec82b10942519e07080cea8cb3b2c78c80790552310499b8eaf04523c02a29d2ed1dcd51062c3871306ea5104a18807918820aac12b81d328a6516e38980790556095c0178711098a11c2a29c4251d5d51061ba858702a2054c03780a300a61c442598b9b099e03bc25f94191d964b0403d846d01a600d40678473010a0a249e24b9b8b0e028c38b87110e2a50f403d84c508da11c4239802f079a0f642508b9b01c24e0406782ab1d9950f63898ecb00f2310415587daa83312fc15586a0a70301bc983c0db25e52e6e3898289051e033c12b80e31d811f6e12b8eaf03a610961118e8881470324065819b0fb6034c06d80a31bba399c96c86a12879028e3ed80db01a6032c06487110e26067c0d080a3270e2e6c3508425260e3c847a38f5906ea1152983c42517361f6c06980db0196028c9c3819f0e221c4c9c08c39187a4c1c3939452a60f2e6c3898711270230f406480cb0fb6036c350819d1ca63d449838c270a4a170c7ab860318654c1e0ce80c901961f6c06d80a30d423d447a081a1260d4e0621280c901961f6c06d80a30d422e6c06993870342067c0ce87110d8e1b441ba8e3d1e463c6433794190a9e4e0478f5419833e1f6c06d80a3084a0dd478e842d1e2d109606480cb084a1f6c06d80a30d422e6c0d0819f033a4e8c3888ec51d9238cc7688ed31d9a1c9ca0c8d0b0a4a10b47675419884a1f6c06d80a3274606840ce8ecd1d924c1e36386d1085a153a5cdc7db01a6036c06580a3270e06840cf819d084a4e8c06486c70e261b44a279431260e0dd4350945b17363d1c39394190a9e3d142928c30a833028c06587db01a6036c9c38b9b1e8610b479b4b9b814606843ed80d301b6067498385871e7a2e6c09a8f5297371f6c06d81a1085a3d32051c1a1033e06743ed80db01a610949d187110d8e1c4c36884110aaa5064051941b28820dd461c8c27187a515c33787270e922e6c72854579eb214b472954418da21b1c20885550e223c8471e8f231e3a37cc29692d928a63412a0dc6d10d8e10442aa87111d8a38cc7688ed30a5a1c9c68540a3a8321b440d086c7033a10442aa819f0fb6036c06980d9084a4e8c960930727fe0dd45cd87490b0e028c7784b9b992e2e6ca02cdfd25b23d325cdc7131735325e70092d91ea11d267a48f470e4e5102051c42527461f6c06980db03424b040cf93ff06ea067498380f92832028c0cd932701920f4c2c38f591bfa19bc3a48e91161206bc64b53ff9e423c746f9858728354c1ea2e8ddb25b2392a960ced11bce3b342c392d91d951d26029803903961d2412347db884a066c06580c90e224c1c3ed8e6324de197ca1e47dba60e1f6c0cd842527464c9c0c680cb0192014c960819d033e0684a2b940501621d743b0887910ba1de43cf87fb0fba20c4a33865f0e22519c93793ff28ca518407c815d06ea51ae79094698e423c62a32ce5328ca3c8a9ffc7111d8a38cc7688ed30e4e173c39d83a318fe0f249ff54679c8a3b2478b946581f2518e1ba815ca8c338f4723930308c1500e3939402a8bf1d9405852c1a60e066c21293a3264e063406580c9018602f40298711033e0684a2794572862501405887610ec6217441987dd10be5064960926f28b60dd4a148f470e4e0e841d2830b0e72086c31a8696a8530dd43899428a8bb39442c38e46a8b73d642c392c4a5834e8ca1883750e223d0479e85870e4e3cdc1d2847106164b02a2cce530962391aa2ad3a31d92197ca2a5457a8ae0a5414b8f170cbe) (q (ReplayFast.packedGroup 6 0x964363926f0d9e19849f8819300de014c058875b10ee1d44404948f248a122404a93d70b823c8c9a984d71d6618ec79d4f238d121a2c9aa815114d51d264508f228b0b0f04388815524de00749f8819300de014c7698e991d8a0a6c3a49453269616123a4c3c11d8a0a8ca4245858ed2028c38983bb061602ac1148e33266e3b0a1e0c15500f600749f8819300de014c388871507820334144846d08e211cc017801b079a0f642c293a3054250c47638ec1270200ec06c92c1016201f43ad828310ee1d443f3808707e21d0430d82008b0b055403d871107820334238802f05121c4c2c2829f04aa1d24a16c0d901b64fdea4492d91dd51d2612c801d0d8e1c440aa926f0d9e198403d847107b211b49f881930e2624fc39393d7099e4b64a48806f00a602c43ad88770ea201ec388846d08e6054404487451bca37ac31d8748a7af1c5c38a871309420254a4c93d6927f3af4435c2271de916160aa807b0e220f040668471079a11b42398289003a50c47699381127e034c96043c182aa01ec00e93f1032601bc029871128a60f0402f93a3286250040588585097250ca2c2d3a3280201ec2c285870e223b3431b80bb28fd18de9d18ecd27e201bc0c98053280202c43b0885d0fba3b4c39387130c6e18e4a168ec08c734e8ca0093f7074118de9d18ecd27e201bc0c98053280202c43b1883310be1d8442e87dd1da61c9c1b9949b0c6a18dc31c86bb10d6218c429949d1d821aac33c8d8aa93b017c10d830b27f1526e3538696a8a701ec051871301a2036406980db2582095c01080cf09723bac7548dfa878300741c48e410d8e1c440aa926f0d9e198403d93f1032601bc029871301621d6c43b875107821c9c49f825304ae00bc0e9846f28a652660a8949198ba315c3438c60a91f00d4043545388e6096402980b10eb621dc3a886c70d9e19840449245012a4f5e53b8a730d0e29ba922cde50446378249fc727003a4fc403781930712390402980b10ec620cc42f875b10ee1d44363871102aa49bc367866100f61c4ca188e990c76315c34b81510d4e3b3496084b9006a512c04243c180f601bc05187110e263b4c129825704b200bc0e9846f1d2a11cc9228039010e38020aac58702aa523c2c3893f1d960554144801d1e924fc40c9806f00a60dd439393d705423b9c06c80b10ec221743ee83c107414f5e00e85871e9224fc7658155051203149f8819300de028c02993d700ce02c29ebc5871d5e1c9c1ba81930ec221743ee8831074a0e84185831528ba1cec2e893738a3a04a249fc1550b0e52423a4c0b10ec620cc42f86a90d2d05560aa801d0b0e3d249f8819300de028c02993731d960a5c3a4893f1e32514c058876110ba1f74a4993d6a8a70364a29493f9d961c4c1ba8727128224fca4bc0ef019d1d2600e85871e924dcc765829727e2064c037805301761d2405880d901a63b9c6fc82d307923c041688277045e3a223a4c01d0b0e4dcc765815501461c4c3a48f19076e51c4a498eae8e931d8442e87dd09763cdc05d80c71e920a5c0c986c70da20dd439383a507421d2418583bd0252070c301854aa92b02ec16953738b0e1f6a0aac01d0b0e4fc40c9806f0146014c7a180db02aa0a24058876110ba1f74a488ecb26e6523e78c82ad0546393a9b9c0b9018a161c7a18f490e260dd439393730542523a9b9c5871e921c9c1ba86cf0d8e1c4c9b9866126f6315aa48c0bf18820a7c72741558b0e3d0c06d801d1e924fc40c9806f0146014c0aa87db1d960a5c058876110ba1f749eb805f29223c64a49d2ed0f6552467a18f490e260dd43938941019e03b4a47cee7285b1aac63053d781461c4c75793d71e3251c41db53d7852e064c38983750e4e250449f83a1019e03b41e08ee68fb71c4c3ed41558b0e3d0c06d801d1e924fc40c9806f0146014c38980c70176133420881551d960a5c058876110ba1f749eb944f07760edca388eaf06620c8ca16945ca8e308a41138f0107863b9a9ebc5871e920a5c0c983750e4e0e9418593d726e70dd40c982970e4e0e9418583a1077a161c38b8eaf062a517409493730385055606085870e26055200ec01d28e2523ca375471803a523c97e801d28e2523e15282af291b3bc4a45c2271d7551c6a3886a0a903129402983d3082d51ce0298416a8e300747a38f4d01461c4c06084c91e7a522c79083bb047a3b44a38932d266e51caa38c01d1e8e0f4c252805329023d1c25280db00de014c3f8886f0ebe02c41459470a91700742648f3d07a6030425280db00de014c0c8823d1da20a54058875f10de1fc4a40c41728eb18d434e423d8e26310411e401da8ea007415782a50512033405f8587032601bc388948124de4b6423883cd29121a6c31a946d290f014c259934b290d522606c80d31bd5521e02987f1082d52167609483844e3a62a40c2af054a393aa3fc46d08e211cc1e69380a8eb007415782a50512033405f85870e22393c937846d08e211cc1e69474a8fb202426a5475a8ea51ee7599479844e3baaa3ad38128db3ab4972c2271dc5393e7738b9b844e3aba00ed2fd0d4200745cd8587032601bc0518713094613242628f371e3251b47a183bb28ba036c18580f90a5a4c8c14594529737161c3508713018213140aa8eca803b4bf4a378b9b052a51d42c38193003a01bc029945d1e86) (ReplayFast.packedGroup 6 0x524625684a71d9650647a15405851e0a6474e4e91814624bc0c8806f00a602c43af886f0fe23a44a3693778e22132c2f5851d032201bc99c93311d321144719533185563c8e32586a49d231c4405184cb0bd61474029943d07a61052497c4cb1471114607c8155862a4c8a00ec01d02aa114479186391e424cc49bb4639925e01bc0c883750c7124be06980db280918e67ac82970e2249bc79e84b500f6014c058875b0ebe21dc43787510fe21e4449786391de23a44a3b8f4d25b212e434a8dfca8ef1c4c3558c610d1e3162748c05301621d7c43787f10eba21e43cf8417045a003c1e78e9104823cc40e8862f009e096410046398e2249bc7ac8f3d096a0a5c02980b10eb621dc3af886f0fe21e44497805f0ec221743ee875d10f21e7c40480a305424cdc7a6863928e618d410b821b038e0c2c123868f074918e6150829700f61c441e6800f08e211bc12380bb08e618e434484d4925f3d6414b8f3d096a028c02986cf0d8e1c4c75d8661039a18ec108892f08320c2c18a851d02523942791c15508a23b4403d8c411d763c8c03d829f0479114600e81551eb23d1c22880d101b2034c7788dfd25da3c847548ed10cde0dd4a3b82a124920b44785822f04ee3a42a3bc0db1e9a10bca2754538d163162a27cebb1eb21b3c36387131e7a4ffe330934b8c763142754c29f1d51114600e81551e8e1144790934b26ef524c75d534b82aa4cc69768f2288a300740aa8f5908a24e8ca148ed088a300740aa8f59096201bc0c88053053a02c43ae88790f3e3aec2288ed10cde0dd40e6824688a3055475d801d1eb212c4037819100a60a7405884511e47089c778445180f21d7443c873f0eb621dc3a8815500de014c389829f1d52094c12b8dfd04b2071c01a83c1a91e020c22883a1829e00420aac01d02aa0f0479183a12662034c06d949327fd4cc61e0801d02aa3c8c1d08749052e01ec9f8819300de014c38880b10eb61d7c3b1887710de20cc3a888090fe2217c99887b31db6513c2c28f1d26ee4ffa34ac25d269516162c286ab192e1a52998c01d27e20f040aa8f2307424cc43a44c9780f6014c38894410d0e325aa20c07b00a61c44a20533181460a8499b806f03260a5c998942da5da3c72998c71124de4f5c02980b10eb621dc404875f10de1fc403d87110d4e325e26c84d50b7a11cc20a83cd08dd0e860c9806f06ea4cc4150942d00f61c4499880cd08e20f3401782a1052a08e493793f100a61c5438980b1192e1d6c3af87610ec61c9c43b886f10ba20cc40487f10fba217ca2983a5074251dc96c82831562524434b947305823b8aa48c30b00be18d410c533180ce0a5402f82390e2201ec9f880a300a602c43ad875f0ec221dc437885d10121fc43ee9331192e1c9c1d0945328ee12e4236948789c6033aa3bc71327ee3baaa29c71318ba1c44937807b27e2014c63086870d563b8ca20d47308320f342de9437a86e11ba64bd3f1052a014c058876110ba1f743af886f0fe21d6c43b88090ea21c4493787131e823bd464b858507424fde1628c60992f01ec3888c971ea24dde12e84b92697512ca475331a7e2014c058876110ba1f749a58727074a0e8418583bd00be1c5416980e326620a14167534b81464cdc9f8805301621d8442e87dd0ebe21bc3f8875b10ee202402f871124de3d047a88585074a0e8418583bd269618d410d534b80a602c43af886f0fe201ec3889473079a52542384f238782055400e934b1e464ddc06c80d301b64ffc15193f6a6ef00740aa83c126963c8c3a4807b0e22033423883cd051249bc9f8819300de014c058875f10de1fc49bb82a328da521c31d9381a9223a729bbc01d0e92014ca2788ef1d493c8e03d8711019a11c41e682890d8e49bc367866127e2064c03780530e260dd479180b101a6036c9c38c970e4e315c31d93769e470a2436386cf0cc2064c38993810ec221743ee875f10de1fc436386cf0cc24fc40298ebd1e823c8c2e38414a69705549a5944101b2034c06d93ff25da4fdaa20c3c1003a4d2c3a482970e220554937807b27e2064c03780a300a602c43af886f0f22514ca369477288212e42388023292d51de9f8806f03261d2414b805301621d7c43787f10eb621dc40494990c761a9ca3b54999d3a3a94a48c06b04623a82a29c01d27e201bc0c983c126961d2414b805301621d7c43787910fe21d6c43b88090e22055493780a3266e5244a4c9452a93718eca3f545380de064c14b80530162514ca3f54998e2249bc2c293d6a923510479d5453a8a64f5aa3fd2ed1d49514e3b1883310be0a5c31d949aa66f01ec3889336a8830a5c05180530e263acc78e81cd0c760eec1858210a7af4bb478b534b803a1b1c388815524de1b3c33083c1032601bc389837526964e063939490a6a70f6407184a0a6974d2c06980db192d4d2e75e82950d8e1c4493786cf0cc24fc402980b10eb61d7c3b0887710de217440487f10fba24fc388926f1e8201ec9f880a31e4616147a89337897203c4960d44108e1161602985849e471c4c62b820f0749161603d87110b8e170420a84d3079a11cc23743c1803a0f042c293a329263b122c2c3c10b0a3c8c154829f248b3a941138eda9e47161400e83c10e920554a298f231c820a4414d92ed1d393c8e388807b0e26095c017846f08e611c425c81d304a6))) (q (ReplayFast.packedGroup 6 0x16ec36986c70e263d0c9b694c51d660d0418a8a39170a19bc7a84f45897a131c79d486b803a053c06980db295a01d406c94a927fe0dd406880a300c61c442088f450bce52d443592d908da12242fd844aa96b017c15080ce9e8b00742618f44a95b1c4491c8dfa90d71c4451c92391e863d44337886aa9531c4491c8eeaa7ff1c4491c92e59bf63aa47664f45829e036c06980d9003a12f4a378f431dd637ec75494291d9921ae20886cf0d8e1c4c9ff8eb2829f00743888f45089a49bc261814f10d64b94a5d94a18956526496252e58e220074261926f1d5a528451c92e4a9431c44937844d258a12aca56486b829e00747a284c3096a129c435949928f71c442618a39260f48e4a3d486b8e22528400e414f8e2200740518f450986179c2f685eb0a3a01ec23883d9079a11b4239926f10d60a540c8806f00a602c43ad875f10ee21bc3a888090fe252a4793803b029e52c43a28ee309a64e1c12e80868e8b01ec388847107b2008c236871505424cdc06780e3249d053e7a2807b0e220074261847107b249bc05185e708da11cc1e685eb0a3a21ac14a806f0322014c058875b10ee20243af886f0fe252a4793803b0eba21e439f87510bda0734008814f09a61d127a2c01d01461c4498384a30bd652d4a658f37267214dc7a28e468cbf0abc32f54cb803a4c1ca5a84a50e22028c25185eb0b76028c38894bb0a6e48e4a6281351e9552ee38894aca96b1c4425684a729694c1e435801d01461c4498394bb28523cdc99c84c71c8e17ac29b8f45826a3d12a5dd307003a510ca6094992975530638880a3288617ac7a094c10a6e04d47ab54c985421a82a5dc711003a028ca2185eb0a3a21ac14a837529621144a6094bb298f530c34d54c5a6da392aa61c22727dd52ee15294baa9833d0499c8e5288a306440378450a977510c1c480a30da61b1c38986a11e82018499c94a30682394c18a88eca887131c2658f40a60f21ac14a806f0322014c058875f10de1fc43ae88790f3e1d6c43b880906ea00740518711288650a498385eb0bce14742f684150832003c1e782471e561a1c26c84391e854c1e435829500de064402980b10eba21e43cf9443285252ec02f875f10de1fc41ba801d0e26033425e8f43260e090412c94c11dce1aac3918c60a98302eca5fc0cd05a152f62f684d8a977510c342841110d60dd436786c70e261984a1494b9a6f652969aa8c52a8870074a5294431e92529e2659498a88721ac14a806f0322014c058875f10de1fc43ae88790f3e1de400e80a30e224c0ca539442a94b5294a5c8e4ea94b0074a5d82a128863d2426586a0a887017c435829500de064402980b10ebe21bc3f8875d10f21e7c3bc875b10ee20241ba801d01461c443899303294a5204a0684150c6a11cc22984770a3a510c49a82450bd6096405d84cb01363802a5dc01d297224bc7a454b990d60a54037819100a602c43af886f0fe21d7443c879f0ef21d6c43b880906ea007498194a50146014c388940d082a114c28e82470bd607342658ebca94b028c0298711294a51be25e84cb1ea150360298711082a5034269486b8322007403787110e2621ac03d926f098611c4017946f296e3104a2d8257053e51b425a893ea96f1c4422682bd094e48e4766546f8e22028c26185eb0a3a01ec23883cd005e49bc1c480530e2651bc620945b04ae390414f80b10ebe21bc3f8946d2953014c20a546f8e22130c03d8471079a113402982bd29661fc4437875f01620a24a37940090d70074388886b295212ac25894b5a4723d0aa54c86b053a064400e806f0146014c38880b10eb61d7c3b0887710de217440487f10fba52a49d18ecb27f23b2499c84c71c6617ac29b81351d9d4fe69d180530e220f4ca5984bd27f23b3476086ab09b2503420a54b38146014c38894a4a7f30a841e993a300be0a740298711017612f47669481082a18d428e85e10bda086c26c830b0d164fe2a55c3bd074552a6435829d03220074a4f83a129520074a5594b181461c447569339098e38c42f58537026a3adaa55c0a30e2252ac06685eb25ca4ce429b8227295f3bbc09a8e36a95b48e479d54ab80f2028c38a871304a6095c01081d3050e4b942639466a9530a740c883c19c9e01bc02980b10ebe21bc3f880a30e220f4c1e09479294f0334a52c5eb0a3a1052a3cc0790eba21e439f806f00a61c4c12b81c703a639c401c801101ee383a1e0c3d300a602c43af886f0fe2028c388863b2902106c28e85eb097a51e21d0c07900de014c058801d01461c4c14f93151d52094c12b82590042071c1d094a307823cdaa51c4c71bc303b406743c18eba21e439f875b10ee1d4403780531d0a37dc01c83c0874301bc02980b10eba21e439f875b10ee1d446f0803904463abc6f283d3074137863ae88790e7e1d6c43b875100de014c7448de107a600d41d0c3a10105527e14e806f0322014c058875f10de1fc405187111d963a64a518ec92672131ca4f8e32a947028c029871107a618ec20d94810a3a3b3425e85ea90d70074748886aa94348e47a8486b9da601e46208ebd281221aaa4fc5eb01f20c54a4ec51d26455026769807918823af411194089d23132c7489499855e4fca748c7110146132c2f5892f280a3a44a4993390a6e4cc4a4bcecf026a38caa49d4911e6e3b2425294191e75) (q (ReplayFast.packedGroup 6 0x3d5e1d08a391c82129c00e806f0292028c0298711032202c43ae875f0ec221e4437885d0ef21fc44188e2d0a3a03b47ab807b08e2008c01680cf053e04944e94f578ebe21bc3f8875d10f21fec36384110d9e1984253801d00de4dbca398f5726f618ec22d943788c211dc74c8ea91bc93d5e253801d0d8e1044367866126de1d7443c87fb00de3d647a4852308b63d5c23a843d1e694dbe38883d308263d1c7a493338e4e351a716c411082a10641e683d329a24dec7a443a1894e104400e806f00a61c4436786c707423c8475281931c5a1d2472086610c7602c46a38d430eb61d7c344887710de20243f884d90b861062716c0cd094e00740378053098a3c641e98e2d260f51d4a404e2d8fde1fc443c886f0ff61d7c22d80b108ee0a4c233cdf31d523b121d0c4a70822133c03780a300a606441d08e41099a02c43ad88771012119c28e8e2d018e030438881250fee00b42f694369c5b01bc0c8805301621d8442e88310eba21e43bc80cd018200740a489d3047a4c542968e2d044638c2233c75f10de1fc43ae88790ef21d6c43b8809032202ec06084a7003a01bc05180530e2210541e6800d08de0564239817709a617b40df43a18322033406380c1094e01bc05180530e26119c28e83a101620a5414c8ebb1d3214b412b8e31005604923fbc0bb018e1b4c3638129274e070a233c4c50322033406084a700de014c389846701620a5414c943d1d320f4c7548253082a379412c87f708ee4dbca47446780a61d743af887910de1de43f8814f08290e8626280cd094e1d743af887910de1de43f8814f28ea51ca0a7c191003a01bc00683d302ba0dd4a1e401d803a053c1d080d901b64d5497694a887430e84a3f84670e220074999930688cf0e84233947fa9324ccc3d9947ea6674bb4a3f446788ce1c4400e80a3074217ac28e814f294a1d24255947f25da4f8ca3693392666089ca58533380de052474e93211c6e03e49999322a94b0e84930947f88ce007438880a3074217ac0a78f1f9e2e4ce429b8e3d026a3c7a233c01d0742053ca3f8467294a52643d99354a94b119ca3f83a1029e007403780530e2252943a484b529364f8c3f8886f0ebe02c40a992390d8e104436786611d6618ec9ff53558e224d52a52c4670742053c00e87110d420ac49aad2391e39119ea3f8711003a028c1d085e70bda17ac28e814f00de014c2538467274652643a487b31d8a3b6c14b86ab09b22034407886f0fc61fc43b284190162054ca3b4467894e51fc388801d01460e842f385ed0bd614740a7806f00a6534c3a493e326aa054c05894bd08cd4d5636384110d9e1984a529354a9a71a841589244a8ff00740a7947f2859533e19883baa8ff51fc0518711003a0e842f38745029e533c0a780530742007438880a30bd614742f385ed28fe0a843508749094e01bc38983d3082a1fb43f8887710de20243af84d909a611dc22994d30162054c49a80ed2969534e9d182970d1a379c4eb80e32969490e31a9242a8ff053c00e947f285b1c4491c942ca93712d42088711014617ac28e805329360f341e994d126f61062a68c711296701ec238549b896a52caa3fc14f074228e43a4949b00a60e8400e8711014617ac28e85e70bda053c2088a390e92534423384b50d8e1b3c330806f28fe4d5625a93552487106492184d888cf12d420887110eb61d7c43b886f10121fc42698415083211cc1e6846726f553460a78411074228e43a484b50d8e1b3c3308711003a028c2f385ed0bd61474037805307a610543f687f110ee21bc404875f09b2134c22993d728ff054c058829b28fd4f5e3898c5d0d164ffa1d0c14f003a131c26583a11e2e4f5c77187b328a7089c75653d7829e007426393d70743053c00e84cb097a0e8478e94531dd61ecca56c2271d65514e0a7801d097a50b41d0c14f003a132c3a484c3094601bc029871307420a5ca5694530f663c6476d866f0d5631646c5815301621d6c43b880929971cb426c5453803a132ca56814f0e920e8414b84c3098e128c03780530d9e1b1c38986611c9e19bca5e80b102a64ffca298c5ca97b1d7c43787f10eb621dc40480530e220f4ca4084150c76147474e85e10d5652f2a56c14f003a130ca6794cb029e0074265874907420a5c05d80cd00de1c4c3378c5d295a18d4a4087ef05a221e412c879f0489532e00e84c3029e532ca67d2ed1e31532e251806f029e0074265874907420a5c029815301621d7c43787f10eb621dc404871107a6105428e85e10bda1a9c26c54ada8a631421d0c01d0996053c1d094ad27461ecc76254ad803a132c1d0814f0e92130c26384a30d9e1b1c33094850782054c9ff94a58c7651dc74e53ff8e2652921e0c3c127c70a4414d8e9c8743053c1d093a327c50e860a7801d09961d2426184c7097a1b3c3638661074252e49ff94ad029e4bb46f953ff8e2e1c5403e8477093a4ffaa5cc71329714ffe3898c1318321a3c60843a1829e0074251806f02a605449ff886b074252b675493e28743053c00e84cb0e92130c2518de7074237929ffc14f003a132c3a484c309463b2c75783a185360e82435c03507a611dc04287550ea621bc43c87f1101650320a7c01d01461c440a780d101b2034c06d94a927fe0dd4a56807510d63d14a5a93872472532aa66c3150cde2e12a65cf450712) (ReplayFast.packedGroup 6 0x1c82716c71100f2508c4c847db8e923a9438886cf0d8e10443ed4bcb847a0e8478e8ea5003a1c4436786c7097612fc78b86611d0a1d221d0c23d003a028c38886d30d8e0e842518e2d14723c7ca5d926f26720d04a2c94c1272e0c545e7869117953c7e38884a30146179c20884b5269a3d4403d84e108d938b63888e2d27e23d6425a84b128565372716c4a314710e860c8823d00de014c1d08f1f14723904058875f10de1fc4716949b29620e8411e8f1f032201bc02980a314723904058875f10de1fc4716949b0e2217ac28e85bb08a248e4a624e2d8e22028c2f5851d00a638b4a604f1f803a1c4436786c7097a131c265946f1e8a3acc3edc6611d090e8611e801d01461c4438983a114721f6c75d8eb31d7a1c9c0788c3d13362674067837527bd1f6e0c8806f00a608f41d08a391c8202c43b0885d10621d7443c87fb003a1c443898f1f082249bc98187db06ea30e4a018c3c8fb71c44937841100c2028ca06933d057a0a7c3ed540d9e9a3b449b7c0f11e4d4cf60308191003a028c388872728fe26742e780ed019e0a7c76685ed0a3a007403780f508b611cc27340f58e2201841e684230cce03d46a85303832201bc02980b10eba21e43fd879f0ef2007438887131ea2502496280f106ea0734981845b1256056c1208473010205dc12c809d1c013c7e00e87110d9e1b1c33094dd1e3e3a1631d8d431a8e1a246a243a1847a007438887130742390499e8e8509763d347598f510e4e30f41ba8ecd262a088c746533d832201bc02980b10ec22174418801d0d9e1b1c2088661267a3aec7598ebd1d6f51fc29184431d6d4cf60c8806f00a602c43af886f0f220334060801d0e221c4c78f863b186e351c1ba83950e4e3b4499e82109e3f007438887131eb250246fbc3750e4a30f21d0c0cd018e064411e806f0146014c36986c7098a12fc2648f431e9a3acc79d83d3053202c43af886f0fe251d499d841b1c9614749248339025108f66fb83a11d4a08f400e80a30e224dbc2f585e7147214742f687491e3e1c4436786c70822109431d86610fda351c6a188770d12202426c536f803a01bc26384cb09863c5c3a48f190c760f4ca4094d70fde3d5e43c87fa87430e846fbc4a3094e12ac2528a3925890e860c8823d003a01bc05180530e220e842f5851d14723904058875d0ebe21e443787790f3e1fec3f884251bee5304a58806124de4ce42289461293e03b4793c079053e033a6fbc711014617ac28e8a3900de064402980b10ebe21bc3f884250eba21e43fd879f0ef21d6c43b88090bce17b47568f4109a611cc6fb8f371cf701ec2364df7803a01bc7ab847708c237dc7548ec8884b014c71643a1832208f400e806f00a6131c26584c31c8202c43ad875d0ebe21dc43c886f10121fec3f883a11d5a3abc75e83d3286e50321d0c06f0322014c058875d10f21fec3cf87790d8e132c36784c70cc2130c063801d07423cdc7938f5708b50e86037819100a602c43af886f0fe21d7443c8779003a028c388871307420dd40ae8c3701e6003407c863b082a4fec72943a180de064402980b10ebe21bc3f89409293e18ec98a9481084908f600e806f00a61c441d0823d250239ec7908f17032649bc78c8a391c821d24058875d10f21feca6a94d6a5031c4425484a51bdd39ee11e83a1003a028c388871314723904a6e80611cf63aec75e8727187a26741ba8e99053e378273dc06f0322014c058871124de1d7443c87fb0ef2064400e806f0e2639ec9408375187a056c0bb822926de1184a1e536f81464dbc78752818e2249bc3b0885d10621d7443c87fb03220074037940925021c9c2e785ef29be0a7c3ed845b09a2353aa6fc2bd1d9e116c21384751d8d39ee3ae88790ef2064400e806f014600340ae81590452088c1ba81771cf64dbe076936ea9bb1c4436786c71e7a3d0433087271a8e536e6a586871a9d536607681be847b0e8400e806f00a61c4406080cd094608f47908f17032649bc2648f191c821d24058875b0eba21dc43c87510ff6535c00194d90e431c8476254d98e263aa41298df304b211dc04354d788c2116c76284771d5237caa6ac71124de3c641e884291e2550f63938f46a5033d1c768845b1d5211dc6fe423d8742014c00e9281094601bc0c88e4101623a143b0885d106208f4a1e4f358eba21e43cf8779032201bc962940926063cd2a1ec19109463aeca548ebc847b1c44937876110ba20c43ae88790ff60644251801d287a3cd411e94a98e4e52962f985ce847b128c06680c1003a01bc11e4f358eba21e43fd87790322128c05d80c1003a01bc962940908b60dd4239847508ee056c79a8e0102ee013404c423d847a3d1c2308ed0a8ff1c9c2e9543d8eba21e43bc81910176007403780a3001a05740ac822904460dd40bb8e7b26df0f240de4e85803a1c443898f3d1d5a3d043938c3d06ea3a12940c19109460334060806f0e2613142648f371d5a0a64058875b0eba21dc43c87510ef21e7c3fd8f2708b6000c9818ec91d52094c6fb8259010d3c9e14c80bb018201bc239847508ee3c9c6fb8ea9009a3b24940809a9eaf064403793031d0b3b2411193151d090e8600e806f00a61c4436786c70822129c1d08a391c8219847ab8f211d4a1d240c9863b0162351c6a1875b0ebe1a2443b886f10121fc426c85c31c59))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc7284991a60e50fa3a2cef10a5a38da055c4111da23b2c71983d3015614b43b793d1082918de26280cd047a01bc0298745098a0f049d180cd047a01bc0298ec51d820a3c31b43c1882208f400e87110d9e1b1c4c88661078206440c987490f221aac74e8ef1267a18ec2618d430cde393a3c8c7111a9e35243478d44878308f44c8893f019a01bc05180530e2602c41e0875f10de1e4498183bb25c20c2c9cd9380a60708f44c8893f078208e403780530162104436386cf0cc2007498193e3044e3aec7528ebd09860dd4a5e94b8a7c7104436386cf0cc21c443898e9d277e3bd431d8c36a60708f400e9303044e3a94a068ebca6073b6ca068ef4927f39049f192e0878308f406680c10e26133c4c8948504ae00bc208806f00a602c43ad887710124c0c49f84cd07824c5e1138ebc927f1c44237847309aa1aac49f4991847a132c4c881932919264611e93f90472264498b82931d39264605180cd0e2626441db84c5260e51c4757530780de014c058875f10de1fc498353f98e260334060823d00de521412b81d327f2500c146822d1ce1500e066823d26054fe606684c500a602c43af886f0fe24cf434e8635044e5204757533d819a4c0e74e924584464aba4c8c4c5019a08f4922886b847a01bc02994050c6d1d16a038637816251d40a7423d803a028c388823d00be4e8c1508637094621ac98194550d424fc499e874909621d1407880cf133a1a444c8533da7e2007405187110e2611541ba94bb1256528a981c86b09460a8420884ad09661d1499b8a3926991d163888f4d1e861d142f3486b89461c4425384ab094a4a0496285e70cbe1d1479b46378c6e21ac0c892ed285a1f6a435d2ed10d618dc11e82a12746017c00e80a31e8a1a84a0193f9267a4c0aa01cf1d0e9203c499b9403019d4cf6388871326794c0e3888ed31d8a3b3439380f1133a033a7a2cf451e6a4c0ca049423281a1152a11cf1d09763c5aa06c7110e260dd43938c3ca8133cd47a884bb1e814c0e76684bb1d913cd625f84c91e7521ae9768637047a0a849d1801d00de028c029886b0d425094058875d10f21feca04930300de014c11e93a3054218dc43586a1284a02c402f801d01461c443898f35267b0dd461e892b0e4e033c0788f5090d718dc11e93a300de014c43593df284a02c499e8f1d097a3c8299ec75d10f21fec31b93df047a4e8c00e806f267a18e425e84c328de3c7c7a153df899612fc7a6486b8c6e08f415093a3003a01bc051805310d65094058875d10f21fec9ef94099d8a3c743a493371e3e3c629efc06f00a602c400e87110e2637dc79ac76110ba20c400e871128121c9c2e787371a9d21ae3888713097e3c746fb8ecc8c6f08f4150805f003a01bc05187110e2618dc79a8191031e4bb407687db1c7a033c2f5854700ea01ec4958f171be63c640a5886a9e6b4bb431b823d0542017c00e80a30e224f7c79a949927f21d247908f1724de528ca01ce2d1e314fe615093a300be007405187110e2611542f585e729821d149c78375187224ac33794a31e6d4e3e76485470a6e525a22ac7110e263cf47688f5924de0dd422a8f469e6b08f49ef93a3003a1c4479a938f1d8a1d2478b926f28d14f7e31b823d2746007403780a300a61c449ef93f9284a02c43ae88790ff64c0c76287491e423c7c2f387451e314c0e3af886f0fe21d7443c87fb0ef208f49d1801d00de028c02987110c7217ac2f3851d0e8a1054981800d28c518e600e806f1eb23b4431c8f1f1e8d4fe6a64823ca7bf18dc11e82a12746017c00e806f00a61c4479a942501621d7443c87fb271e3b143a48f1f1e3201eca19538f8c6e08f415093a300be00740a480a30e221c4c07680cf1256267439392cc929711dc4a54f35847a0a843508637a5da18da77fc4c91c8a04cc77f4f1f87a61182619c415001a0f4c08e8e468e431c443898c3d1866170c61346378c6e1c840c887db098e3c5a390c637047a4e8c390801d0e223c7c7628f170e9249bc263946a9e3f08f49d18721284a01bc02980b10ec221744188637003a1c443898f3529521ff41ba8c39187a19bc3478c370ca63cf42618f368ffb3b442638ec88c6f1c8411e801d00de028c02986370322063c3ed87491c7a130c78c83d329ae1ff443787f11e3d18de11e93a30e42509400e806f00a602c431b875d10f21fec9c78f210e92130c78c83d329ad4e3e11e93a30e425094037805301621d8442e87dd0ebe21bc3f8875d10f21e7c3bc863701760a8402f801d267a0dd40ae800d001651cc120863504b2511299ed3a31da2130c981c76110ba1f743af886f0fe21d6c43b8809274650249fc8eca8c6f1c8411e801d00de028c02980b10ebe21bc3f886370e924c0c78fcf1f1df204e470d53038b76104438886c70da2155471e852d1a0a10643478d0a8c6f01bc02980b10eba21e43bc84cf082216ec26680bb003a1c44389863706ea30f40ae872701ee389a31bc76110ba20c422684cf047a0a8400e940928fe14a431b4f1f8542017c1938933043600ac31a812b0a3a10625e5cf171d9237dc79e47db8322064c7904721847a0e86150938e829f1d7c43787f10eba21e43bc948128e6053c78c423da5da08f41d0872126aa3c82390c23d07423c74078801d01461c445e58a390e921f6c78b806124de3c6471680cf053e) (q (ReplayFast.packedGroup 6 0x21e43bc82af0ce21d1431b8f1c8e8b0abc055801d00de0dd40ae80f725fa3882338c2af27463b3431bc4bf27e50f069ce8ebc82b7056c055865f1d5a10bc759415b815608fc037805302b63904058875d10f21de407e8411078221ac36386cf0cc2007403787110e2630e461e815d186e03dc3478e26878303f41e0801d0156056c31b823f00de014c72080b10ec22174418875f10de1fc432f8ebd1d3219c4a4d8eb71d7519c606684b928f20f4c757465f844e03f231bc6c70d9e104433087111d663a147a8415b8156056c11fc19126aa1f6a0adc637047e08f4a0380fd003a01bc02987110e2602c43ae88790ef21e7c1138ea506ea24ac0ae815b001605dc120825904ba096c6f293671ce118de07e823f2832520a11fc0fd015652b207ec0ab047a007477580fd0c6e08fc3d98e9d1dea1c4436786c70e2a1c4c208863b0cc2350c61b82230cbe08e4337823b1dce2b4c96c82828cbf3b0415492ae8c6f03f4055823d27323baa07ec0ab047a3bac07e823f885e3b8a07ec23d1db60644037805301fa3bd414e80b10ebe21bc3f880ab003a18dc9d1823f1d8118de77a8eeb186612f4a4d40fd847a02ac77584bf293208f476d819100de014ca0280b10eba21e43bc823d1db606440558eeb003a01bca0c93bf02ba03dc70a40ab847a007405187110da61b1c38980ab0946129c25584a525024b14a50926101ea18dc93793391e323abc07e8e908c6f129ca2940fd8682391c07dc375062a2df207ac711261502ae11e80fb01ea1ecc055806b8462089c0358ea0815702ac11e80fb01ea1ecc970946d127e01bc0a480a300a63a7407e80b103264c8499c8ef081fb1d7443c87fb01fa3b04154924481fb1c449378ee7003a01bc23083d108523b7a07ac0fb0156007405187110e2603d407e865f274619c431b86ab029e30ec22a8375271e17aa31bc0fb0cbe4e8ca12806f00a6007405580f50ce20644058875d10f21e7c3bc81490c6d197e07a83c101ea02ac00e865f029e089ca588eba8cbf03ec98b80f481fb03d407d80ab003a03f49d194250ce2064432f46718e221d2478b8ec50d5649bc4c8465f80de014c058876110ba20c43ae88790f3e1de49d180fb015600740a4865f098e1154a5486368cbf1c443898f411d921aac1ba8c3a81fb03d41e0801d015603ec07e84c7044e3af40a78eba8c6f3b4c9668744829f1c4435587271a9d03f636786c71e82198468240f5847a03ec055801d0e223b6c7718ef50c6e49bc03c8c411dce03f40a78ef10e4e536c07a414f81461c442f585470a6e52ba07ac19100de014c14e80b10ec620cc42f876110ba20c43ae88790ff60074a3f87270a3a173c34b84d101ea116a07ec23d00f2310474e8239019a491207dc0ab01461c4c07d82b1077603f4a4c832306623bfa07ec23d01fa197c93040fd9dc6132493040fb81560074388871301f64e8ca4c84cb09922f2a07dc0ab029e028c388865f01f606440c787db1e2e4cbc71e40fb8156053c32f823d01f6531c75240fb8156053c342823d003a01bc02987110e260a3c058875d10f21de43388375187230f40ae80fd01f61e4461b860d0dda18f44cad41f108d1e4632594c31d5919c611e80ab029e197ca41933128d9197e2649452829f1a1411e801d00de014c38887131db63b8c0c8926f09924cc4773865f1d824efc74e9405187230f4a6180b10ce230dc3ae86ed10f218f43bc884702ba21ec07e80fb283902ae11e801d0e221b3c3638411029e02ac3d992e10cc234143c88e9d0c764d7c6a140ab847a053c055801d0146014c3888d45274618dc4ca81910fb61d242f585e70d56341428e85ed248526560a78d452746509400e823d0c6e02ac03780530e2202c43ad875d10ee21e440487fb1a921d2476286ab1e3e265426a944b1e3135260a78d4527465094037805301621d7443c879f0ef21d6c43b8809003a08f431b80ab014635241ba87449a931c4476986ab1a9e136439385ed0bce3b426a2c23d029e02ac208801d00de014c36786c71c8219846a280b103221d246828eda9a8b104436386cf0cc2028c388875f10de1fc4212851d0bd630cc98b8d058d561e42619c4110d8e1b3c33087111db63a7477a8ef1124f1c9c31d8d46829f02ac930823d015652640a7819129a5053e11e806f00a6053ca0380b10eba21e43bc879f047e1d14435c3750783089c752423f80de014c11e940701621d7c43787f10eba21e43bc8239003a028c3888713277e249c0ae80f3001a03e420a93fb1c6d053e11e823f029e50141468ea4829f08fc055806f00a602c4a41945b0556502c0a7423f847a3b6c760945b055621aa055c23d003a1c441e093a301561ecc31b823f03221f6c3a48ec509861aac4c8cf190cde352211fc01d047a0f049d180ab0f6618dca12806f00a61c44058875b0eba1d7c43b887910de20243bc879f0fe208fc3a283750e921aaca658d4e8e8b007403787110e26057461d800b057e090231bc7110e264efc77a8c39286a30f211fc7111d8a3b0476986ab1a9e3524393868f1da252042618eca81570f0406680a30e26132c05587db299e4cb2055c4c509960f049d180cd082208f400e80a300a61c4436387130da218dc1dd830b06460cc42aa80ab13220a2c3a28d05047e309a4c8c06f00a602c43af886f0fe21da461989911e16) (ReplayFast.packedGroup 6 0x31024a5c6c70d9e10443308ed113a6264249fc01d0b9639b472b894b24a108f606680c701820dcc00e80a30e221c4c49f823d040a350c9d1940118764b240ba802b042e325c26786530999350e00e893f047a08141b98e411a8508f606680c7018200742e580a32886528c261823d0cde3cda6a1c0cd0182028c388871318764b240ba802b04ae310464bd26f0ce1310600e85cb0a5230cc33786389877036c25180cd018200742e580530e221c4c7318e6d24de494473293151d52094c0398e551bba0964058803908ee4d64043493f8da61b1c1b9893f2592055406387110e260304051817500560f0606694511265055638980cd01821c4405181750056095c964801d0b96055426183c1032a394c7238ad38cde38ca1e0d401003a172c56989d3078218ec619ce53179704b47134ad381b6128c07e863882ab4b2436986c70682104436786610e2603340608711014605d40158257280203cc01692e902ee036c26784a3003a172c02986d1040a13342aa846f08e621ac0aa941b00e202c43ad88770ea2202426a84d30bda1c8411d808915a61a1c5c9d3051c012b4e3888d470b86340a435ce51025a38920aad40101b600742e5805310d6274c03880b10eb61d7c43b886f10121fc42698c970b7a394c0aa8ebc93a73b4c31d8e9890d7104436386cf0cc2500406d8053132201c443549919da63a647198727062a2faa49fc0db094600742e580531cda0a7449f93a3264e494426182051cd602c4393875b0ebe1d8443b886f10ba20243f88831192e529249fc01d1cda10442e587110d9e1b1c3308e570c76264492884c31cd624fc9994991803a252e98a82231ca924fe00e8e6d1cae18ec20886c70d9e198414e80db099e128c0298205099a39ac39389c710d702c43ad875f10ee21bc40487f12881219e38b87110e2a01dc03a807b1bba12744a58e648f230a6474c437386e600743a6d3cd025a386a34ac07702ea007c6f0437388aa197c1b98a388cbf007405180d301b637ec9828e6686e700742658205099213142518373052a115415286950cbe399c96487459c9604b47104695803a1a4673192c90ce339140968e1c8cbf00740ad8e65259218e6723812d1c3d0dce22a83732746007472c8637a59214a69638e3288ab12fc51c4373947218dc152801d0182131426584c908aa08f41b98205053214a231bc0d301b64b92294c07309460a9400e805301621d7c43787f102b6399c9ef947525924cec725423d803a028c38887131cc608f47644455803a028c38887131cae08f474c4373803a028c38887131cca3b2c11ed33502e908160ca81991ca24b24735415ba8ea03f602980730e9a5202055cea50e921c4436786c70cc23c5c31d8d4280d74be43f7401d80ce08f4035801d015622843d9815b044e4e5a055c01d273208f4055806b09463baca4c94ac803b01ac00e87110e2603f422a93f106e614a41ba8c39187a1a44102452980d611549f880ab0e224eb43a48f2124de12d4a5d44558a52115415792fc88ab14a438892390c6e522c22a463780d6115411393848a570974553452981fa01ac25180ab003a028c38886d30d8e1c4c78e949906ea3acc2948f3b24de3d0c25794c526da0c541a08b7c8a5301ac2519499015612b42598f4328f63d3222ac06b0946526411e80ab1dd601ac388845501ea12bc91c8ef088c3505c5c9445580d602ac11e84ad09663b9ca3d8ef081fb01ac38880fd27e20dcc22a84b5096248e422fc7111bdd1156388820486e701ac9f880ab0e223d447a684b5096252ec9378f4282b74c7477a40fd80d603f4762815b057a11342578e911da1056e2599491296e3b4207ec4a328b64cc4a49406b847a03f40ad83730f6601aa1b9c15b01fa02ac051871305620eec1b9828b0cbe4e64185806f1d660cc4a4c8e4b1e6a4f7c07c818f284d0dce0ad80fd01564e647668079188252b20adc0fd015608f400e806f0146014c388823f02b64e8ca0a80b10eba21e43bc879f0ff618dc1b9852908aa3c743a48f1724de3c64716866f08c2117c006800f08e60564121817704b209746f980e5013911567a29415047e01bc388871306ea30e40ae800b01ee03e4120825d270e389ca30940d0cde115499c8f368a530dcc31b80ab047e01bc02980fd047a056c9d1941501621d7443c87fb0eb621dc3a8801d0e2214a478e87491e3e3c6403d92d909721a546f9452986e618dc055823f00de014c07e823d02b64e8ca0a80b10ebe21bc3f8875d10f21fec3bc801d01461c443898375187230f40ae800d01ee14a42958e27281a1a3c31c841b0cdb14742f5452b8e261c4400e8375187a12f431c87271c4d14a63898711187a30e4a1a8f5086e702ac07e815b27463b342948373085e3b22294c2311d850dce1b9815b274602ac7668ec50c6e3b4c11f806f00a603f411e941501621d8442e88310eba21e43fd877900be00740a480a30e2214a491c89d30c724dcca3f4529a74601bc388830b064e506c71985eb01f252721b9c15b274602ac7668ec50c6e3b4c11f806f00a603f411e941501621d8442e88310fba1d7443c87fb0ef2081c00e81490e221c4c25e84b913a618e4765811528fe1c9c2958529187a352c2e783730cda1aec433873b10f60e8c3e38231063918de055823f00de014c07e823d02b64e8ca0a80b10eba))) (q (ReplayFast.packedGroup 6 0x746d58e5900ba1c5c7688313255a4d4421884350c0a495a11ececb1da612c474c80570e221d7c3b0886f10ba1fc4418845f047a3b4222fc01d1b563b2c76984b11cb23b1439385870626173c2e98561086a3b3a15ec01d1b563b2c76984b11d32015c02e80f50e220af4058845f02b748e40ad8ecc88bf00746d587171da20c4c25d8435083e18143fb43139da61b3c3638ec90cc2274c58c42bd9da612c474c80571d8a1d7c3b0886f10ba1fc441882bd0ffa0f4c4e98416857b12c439385870b9e174c2f6851d0fed08f699c85eb1d9214741e989d30835053e02e8a391d96115476684a51d32015c00e8dab01ea4c9c26584c9029e02c40adc0d71bce055602292e2829f3b2c76483d31cb23b442c384a5003a36ac993875d10f21fec22d847508ee3b1c6f3804925c503d607a829505263a9207ac7911d8902be15282d28147090400581cd02ba3abc2c38eba803b02bc00e80a301ea0f043d940a3803a01ec05187110e26053c0ba802d08e203340aa401d82b602bc0518713055a0eec191801d0266325200ec0af01461c4c15683bb06620c8c00e8e0502724f2a0adc01d0b9603d4057814f02aa0aa41588425114218dc3378b9a82ab4b249be80ae829f0c4c07ad2ed015f00743a6823d003a028c029871102b601ec937815500be4e8c18b83c101ea02840578205098617ac2f394d108da1a5428e83cd08e64b2472d8e631cda17f420a8e670fda490431c40f58e2249bc03d844d003a028c02986c70e261b4429492c501ea398c15e80d9259205d4038802d08e211bc25184b9098611cc0588f3b08be15543ad86ab029e1c9c43b8d2f101216f426b45298e2201ec05180530e26161429481750cbe00b4238846f094612e42398a2318661a44058807100da4c146f346918eb621dc40487450c731aac26a4529803a028c02987111cb638a49938e6d01b212d4058875b0ebe1d8c43b886f106620243f8885f0a5253441e684150a3a14b42f58e6a8b0b007405180532592396c9938e6d01b212d4058875b0ebe1d8c43b886f106620243f8885f0a52534401683cd28c914a600e8e6d096a396c06c84b90986399c7358585029d0f06262949882ab1c440ad926f003a1a4411e815b07821c44937807b01461b4c36387130da20c4c9648175068200b423881550972130c7258eb31ea23d342aa83150e4e14b45e343c1803a028c26294d1005a4aac5e0415b82b614a49d183c1259218e40ad852927460f04964801d0b964e8c3504529847a0c4c9648a23044e14a2350c4ef258e19bc5e544ef95a6394a212cee71d8219bc77a415b82b6526411e815b084a13bc964852902b61a6c2128227047a4fba277c01d298e395a212c15b2932056c208842525921a5411e865f0d420aac27786388d2b007405187110d8e1b4410286718bd621ac2f3465f81464c14a4444ef87a612b403994052592014c058875d10f21cfc31b84ef0a5338c40968e0e89df1c443898077014605d40798053039a004401b82271c2910960ad9499047a0c4e00e8bc082b708f42648313259219c411e8713019a030438880a3062605d401580c702b60dce3268216862f501ca0a8ec082b708f418992c9097e1d1431c84a3047a501400e84cb040a12fc32f80cd02b50c4e00e84cb040a12fc32f84c90946033472d8e651cce398c147815a847b00743a6837301461c5c3888715047a0c4c9d182a10d2a31041e084cf00f611b4238935329690c4e11e801d01461c443898313062e01ec93784711cc600b40ba431786e608f4051893f0d2a0a7c96483170c724b2400e85cb0cde14a218bd2c918650c4e1b98e41047a007405180530e221c4c21285eb0a3a252c226807b08da11c4239802f005a0f341ec92ab1cc239b472b9375007612d420d87ed0fde1fd443b887910661f9c39f879507e20fbc5b5801d0b96182c02993271cb207349cd801104460c5c18984ef26d1252e11e8711014610942f585e708220dcc36386d1127e4b24435c5fb0aa1109636383730d9e10443308e41047a007405180530e220814212844d00f611c401683cd255639b47359375096a1c9c20b89c70fe221bc3af80b101a6197c96c8ddc884b1b1c1b986cf08221984720823d003a172c05186d30da24d34212886b25921a541a08555053e252c03889910cde4dec7a38e470e4e30ea4c8c7110e2601dc051817501e64b2400e82051ca6515c75e83152646034c5c9486b8d8e1b3c2088661003a028c7338e6d1cae39ac1e080f10e4e18ec03c829f138a033a212c37308224d3400e82051c8208f42e580a300a61b4c36380db13224b2434a8341053e252c435807101621d7c43787f1084a30cc29693289323036c208934d003a39b472b8e650c7603f234ac7110e261a521e0c01d287508f611e8991019a031c1b993a318824b2438887130182028c0ba802b0da61b1c1e04c9780e24c8a620c01d0b96028c7338e6d266e49424c8c01d047a325c06680c106e6028c38887131322350c96481750056095c620926f266e3cea6a1ce670976398a64bc0cd018200742e580a30e221c4c25e946f0986399c7a181750cde00ac12b8ecc93231b1c1b986cf0822198411e80cd003a028c3688991266e3d447338eb31e9a18ec96487271c96155461dc52d1a4d26461b980cd0182028c3888713127e4b240ba802b04ae) (q (ReplayFast.packedGroup 6 0x6340558e5f1cca367c72b807300ae0a64a0784d71cda4c547548253096239546ee8259007e03d40ad80d71cce16fc2dd8727033a11141a08e291cd2153c18a8525178d03d600e8d9f08f211dc730843b1ccd02ae00e80ab062603d2238c04724e10c4e03f81a1062510fe33793e886271b4c3638313068210fc055843708cf00743888da71b36374c91d8dcf062a11c221fd40f00fd10d63888713170a2df42298b76815701bc03f80cb268228e49a684351e323a943a48f1727720f4c31d819d1c7a03e4055866f1d8a119c98a8e7f007e004439f88790fde4cec95e40ab819628e4055858703423c8221ac6c700fe032c51c86cf0cc21b4c21f807f03420c4c03f80cb147202dc06480c3017a1c4c21a8637029e13bc12b443f9d5e3d249bd819d0682391c18a941317cd0c4e0ce807e829f0c4c768407f80fe00742c28d9e80ff01fc00e85851b6d01fe037814f0e2601fc03c829f04ae008412982591d524c540c885d30d42161400e843f1b851a8607884bb019d161603f80790e260a7c2c28256887f00746e984b11b4e015c21f45d380de06442e9465f8e62353a2e9c14f269a4d04389807f00f20a7c12b802104a6096475493150cbe1a542c285d28d2b03c4338c4bd019d197e0a7871300fe01e414f82570c6e161607485848c6f1b1c3678661003a1c446d38dd31b7e48ec4938dce829f1c4c03f8079053e095c00e93e10176053c2c28d9e829f01fc9f084c901761c4c03c829f04ae00740a785851b6d053e037814f08aa01fc03c829f0e26094c12c8ea9262a08e49a094930ba628e405d871300f20a7c2c282568ba7007421f8dc28b0b0084277c01900d110fe00e8da71b8e368c6c98299007e11dc06b815ba78a021a03fc6cf0d8e1c4c03f814f09ae06440c787db1e323a9476287491c7a4ce433786611e2e02ac31d815318a1053e0a78e5f125e08120a7c92f0fb501fe993814f02b6135c21f858500fe13ba294c529037913be00e80f5886e36da03fc6d30d8e0d0407a87110e260dd403f8eaf1c8e3d2402b81cd01f20c545c58b850e4e1a3c7a38211098e17ac3ca851d10661db408e407f8da61b1c1a080f508220dd42e980e900fe197c18a94291ca511662c3945d062a3aea03fc3750e221c4c47588ed16fa2e1422b858709de19bc22c80f91d7a3d64a2181cd0bd61474228811d0ed61da442e886f0e8e1e8c3bd80110482055c019807f04b205dc04b8e008b0b10fc0ad84d70d8e007436787130cc218dc6db8f191d4a3c5c3a4805b01d218ec3378585015518de363815b0d9e198421f84d70da6053c1a0871306ea18dc7578e471e924dec18a8b828c6f10fc0ad84d70da61b1c0a78341086a19c425e86368ce31c4436386d10ce11a46507838f144118de1ba85d30e221c4c348863716f91a4636386cf0cc21c4c3488ebd1c6219bc18793b31d420f2460346918e260c547228e5309de4d2a32fd4291d7918de38b87150e262e142298b770882125a2e9c01d0e26369c6cd94cd1ba510d61ba86d30d8e0d0436885550ba6161c21a8f58887f056c26b86d30d8e053c1a080f50e223b147658e991c663b4c18a84b1087e104431b84c70bd614742289239003a36ac38b87151d9a035c6f3865f0856125a32fc04500ea03a461580988c6f1c44768943108e31c9c5e7443f9da61b3c3638ec90cc2274c3918bea82b71b4c363814f0682007438b8715054a11540ad8a451cbe39946cf8e571c52399c02d80e9062a10fc26480cf00ea11c4433443f9cae38a418a86c70da224bc73185551cd614b43928bc682b70a940a7815b087e1324791443f854a1b4c36383410e221b44497855501f610fc78c8ea51e2e3c8471e852d0b0e2ee418892491df110fe36886c7125e155422a871306ea174ca2e843f1d5e3cdc7a383150a5a2dea2e9c7110e2611845be8c270792046c718830d1c7510fe36886c70aaa1c5c38a871328ba161c75d8f3d062a2e145bd84530a4e2ddc7a9843f092d03ee36986c70682007438887131b4e366c6db923b01f5056e22a82a50da61b1c1a0801d0e2e1c4438a8dab1d8a3b2c74c8e3300b603a418a815b0992033c03a8911120211c624e845311e1056e71987110d8e1b444978ec90aaa3b4429685871771053e0a7815b09ae0e5c02e84710b972cfc92d447180ba1b4c36384708b0b31440a88a6b0a534d4403444d7a872291221ac66f289d0e5e00e87110d9e1b1c3898da71b6e370c6e983750cde30e491d93390cc24d2c6df415b947203b402e801d0da61b1c36884cb0992056c26b8d9e82b7132426580ed029e017407a801d0d7e1b4c36387130da214a40ad8f211d76373c1ba845f0a9610d41de83c906723c2c091830d01e60e5c712830502162bea294c0ed00ba007436986c70da2370c26bc45f0a9610d4238c3c9067211b663d8122886b15cc0e1415b8946053c02e93270b0e056c43c87ef105e10d422f851d0b9a17b459f925688bf017463d8124886b161c2649341094603b4152805d003a1c4436986c70e2636dc6df837507a630f421a85cd0a3a04a49238338886b170c20a415b8b0e1324251845500ba1fec15e815b1e3a3c5c1e9845b08ee05546f942bd8b0e007438887131bee36da0adc5870e221c4c6fb414f80ba03d4993801d0e2236ac7658e591d32015c0a78ed309620af411e80b102b6) (ReplayFast.packedGroup 6 0x14a20aad405032201bc77a8ebd1ea2015c25280dd01621d7443c87790f3e055400e83971ba5055600e8dd301ce06440378ed3259a0734120825904ba38049ab81770ba6389a062c7112472064403783bd0856031411e814f00b6055467b80e700b601e438a871308b1053e03c801d0e26369c02b930f04b209540e99392818b501421587150e2248e438980c501ea33dc140814f1d3239c4759837504b61aac556414f8e2248e407a8cf700b60ef40c8806f02aa015c3a0931b043e3a3207ac01d0e2636ac6e383750cde4f02062c2b30342007436786c70e2636bc21293bf00b6039c49a8c59019e4f5c2638660814702ac03f801d0146370c7a48f470e4e0e5c00e8dc319ee03d2051c0c5015601fc00e842b0876028c0a78dcf072f039c02d80790e2633dc1cb8068829f12c4a0281910e221b4c36385870e4e11844cd8341033a172c037801d029e03840de81c302ee17b46cb85cf01ee20d40ac87e30f01053e388899906264e5405c80b103861d842f6885d1062173a051c07f015610ec062842b0e221b4c363871308ae053c768872306ea19bc2df843118724ecc23380a2829f01fc05580c508561b4c3638587281a118474c814f08cf06741a04457803a36ac91d940d1b9d10ee11e843a885700746e9842b1de9031603f801d018a370c7578ee7089f33dc10f8e8881eb3a2477387150e263b2c1408375285d031603f83cb077a02ac00e871101ea113c22b8da71d76016c2c38727133205540624457889e08f41de8057018a161400e86372476373c393845708ce0674388806100f2007438b86bf0da61c4c3688123025200ac29e82551b2e14541388cdb060e04445aa445786be4f749c940c5896208f403c9405032201bc38a87130626031405c80c908ae33dc22cc28709de095222bc01d2476373c9ca872701621d8442e87dd10620e8ca3f830b0a3a04a4233444f847a00746e9842b99ee10aa11ec079003a1c4c6d780e719ee08f41cbc019008a4eec12a423d803a494c6d740f580fe02ac00e843b089e03d40a78da71d323aec39185bf0146503207ac07f01561b4c3638715016e06740d7834101ea119c67b828126ad053e03f80ab0876113c25886d30d8e08f40a783410b0a119a0a7c4b1047a038403a80ab00fe0acc388871300ba033c0a7839706ea19bc39180a31871053e00e8dab029e12ec391423d80ae01fc21d80ab280a0644037801d01ea16fc6f38dab029e035439184bb047a02c2227c01d0e221c543898dd31da64b347ac8cf70b0e0a0474a825b154d10ee00e8daf1d8210ec391442b88563af2222c713084a4efc9f444318e221c4c5ff8c070b0e19bc7ac442b843e3a52189c0790e2a1c4c9618252857b0dd4037879f2852090412e8e0081f73b04a148ef481571c5403f80ab00f20aac389825304ae074c1438021003203ec9718713055601e412b81d3003a4e4c6d340fb803a4b8c6d740aba81e02aa07ac07f01ea16fc07d843b062503d638a82830da61b1c1a0801d0e2236ac7608e991da238cc2c3831501ea2a5a055c07f280a0644037801d0156370c7578ecb00ae07341ba858505790b0e1df8b74857b3b2c773801d1b861c5c38887150e260a0c6fc825d01aa2a9c1208ab10f3e21e43ae80b10b923d1c91c8f43093a129c5528f3708f610ac79540ab80fe1c440559239086210ec2df85850579028e21d837501de1c4491c9405032201bc2c38ebb00ae028c43c875d0fb2113c058844505860dd40778713180e114c9c18bf8888b111402d8711247250140c886c70da20ef4a08830b25ba1162227c4450e2248e47a987170d7e1c4c3688457089e304c2478f310a3238942838c1e814701bc3bc879f0d42028a15ec7112472007415e8dce8b7f0dd403f9405032201bc38887150e260a0c29585bf04ba035455388a51556161c22b8ebb016207349f2452b803a1c44389923b0a56364a21dc37501de1c4491c801d0e2a1c4c3688daf1de2161c4958cf7050239dc553825f1bd6011404d843b088a4a9c70a8edf1dde141c60d44318e2248e4a028191003a36ac7608e991da2015c25785870b0a00746d5871124723b44077806f1bce0354058876110ba20c461581bf0bda180c2e68ecf0a4610c476447458ec202c2055c07f01561d1474c83750b0a3a7474c8eb30e2e1c543898283093a379423b825d15491d1603f80ab0e4616143a24747894a4e423a2c4cb0e2217ac28e85e70bda16ec02b94050e2e1c543898283093a1d1c1ba87451dd637ec12e8aab154e1d362298aa48e8b015c0c8806f094a1d346f580dd016211443af8ddb10de1d149b5474d894a015c0c8806f01ae11dc9e147499012134a3a3c4cb0e2217ac28e9405032201bc7608de71d9a035425280b126ee1d7c764886f0e8b0f4c9ec47238b0a0c4a350c25926ae05dc71285d381ee055a2c2c04500b64b8a189c7170e221c543898283093a0c4c1ba85bf0b0a3bac7a6825d0b0e2a9a2dfc71505061c443898deb1bfa161c07a8aa68b0b1c443898477154a303412e85871de10c4e38a82830e223b046f38ed11d9a161c23b8abf01eb33dc3a040aba80a0644037801d1b4e371c6d58daf00ae03742528375039a02c43ae88790ef21e7c120825904ba096c6c98da300ea012c0708d97012e03dc0bb815680ff007436986c70e261b4403f80bd0192)))) (q (q (ReplayFast.packedGroup 6 0x21dca1047e390ee21623efc8770ff11f563f287d48f871f943e147b18fca1ec23cec7e50f391e363f2878c8eeb1f943ba47dd906e20aa3edc83710411f6641b88188f5b20dc403478b906e1e2a3d0c86310a51e7e431884a8f2b218c402479190c620fa3a1c87d0e851df643e884c8ef321f442247778fc621823b5c7e310691da63f1880e8ecb20cc42f476390ba20c239fc8790e7d1d8643c87e88d7721b435d474390ca1aea008c74300211cfe39f80108ebf0dd40c8829507391d7602f89328eb7067c3d047538b6a4a623a6c07924f51d2e33e925c88d301ec234409f80ea027a04dc07501350c1e3718306842b017c10a446b80f611aa237c07b08dd087602f821c8433017c10c421780be085a10dc05f0435095e03c8256849f01e4127425180f20942129c07904a5095603c825487031c4c1c045158dc214522cec7110b39167e388859e8b431c442d0459b8e22166a091c05d024504a602e812882570174095409980ea026204bc075012d027603a809c824f0174093412580ba0492319c6df0c65146e370851a8a2f1b8428b45138dc2144a28cc6e10a310c16371830486131b8c18443038dc60c0a387c6dd0e1d0e1e389838687071c4c1c1437f8e260dfa3a3c077245505be03b816e82db01dc0b6417380ee05ca2d1c7110b451d0622680f4814701e4051420583220812391c01d0e951a8602f92268c6f00746e94603803a373a2e9c01d1b95172e00e8dc68b9300746e145bf803a36fa295c01d1b7514a600e8db289df00746d744d7803a36aa247c01d1b4d11b600e8da288cf00746cd4461803a365a22cc01d1b25115e00e8d9e889f00746db44459efe05e47b3443f8f7e10ee43187ac886b0174513442b8d020a0211ec07103220dd411e8156884b01740ce846c88471a0424b43a1827644d21b9c5fb03810b0e0308422847b08f412342bd8bce17a427d85a0847b381c3be417590661f7a0aad1c7044e3f920a7c14f220a0c3c8cc414f862a0c3488e40f5a5da01a2058c7e3100501fe3a888770eed01a6034807f00ee00743888713033605d400f8017255a370c6db807303364ba40bb9305259200743888daf1b364e546c98d97051e01540ca803d01ea020c3a988790eba1d1c0588dc7095e48e46e740f5803a096412e93ab1b5501a603482a100be01fc96480770e221b4c3638713033603b40ba802b1266491c19d406980fe01dc3888713033605d4015806901471c4c5b540698e221c4c03f8077033605d400b801f01da4b2436986c70682007405180691b6d028e388871300ee066c0ba8017003e03b4982814902e24b240518069003a366c6cb812f1b65028e07683c900d2118400e87170e2a369c6e18d9b1b560c54229866f0146374c22a849c814710945c6407f80fe4e8c05193b709ad028e07a807f01463b6c00e8db701ce4e8c7628f1900be1c5c38a8cf700d239fc140804526a2012412d8e1b1be6055478940a3803a36dc07393a300be1c5405140f5847a0dd40a7807f2746017c36986c70e2603d415e83730b960cec1d08445086a10ac1618e46886b1c4c7878e53077e0c3c5ba43a1855e017c36986c706764f6a161cf0127fa0b0a1b9c0e70e2e1afc3698cf700d24d4418381c1037a0dbc2bf81a1088e181215ec0f501ce08f41ba807f2746053c18b819100be1afc36987150e260ef41e58cf700d20a0400c804526a20c1c1b983a1061650443ec8879057a3b9c70f8df90e8205e44f842bda8523bd474a81cb05790e8602f836b0cce08621cbc05f033a0c9c091437381ea01fc120c05f01ce01a400c82af06e503d611e8375029e01fc9d1801d0e221c543898daf01ea09041d08bff05762a9c14081d1072d0e8600e94a72475090603f83970032090207ac01d1b5e370c3888dd308ae48e407a4241a74609040708075003a36bc02f87110e2a1c4c157839703a2368c140825b012e2a9c0d790e124750e5e15782f580be0dca120c01d1b5e370c38b87110e2a1c4c1418d930a56097491c8aab154e12743a6423d829e01fc02f93a3003a36ac0738ecb1d821c5c38a8cf700d20a040229351009238446f387411d8e055624f817908f227ca0a7c07f2746017c38a80ed0482053c11e80a382aa028c07682a105a108f600e8dc32852374a0a7c0ed00fe4e8c02f801d1b564b5403f801d274636ac0aa80ed05421c5411e807f2746379c00e8dab1d961c5c35f86d30e2a0f2476181551ce60c0c0a7935100923844763849f02f20bd423c89fa84830e8403f423d850a0b320aac05f25bd053e076931881f710842a840c595de091a051d2d5050901fe051807f1cae396c00e8d9f19ee087c72a40a380fe028c7528edb003a36dc67b821f1cfd02ae15586a4814701fc0518eaf1dce00742278dc2814701fc05580a303421c4491c80c502aa03ec11e84b1280a0644037801d0e26053c1208da726e23acc07386ab038617b426c880f0fc61d943a38937071a277a120c06f032201fca0280ab0e22028c91c80c50342055407d823d029e090402b84b10e2248e400e86d30d8e1c4c9928dc701621aac3af886f0fe20e5c1a08d9b062a10c65c3838d17e90e5e00e80570962068499c8dbf07a623ba0a7c397029d109621a838d175103ee03f80ab0146031421280fa88571c4c1ba843e884b1c4491c81a102aa03d4120c0e700b6) (q (ReplayFast.packedGroup 6 0x1f343e34e918dc61c7a746c07b00ee3a2627d85a09d0b1bec3874e7f854e076410b4e77854239a2739c04d0135077e0ef81e10db539c636d81e1070939ae038828b279d39a60e882169cc317ec2f44e5f8c76106272dc46b296616a46e34e558bde1742729c47508f64182728c1a506fa05b2727c0ed25fd121e243871e9c970f241674e4781da39160d080ce9c7b0a7c1684e37853e09ac716c1d3049d327639487311b0932667148c9d0e561cbc64c4c9d9b1e1ce464e4e298e621ca439a8c9a9c4b137c3024e0780ba38a2432c4fb187115b62b68c94906f182c31146279c36033c03b838487c711dc23a901480030db40cf81c30df615d41d9870f1c4a38b437d83b30e26067c0e181bd06e215d4387851d070a06140b48165086a0ee406682a307c615442a684fd2966189c0008e331c7a41c470390b88003067c0e185fd07720ac41568289037a05dc0008037106e3dfc7fe81311f3520de01b8865106e3dcc3378f86906f04c441b48659f1e19bc7d14037874200dc096813b227619bc8884037806e04d4837866f210100de858866f21c500060008e45006a00dc001d01d026a4012000c001106e04c47ae8f8f007a38da000c8651efa3d6c7b98f871f023dc400184a701aa097431d841b00021fba313ccf7060e0d9a1f1c6fb038615d438781bd0b621b7438f842f0c0a150436d86450c4e0f8c1b3830724c61862722ce45025a04ec8168e37222139167228135200a38dc8374e45a03a38dc8584e3d825a04ec88b4e3b82623e3a71bc0d504ba020c9b2824490cb3d6c7b98f7101aa073443248379ed23f448018fd51ffa035401e825d0cde20da719cf911eea04c47ef4e31844e402a716c19f1b7d38a6030854c9c4f03bc070901a9c4b0b841b34e1f88ee021270ec58708b5386e03c82a9019d38567d1866f1f35384602780309c0f04dc09a90b31eea0f1467b83671c0b0c1c17083b29c0318546fec7010db537ee319867d0cfe027a6fcc1a301fe04aa6fbc1a506fa0aa41d84df38dfa0d8438742d584f6038c04d42cf85aa02e41674def85020a0c67b8189030a20bc22b84d706ea113a6f5c3a705ce0dfa6f3d19d061e44226f2c6090c3d377627585590a15376e31f8dd38ef220e26e7c5ad0e3d372e2d685129b8f13ec2ce4dc387fa146a6dfc2a9077136ee2bd8dae9b6f03942734db38f860bda4e3c6d70c6526fe4e3872b137d36be2d384f50a2936ae17083849b4f204c41d861d0d6a14226d1c4f50a31367e17083069b371c0c2aa4d978e060cea6c9c4031a9313cc28b4d458806146a6a1c7730a113256279851498f710243194c59a52a4f22620c6890ced30ee2d58c3982d21672619c5c10b1930ae0378073179613b441387730a15309e3b0880a983f184c30880309837044c0c04c138f62099a606c2db06f5301e0e9825095a701cc0368ad295f701cc0388bfe95a7134423e414f95f6053c56991a697ff182c33c4bcb89da163a5e0c07528cd2ee600b81fc973716a42d04995932a18fa5c9c04d01310e961ba83a496eb39eca5983d9249d2dae5ba818f16d52dd65ba90e9032e454a5bac195032206648754b6b832606448974b3fa6f21fba338c1a101de19c2592c0550a5a1ff4934811c8ecf1d9c3a84b198dc61b7c1014045808a026257dc14f22512bbe07f843495a70c5418891de955b177427d859a95571a0424f4aa78b2a1d1a54bc4fb0b4a17542cd4a6b83fe08041718304906f0a4c0e68836948b035c020847b010d00069bc9361000128e60ce83c70385289e0cf81c28cb7196c25484b32421196e90f84a72425195632a865b0db5288e2c185ea9443186436d4a0f8b661b8438f43a1941e04b41d04a0fa0f204d486c49fb80ea062a4f8c5b50e3d277e1f183e10db5274e038829525e10316038829506ea03124cdc8270b11266616f8302932303c4169494b898e0b0a49fc025024524de39b89dc926717f40e1492f8356048a493c01724a523c615282d091df03240de48eb878e21de0768876914b0a8c9ad487d86ea06440ab487b85ce0e1243cc3c705a521de15182d290eb0a8c0d6869490df15bc27992a690db0f3c20a486b8a3a0492434c47b0109219e075925290cb097441b48638602080a430c0e10379217e931820090bb1b7438f48598a5a0472429c7e528f9213693b81fc90970ac4351484986e20ec2422c7430f7120fe1e78416907b48f40e147db8fb61aea000c0830002090a41bc08326ca090a1eec0ef037d0f6e1ee83db0db520d6025827d092a026a419c1930fc920c63e287b8905f09f438f423d82f208f219fc33f024920ae0239252867f1c0c19c423d81ee08f219bc3370d9a0cfa410d343082d207e03792f282b701b40ad463981ba18e207ec4ad01f908f614a823c903301c4592480f81b6134a403c0731e3d201625b947e88a30a64228480380b24e6a3fec4af26751fee38992748ff3129ca3947f780da523a0abc06f02ad021e0368086848701c4121415980de05620aec06f02b9105e02c8416810701b4041445d80e6117220ac0590829106e02c841a8833016420c421180ae084208ec0550239116e039845a810b01b4042408980da0222123c071048d091603882448fe321d443447ed90ea21223f4c875103d1f2643a87c88fcf21d441e47a990f61ea23c2c87b0f09004643780108fcb) (ReplayFast.packedGroup 6 0x85449f814f11ae030405f869f028222241a788e3004e085449f80bd005201e437d82c307761c24476891111221a1c8c548eda20646b48d291a90d0e149c4c0489180ee0e541ba8de7131a439c2939146829f030405f869f041e01ec03c870f0aee11241a6814f231244048d0866f1121238e48a89c1041e23b44da89c100ea01e44e6860d11ee20e46f2861d03ca07ac14288e30d020c0c4a986cd07da1c3c2be896e91ef27044e6860d0dea083c3bc863f0d1e2792476c07500f219fc4628283050a238c15a81e5068a243c9d7434f817e009c10a88d70282030403d80790cd6231434f88ed122a27044ee89cd069e083c8c491990cde4682476c0bf004e085439889c3122e2744472820f0d0e0d148d048dd8c16187c0aacdb31085053e8cc814f078e0552462c07500f219fc0fb8284911324ec398893d11121cdc496488991da050449f807b00ee06e44608889124a23142bd892309d6043408d8ebb20d241e42dd85870bfe167c49548c58282230449288c511da24fc06080bf017a1c3c37c89310d4a0eec4a089350d1e046c8989125061a443246dc10d136d235e0a080bf017a02cc1dd82d10795234e2bb8e84919f479489783112355232e1f58d42918b02fc461c027042923062ba8e84893b16dc24e4141828224dc45fc7310e52279245bc5790a2522b630f88ab8f221efa454c2d92515228e16c82f881f71bfc07d456d8b5a15b244bc6970eca4f3a44ac25f04b6414a448c11b1301221e81e825d22d522060f48e9483fb02fc05e807b077601a20a0c93f017e02cc03d8075002a01e401386dd06ca494c10a888107920f140dc8069110e0504460889503fa228c44881e911ae237411d88970e3e16dc2d588c3119e114c82682612371225e46980c1016601e433e88c309ce238c26882bf2375224603c8890912b0f141e48079112e37ba0a0c07b06ca0f1403481b9079202cc00a92530dba0d0c0a085b50e3e225444b88ad0e6e22da44bc015004e3a7433f8202912b0054013825903fa225c39b8895127522662298672912b01e444a489780f224b444ac1e711233aa4448837522b63eec113916a91234584877831522a91d3e11d8674828301d400a8079004e01dc0c5871d0b560a0c0fe814112c222ac08881e720d6421c18a908e82830b640a089231d6e24b20a0c2d90166005492988950f8222443a787d912ca22b408884ed03ce0504285813520d522569e482f70222079c45448919122044439b896e912302cc00a92530f821f643a787b90f8a01e403b81411202223c454895d03ce41ac2bb8ec2911f159c9494887920e1cdc48a4881817e009c10a8365127e231447b8881110e042c45f4887802a0d94059925311fa01dc08588c1119e0544443811b026204b446585711f61221e03b90e7041e199c46d488191fa005405f8027042a221c440857d12e2223c08d88910b5a35143338897040622640f5820f21d922464478891018202f444a85e30ac216f489c48f7918a0d941a1893f00f201dc47b88871112220416e82f90f721f142be8901111e25c627986fb1a9210a42a8490185ba3b1247ec07b00ee169c75248f791ee231400a80bf004e08540599253127e23f475e857b0b5a3254492811b20da3dac11383c920e123f605980bd037e23dc4628dbb12f123de4628365068623b445f82db05f21f043c5817d02a224042be8dae918b0d941a1888b133a23b445f88f705b60be43e0878b0fb2221c05e80b300f601dc0df817d02a224042d28a970b4223f427489709117222c086810b1189222e4408111111526764ce8365068624fc05e80b300f601e403b89231116231416e82f90f721f140df8979152e2574762c6f702363b1c18d499d817e009c10a893f133a222416e834306ca220417c87c10e9e00540599253017a01e403b83c5037e05042bf8ec31d89267600a8365017e009c10a80b324a60d0c49f899d11820b6417c87c10e9e3af41e483c5028215fc761906d044e41c2761cec3026a0c54854414182823de418a8f709d7b02f405981be933b02cc05e8ebd037e25e649f834306ca02fc013821512f202cc00a92530aea24fc05f80bd00f201dc1dd899d1d8b3b1c83a499d80ee3b0c18a8ec913393b0e7bc8135219525e616e807900ee3b1417c87b91d863b1c08d831512f23b260a890829d8f41bc1ba90689d8b01dc46788cb02a2046c8344ec385ba1f149c6837902a225e4760c6f725213af600a8365017e02cc9298343127e02f403d80771d7a3a342cf85a10b7613a41dd82dd1d76232c4c682f9072a1f0483a8f790fb204d42854ebd817a02cc4c449b789d625c62ae850a926f02f4059893d136e24dc44e8151132e25c44c4c5a5037d25c649e89b7126e22740a88997122e01ec03b8e8d0b3e16844c485bb09d213d44b88ebb8dee046c2ae810d0a5e4a342854937837224da75bc4ed0ace0444759c50b1d5f0be4756c7c310353aa603a807900ee40bc89f825d22813a9627a85a09d3b01d403c83c904fd26de03c8077136e3a744e8823b078a452274ece9d122d26de48b82dd117226dc74ec39513d926de03a807906f21f3c3f383c9050609fc33f81e5136e3a544e8493f817a24fa321c6430db53a6658c828493531e843e84937926e26a24ebc1e91bc92446488839513ad26764ce839512013a56305861e8f9b))) (q (ReplayFast.packedGroup 6 0x163445a8939115e0b6c3e8837a8b1b1c740b4859d0db20e1223ec9cb0f4e01cc036867f13662bec42a87ad08fe11f41f684cf12da1aa44d2807300da19fc4d98afb10aa1eb423e85f30b192536037807118191aa638e86a8929302e405d8251005e11aa3eec2651396238413287dc9177132c15580ce916318ec33089be8fbb1e9c2dd858d08e61f7434148af80da01c421d81e704cd198e33189be8fbb1f7433489da914f0b641a3817f02164a1a3eec72913c5163638e806f00e601b433f89b315f621543d687dd08fe16341f583ed132625b427a85130af215f44d2873313b5099647082650e562752356c72b0e722522354c5790c0909963d3826500e601c43548afb18821ab242bc1d104291ab645d867f13711aa63d3826510a21f9c39588bb0cfe26e433bc60b1e890996039806d00e21aa433b885710aa1ec43d686ad04c91aa60368071114e1aa413248a780e601b43d787ad0d4e11f23d3c07300e21e9c33f867d129e254445388af1882255a457c06d00e2215c3d889ce8f4f22c40368071129a1a0445789b313621e9c4e7c2bf04c91e9e03980710f4e1df462089b8916301b403888b1139e272c45a8afb03da304c42b49cf8d022542458c9cf1ea222c24e7c06d00e207b413387a70efa2bec7ac8609137e1cc433389ce9eb301c403681ed04ce3d343d54f53822226da7a8c6811ea2253a458c8b11ea32bec30588510fce3d160f5861e91c33d144704f4d8fce187a356c6ad08f93d2639b88e09e8f15bc2894f458e5623a27a1c2a104353d060f48f3d846a379479dc83b0f313cde015801704053cd618f82189e63074410c4f2b8d721422000c3c500013c8e17083809277073449d4f2187da20da78fc5ad0a293c7609e8f6a9e3303a41694f17870a09ac3fd4595820e1652022c0df00893bae0e982009d8713d42ce4d438c2e00c222dc3d108ea116a3a6c1d90e992b5676182271dd5280e2618d4293ef03fc56a4989931227bc0f589f69313079c0f48a028d3b061c4c4816e8d371a6c066869c9bb718246f2868b1bb51b2636486c10d9e1b549528f138542085a613cf83026641f21f7c47b0082035c25383cf184e21b43f793450ec220341f7856709a5309e23d804101ae15742b083ef184e134a787c55d0ac2158c6724119879e129c23d8041148a056c3aa8119268a1052785c21f1f153c0627685089dff17e42c185e29df3165c0b74ef595361e947354ef18d961b641a04eefa40647dc33791c09dd7088c8b640438b6a3252014c04300513b9e36a85189dc709840434edf844e429a76dc6d90d9a1552769c3c913213b4645586248e831d042e44ecf8cfa48d2766c7070e8621c2763c7bf0f9608d26a1c5970bcd267e7ab878e92f31eec17f49638d020254250490383d64eba468c6090c39030e4cf8577120625e46a1899f0e1a031c06185e91d8e258c468811106aa431a763c72d1b771cdc4f04d438afa267a481cd430cce240c39b8ec69a87267c386805f00ba350c6dd4ecb948244026ddc05f00b601747e48f8d025e3dc26a1cd43220204e48364d4380be04cc520c12d213d279633f871e933f19a46a18a41133e017c009802113ca0d941018dbb22be0f2411691909b77088c11383c922dd29064cf80c3016a016c8008a411b76070a764c1111f0536ee1b2929d00be016c7e8805d1f3e004c010866904063f0c10f8fdf07863fc418a88bd03d624224bcc6fd06c225e24cfcd43253a3a746dd8667133e379c47c4ec79226083c4de4ec58a4e43b2761d15d045a463a6f3c6fb1bcd3af642282f69d67087c1118fde82ab05546f24ea9844e04ec8454ea59f2204c47ba4e9d80be017402d8e9d1f1a04ec8364e9d80be016c09a81311ee137be16c81eb0c12379437a92da9bcf018402e84f30aa136ee33389030ace259e4b3820f11e536ce33482029a87030c05a81c2933f1584481c903041e267a4bfc6fd0e1d23e64bf820f11f1290606380c31481279606380c300ba27946a18db3026a29048914db39a86031c0618a4123fd350e4f280c701860174099813f2272290674285e893cb031c061805d00b63a142f490011fd604dc7d049cd84221e4c08e49c99fd6448c09690c693871eec17c42cd84d60b324e0c5ab0e3d267608893c90f821f644db498d844e088c8b449818cfe07dc4e3830292f3017c02e82df067925c611391c492bb13ac492928d24f924960888ddc80ff249412b402981ae064c0bc858710d201fc4ae40238036008c014802f2452145a4b7c6531cd1259606580bb03851a9605d80b90d4925861ec846892bb03dc0bc81588b2b16549544953a54a08524a0c58702b903e60c780f9023924fe1e2837e87cf13f41f386da92770a4c10849378b52118c55649318ae6181470384e4925b1e84414492b824a0d02492c2e70701248e491810b02222902491ca03021a2cea48ed093212e149c835491780be085c01380ce922b1c4c38f491189e6243e38186da920f15f495346b38c161872358c6b10d663aca480c1eb05f61efc3e087910fb2187c35a850a91ef1eb442048ed8e06152a471c2e5060d224630588390efa19ca444c6870c1a19ca384c681012a0a0a34fc3f7080e00c21a7c04d013d053e0a088d711120d3c471814f0e5624720a7c14111ae22241a788e3029e1cac4e4414f841e05041a780bf004e) (q (ReplayFast.packedGroup 6 0x19a486c53058206049a981c0ef0386032c27352fd8fd24892979c4c31cf54bc625c8e7aa5db1fec18152e985c20d9418252e59046162a91dc2d903ce48ea971d2cd009a062a970c4f10b7a49f296fc453111136fe1c28dbf07013abe0888eaea5bb1a1c6af52d5898611aa447c8270ee6044444752cd8316038404d4dfd8dbe183c6fe52c9a4de152a963c2bf04c54a0605e9280a58b130c2f452c38042078c12680ce92bb170c4ae52bd80ee009c93052afa2423fa409690c496a3049419b4b47968e2d542de8b50968f170c2e08b46a55b0e041c1807925214aae03b807907054a9e0b29260a52b02ec2f1529185da0bbc01849fb80ee27ea88ed11d093d4a361a38bd4a5170d9c38752898cf208e41c1528783ce0bda940c0c9035a4a22894c4f1225124ae37e82e706fe0e043a6816102ca24aa87dc1ff21f549ee1ec846ea06b13cc81a47e98fd2209a93ac14922b549c62de8bc69a03170468050358ae240d230bc7010c2e1b6a934c5c70b823452930c38507020aa4128525d844e3f9a686c5c71a1939867308672a4b746ec41b5257915a0bfa3f6c8510fda18fa928c5a709ea013c28c52479e7608ca922c1eb1cf1490e27684eb1a1149063998d58a4770d1417b522b8e2648d26d3c3ed1b4d46961f68509a34a205c284509ba10e426c31d9092a44f038404b4bff84722ffa8a4d1491081487e1738deb074e1bf41b1874d0671484637e8363067147fe1f6861ca3cb1efc3c88de4a3bf0b6437a8742a38f0b6417b51bb91560bfa046c08d031546e617f82fd06861ae438785570a1640b430f51ad80fa060a757ceaf1ea546ae40d8775028d46a608d91a790361dd40a148f78dfe10842a5447f88fe23dc31151a58f221aca8c7c04b013d2b7e57c872d15bd45ae2ad85651a19458e306868f0ce5274e39989d2a2bb35ec3968d56a2b70b9c1d38380a2ab012c04c5153897218128a4c7d90a1d451e0f58de4a27f0fb493c513b87be1304235513986fe06940b75135a4521452894c5c70b114476a5984b90941272e03d89cb0061441606583b8a20700b4a594d018b8634024c2c9e11346170c4c250eba1d61cdc3988ce4a1d7338c3998cf8a1d3439c395872919f1439e67d873119f9438687090e38e561cb467150e199f61cdc67350d9a0f24206840872b0e52359a840d0791ad21cc46b550798e5a1cdc3998d8e964b41a4592506f8e563592834c72d0e6e362a833d06716b32d643958b5ca0cf1cb439b8b70a0c30a7c12b5053805600b412b80cd296540fe00d8202a07b1cd4649503b8b5e217281ac6fb0a9540be286902d8fb221027fec1a31f3703fc0b74f7d90e63da63dd881305f21ae428543e787ce52ca7b3c5c711693d66344868f1ab93d46344868f16c93cd601882ef1df313fc36d4ee389da2f2c94785089a1f171c6874ebb81ba214a74cc2cb050d39ce06481c2981b303494a93ae98db39cc638872b18d939ce397873919f519ee306868f0cf530b61c68c2c98271fc442886788e7739cc39c873b182539ce739872d0e56320a739cc9b0e6e32125d8cbb10e5e4ed25d8cbb1192539b6270857f0c09399620084a08817102c731c1f90c65398635b82f89cbf29d40898cf89cb31ef417c49e9a7621cac3948d8893b32764395873113d127664f0872913b1395e72b872b0e722caa72bcb710e5e2c9a72ac19b019d393e394873116e1379e501872b0e622dca61ccd590e563552609cd690e5e320a592cd650e563582553d28505fd28e60ec82a704ad280e5b8872916dd27563948ce693a71ca45ae49cf96ca1a3c5b849b38aca15645a749938322274a062c1910189225638c8e98910f2254443498d895239524b6c19716490e9614a83a492c712ac31c40fd81b603f234ec19b0d3925260768a38807f00fc77149418452263249cc19312812446370891091c312d472f486981ae21a245bc2a31c9d22d62758eba916306847304819852a2062403c4ad100d20160cc880490070a5c40147fd80b21ff2457c5ad116d21562d588549137076c79a445b894a116a432c1a714051fde0d38ef88fbb16dc4b147ad854a49223d3c19d02491e262d5886481a7034c3fb46c980de1c440398e6524de398c0388e592746395ca2d8e6d0d9e1b1c45846a98e221c4c0b9802d25ce032ca5981a500d11656170837e8b1b069c2ca447d8c8e1b2213ac5711bcd09960d38aa683fb1c4c0fe4253891a09d44a487ad013505fe13288e100de01cc03680710fba1aa40bf9067209a40dc12988b5115e1f444a6893906fa418439289e284a701b40388073209a19fc13989b303d640fa0bfc6a911c209943ee87a708e61c74037807308fa22d445787890fa220a44a6893902fe226c129858d132611bc2c78bcb07b20f94278896d0a2615bc4c3417f80de01b40bf49cb87b21462129c06f00da1d344e580cd098a13041288253005e078423781690b3a40c481d90350d9622c24e5ce7b08d600bc1f28c3904a91eb600c801b04a2033423546a991c209943ee86a901c21eb24d2c9a50e5a278a3d6c7ad0f4e11cc38e806f00e639cc04e88b5115e1f44414894d127221544c9858f179613a428c896c90ab05a42cf47ad8e3a1c6438a807300e219fc4178275136607ac8b146a991c209943ee80e10f4e11cc037807108fa027404d8019003611bc23580cd04a2) (ReplayFast.packedGroup 6 0x2172046c679011a16c4389885d18e635966e186829a23162c6684c95817202dc1dc4c73811a19e42bd8c989877325433c4c398e0a27a2428c1e910a21c1a046c679037202325ffc4ed09d6341a5b6c11b22412da62b98604963f0a8c1dc4add85b24cc2559c8730e0d0236714808c86c313b42758c72811b02341b08adc8d670444358450996d22db21b0c679037219e417382e10d9a09462bf928a811b023461d89e90cf214240468c3b03c209446888cb117fe1cac6634251811a30ec33c81b9187107862ea8788811b14240468adc836f32c46a8408d8cf206e40468c6d04a22ec433c88c106c207fc37d85750dba06dc33c85fd1ac906de33c85b10e2618140db81b10bb20f9c0f0818509320fac35988410fb23c046688ab3163e044484b41e1a57a0e049308385064607849614251811a19e41288e5986ce2302128c679118216c40db81b1000236fc1bf8185060e074c10082510036013c06694b309c212626b2c6790b6239b26a1c1b700020c12284c6790a1230ec69bc1b9193134466a88bff199533860f48a828a13142456ecadd193132c63958d4c95bb06e433c48cb8dde1bc45e244639eae202a1d6c16919620e041d683af08c5142633c81b90a1114be2e384f10a5d14262848bb0904f4a3c2c5450999c219e463685090dfa209a284cc6d09da160c33c86dd26360584284482789da160c2d884e11cda16ec0d08dbf0bd605240c284c30b16126446588268a1316c42708e6d0bd606142618add0a11338633c81b919c1339e05d85ea99c3338449583ad075e118c6594ce1996232ce6598cd18e5e32d639c8d4e996731fc42ac72b18f9118e95e867902d249840db8021019e118c2eb8854996319e40b48c95836236fa637c6e3264130ee33c85b10e261a0c42e4c3998de1ce467c4b9b89da13c466a4b598b6a14521a8c35706a22c1a313c55f19a1185637f86db0c2a350a046cb5902d213ec3c485ab070249842d085df0bba0eb4010802f08d602343134b5982d22d643c44b2986b62ca25acc5df1b7d2d5e2b78c948cf319e4840867920f12c9696d8de495c34dfc2694add87d61262568c28b1de90d2616c83491d79266e0f490f890a348cc74a484590764ccc74a452f8dee14ba3f8c7db187119e633c9307187219e498387db8e5a1cdc6bc46798cf216d494c873b0cf24ba43ed921f260e3adc93e85e10fe22b6c6888b5717aa34dc6b281ed0236171c87d47f18cf23adc39d921f25d21f6c30590671a7a21140f6885109e21fc449bcbdb124b1cac5eb47f185b20d1c3f88ebc90a3249468b484595c21cac56e47f18de21bdc68b46798fb61cec90f92e90cf24cdc3f88adb19c232c45ab8bd5251a34dc0f684ed07da0b6408882f71d5a14323f8c73b25d219e43ed921f21c2419c08888510e5632cc56e8bd707da07b41a3925a8cf319e459246bba5ca1ee233cc73b0d764ba43ed921f0c1619e43f890e120ce13b408888510e562b745eb81ed0de20b6442282fc90a32b845ed81ed068e0b640aa86671abd1fc64cd8ad08cf31c4c2db873b25d21bec36e81690f1213ec7468937036a30ec87090670b76177c15e82d70222030c22680cf07520e0c11c829f0cf20f2c42883431cb11aee39d921f0fb61aec985933716b22c948708d3d0c1613b45cd872b1966344c5eb84530fe12e6e3058d1715c22f6c65a86f703da0b6496d8f208a5f046c29746bb8fb61cec90f8b2521c2182c5cd8d3d09da4c2c8338ce710361f643e186bb0e562b747718bd68d77345c5ed86f705b21aea5cdcb250fb61cec0b48b9b25da06d436586d50db24af41c087fb070a49841d582390e9a4b0c2318855098e132c3308f591ce221443b98ce7a0ce43846738f53124b1cac68947db924a4c3c39d892525d2487c75b87370e5a419c8348d2f17ea353c30586f70b7a13c416c87da9d6f4cdc27a8b9a924b1cec90f892525d23d3439b872d20ce33ec5fa8eb71a9d4a260da80ce9e9b1cec97487370e5a1c4c0b485ab266e1e247468937036a177c15e906720d2278457b844d0c16033c0f68f4d0752214494449258e76487c9858924a687336c99ec2d9068e3aba492c7370e5a419c8348d2f19f62fd416c860b0dee13ac3a1881112494cee8168f208fe3171c3f8452f8a5e162a911c8430f3a488a99cc36106094cde36e93070b561a0c48a52dd8e8a1d8c2e6499b96a62f240f682d9068e05543338d348fe31fc44cd512988a644a2953c02b254d339e6738d171ea62d72960c07b25813d667ac92dd1ad14c3e36e93070b6a245499b8682979b0b641a3930e95af2b5c7718bcc8fe30b6437b87f0a66f16dc94c527d9bf2049c01582ef24c11f6e3ed927ca66b07ac545533383ca0c1a88bc12d222d4a062e085c31a0d39c63058674887f10fc17f4c3b8e2639c49304b9b82d22e6c61d8463250217a2998c1ed11b93d061078f40a65f1eec3b8532d8c1a1bd434387e9841e18fa297c7e90a5d136e26d9486925b2f2c339c92d0ce54ca60178502a64f143481686b29d6f0b641a38eb6a6431a0c38f4ee3868e07b48e34bff88a60fb47808ee3102e05243d08bff07092ace0f48ab2a6371c4c930838500564c6a98ec9df05854c6e017850303bd4c6681686249a7b34f43958d38a5db0b841b292eca62f0db418253158e72344a987c11105f14c2e974873aa60f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c62ec8930a75b1b7437086e31686042c52453ab94920444505488b8e361b84371888a987f30fc6ac53a38d7a1b0c02e80610aa1222e4fd888aa73b0b6c11d837a8fd31bd43f4539b833653629cbc90d1e014e563bc87b893e31b844f8539383d60d144a9c2d911b90cae330895306561b6a95fc2ad257e08540ed830292a70ab44a943e587ca164ca59539184960e129c7c2e306054e2607381bea4b7132c92d538789f60cf29c2c20f05ba0c627ccc05300aa01647cc51d5894e12ac8ea53838dc21c442d3871ea7031c741414aa9955207ac53e537da07a0f64034537b872a0b741bb53778b6a14627a3c4f31e8d4dd603c82ab24d14dce6488c05072a2e629b8c2ad04294db61558256a6d708e40a483750706308a4d5c6f5041e26aa9b4c5b30a354d9e0778604985b31dc6168d2e96c3079c0f48b6095334d9c58381e715314d9e0f581e914f5230e46180cea6cb086c10b832925494d7e394873114ed093e0ef824e92c3130c4b0535b83b20bd29acc58302dd4d5e32386daa6ab1aa422b535385321f929a8c3d3095a105a832c10302550de616e8378a05706ac0945025895612d4832430da04a0c34815534d81ce06740e1534b83b20a9c10a5339a586086c08180c902454cde10d80c90251068e07f81a2a667039c0e1533189820f7c1615321a5d607fa98dc2a5292a48fa987c2af04354c2e0d48128938704444e151538bae454c2cd51ab894a1352287d1ab0a1d4bb616f9338987f30fc1ca8bd0a5d70d7c950499986be2662964d25f25914ba6027904e9b6f120c6db52cf849219e2965c19b02d94b160cf92eaa5874a9410c52bd91360b0c98e802f06520862957c4b310d94ab625683d308291fde07f87f690b3065c42c4ec38b4e3b0a756d3c91d5a37726ddc9a31b761cb44d152a7a3ce18ec8ee510b861e0c348854fe39f9218ec7f149ab85ba0e2c18c49a393461cac4d54e6d8b5e39b26edc6ed1bb50e960c883a4875f02541d7440b8d02102a63dc67d18f500fe06a803e9b8f16946e343618b560d82834c71320d1046602a81189d530bb41bf449b84463aa224cc49b0e3a1262947c2cb0592033a946c83b0c494a2e08993c8a4fb0b94182526981de4e22930d2a3250a4f2240ac4ed021a142c40a92a2a4b70a947235233984e4aba74cc287050a0b2412b408b81163a628f7c07500f6127a556c6cb0d9a04221d6c5ab0759197632e86da875b0eb42d08aad034e033a6a1c40d1a8546f627a84f9255146de05c8e72a2cb066c9544d3b85d64aa261dd269187634ea8b0d19304463f82865c03102ca4ab2495c35d12553c860fd8f208e9f1a3c306874e84c708ec1314dc78baa371a053c4ef014e116227bc3fb09ee146277cc6ff1df1415603b80790709412e8ed91ed0e4e47ba443c887236e412c1309160a09f01ec8655041a08246f482a825f22dd4106820825b04c2413a820d04104ba459290fc38f071a2a328fec38b16190d860b38360921f13ec48741a383460492053d2cf014e097426b4869808221a28dcc2e1060944d68ad83c51e460daa613cc27027204bc7cf50fb847630325dcc02b1771432e1ec80308fc31ddc3f050818552095a83cc66f048541a6017802b0e224aa496580cb207b5344034433d87ca11a219cc33d067206a40924fb99fd2472c113919c99cf02dc6734f59a58a16820afc15f033a0422746ce8d15f10cfe19f83369e9b4b542d0416382c6167257ecafd21953c8672c830495af1c0468486da92832b5c7dc894122b13c060f382329deb0cf4771c1030db50ede05c80b7076d3a366c6823b18c52fee5fd91fa9cb30b8c17280309a870fec5ff4d0985d23422688c3210db52e3e29a86da95af2e3c56b4d0985d600c2639c2af042d30ee2e18d0897ff238c18382e300612fee8fe872723c12e3e116821f1f912dee2da91349653025424e4b0f871a0e3c5bd4afda25a04b47f84ad7a31a25047ec492b86aa2ca2465cbfb072a2e3a2c5c6fd0b1520de2d8885c8c0f1b94465458b85d60ce21f3c1a10bd10ebe2db8aaa875b16ac2cd436d97ea0e2c63043618a021672160cafd072a2c3a0d8c5b10e3d023633c81b9036202342ab8c73193106c65d881e1011a06c4160860b06c21c0c6368c991cae07b474a88430f8604448dc4361993202340d882e70cf216c438983ad0dba1bf498d892b075e4a9c2708e6d030a16ec2f584c309320fac1f985030db6181c30e883910461b7498d814918da0d845ff8d110aba31da1b0c73919660d842c542c18aae37cc64c425199f2157469641b183623262126ca870e562a2a0d8c1b103c30784397872b1575078657b8739157906c604681b10aae3a3433c41b183c206c472c8678836307845d88c6d0cf216c427082511cda1b3437c81b10b7630ec1d68149030a17ac06684c3077212641bf83eb0472395c0f688371072210c411877d0f621f0c7388263049a2b5c5ff858a849b0b0434486871921078604685570cf2138477a81e105c216c438981b11b7e0c141838d43030a3b8c2ca80cd049a0db437186fb07ce080420084989deb0b8433c85b1036236fc18381691dc603342f586049dc70ee460385949da33b4417b408d8cf206e4046492f8aa224bc2a54ebd8dca1ba46974eb78dca1bac5fa4e8d8b62370a6b2c731207902360468c9898e719e42d887131aca) (ReplayFast.packedGroup 6 0x4044193900a90cb08c423e900e90b70f6c7084853835604922c8c28905160a34148900d20164d6c810445f81ce08b47ad432f81da21e2095c12b2009090600a8241204100563428015200a117c197900e88bf110480a84b510a6112480e886d0fea4b5c238900908be0a8492481372021117e805829b0c760724110821120220c541e4887720250cbe07392530882405442984b50036112480e844710da406c9a286ab01ba203426a84d908e6358c2f792d5203d005600a84472035005681080e7088240541e7845f033a214c25a8dd71baa10543f987630b22403c224847124aa109480e9009002a1c0c42d80cd273e0f1c1e4901320220884805832f08fa1b6c2a1901f03321c9c4c6485b80b652d4793900b104240322c8d021096a214c0738441202a0f3c20a9345101a133c0ce84490d56037431c901d09b2358c2f685ef037e407c26185e710ca16440c548538a3a112480e8527200a117e0ce845e8fc7012492a44879806402c0e880dd0fc6202442d93450eca12d402c84d9090e18d473f8e69201a0ab47359013032a40141188219064e4042243c4b50ff2520420c885320321714243901e87cb130c1f24c59843e4024601c22719ee3d6a243c18d0d5603742538487082e4d14406863909b211cc2f692d510ca00b48038191031e404c80283310245121e6eb8dd5079a0f3c96a925f202a16a4243485380120a4435580dd094e0164a2f88530ed2300c26c4c1d9eb639a41169008980711cc1e99019079a4b542f9901e972f063421a80ff0252401c0c89013078a325400048218882405421b8447202e409431d83cf1042200c18584248c9331649e346438c92190a5c1cc6b071a30725c0d37318ae0e2c5f54ab197ca322c1c58c4e95472a8c5cb839518052a8e1c7838d170114ee9b9838f071a2e0a299c53b0a661b6a547cab1151e2a8c1ca8abc9563487c550838b156130062a0854525492e565ca8395180127d605b925284bf38ec7b9425b93ea097c12d902893eb408c12e90f093df435c4fa811113dd435e085810d1505058e2d58162a1a30f8c8684d639ac6435c23c901a9ac711ec23a901899eb358c2b38cf49b8336e46728dc0a7471b7c37181d104054dae027840ea48b1b743719244a5df1b74371836f125637b2922c36f12563bea8d5c6dd0dc60dbc4958e7899cb013436f86e119c9355e23a8d570cde442e4058f5708b94136185880299cb0f646724d5788ea46aa3abc083073f1b7437086e3073e1d5c2ac855f16851d5e1cf86dd0dc641343ab439f8dbe1b741cf87570ab607ac6ab439f8dbe1b7437085590abe0e7a826c55b16b540ce9bf84d49fa739fc73b82849f6b1b74371836f125636c2006c00d08293e6e1a1910b119d3d8e1c281a506fd3b9e521811114093b1e088810d14192dfe1c6838f16fd30965db8c25071631c2731cc31178e0e2c63c4485890a16444b048998c1a22621a4c6eb069138e62fb85b893f716d44fd4e1589d6156c28544098cfa10226efc4ed021a142a6e1c07b00ea01e403b8081209a40cc2298151126910262d9840923dd36ae2018f469a8b16b42bc8d44804f005401382028ce715e478f458988a619cc2c44d9d84be0974845414d8d0248d20a5c14b029a4bba43dc07900ee21ea63dcc7b1b3a3d7c12d8f649b3b097412f8fb699c338547c747fd80f201dc6d5406b8ffa01ac49c4c7b9ec63ed41308fd2969f3b1c17d4b138afa370a56cc5b308123b9c63d4a3f8cfe10347314a0b850a038c04c49fd8e661cc45eb413d8dbe1b8c09e48958d8a009c03c801500ea415444a88d693ab036c06c8ee89117338459d439f83d633aa17bc1eb03ce2b6209ec27703fd043e35b82f68107155c0418569274615ac09d813d11161b7c37087190dc6043c2c28cf701ce0e7c3ab89d512462d3c9d893b5037a03344fe928f050d27f636f86e10dc626240858ce093ab161436e86e303724eec1b78ded088e10dc3ebcf0307de3bf23abc6df0dc21b8c66e81eb16710e7e0738ddf073d043e04185690ad604ec09e86dd0dc21b8c6d8836f021e06e44ea410f827604c46cc813d1b62155c04185690ad61c6c35e86e10dc61b0c5a7810f0a961d5c08593b716711d5e38d86e1276e28fa087c19d0dc61b741b786e1021e27f459c85d5166e3e6c89a8d9d02a22c4a087c6e102161ca45254083827604c409e86df0dba1b843718a0b248a4ecc5a18ceb03d6043c71c81b501064ee41e4839f1b7236840ff804f040600bc0e98709081d0e7e9298cf700923a02041c3bd0dc21b743718b430dbe33ac0f58ddf1b6236841b583c507920c2c6da8083030a4f746ce936b1b51020e6d6828f0dc61b7c37086dd168633ac0f58da103fe09640bb871b0e32062c6c882830292035411c8083181a1d443ab87d70f6e0e7c39582c69bbf161467b8ddf088e10dc74583ef1d0538e636e86e306de38e49a68db0a48b1b7c36e86e10dc606e49dd836f0a0e36c45a18ceb19ee4912505ca0b27594eee36e86e303720dbc9dccefb088236c29dbc42f0c094e8e37093a312b14b6e304861da5b618729dac71b1262033a505c6dd0dc615a4088810d14152d3e37086e3169e15a451d810b16693396244840e969f1b743718b4f0dba1b8466a811314ad2986530811319c94ece36e86e30ace04445ad53b18d7a1b0c0d0819d0a9d)) (q (ReplayFast.packedGroup 6 0x12e480b901f20321c9c2c380a50ffe201c056c0ad201902969d9901b097a407c25c90190b0e0294988876302b2173c0bb85ed24d501fe81080ff200e0644054900b00ae01bc00882f5066a1d149a48763268a01fc28e821111c2405a108c51d01fe401c0c8801f004a06342a3853d203e40743938805131a160c2c3901b2032136c2a9407f81fe401c0378011032202a48058057066a517c05893cf25ae01fc80f82110c76405c998842f203210a480d858708b64052108c3890152402c08080ff00560634056900d12760c2c094407f866a00b44a5807f202d003e108800f082d01fe81580a9201618ec02b80ff200e01bc0088191279e4b5c1c4802b061624ec03f900c866b040407f84b7096a12c480f9017203249cc99842f5831a0bd437f870102510bd681080ff200e06441c480a92016015c037810302020044079802d002e00ac6eb8dd50db6183c056900d070e07341ba82f51032091c12c866f20320cd43a2931102ba08042c1900924be07a480f8727189d0cd6016801f004a063425184ab08d6136c80d42f580de004407987a326c24c449ea815d096a12c42c1901724de4062056c38104ad02a607f900700de040c08080111bae3754056830b066a0cc419386db202640440c88659202e016432b80a920420bd451c84b5201a1dec9e781750ebe0ef41df939f201d1dee00b80d124a621947ad4659815a04040818dd71baa0cd436d802b0cb2085a32ec37104ad195e0158216815b00ac10a401180220a240158215002202b4810829d20260cc41919005202219160998ed285eb0bac07f8331070102b6008828900560bd2054c6570cb9004600f802520160a641469013201e22dc805828d201e0a648098289258a0a6c81084c52032132480b83d30996407c00f864520360a4c806828d201e0a6480980ad015203cc0168017004a0dc4948837d200e161c49c877b0f0202c422d90151e2e40240e48011007211047ad4645853640840c684bf18d515260cc8b97064a404a299c197032606648029007202604fc4fb90108a03014c03085ef0aae12a49d9818d1bae37543f28809101e20f4001847300f60f7c26085530b064b7428e82c30a6604a432280170a022b5a299c0530bde4ecc0c692dd0a4a049480243e387c6375c6ea8c01203e076c0ee8533203a17bc81081d9201a10a421b90151eb6117493784fb254a1524001445d8956133c80c8d63107a19bc1e8910a87c700bc1619331243e128c26390192042407c22e900b03b240343378433086e10a480e8f5b202a0f8c2f783d12216203a22ec4c7203e128c2198437085240747ad901507c617bc1e8880f1016088c7ab900908ba074c337900c9d330a6c296863b2051392e255829d269137f68098199203e03b48098195200a064480380ff031a2e5c1e48321024a070c1bf85d525512736076924905a24044135822f201121de1e49010907b4ecc26790191ac61294269458d8b1a402c1cc879b98b2403a2c6c3cf096a18d420b934500b2155c3cd900f01b208b4804800326120c9c809934b172e38448064399802a3d6c078818d1bae37548058229044640448048e4b07920cae13c883c801b00340cc88eb202500369d984b500b20a5c038874528be499c9e8832b073218ec8058f4306162734802852d001a21621ccc071052e12d4195805927664f3c96b945f27a206341d28419200a14744e6900b209a04a2195c05927664f3c96b945f27a206346eb86350ff20e9420c800f200a1474092812905d6040c18588771bfa08448048f3720160c9c950424585420b4412c82d30d0a11f425384111bae375426193b7203252043f787f526c23d5c3b293b90ca23a6480682970cde201c07e8699048a0dc41cc81532026401c2c6832a9d33130c80c826b2696076413790091d320e9c8098877053a40140ca80fca77339fc10b900d038e41e614b9078a76f18d400a8f5b276e402c1508e771e860b4c16890091fa619fc3358363045e40429dbc6350c764084265923e8f5b1eb48084451a5ae24ea0c6c451201600540ce8f5b200a04cc1139011031a403c3d69020a767036c76953b183be095a957c0d91da700547ad45d18ca6085a228c0151eb606349fa9020885b148c95785d10ec61fca0c6c18d033a000a0c6c42d019206740cd81a1033e4014803901f202604cc0c6901120163b4c228852d0866405a216c4b7085a407c0d58002885b12d42559017085a406a0c6c13320220454001805501920634769c0d901b6403c769901a874b14b420c418d833e404c14e81a1203e1c9c25b819b200e01bc0c680c90e8a517c9f5877727621a5c31a821b1cfe0c2c1d2900ca7630324924900f0d56110c80d53ad8012403420d86351cfd4dce13582d0a6df0c2c10a535ba4a63d6a90fc4c9058527361508e77043621dc8044241894a0f4422e4015886e405c120900b002a40844e68221043e40443d6900e939b33dc804400b8c6a0a9c80680551c224d143298419202d001e0ca8055062a00149a49323263e002c1084005800a001c4e650d785120a84151900b2026073418a902984221e4c07c4ebb8d563aea812d0050662404a771c1011dc53dce09190049cd710bc80d4e3b80b603a40674e1180e20a549a44c6b851a0a4c807936f2019300e25384a50956405c80c90210c964cc243bc22f0446) (q (ReplayFast.packedGroup 6 0x4abc80782a101d70dcc31a82168013404c0758399202e03cc03f9005014a21643b793d12656001480581970a5a01ac803810500aa004401593231c220024806841b054e18d4054821d2042365c393898a81d70e6480b80f300fe401405288590ede4f4499580052016065c2968055002203ac9918e11275903ae0359007020e375c6ea92af201e0a849b2863506e50296002900b066a403c957830b00fe40140cb8399202e14b4015821900160852002c07f200a001418a81572025001662c900f0732405c05290210c7603ac03f9005032e14b400880f306e60014991415798b2403c1cc9017014a408431d80eb00fe40140c6830b0622173c80840eb8732405c03f900501e60a7c151900d20260c541c38858814b3164807807f200a065c1cc90170a5a01ac803801101e6063415280a501524c8c185831520260f1c07683b102ca06f2054c06b200e00b4015807100e6403480c84c504ae05aca59406b8732405c03f900500aa0044037818f00d6403c32192af0c6a02a480f84b328be4f441d240a9804a01ac80780a9003e06349578645019e0e6480b80eb0213129c71340eb82ae404c012806b201e02a400f818d255e1914067807f200a063c037814900aa0044079802d002e4f5497c80eb06160eec1b8929102ba04242c184ff19cd03ae03780eb201601fc802818f00d6403c9578399202e004407993230a4e089c80e864f88923d6a0abc06b201e03ac805807f200a0c540ab406b80d6408400f8025031a0a940528de10c8b01ac810807f200a063c0378399202e015400884a3098a132ca2f9019203e4f44327464380d6408403f9005031e01bc1cc901700aa004480792af0c8a517c9e88643098a132c80c901f0c9f0f4c29684148c8706340359021201e02a4012801f0c85191680780a900d6408400f8025031a128c321c6a5019d055e05492af0056190c32781570cba4032321c399202e007c012818d0946129c71380ce81534abc035902101d6402c03f8149155a40140c78399202e03cc0c680cd05620aac809900d062a0dd4054864f02ba12cc2538583203e406c2f588b309fe1cf2035c0eb20161e6c03580cd0732405c075900b0c7601fc802818f01e6063414f82a3201a404c0e690d706ea0c5474c851d0a4e200c322901f203a1e3c9d992f920363bfc0ae406b8732405c075900b0c7601fc80280f3003e00940c686430caa03449d992af06e6033c80d900f062a0c4425e84b92026404480f901907862124035465581d6402c3cd807f200a03ac80586450622404418a90130c8606342e746458732405c25a807f200a063c008806f00aa517c9e893cf25ae03ac805863b001d190e1cc9017096a03ac805863b00fe40140c7806f00aa00441858373073b4f3ca2f92d727a2003a1b9c399202e01fc80280f3003e00940c680d12766033c80d84bd0972407c4b6901881d700ac1b980eb255e3c4c80740eb86e60e740158643054e0ab4806901301d6193a321c3730cad0e761cc9017003e00940c684b5094e408480d82af24d10dce0158373055a0854191901100fe1914802437380fe0524556802b06e64ecc957901b201e1d74150899105d64ea21b9c6352026193481086430732405c25a864f201a055c1b88a3882af0e6480b807f200a01bc0c780f300224c8c293901d0a5a407c02a93cf02ea4f5497c839d06e6055a327c399202e01fc802806f031e03cc00893230a4e4074296901f00aa4f3c0ba93d525f221f43af837382ee0ef41b946438732405c81084b500fe40140c7806f00aa0044079802d005606341858335201e4abc10a934b27aa517c066900d25f24f441ba815d0b0652cc80c83d31272106c336901e897712ec80d45cf87860ee229bc227201d105e03f9005003e00940c6887501e2404ca5a831520150efe29b8002873301fc00a8f5b0866000a1c3c79312750cd6150802b26dd084699180eb86160862054c77f02ea1e940e6831510320aec3af407f80fe02a481082af2016005c05c82a5201e02b6113935a815302a403f80ff200e01bc08181010022375c6ea80ad201e0a840758211066a193c80b4335a016015c25a93d527660e6480d421181d601fc056900f0542402c02b80ff200e0a7c80680a900de004419a93d51042019c7ad40eb81fe401c03f80ad201e0a8c809829f201a0dd4150900b039a02a4066801101e600b49b092f9048e0574337858329664062056cc59201602b47ad802b0202040c6eb8dd50462404419382190ca24d5a056c07f0172249a054c07f019a03fc803801f004a06448098015116e0ab47ad8e31201d01fe012801f031a02b4067807f202602a48058c59201e38ec7ad822920220c941e18c94815b02ec03f90130152402c62c8879201d01fe07f9007020203cc015838900fe03ac98882110996131480f901912720dd4056421180fe040c0808dd71baa190c351807e81d701fc05280ff200e0644054900b00ae01bc08181010022375c6ea87450422407c07584a7094a405c80c85470caa4cc2075c07f01fe401c0c8806f002202a48058057014a1d14012801f031a128c0678211203e406c34a80eb05eb403c1138f5a842312a42598e6b202d029600f8025031a03449d980cf097e406a03fc0ff200e06441c4810101e6007c012802b031a408403f80d12766033c80d84bb097a) (ReplayFast.packedGroup 6 0x14c0a9807126924c7c49d93cf0f4a517c3bb81cd020e19bc1518699048e0e548094153815200547ad82292022403c4528dfc825702a480681cd052600547ad82292022002c80d93b3201e001c02980cd0946131c26084c9203e406481081070a92065c802410780e24f3c3d2944d20f102a600a8f5b04464024054900e8017403c21780078256055c095800b00124084003818d00be0a8446194b51e4e37ac03b807b201a401c80c866f126a0dd4083412b831e002c00a8f5b031a375c6ea8223059e0cac804400b800e405c001818d203604ac80c800b201a01e479394b52016059402e9005002a3d6c0a980fd0532041a0a9c195020d002e80b8003002a3d6c80d812b203252043fa92d702d6002c80582931276057407e830b045240145cb9010801705ac11c9017000600547ad901b02564064a4087ef1eae001c0c6805f0542230c00594b51bd6408403b82970cde201c80380fd02a624d20b5c12b2032405c80d816b031f4ae4805416b8472000c00a8f5b29021fbc9b081cd052603f411480af202240846fe907905463b5a095d0172036129c00a8f5b2766001c0018053000a063403d94b5201605ac0b2900d04520b4c0579011054640848098dfd1c224d1498f8419100614741858315025505ae003818d00f652d40ab415d894e00547ad93b300a608e411490110786404c6fe83151c224c7c49d40a9853e4dca006c29f0599001e80b80cd02ba0b4c0ab94bf0e3a000c25180cd018e030400a8f5b031a3f4c3269021001a406c34a84b9203e40640b580a9042627341e3900d20260a5c33787270d321f84003416ba6962ae4142400d819a00547ad8245203e00344e6900c82bb033416880cd002a3d6c0ae8279201208bc924901082bb375c6ea871e820f0f1c8094003820e402c0ae80af204218ec001901682cb0a7c1694003820e402c0ae80af20420a6c0c68061085e10cc214901b202a05947938003201a407c038811c800706340308f27201a00547ad863502d6000c998416ba036063422e85ed0385059626384c1203e4064039811c82bb041c0abd00b002a3d6c1148876823b10a480a8433203a00547ad85330a01041e31a82a11cee39fc7a181072036264416882850cfe19ac221929c820f18d473f900d031a1a6c81082a1122e041c80b80151eb600349db901e820f0a8403f84ba81e74a9410b40eba68a21ac20a40ad894e20fa054c1970332409203fc07f099202861f185d080ff03b40c68916804b06342638025054203b448b40258866131c807802500060b0a035d3b3055a0a9c1579013201a40840ca80711c9500969d9802f079a0f5c1ef90152032129473f8c73201a40843558d56803f03b480740038a8e000a008c0a51e620c9c001400f824a048c29a853f1a210026004900f097e063400a80ef1eb6089c805800b855e193448b4009888e3d6c221901d027e1eb2003c2a1042a264418594aa800b0e6480b806b200e001425984ad094e407c80c901b0b2e48e2002c0072042002c8058005203e007c012801524b60bd2003c0a1000a407c054900f001e01fc802800b201600240088399202e18ec003832f202502a600580a598b2402a050c00f0016402c1cc901700fe401400880a10152408431d8007014a404a050c0cd001e002c8058005203e0e6480b807f200a03cc05093b3255e406c8078417054a0a7c08e9021201a1db431d84508153003c005900b00fe401400880f305620aac809900d032a0c5464b400f8016402c002901f0732405c03f9005031a1474293901d001e4ecc95780092036403c06685f9082e0a9414f85e32042403431d893b133e03aa007c399202e01fc8028527203a1474005900b000a407c00f8025001e065480980150bf63d6c0548227201e391c1e3896481530334458400f8016402c0ab9013001e0296151879a801f1474056807f200a002c805800f06224044185815720260e6480b8527203a01ac8038055002206349ea93610412029480783c31bee0ec480683711536096416740a5844e193a007c51d000a407c0528107204202a4265940b001d055e1cc901700fe4014293901d0a3a002c805805500220c540528107204202a49ea800f0826002c805807f200a0154079820b0e7e0194327400f80fe4014008805526924c7c9a2800b20160e640079016820f0294005900b0732405c03f900500aa004431d839d015b001480f806b200e007c012818d00e64064261859719ce033a052c0a5201e02e4005900b002e02b2052c00b20160e6480b807f200a015400882a5053e4084806863b00e24b4449d400b800a407c1cc901700fe401402a8011031a029406682a7055a0a84157900d2026403c8108071032a4abca2f80b101d6002c28e85270bc617ec80e400b820e01fc80280a50542403c95782ad202606540054107800a407c05282a7201a0abc810807100220a8480792af00fe401402a82ad20260654a2f80b101d60334079802b031a19b410840eb80d6401c1cc90170b06165c4039018814b01ac8038107005a005c00f80250056375c6ea8215042e191c56b4009803e00940c680d12766033c25e901a800b00ac002900b00120ab49b7800520160024156807f200a065c1cc90170a5a01ac803801101e602949918071201a0df451c40a5805603aa004c005201600ac80980a50012)))) (q (q (ReplayFast.packedGroup 6 0x1b3436286d30db24ec23b6c7330e62344a3b1c3d30b411b9637586e5178d1d7e61d8d508cbb066432e434b869626aa3aec1a112651d162d29152811b186c046424188ea09022efc5ad0bbd1cfe253886c814f4bdc053473d8b662c4a380c4b91b6d1a662b78d92875b13ec1d6469585d63bd233ac711121d185e174861687af0f5c1f085188cdb07fc10181d3270109de0708b92802309dc008465d853a4fb232cc59724bd195e1558c068cab066439388968ca3111c22087dc8c9f0ab410d46478cf21a0491546458dea4e12321c43b04d104fe0d0813e8c7309942a8461f8b52179a2fcc2d7283d178e16e8ec08bbf15ec28a45d188421bfc279854a8b9f1a0448a45998c121fa22c8c7c5102116363708dce8ab3044c0be42fd8c3e22ac17e45499a9e054453b449f893e360c3478d88893f1a243458d7e88cb361c6c786871b190fe62d4867d08ca0fe424f433f867e048a0b1c5df02c5151e0f381e916bd0efe2b48cd684b70efc12d90268a6f03b40e14533841e046c18e431182360c42280c21b055a0dfa17ec2db05f913268f282fe89830c0c366870e897718248ff448989f64b0a243c2311f9d120e3e182fa88fb10442a8445f894e135222ec1ed08a320ec3dd810f821e187a20dc1111585105e2ac913e88271c1486c43e385b63b421e9c16d02e6069c2cd43bf80fa096c8778261221d0ec605c88ee874b11ec23c9208873b3b9c086810b16790e66070809c870f154c22584b908d10dde2578e1c86e7012c0c5437187da4c9a19dc67513520dda19acc1f03ee02a2197cd1706571cdc69743298afa436218fc2e5024d0c46085834702864cbc45142f583d6495a169c71d1a86271c18342cd961e2e42153cc3b1ad50a6e0158017040109b60f588dc84af1b9432f42478d020a1a122c1f51b3d087610e810d0222282210eca4702162d0210ac215147a042c59b4215821a0444500418f9e1e063c2b4856b199d084625c84831cf5082e03d84c31c89082653a810b16dd063e787818f1a290766270924e831f3c3c2b38cd4831b063483d911f02723e720c6c18d1f0204cc861418d825e04b47f3416b8b7a34ba0aecd030b8634d20abcd392502353a0a9c2e71a750096919802502a641cc09d8f9282a704d40988f76827f49ac2f441378d961b6419d412b8dbe279208ed1630c1a1fb2084d00120061c9c7f841078dba1bf494e921106760f2c23e8b8f034502fe1fe9368815319fc31940a584764dea050c1f5060d01fe38989f080d71a045944025984e04dc09f8f1c803f12a40cc87e4802b0ac497f401181c6012c04d92351611002e244927a800f1264340926f0b521282002c0e304da38f2001c005000603b42c8900e800b001400584a9203e004480b8007002a3d6c1df8c028023042400140058022402c0028007200a000c05c80151eb60634099901106464c241e283b11b3e0d9a002c003003e001400a8f5b045a089c012900903a2402a012c003017200547ad8227042a402a002d0130022402c035807f202a0014038900d03b201cc80c8003016a4ba48048025201e117c001407f8006007c035806f200e01cc80c8071201a000c71380a125ea076400180b91cfe174403f40a1802a3d6c00180bb1bae375440482311cfe404432686470e020c7c81086db0c721664239833c80d7001c80281950006034405c80151eb6014c9a4934500160094035900f202a08b4804896f1cd201fe80b8635015901ae0039005002a3d6c00180b5016600146eb8dd5004a403c0999011063e0ca4035845f201101ae0e8885a804b03b40014011800600547ad80ed0a6d001e00180ed000d003e13582ce8017406c0778002800f403c052900f002a3d6c002818d02460c9c11890108007000c05280151eb6000c0038289054e4034116900903a2004480d8071017e017c0028dd71baa08c48088025202e003c00586510011009600a8f5b0ca60474012901e801f405400a8f5b000608c48088007055e408411690090022406c25580cd00a610441e7844b001e3cc4193900500d64d1420a851d0a5a22c480f400f802a3d6c0298005031a375c6ea86350c8e1fe4007934500d64012008c007055e408400180151eb608b48048231202210bc2218439202e407480a858d0021002e02f80151eb600146eb8dd5045a08c4804901103a23cc41948009809e18bc431885a800f017c00192af002a3d6c029818d000e406c989901900e6002c80b84ad07a608b41188009201240448108e692612215c19382910c6a404c8028195268d002e7358007800600547ad818d1bae37540039017094e002c31a864d0ca2191c81082910d5608b411890092022121c9848857064e1a5c809831f200a1c9c36d8195203e03f480c84c30b264b02005c003002a3072003c6530142194c0c684c9122d000e80780070016406c001900b0542194c03f40038016406c807800700c206340958003095612948109019054a01ec067400382a604ac054900d052601c400a8f5b04524044005901b2766403c00380610006014c0c69349263e24ec185810720420a9405780cf02820f0c9554107a01e000c054900d0526002c80d93b3002a3d6c029815300e24d2498f893b061604ac0038061000a0634083901900f6033c1519013062a3dca083d00f000602a480682930016406c9d980151eb6) (q (ReplayFast.packedGroup 6 0x58e27d8162984f4c844cc486d94d22ba40408cbc86b30d644364c1f816e02ec2f34c1da68a3842609c6e10db61c5c28a47418dc21c4427a86da814f1d0405346278c4e33722f4c1a31e4516862f481a70b4130261408bc105050efe2b183be94bf1ccc52f46bb8d764f22601c72b1ae11a563988e0a86731a5419c461589fa1852131c1e904c52d065a08f1e97ff16bc4a14bc18096080a5cbc23b1825055616c8154862315841884b9185de24ba5c7d3c909e21aee0a886ba8efb20e43be8e7096f71c741434b5f83ea07bc0184b5d833a04a25a9cb5316ba11dc23a905896bb47a423d905a96a741748fa847923d52d1e88990f3045a3e4a5a2d16503152d0636c9316923313ac48c4b3f812e126259ec16f0536367a419c1e913ae0aec9114013802620ca49cc01312710cd600983348417004c105461580261852169c01305a5216e009885a8013004c0044b3780264ba200ac01300292ca600993b4964b004c9444b138026307a582c0131e692b5e00993749573004c9474ab38026496a556c01321950eb600983ac9423004c82749e180263c824ecc01316f5272e0098e58938b004c5ff49bd8026342226dc01309b526ee0099290935f004c4e5469f80261a7a4d1c0131e4d26160098e4692fb004c70d497380262f02338c0130ce1033e00980ce89cb004c2724031802600c24b5c0132451259e427884692b34b9441c49438d023a42046c5cf0119246630486f31649244e192930a9217369c55949098d02217217ec60905f9241e45589d691f304448dd426384c63a52479c681012a0a12131c2631085239e015932888ff113423f48df8cfa493a46cc3232695231e1be92e682cb03b40b248bd81e252d2441cee302491dee33e85f38b5e3a422f8c2d905f50e4e36c877a84eb292c183420d860e1b649bb40c7843e3692061c2dd041a0e4c18c40b5955a0c1a02fc569021a201202ed09d1eea088c845401380ba004c1a1894313b2234c061805f00c315fc94e405f9422246202ec34d0025016e04082688027276400989e100ba016c012401380c202d44a1836506c62784333805f0026231c46c88bd041e031a02fc96712b2031c479401392860d8c1b280610cce278402d811100be23e42ae8f830792089c009405f80be3a748544061816a36ec4a1836506c6018402e85750df6381c2a884e90cd217c444185f304ea044448486b705e9220e46f872b11cd17ce16c82748be325ac395897284eb018402d811105f21f043ec850d07d617f422540b584ea02d4061c9a301861cdc4c240b58afa02d438786cb0bbd02d633489430afa4a743338365016a242c4d788d9272626ea05ac94306ca19a42be929d016a09d42f88909117a182417a810b0372220a2f8c20f018e25f46f788c6818f017c02e811b1d3a442205ac0b50cce26f439589c4816b13a44a180c7016a017c2be8907253a2ae44d180c309ce1cdc2f885f3252e244a55cc4e90bbd2ac62ae9278955b1b6478f4aa38b4e368a54dd117217129ae7858f8c94c704ec09a907094b3088c87f425b98f6410409a825a949f0d0436c855088d3160c2344a4b8db21462470c67f13e1091e470912e80430254123401380be016c00980211fbe46441118db322dd291e9bb8a2d8db20c124f0c57f1b75251e4a391729287250c39789430e722782508c72b122528261128fb694031be438749478c7645da4a1c943128d27de1168fd093cb238489649438e56250a4e6c4f50e8d271e0278a6a93570b7416d8b04933f16d428d498d821a3852418c831063925be394924092db296452785c714c524e603b8e5490db2d1c4368b528f631ec482e80dd20a11ec606a80d72391098e3d8826282a7165c0a9459380da01cc81b433d8b26130c19e415382a60dfc954493595ee0aec64d4419896a106234bc4ab05221aac34b49338cde0902372c6e90dc9249e252847709a64dfc04349178af2243e2d6851a921b0e5460448ef879e22ea470c8e10a5a149490248e1a40e149c90648dd9af61cac6bb48c38a4e21d245dc059096a4d1a45bc72911671cc466448a581ba1aac93648978d02076243ed1c50a4e444a43cc4a70956129490a403d807a05e470f44d989561aac26c47ad8f5a153a249c1a10c090a4e30686870b11090e2498b92826707341498242825f04cc7f0812f1ef104ce0968133217904e683a911902723e5243bc4c508d521d639f8b3f148920ce03c88ba8f2701bc41946918d221e4c51646218c1207ac310486d96ba171c5a4486b9a1a3562432c1e92669218e27d854e90b31cac50d485794f21cac53a4849916a34b241fcd2d0e5634c241ec4ab1d7520866ce8002903333f42b38d6a893f206424f818c903333dc184449f860a0b94950843488cb127c2324807921a08da402c3ed229247fa401c5230a4a449a1a9c1eb23ca0d4a3e6c0bb019606f21a9c35312051e0e972878286f3111c250434b86f21f341a547ff9ef204d483a47f9842e39fc150827e8fdb3b1c525810b16891eb60ce87ac8ab3054494592850ab11a4634887938f2628c41ca8a108fc3334463f47ada6ce06f23d1d3ab021a042c5a1479ba3fa2c721bcc38b06f11e4e1c6838b143d09b616d826c8f1f359c2b38cf88f0303540ad477f885218ca14cc5d509c2181214ac299052a46223bdc6cd0aa11dde5518ab08edf) (ReplayFast.packedGroup 6 0x2f1446d8a1c911322244b3932c972f31545c48a2b185e308c62f932d17b2236a5b6c34d16d929c610c8f31271d1d7e1f6875e949b13b42758a4c94db20443e2831c94bf1cc45d946e986120d0c3744533868614ca52dc3ff0c65295670a821a946b0fb4655498d9b12317a3b6c60d09d62e5a374c18f0dd21c1c439881321d6297c4c6876c94531b8c3168c5882db032c0b64871821a36fa299c5330e620942299c6e90e0e21cc4388813104a1f14398853314b628a46ef8a7108a628d2514ccf308a6328a299c6e914b614cc6698ddf14a914ce2788a290b1e054450d853314d9296e6838cd9131a296a04dcb4501364b8a6d9c8e31b65345639c8d7897632ec468a4d8995ea3a746c4823b22213b36921850c95630fb45584e599cb2331a763c4ed1b7d3b0e05b816c9d7720848444eb38c162012610c6090c7d2e561f692da8137013404d4a29984228a42854b7f8ad213b4766438b87162dfc5ca4e63871a0e3c5c34dbf87da40bc8ff4be395de36fc0d483808bc731345f185e31a3d2d2660383b986fe3d8c1dc425196920942514ca29021a3082667cd3102362fda5fec49303792fe65fe8395071e2fe25fecb77071a2e3204dc09b168904e609781388137026c05b92a882af1cac0ab4b0f819a44121f4c6d907d10e2e6228c8507162f6a3afc4eb25b50b3673182cd072a2c3c5fe415d82ba1d7a505ca0b050130963958cce96f33094465c8cb071a0e3c5bc493d917208ec49e4cdf99be33c274ecbf3023634b274ccb9f0e562e7262cc71118b139de3128de507da32fa738c2c30895159667d85651ad12bce5798d4099f334c467e88b514f1212667c8bf3109229d26abc6871aad39ae7ac859c9cd333a49498d3e9cb30fb467c4cdf8e5a337a61dc72d17ad0eae1d58f2282bb05746a385bd1a4d1d7e0ae8d5e854f30ec153875f0b7a34c272ac6cd0db2391e2a784330aa934469d8827e93bf277c2a841f5861207d46884e1b8e2e1c4438a806926fa386a722d11f23c20c548cd43bb833e46e41dd4e3da4de24bc01692c88c2b3be430a80309c7712cc2548ff69ac7358c86890ce9c63089c83642d39ede087c7b8427585a609d2713c1b921b1235e3fe88d69c3f4aec73b83ca829f1ff40a74e1d9c2a4ec2489c72b19a517a648985e893ef27dc7598fc3044e45ba4fbd19113ee457a54dce1d044e2a6a70ed0a9025a44221eed23d07b908a67dc8e1d044a08a47ef4e1d9fa208c48c848cf9f36233c8918315233d386e2508e7a9c2b02e406481be9c23511c0df4e07846208bc11491569bfb0d0c184489191223a526fbc35f0ffa05026f0c72b199536de29691f282d71cdc5ed415782d6055a1f4c6d707d1358666a811b176934a63958be497b31de44084bb182362f620abcd131ad2171c0ab416ba50205ac0ab4b6d976227a41b28b6d0aae375a5b6c36511a6199c6948b6d253a36dc34d9121240235843458bf1023634aa6b0cbe70236348a694c36511a615f42bf92eb1bc235845388bed1a5233cc6c585c3116937862bf8de09bab046c6ea4b6d86ca4a747428db717da2db46944de18e6e41ba6ebc70f0d9a0c126ead125223e1aac8894dbb821a2c4e30488048abf1c442af49bd962626f44884861892621820b3c167006136ae344868f17d12ce608982fe93971ad428649c180f201d41424845803652ca2fcc70710e6182c2fc88448fd3183434787e88abf19fc36f89c089ef1c444e0427589ee09d420689c48ab7156c59a855f167126060fb88c513020c0c1fb840713951876305861c9b27165c0d3933e9a67245c6c981ef0169337627a8f4d1d85327e2d68daa93c307dc20180a092df27844b74a4783d6471a479c02102ca23ca4f0ca4713f60fec4f04a7f850a41841434a11993e134466e453385ba14ca4e3c227238501ae3ee8a1100d525be18489c7148d231e0f581e914fd0cd63668d3282bf1b8c0d840a9824e04a4080815e8143238c19a80a90dae0282046c5b7011900f606b803c89b3037426c48a992de4572106c9fb04190d1e1a388a8834b0694463475d81de1d722c9c06f0b25028e38a828701460a120a5c06f0295041e1b18106960b1c4c582435786ae0bd208ec68f023920f6148883c8233035c08c442d896610b219ac8c5066927864f083089b6f49f40934db38dfe1084279856f125d368e6c988ae9b3b0e542f14d93880a35ae4b586729a7715cc6b54ce795de34ea106c20d26ee07ec6734b418af206e45a045d18ade17426c6c569176535fe69784f11a9d35ae27d85d511ed2d262b1856919a5297e3988a5e8ab715942ad8b489aaf1a246b84d0f85b22e1a680c56f1a912e06202851a90d7340443541619e4616540b092cf019d14ee29d8b808c4f45ac31346e98dce1ba20aec15d0b82343a6a1c56919d934ee89d854c983331a41c58c189a6b00b427e892e9a671b64172892e9a23272c182426584ca153232ac4b70ca9343614d83069a130b8c1834d0387da31a25cbc2dd172d1ba637486eb177d339e0f9896a941f1a045074ce38a923182668c5a50ec51cce3998bda999f1cbc6444a9782924e722b5c5690ad6338a3a2c573152e1d142354cbd819a0b0a64bc0ef09cd24ae382892a814f029c0344c7b81720262639d331093131ae2de8d5e98b3169438f4c4f805e006c10040f3826e03ca435c86b1a65))) (q (ReplayFast.packedGroup 6 0x225c1a186fd0afe1c3a44bc3432542225a083c713020d22fe1aa835b165522a616282bb150d181e0f585088b1707a43034337a05a3d4a079c6fd0dba03cc19b42318006208413090ae845f422c1188f6e845708ac1178f74880f101c2c542218442381c5048fb2844308ac110822f1f8d225e1aa906690db1cac6784851a0ce212608890e0826f04840d081371b35041e17383a7020e456a1eac283050e074c1ea481d8ade276420293768b17162c5a84815834639aa19cc6d50db20ce23d2d33b0e891e165ad89b31685077e0ef8a0a89c702ec2718e708ecf3d4428447338fda1cac10e46eb80f201d414145f984963aa2049c0930802225a048c5b7012239922f1c2991c51153e88192a887fb2bbc2a742998e0a43640dc814a84d300bc81f425783fe02d20a5c35d029505c62d4829882671e94099414b82961ca413486e30bc61a040b886eb143e1ccc37586e510de2edc2d7891518b22e2c12b8569102905c638290d90296178c34082690dc61ca42d78bff02e21cc42fc83fd0f0917e630586810dc616bc48a8c590bf2318467d8b7f1a9d05c653981712495178e209814b1872204c2f1876690270ff448b47678e0a43a41da856910a117e65db8bcf0ad217e2134cc3904d21d9c9c989fc8ecf274c134c14b04d216cc370872910261a046e785cf18b21d9c3548705141a2c745aa815106d63972409ce4f18721ca43988bf515ba2bda134cc391c9e204c9c98a5f04d21cc46c648139c9e30e49c98731143505c638f8c5902e205446a5478da1d215a412a4785a46222ba0a5c61b0295158e3c581808297104c45b835d0f0a1ad40a585ad0af22e042b181ef117e35aa2b1c14b0b5a1e1435a857917021ca4398918f05363bac53b83b5010236bc59e8ce302e640e42b1856d1a5d1e1639487671c9d1db616d8d0e8ecf1cc43828bf5272627a23a2c3ed0a1903e6043876701f11ad638286b519311ba60228b9308951ad61ae80b48d631ca43988ec28d5f169c66e469f868a291a19ac2df0669195627d87448c870a7432a421582ee085208ec6ed0239004609e801086af160478340b5882606e405a87290c861c1439889e914ee182c0858356816b104c72780b51c9e190c4cc814b8e0a1cc475b814a8c87019434a460783d62a1a2f1c7311d6d02d62bc80b48b2307ac0aa456580320862298c7310439103606b8926813b0e3462940659c5202742098d4500ca351429843fb881a0fec4de453180be11fe1ae8254880f067419b43d5874e42021dfc0510061095638287311bce43a410e8254869f10e421e860486371cc42b242e3841e33c2134c11304ab1ac47be8706839f190c3df4145a2ea3fa411691ca814345c48c9821f2385017e02f8145014101963948064828b017c462840707ee2712032c56900c9030e0dc8e2880bf017c714809d8e0a389a02fc05f0e0a266464c40658e6233ea02fcd9f00ca1c1402f8a5b0d9e1dec86c406591ae38a202fc35d00ca02743988729018633240a28729039e287c5db805f0ad21abc48541cf8dd6052e39490e90ad21ba20a2c72911522f944368a6919da1bac6a1870710e604343c288130302377c0a48dc71a81030e032809d1b6619aa04ec7310e522fd403286990cca342410c87310e5243a486c8d8514ee15cc2b4810d041e42a2032c3070db20b5c17182e5077e019404e869f1bfa1cb40a2814b024e1cac30381cf04aa0c6c1348a9f174e030c0f483ed26310c6e2c0818f1762266c56f426984d2295c6558acf146a07a4040810d2632143476686b508fe3342134c2691022236c5588a3684d31f1474e831a84ab29246528ac91ac233540f480810f8e43d481187a926e24b4c13490ed044e3e2a0e7cceb1a3e299c2f1859111b5052e3958725109105165c48c4d184630bc5578c1703d20fb40938a2b02360d3c87b40c392ce2ed204ec3bf04ea019418382e505c6049c3328219143a09543958b9704a211244c64065877e0c1c17282d718c629e46658af90102030c03281271af602741a78aa31d19030e1df8a7919962be40408c63060e0b5c13a80659a6233f42758bf70dee279c53c8ccf069a33e408688db0aba204440d87c5103a1d0c3ba878d01860c7429883d5028a06040e784b300ca019c0a54533a2c245c21dfc5330d3e0efa374c73119f6242c45b43bf86ba0efa34fc3070db20b8c6d190d88a670c1c17286d90cca1a7c37483090a66334422686e50e5243a439883b513d234bc5fa8d850eda318234fc6d705ca0b8c34f86330e3a292a66accd51b3a2ed21dfc7290dca0efc8748731116e242c7054d7b94f2332c57c8ccf1af63b42769c73118c128ae5c48a2b189a30bc5578c17023607a4768c08120453a366318a791aa2333c6bd815121c935ee6bd81e915f12e5e232869b172e3b44746823b25613b468c5916704463f5a761c5631a5d36261ed8a209a0f1614223849883c7078c36d4a5b8cfa296a0f1c1e312d5027604f809d002e3b0a679c58508e20a0a66cc0b72529328e9b181328e8f1d1c7fe854e98ab2b547e6821f1fb91df63be8e94967b0b841c28f63167928869318a2097df0dcc9664bd99a4a083c5e14bc5978a16625bfc2dd16fd2f166e989d68bf313b42fc4a4da6d60c1a444c453111128d651a8cd49477293451d84f114792db6114830113ed28765b68bee92cf) (q (ReplayFast.packedGroup 6 0x1fac7ab9379036a03bc8cd828f05220a2c8c99189007641140f8845b10d2160c2c38177034a451201dc0df1f9203bc8cd8429232a00ec23a83d104820fc4116877c82cf03bc8cd80d109a611d40f8405580aa059a0fcc0ef233613648d0864b0d490156077919b233e12a4068806d03f2440402a81970fca517c404876b09a611cc23d8477232a46642a985830b9a1494213919c83f303bc8cd919f095203440738fc900a607e43c991451f92068c29e8211a33a04ec84f41f981de466c068880909a611ec0f8c429232907367e4803500a6463403680ef233612a406880b908ee1034269825904ba202411091890f26007c716914506fa464a0dac0ed2319059e07090448267039c7e440f58cae4622043c087010a09740bb8e51231103c637e829906a101ae15f81e9069a083c92389d6802b0f541e5400b8e2e1c44389806b08e619fc12c800b147200540f8826b0c5e09c4840936d15561284720844d24de133c2238723268214ac9aa84ef08b218dc25a8041047e1e0200ac6d30d9e1b1c36883ff150d002e367840b0e2201ac33f8015050a37ec215800b01e9005638b87110d9e1b1c035867f0c5e47bc0b3801505062aac250845524de12e407884470c6e16fc06788bd26aa135c151848f0cc2113c31d837527fd0056317871100d611cc12c8b09002a4b64223923900d214ac9aa84d70b92180c9cc87b307a20ddc450848f100219bc0994015811e01ac584867f0e2e18bc8f786cf0816096424b81b50422494c388926f268211349aa84d709de172c3919325091e18dc25381cd098a0054227837503222b420dac7170c5e19fc24b844d00d62c2434281b50f6633dc295935509ae13bc22785cb0e464c941ba819103f106d638887170c5e19fc24b926f089a023c0358b090d9e102c23992530d0a1b1c367866126821aa4364871326aa13bc2e58723091e06d43558d050c764d72108c3c119ee18da0fcd477052d06d641e85ca82cf032c0b3802d033e40f20b3c67f0e2e18bc8f786cf081601ac18d816716120f3435486c9003a1c44239819f03420674034831707be08440da81c10bda1614277844f0c063e642e58e3b264a007c3a441b5833a1b4436381a10aaa067c034844d062e06cc92a872326aa135c277844f0c06172c9928375103e1c820b3c0c90c5e07dc38b87110d8e1b4433f8283155612841ef8991088e48e40ce92490366180c2aa85290cd20a9a035c0950b6e19fc36f81b502ce00bc016801b07f201ac91e87131689059e0da80950cfe1b7c0b384dd247a4bec81e4167812a19fc24e81b503f2033436f8167141a1c241898ece83f319fc36f84f716e906d60b3896509b616dc04a86df0c8e05342af94d1005a2d120b3c0950b6e2b2456781f903e218bc1d787dd097206d40d78ab9019e1c24124818b0a9e0fe40b34acf8b6e025433f86df0e3e028c834818a959301ec26dc3ff075d024634084db012201aa55ac10b12160d1a0e7c2bf2476079c0e74ab182a24e824e5c36b1cf1188e31187d91395029616e80a5072a1f3c3e48ec08907210c16c834509052abe6c1872b1b0d2a8e1b288d2953f480c6db9124950f1b7c31987150db529ce2a5854d09fe10d24fec2e113f927968d991d7044e3ffa401c80313ed091e12389e4846308c475d49c38dbe19aa4bec97d16c207ac544497d96c22b9a0d6c1ad12f9266e4e18771028520c616c820f106248ea3dec1f700bd1eae15f820f272e48ea322c3950c890cee1ca833a8d6f07ac96387ab0f7a1f9c94386b71e8925864cd896094d304c47c04a67984a35e24b0cc89057e2ad2240c9610902181240ccf5f1eca087c7b0431b83f207c4018430f86362062186c30d061e0c548224a5f81c2455214bc071052e23ba52dc47b122d293e3818a4e922f1d543f59345079e02b41f88635122d231e4638b2103ce2ad252cc5510a9a13ec60f49418e3a0a14143829f1e310886110894094af2b0c0f38b3a949b013c0268a7e813716d46d78b59133e13e404d43a5874a394c8314a3f9fca3fac2c38faa90d728fc4358d20841b100c1064a4b876601a24ecc6df13b115169969395114512962a2854124c5118e252846308b512962528475101d2926473926292df1c7c417862d189e0a6c0ff885f12de140a523c82f17dd28fe4358af293eb049c094801713e928de37183db1499200e4018a37147e087c62a85271f1928fe7de85271f1528de56a822d044e3b1251ac9650d4a39cc351449b8276126c4e9c13520d9200e4e9852721e229647c842479006091a515c44b0c0a131c98e4a1d84f20b3a50dd0b11faa04b488843b9a6960ee41568594941b0334a4a4a0995fa1ffe3ff813b02623e524fec3b9054616524b3c967031514de9f3853693cf4d2c7a1827e92d725ac28b49d98cfa48ba4e9cc5522d9274625b84b523e112fe25f86a286731b2c19c4857a6be215a4e2c21d0fda1a2c1ce493d927a27424cdc2bb253522be0dc818e8be717cc86c46138c26266c45749bd8d3618da4d9c57d253914c629887a28c2719fc30981f10c65266e36a8a3f12d50d6664b844a854f0d64153498d8e2216a44844967833614da498c931019d08be6f08cc6845708ac11748c58d1635d237ec6fd118a249e9758c98922f186c335490ba50a060a46bd4d90795231637e83551bcd225e1aa8b6e8dfb) (ReplayFast.packedGroup 6 0xca615f81e7100e4a1a18dc1eb0c4a22ac17d40f7841e03da18bd0c30e1a4372189c70d1fb10b8e0f582c5046e11443cc42d5988a1cac62142b9920e1a7a02ac0d700a9052e3d1814b12450ade1ff88de854f15e41944297a5fa4b8214ac5af0b9d0a2e2cc8dd311a10a1614284af096e4852142d21309624872138c81710361e843e18e6084df002c095426b8e263a4212ec6ed0de634c2129d1cd22ee08b47f6423f938e3f82115c04b1b3d08464328ae903ce2d8a0f8cd951b421d5c6e441818102016c0c0878b0f5d02ce059834d03e102ce37e80b281534c1405441f98e562eca0f8c6fd06ba2fda0e6c6fd06aa2c320e5c7a3000506fe2bc8d32836b28b433941a5821a042c58041a38b364aa2059c72b0165065e1078b0a832709241d4838283230e3458d4189a13242ac1118f8482cf042c0888a17133e2eb20adc3b1273d056639c8bf482a72fd45f5868717e1003600689fc828f1cac58541339fda089c8e641039fc63fb207fca71003d03de1a6801e81a7183434780d281eb046c41840ef8a864192075c1e91509038e7d2913d044e450206fcbd515b601ac6ad40d384760b7419d40d184564234859822d1eed02de0cd874681670d345f9408785c62eda042c1cb20f101ee2d085e0807f129c23d803e809b260416840458ab61e1201dc4cb019d00d6333894a8053126421192d2803f00a47e48211003e110c8cd4029803e111c8cd401f803e00a42c28fc8805300ec0428035005206fc2ff8210807700d4042803b008a06f201dc01f0b0a00ea022c0870bda021403d9197094e007c74f8ea1036601147e480db01660e64913909f08e6005c026812d09a64654880880d079e03aa059cea11d3e007c0428045105e1c7c13d8220808b011492692d2810f007c2c28035010a06fc01dc19d00764402042c07b232e129c02c801f1d3e3a840bb81850312427c8a280f7010a3f2406d812d027644048ce819d010e03440599195079e02dc8cf80d32326037c20a851d02520ce420385190b01037e03787ef268a4be49a48e4b02b20a248d0858712e613148cc40d3831202dc0ce871f1292034c29f85350442012c316882f10bd034e09481250666005c1b0896f044102de0ce80b681a306740c9919f016f316c29c8103102a1782059ce9f1d421c7c02680350165021e00f8085031200d474f8ea10e3e021c8ca804d016720d424a82d50441021e00f8185228a427c0428fc9027646742fd919f0bda021c8cc858708c5021e750801f03123a7c38f80851f92036c84f8185228a03dc0bb807b232e129c02c848d04a6291c8c48221132623ac8c940858b0a007a03dc01f0b0a427c7e4813b0866467200fc01f232a11047e4843d042101de2b5878e807f035c8198084803f411423d83eb099e02cc01f801f11d601da00fc0871f92014c23d88eb00f6096452287590ed2203c2f68537003e5364014c19d1d95007e1648259148a1d448c980871d3e3a840d78ab9003e0a5414e826f23421c7c55984c5030e427c8cf91990052451200fd19301ae01b401a87e5003e06540c8919f2202451426180ff15de068c1d6833f05ce459203dc8eb2326021c7e4805301ae01b401a807b02ee21a43a887df05a25124144829f054a1f9400f9189234206540c8919f126644048a2919901fe054c577407b91d6464c0438fc900a611ec06b806d006a01ec40588091eae0b44144829f054a1f9400f9189234206540c8919f126644048a287f7233101ee40785ed1c2101de8c9807700f201ec9559145231212641ba891e807f02cc7e49045231a00fc3f580b31f92463482280b7007f11ec3aa880d01a600fc4b1825904ba456407a91a0816f3f2423d8041268a088484f813b025a467488080b7033a0f3c39f83f10a3a186c3d3812925423cda059d045089210dc8ce83ef232d023e3b88146810f12ac25491a11566467a02ac47b15c221a201dca411f9100d60738fc90422039c07090450866465c01d80bb017202cc7e4898500aa088404381e5016602ec05c8985231a03bc8cd8035079e023c3aa8759268a1fac3b4873f015a0fc44b186f31842374c6f2408f816602ec05c8985231a03bc8cd80d101a60afc22f880d268a22c428e873e80ab038482280ef011e466a01dc0ef2336467c01d85ef233a015405bc433232d015605b80b9017603bc8cd919f12e641142f7919d00aa023e23d808680ab02dc05c80bb12e64114076918d00aa02dc05c80bb01de466c4b9904501ce3f2401a805301da46342f7919d0952034406987550eb24d143b484d50572056c2e2873f010f10f48ca405584b2098412e9159180e462201dc0ef2336467c01d919701c2411407380ed1f92463401a80552332073415b840c80ab039c7e480ed231a0154077919b0952034404384d3101608849bc80d304b2097407a408781de466c05d847308f646541ec846a80ab46840da806d00b203bc8cd84a901a202ec05b8e9f1d420ad414884d9101620249bc87e5003e1e4c0738221032e464c8a28fc9039a440401a919901fe021c239847b0246068c8ca8333270e498c59b403ba33e015401d919907be04cc82280df01c64634148828b2342462443b808f0cae0882099c1330eb21da40fc81b48267467c02a8133007646640da83df0522468443b8473056e034a01dc0ef233612a40b3880d1016))))) (q (q (q (ReplayFast.packedGroup 6 0x161c841440b9fa204c45ae8f8c87a32c0c0858a14868b04ac68d932d1a390c6631881fe822f07ac1f682fb0f7e1f043c886228087199c02140df83d61fc2053c135027641aa021c1170632029c1a2929d0cd2010c06f83d118050f5639b80de87a34a740688043068607ac1e88baf174604441f6831b88aa1ae418d43d1808621b4068834302220b6418d83ed0e5633021e0c31b07da32bc1e8890081bf2fa46b78cef03d604442418e76814f0d1437d929d0cd2037c0538be91ade4e4c6be40df8b6e161421b83511a6a062c32c8a72814f1bec0688365253a1b7433481b9014e1cdc6a940a783d6037c053814c81bf1cdc5e9939301bd029e368871108da38f40ff8095014d0e3e068836520cd0c6608b866708e90ae60f5840a822f0d14068836506864a7408b870b0cd207fc0b3804305720c6454e8ac715ca083c08886090b1617c41c787b886330d1433480d1022e0d940ff929d0686059c02182b90dba0c64941438f85b21bd43e2877923be0c7432084e9022a11f218cc60903d63d142c8884315261f0c08893af07822a340468a90857303443858343253a1b740f3816b05720bfc08881b921c10ae63df879113ae0e3c694416b83ce18d40b58bb311f20f520b5c1e70c6a1bd4107923b10621efc3e087910f961f644eb8f01046a0ad4031801d025a04d44fb84891cd1059e08e816717860ae468e4167871e1cac5e3411d952a1644565411782d618d4068929d023a16141bb8259068a0d0c1de866900861f8c22384370ca206e408b81670b22133a0b3c7e30b0a059c5d68a11041e429c8d98131084a441a0b3c319041e2e845e881670ace134418b43198222058e8538003214621d4850411784b2045c6748be11aaa083c2b391af2366412443a91b0823b0d140688343253a1b741de870b0cd205ac02184b9023a045c0a69237131a025471e80a6822f045c0aac1eb02aa2eca08bc1eb0c12045c5d281111bca22ac1e0411784b2083c16c86f503d6182408889790be22d3c3cc87c7108e1efc029806704660c7418c85990c821e441478117096a47fc4a8930c823b03441a1929d19d22f8424e84d5022235e465d820f136a35cc08e87e908a6211c69f87bb02c64f2462544b981a219a41a283430972164439584d682834aac0a044d783721cdc6ac44d5a53a1b740a69237131a38f403444b983724a74267416b877a4a740688343068a096433484b90e561bb45e18987130634740b582d9041e18240f584e909aa25e45a787990f8e211c033823306320c7431f828f032a1a4c98644d582222d6466944b9a53a12e45e344cf8e6e24da25cc34501a20d0c2c88d20896316144158286895f00ac00b927f160912761e280d089370a1c023866c88b710a44974197832e083c22844598c6a1a1c4e74427a36a476410f8227230e33dc801434581a20d9421340d19bae03420a3c0f717c903461a280d1253a051c228c72b1619051e2288a01253a051a1a2cdd701a21144500929d1616051e19d80f681a3051c06883552189034622d845908a2051c38786cb14023a1494e849b1b9603441a28bc30aba2eca068c2191e62086c7a180190172494c068449b83f22f0c2b08bd6868b083c1a2801e88b3126c22d929d08b219a45f0449b87d611440a38621092f07ac42187c3092b0d5417f445b8e56114494e8a0103f2116a247d217244218ec8d9445b8cd24a745f2845105e6051c0f581cd0991116694e8a0103f2114622d8a0108a2116222dc70f0d96177c22d448d84b62b8a22dca01091a33bc246845b14023a1494e8d25267a2fa2246c45b14023a1494e872b1a4e2fac99e8cf0890f11ac3b1445b9bae116a02dc2bf00b5116e500845a88eb349c3958d2488ab0fb498c8744828f051c38786cd060a280422a839d08ea1c3c3668305084d11d622a81470e1e1b341828a01073a06e40888cde88b72d9c3958b6488ab1c3c36581471402177c22a84599abe1cdc6c244558e1e1b2c0a38a010bbe1146395872d1ab911164898cd6828f280494e833b01ee051a0fcc20f068a0cec00f416b9bde34720a3c16b253a11440a381f9022621620fcc44502d64a740fc4451888a05ac0dc90e30222051a222c70f0d964a742ef816b0e5a24920a3d29d0e1e1b34182814702d71c3c3668305253a2c343658bf5088a287c0898bb70bbe05aa222c70f0d9a0c1494e8b0d0d962d640888bb6884f06e483344239a4230a41c68c74882b0e345c343a1874211147d7440d8e62280a205c1e71595101e2de8a5c86eb0d44422925284bf0f64203825f044e04ec4e9425f84be0dd47d685271f11101e50d8a9b06ea3ec21ecce3314c62a6a169c9f700ba126c1ec813114d5017602e82d3045a089c84343f9a1063db4113908481c7038c7d4821f1f4d0f6624d8ea486b70d341ad8b9c87ab2f844eb8be8844b0f54112925c87ab121c00f43d18ace32821e0c2fb0d7236fa1d7ce950a110eb6304869f03d622b21d4c1eb251909ae7ff9137025a0c5a04dc6690af616b44fd81bf01361a0c135438f868a1eaa1bbcf3113cd0d862018612826f067c09b43518fc6341a12ed2eb168106ae373825c81e303c449540ef835603ba0b0c4fd13bd01063fe8160807f010401f416382c61e242ee816903262c9219fcbd31abe0e3c640433b9e86193c1e5433989e62072199c73705a9) (q (ReplayFast.packedGroup 6 0x74c10184010126138c9358e1509aa496449c83f901ca03540ae8f8480bb0144002804301a20d941a1929d00ba018c08e8161017e0f2406781671a4a34641ce88210d6d05865818b4d150a3d045a5411d81a2014434080f987920a1a02ed29d000a2d7494e80d106860d94002805100ba038635082191e62086c7a18377003200ac05c812724a6096c067cacd023a2a12028c043253a19a402886a104323cc410d8f43003202e425a405181a21614021836500a207940ff8f3704d2012c10181d503ae297c0688005253a010c1b286dd017e2634281870b09aa118436d405d807a0342028c005253a2d740688585007b0f241694005807a001427986690df603441b2929d1a9210a4220892f0792033a003c05726a5001600280d106ca010c01e86690df60d0c94e83c900a2001c02e80630b0a1f8c223843719ee49540738a730aa200640d084fb043205e42ec8375270e358c070825904fe058c055820f21362bfc0f58ba081c31bec36e819701c20b6c07c8163041e2a4207cc32902d5038660a8b77181e01ac552405d808600f4002929d01a20d9433483c900a2001c1e286fb06861b7423080e103fe0174350889b0432086c9528161003203240668e1509d213ec9138231296603e4270849907d6282425c81a72792228c54641a78f7e1f043c887d911a2143456140f9a44e103c34183dd1ac627cc5408aa524c22afa070c043000a4a7406883650cd200f41e480cf259601440038343016e0794798826907f2038406a936b01f2066e854906d026a3dc207cc20f01f2066c5808b0707b20fb41138f7a83370bfc3df87911bca34a45f040f995fe2e8417e8b7681ab000c12c846101a20d9423989090cda00cc0728f711eea3dac10780d501f103961ec8a9b026a38c2070d29d01a20d9433483c9019e4b2c05b8f3107f201bc2308051078a1b7413e8a5f01c220bc07282430916120c239903b0bca107c70a8b6b0d46045e1ec8463044e015c7c3883d1f0102de02e86a10432086c1bb842b003231ea028c435084a033a003c0d107920f141b286690df60d0c94e80510192032c0d0819b0366086c723854d09fa10dc214842f00ba069c0ff800720ce079455391ac80a319a437d929d00a229cc2a884fb016e045a0bcd3891c2a086c02e411781a20d940ff86d109d20f2494e83e5022e0d4402e86a1043248e400c844b07d6489c2468231158a4c9c57541178d0638e442e40b78df601442a884fb0da24a740688a7306ca19a41a183e5022e16143f1844706a202dc6b18c11165e498465641178df6154427d929d01a229cc1e4811700ba1a8410d8377247210ac05c86e8822f1bec94e8a731a6a19a408b936b089612f42fe8c96822f1bec2a886d10d0240ec52c848280a31b7494e80d106ca1bec33483c900a20f141a18437085210bc20e841f08c2033c08b8f3103fe05e410182f100962884003c5411cb6001c6b18cc10e5632fa0d3ca1914de28941ca8a0882f31bec36e81d324c6129427d869b1cb60acc4b980071ac628cc6508c11165e1564656411788c21bec36e805d0d42086410d92a51802006405c8e1509f612d4736926f06ee358c1188ac0819f00ac79b821900b9014635492e72596093427d8f37086e4b0c02e400581a20d94021803d0cd21bec1a1929d0dba1c4c071800500a2045c21b8429085e107420f83c507924aac02e84af086a05e4067816f09f6218c2ea898d0b2e288452f8d6305ae069a067d2ab03260e044b980cf05ae001c0dd913b1ac6069e6508b2f078232da0bcc1a1033639541c0411781a219a41e286fb253a1b749558264816f018c5218a65143228140f5897905b21e6408b823714660ad4340849b1211001694e80d101c6010c01e86690df61b740288179093a4aac05b8265086e10a420e841f00ba12bc55c800507060dfc57781a71ca900161258005077d099669a84af04c902de33486fb01a20d9494e8f37016e099649786d909f60e047fe8264816f1c4c33486fb01a20d941a1929d0dba10a421782ef0db213ec2a080b707010bbe13481e524c6288410182d700960bec00387bf22761e446b18de5197632e42a28ba080a303441e28050849b2bbc1264105a1220fbc849405181a219a41b281ff253a038c37d86dd25560414028838115de122402e8437049b18e42a640518db21b5c17782ed125e10dc214841d00ba2c140028050820b0344334836503fe4a7407186fb07060dfc08286d9125e10dc23e419783fe09340cb908708b20844345854688b307fc85690870d4a151c47882bf213905e60688365253a038c284869b08b2065c85640e38d42226c280403d808600f46a484d101a100f6334804301a20d9494e83eb007a0e740d28923138a0a2a01ec0d1253a1bec214843908820d94021866908b61b74279886f253240d42a8871d0e2e121457792c3007a135c09d83c904ee038c143881902f2262201ec04301a200f426bc3c913ed00f609d8fbd1f823efc7d292ad0fde4de401e82771ebd116e0f28f3709aa13cc22d8d4889ab0e740d2821d1246083c6ed87ec892304ec54d40e581ca4554248885c834b0694509811113f113461b28732897329ec53e8395151512d604b842b013112261e480d089071bec94e86dd0bca29ca23ec3c900b9118e8508f712152429c85290ab026a17bc836846315de) (ReplayFast.packedGroup 6 0x4a74002851d01a200d44fa858500c60d942d685b10cce0d0c21b83c9050e02dc0218028809700d4068836500121c74070805c806b00d400485a50b5a1c5c33380050a3a034494e86dd0096086444d81dd11ce1c2c36d404b81a24a74002851d16ba00f201ac0d106ca00242d685b10b4a199c00580050a3a4a7401a83c5079206ec3008f3103ca1c5c36e870b0cd229241348f37004e4dac0188127070e012c34e844b16d6164c90f84d51ac6045a01ac5ad0bea19a4134936b006a112a004c66901a20f1494e80050a3a2d7433386dd00124cc40348093012e00d471282c2812f03441b2801b04d2495401e40938436033495e4009837606e406883c9253a001428e8b5d0cce002c004858522aa02642b2880280131b7404b929d01a20f140a081b303720f24002851d16ba199c005836506ee02fc28a890f1b5e024c27486cb0da21b6427c89cd07d612043f1834f00120e0450485bb03a6097c06780f5182231445128c3708a60e8207ac6f302c203d4625876d0c3903d634380f5181e0a2c5bb4161970a37bc62440f585262df49c98c34819f14245888b1b162e0a4c58a40bf8cce034494e809706ee06e41e480050a3a2d741b2834301ea200c0678063016e1a6c05f8451161502fe08d80bf073a2714107910c81eb4a7406883c5028206cc1e480050a3a2d74333800b06ca09a467b936b0042112c42e84e504e61a6c15940cf81a24a741bb800b000a0d941a1880300c602dc0f58923000602fc08d8ba1175a2f745ef8be10aba3d4c287868708f209c205fd071043e41b205bc91d034a0e74491820f1e79025e0d981b901a20f2494e80050a3a2d74333800b06ca0d0c1cc81ff012600a4021891d13de06941ce86f701e9010e54c80b702c2046c021852320ed00a60ff8029123a06941ce89230236083c79e813b21f1024e94e80d1000a14745ae8667121e36bc3f1834f0bd600f4066821a80532a6408d81670006010c838855d04c22a0a005c0050a3a03441b2929d001602fc0b185af01262d740dc80970fc64da433486671cda13842dd83c900521a6c99880cf13122a6445a888a819f033c48e8131138a43f204bc0d106ca002c94e80050a3a058c5ae83c5141206ec1e480bf012600f49a581b90cce038c10c84b90032025c12d416793de07a4491416381a20d940059066817f03441b2800b20ce263434085af02c640ea005c00b0b5e02fc4c6890902c71384002851d01a2181424985eb078a130c03440bfa53a0344002851d00162d741b280930cd202fc3338e6d09c216ec0dd881302c2058c998894b00360fcc59f4163923a06944919393140d05860f58989153222d452b40bf8372002a049c0d106ca0172010c5d308ce149c2df400b81a20d94005802100bb19a40ff40218cce002c01080bf0cd2017494e80d11e860f0c1b2800501d61474a2481290126425c8bd915f21f20c540d2405d8cce002c01080bf000a024c00280d106ca0d0c94e80cf03ce27bc85c821f215219a4071805c81d7262454c831105ed033e84b916f13de0afc10e400b800a147433380cf00161c5c4c686dd017e03443858a4906ca19a40138f370012080c025815d253a049c0f2802101d505762178c7281d7001428e85e101a20d94075886b02ba379442087d91ea64382075c73320fd038606883650b0a11c4334849a819f263401080bf000a14740688365253a033c4fa8669086e199c0708923034a03ac6f7839c81c3001428e85e101c241fc0f5886a819f1a040058717131a008405f80050a3a1b740678cd90bc9033e33480ce823b4d2c7a1828081d7147427882151475033e002851d01a20d941a1929d019e03840f5886b1f0a062411686671e8642ea070c0050126425a067c923034a281c0f58952801726343408021017e001428e80d106ca4a7448485e10016033c070846108da07ac49140e18d0216142208378819f14741348f37024e01ec2c287e3223901ee30185d30a4a119a010c0d106ca1b742db86470cd201ec4c6809507922d1479b802080f703441b280bf0cd24a741a180050b6e1b74323851d0152212403d40b783ce07ac20d407b83fe147402e9097123a41ac2929099098e00d41f083df00f5024e2ae90e080bb079c0f582f715523ab45614051a67a4382021c1ff20fa425c08d8a98800b199c02e929d01a20d0c1b28043000a19a402881e5016e083c0498f37024e3cc4067840b07921242067c05d253a03441a1836500860014334805103ca02dc10780931e6e049c798819a812707940318093016f2c0c1e884c91779024e1078f3d1696294468e8d1b0216151202ec00501a20d943348b4d1a324a745df93931a45014694e80d106860d94021800500a201743348b5d078a0f2404980cf160627fc5968b4b041e02dc0868b3501c203ac0b080a701cb04b487c40e181a24a741bb8287007a1c7406ac7e30a3502de4ff800301022a141bb80b70fc6111c21b8162819f4a74068836500860014028805d0cd22d741a183c501260f240678a51177a329c085820f068e000c3df80810f3e2b2c1bb82871c1e1c741a240cf819e164450a40cf8c12042c17a409394a62d345df8ca91a32042c0f5800320d6423c0408315159a0ddc843405d8cd20344002929d06ca017479b812703fe26343408043017e09a40f2834300a203841e48cf70506))) (q (ReplayFast.packedGroup 6 0x32d463f8009020e26cc2bb8c3d19b6267468540e38cbe35449768bcf069a038c3f040eb86263f7a072c1111ed1038e185865f1aa2199c070820f1a8d03861b2866701fd037e06f84b70952486a06fd2190956487206ac0831c2d03460ce8ad6819f0c840808434817f4adc5dc8486817b388c6ca81351c05027e4f0820d013e23f43fe8409117222744cb8955127a370a04fc40304ea07cc0fd82a712d501ce115809e80df3854338406d80da1ca439889e280db01bc03686ad13c501be397806d128a1ab4036c06d00de01c62bf800880df27ac39589da80db01b405e80bf00de0d9433392ed14e226fc39680d480df033c0388f4900e601bc06892251866262c004857112e9034641687d5129a0024039857d0aee24844ad8107052e23d2038c06f00e601c45e588290f4203442848afb11d2235433d866281a301cc037888f1795033e00480cf0aee25da067c099119a0024067857d12bd033e7a9899d103624a43e18107179a23fa05ec06d134e263c067897b09e201bc03980d10b1e419c41687d5129a02f416a40d186ca199c9768a71137e03dc48240cf8012155c5518571019e419a05ec9ad0012155c08380d1120a419c05e897b0ae2033e8708111185502f6004855700de14ba036c0bd019e034408380090dba037c0bf84f701c215dc036889f10fe22344ae888480db01bc036810d02f61e1c3b98ddd11922ad447d40e180de01b48338905114e224a06fc0cf01a243840bf938281a3041c1b2866714e2034206ac0f71235033e06783650cce4bb419d80d1937e03dc48d872d1209033e4d28333134a1b74067817f09ee419c037806d129a1f4c3c58c1b0e56227a067c00901a2033c83389ad21c224144d5894d0ae20e543e7897b0f92026476040d1934a03447a486fd00de01cc038894d181a1f440f287950f422b4c06a8c4115f6255c4ba8ad9137103560f28969129e2b6430389b081a301cc0389067135a26844a689a91881033e39b89a4817f1cb44f540bd93d61cb44d340b78e56323a054c2e1077102661a683550dfa2c2c39581cc812f15fc833407b8e26292a02ec56d21b100f66ae820f17ad00c601889bb272100562798703002a15bc02e803c809706e41b7403d807a1b8400a86991a021c0c27992630ade362407d811f10b623f402783f524ca1744090856d0bcd00f60258699007a19aa025c56f002a1c0c279804b00bb1b3c609404b8ade13cc07d811f002a1b84700861716ae340438e8405138200c201ec03d08064a6401e80150e0613cc370871d0e2e16cc2da891107b6199c30c8a210032077a01ec5711a91005600a856d05ce0ba402584f30a2a1c745268d48802b15b400a81c10ea6326200ac6d3141e0ba417382df002a00f44f88e150ede080c505403d80f600f417482eb00620b9c36984f30e3a025c4d783d324d601741eb8137057a3b6a04bc07b05d20ce201ec2df002a0ba4175807b00621b4c50782e70e060f24134803d0e3a0ce427986e11c2a146413b8d10807b0ba417382df0da61c0c27986e113e23874604401580f61b4c50782eb05ce1b5c33f88e107f618cc52f80150792385401e40158dae19fc03d82eb0da60fec3198a0f11c2297c370801501da179402e8e5480f71b4c05e856d00f619fc47094d90dd501ee2b682e905be01ec38e8203138101ee2b788fd018202f42798f470bce10a4476405d82420cb419088d6809715c486c40438b162b9201ec76f050500ee2fc8678806b1b645c840299c2e386438f4023834200ea010ca5b148900263338008801707445e040098cd203441b2800b0012419a005c005006a00f401180d106ca00140048021253a0d0c0058029006a00f439b8154807b4a74068834306ca0014005800900421f6c0144035a53a03441a18365000a002c004802107aa00a683390e109d600a46a98caf03d6044422a40298de6008c5e88f5305b2046c1078a6c80470cdc8a340218046267c011929d000a147405487e3005218ac214802113e100a694e80d1006a081c38583eb0052008c002851d015200241a186670852226c07182190436193c0ee80cd0e820f9c123838f01be247401e83a907c61e6416a82350ac2039201ec51d10d630fc2b09184806b03443f1802900464a74002851d015200f2014c0230b6a00a401a862f0a2500d601480230da218b44f840298046267c068836503fe3cdc011929d000a14742da80a90dba013c10181d303aa075c38587e308521d04010882f127e2d12011c0d106ca00d40118585008e11c4334866d01a9008e01a80d106ca00a46d78009000a14741a1929d0dba0ef4011804f0e1618bc79b81ff0406049c12c81d303a207540eb8667085210e403d86db0a22217413c804302e60f641e28a0916d61a6c12f82d50ac209ac2138a9b02122292021c1d503a644e493b4023800a147400580090046199c93582c306b100d601a80d1005236bc00480050a3a4a7428d85170e3a1b549828633008600f470a86670435010e0258009000a03441b2929d0b0a111c21b804301f203aa021c91d0216010c8c1917f230a410c1f7917c809700241c7403581a20f2401a40438a3a25b42e18406806b00d4333929d0012295201ac7e3000a4a7428e8b5d0852200a014c009000a147401485a70bc100a6002851d0012145427a85e08013002438e804b0cd2) (q (ReplayFast.packedGroup 6 0x19346e886ab02c236c40148045087a36841408dc904b64d2c6bb832701f61ac2014cdc50d560a446de80dd1b7202b43fa87b70eca0b1c39786968017008401386df0dc6014c0148f390c9a3cfc0b0822d1dfa3a0c022800b261201bc7928df51e2a390c23d819503ad00a63268259004218d401386df0dc600e404880291e6602b43f79379148a08b46ff800b1d2500a6008802713aa008431a871b0dbe1b7438c86e30d56280c0b0822d016a39e477d800b1bda00fc01440b584b21b74371836b0d561b7c3718323064e02d47158e3f00163764701803f821600fa05ac2910dbe1b8c05a8e7d1e22002c08c8df0816b1aac1488053032a07740eb81df03e603f47978473079a4b5479440918022275436e86e31e9e3cb414881f301323c0c1b58323064e3c6c0ca8e488073004438c8045050e0a046728039010b08b47454039807201f61168e9280734d2c37e8291045a3a1c73c80fd11b20c9c73e81951c55008631a802700221c647748dad0ca6193406d8ee11de6008403e8de900720a049a586fd1daa23641938ed91c6a0a740ca81f301fa024476e40398022009c31a8dad0ca63b843268ef31dd201f46f480211cea475436f86dd0dc632644be80f1016a084476a84730072035476e8ce51dca52043a687ef1d7e4d8404240d580a6036c00886dd0dc602b49a2880d06d6117c19183270d1a3b6471a8195034d00e60088dad0072009c7748ee10c6a035421e8edd079e02b43f7876103d20fc206ac0111b5a02f605e8eec80fb004477480211cea1b7c36e87190dc601f414380548043004436f86dd0dc601149d1800b03fe3b740198de904b20082048cce51dc9011602793a2804f110c013804501223a3a068c2231d350116013804501a20352022c0271b4200446d680c7004e368402280110dbe1b7438c86e3027a138403b8db111b20c8c140836904ae25f209ec02703e101162218027008a368406a8e8e8243089c73740d5802239d436e86e3044e058473781351cf20dac1938e2a808b10bc12f80110d7a1b0c04880d51b5a36d46de84391b72087c6d2864d1ba204846e6854b03321c9c02285ed0859048601385fd03e1035604880d1845a02f6008813b1c2502460088dc9045a3bb2013c42f004e0352037c0110dbe1c6437181d1064e4d2c60481fe804f110c0138115025a02f2013c6dd01221b8c0138e0306d600447098327044e3832013c6dd0dbe024433586e31e6e07fc013844300221c6c36086bd0e321b0c1b58121064e19840ce80d1024a0a0c47b85fd247201bc38081851d11048609d8e4c81ab1b7c3718dbd08863cdc6e480d51b323654041851d0a46214c6e640d58a4e020c6ca409180ee36c4221809080ab080c4be40458dbe1b7437086e3008a0e7c0f586271a3d004638d86dd0dc21c6437180770022056c1e485310051004600880d502ee03b403b86dd0dc64f9c1b78fb5038602bc78680551bda04f48d58223274a007a02ac6dd0dc60dbc03b80550123024478340558bda10cc221843d0bf6274478180551df5024638d8719027600a2008c07700221b7437083c90121035603b80110dba1b842208449086e111c2c280d5079222bc78340d580ee1b74371836f248a4bbc3eb8f06812306e445783568023004403bc6e30131004613086bd0d8a052c00893a7078e0982008c14b04c21b140b5825f0ca6052c28e86df0d7e1c6437183271dfa01dc73c8011274607fc6f6804f04b2035477d844310ea3c0a03bc1e502960cc4130832701da097c3298efd0c9a3c3477b811f0242084c150830b077a18d428e86dd0dc21c6420c82d10fe6270455c93eb165249ac32e80911e1202d429c8f0700ee0c3c3448cf482d70f241e38d96829705ac13082cb0592225436e814b01962ca486c414b84c2225436e86e315720dac0d7871b0dbe1b7437087190dc6052a0b5c2610dbe1b7437181ff02d625f44e5416b8dbe05aa130c6dd1931097e36e89c284b71b7437181eb1405090e121868f0d0e35e2123cd6d1aae35ba121c8c51ae508ae4be8e088297052c01441f98c6a07e20b6c0f104ad02fe2d384f5256e2ee405f816d0d5d08760cf8b1e842b328c49d420d8c7647c2101c729042108062d7826e80db0edc70d40159c521c1486c87310dfa080c00a92a10e521cc410087311c9e1bf4394806c802b005439886fd0e520d7c727820d00db1c1c359806c841b1cc42b48cfb193e21bc12b40158e621bf4975801504073af43588706802b06e438286fd002a1e32100c56900db15b467d400780da001a0f9c06d11dd077e03688ba83bb01b432141d780da20f20eac06d28bd073603687e4834f01b49a441a580da4f3a0cdc06d2619035606a8f06832f24d415f82c51579037e25980de83131854307820082ff0fb40f5816106350476798811c82f7079c87d4161869a05820bcc90d193505ce6458d0318e105ae14c869482c305840b3c35d0165058637e816117ea0d6c004857f1875058e3978bf482c31bf40b086fd001215fc26741618e721cac5cf405b83ce016a0aac5c10b8e2eea0a0c72d01e904de39580f4822f1cbc07140ff8af6002207cd33b082d00ee01d8aac812f025c00440f7a67a2f22028cbab00a2333207ac65f1aa203d400487e081eb038c5aa80f5179e197c6a885770afa4d0c68540f581c62d5432f8d510dfa) (ReplayFast.packedGroup 6 0x43c0328a290e0a0ed464c87051bce052c00a88730f7600e4087806503ca1ca41ae93af250e0bfc16b80450d6201f40908ed280fb052c01c810f00ca11fc92880bf27a637aa022c56d00fa1fb43148044829705340a588b6829b043c0328a290071052e01c85a5021e1c44095806503ca1ca41ae92b71c9e030c32a86b10dca1c1c43987a90f76471c50f8aa100b62fd201cc10f00ca0794382801102961ef40a68039081a1ca408787050e6227a48748bf509da0d24332860d19390536087814b0f7a004403281e50e521c1400a8873109e053433288b302ae280c28492df16cd055e008801510e620943dd835d275e1cd43988c9b1b1635fc6309275245905360878065029607940878699002a21cc3dd87bd0e520d7438280c30e62379c8748b3914ed052e0618729021e01940f28705029600544398731116e0ed44f48c990f5229dc0408267047208ec6f58c6082971ca4008810f00ca463c1ae8705076a1cc445b89e914ee2fd4229808102963274798820f003e411c73d846f019a032c01692b7180e05bc1809031070a338a0a5c665021d04f633e83ff244e0762087c10f0d29016602c8082824316ac0b483731099017e0fd805e821f043c37e85e2821f043c2f1801510e620ec09086b503ca3a546b2410f8bc64bac2f1801510e620ec09086b503ca1eec0874121827a1c4c090413d827a178c00a88730f76240c09e81eb0bc60054439883b1d2a1ca462e4121824203ec20941419a76004209ece4f0bc61c14493412182420ed209bc59b0021048671482990dfa0054439845d0e0a1cc49758a02821f043c1d7409586162fe460c408b8cb612b41424059812a1c5404582870b0a0162045c715012a022c4e08713026e29fc00c802f0792494c0fa8120826f02543698585079214a41818098812b33dc02cc05902c214a202cc3bd078a113c03483c9089a1c8c02c871104b213bc147938b012a4bc473d92f30b96128c262820503361aac31b40958e2e1c4438980950e12414c5a24121813214a208cc10d11b615748d441138226192208bc577001103f607e81171c1635da08bc10714cd03f607e8c6d01fa041c87440fd90f60d8498340fb8d0203de2d7806e81eb1c4c34085f281e307bc68440e3a3da47a42c3914e81bb07b417f40d598ee1cac63c400b80160622049c00b012503460058a2a818f002c51040bd8016078a05ac00b1a2102ce0058882815b002c2e7409180163002046c00b049d021600593388107002c0a6407d801619d203bc00b036101be005871e80c3002c36d40518e7a0142029c0090e75014640990d8809f03c4059404b8016191a023c00b1229011600584f6807f16a4008c011196606e40a08d3c8043058401040338d121422013c00b0119004607a8033004e00440db402980160a52013c045008e009c01483630dfa012c07a85e1007e055c863404b80520d8c4694047936600a2022c061005100fe0858111147900a609b8028807319fc2c681fd06c100a601480111a9900a6004857d0afe15dc013805101ea00a401c4027804e025a01cc72d19fd00a639680f6804f00a401c857f0012009a019c72b006500e60088cb101c500a601480e30e5a34e2019c72f18f900a639580e2804f038c08b88548043083c07040118e5203d2005c00b0dbe1c643718011008e07fc58c81d319e500460058449004e0044041851d0052008436e86e10dc61e8c0c786dd0dc6012a008c0290016004436f86dd0e321b8c747897d0b0a0a1a013c7190022009c14380290dbe1b74371822a8053002c01080e70016004438d86df0dba1c6437184b10b0a11041b7837902d9009e2c2800a804301dc0108f03001610dc22484411dfa3c1c77d83ef0b0a37b2010c447001700cc12f800b004e004436f87190dc6058401081ff050600e401f8dc51b4a36c46d4828d01ba1b7c37181ff04b218d436e8fb506d60ef4185893b0f2e4c7c9e887b5058e1aac6e8864b005100fe37180110dbe3cdc0b086350dba014c4ea82271d62007c74b836f1c1a04ec0968eb51c5e10f421983c518b63a9c7558ea31d72129c0568199183900e601980110016058412f80271dd236b475f8e9b1daa00e476e843d017900e631a80110dba1b8c01c8ee1015a1fd496b836b061624ea01cc011086602f2019c02700221b7c36e86e3007207fc0e993dd04b22c64019804f007e3ba46d68de91dba384c522847b122e3b8409d84331dd900fe01c81d31632013c01986df0dc607fc12c93dd04be002c01386dd007e089c7588de31d4e3834522847b0eb2245c3b48eab0276258c32584331ea900fe01386e300724f740e98b19009e00cc36f81ff04b2097c36e8dc51b2236e4522847b0eb2245c3b48dbd12c6192c6e8403980160082014cdbd26a202b46e04021804200a40908da0805308b40634021802236b40688e7480171b7c36e866b0042009c36f86dd0dc6194c00581ff005237146d0864d1ba21aac501858b03ce2b92014c6530016008401380290c9a1b7c37181ff087a021401c86ab00f900e635e86dd0dc61b0c0b0822d1cf23a3c01c8551064e0daa01cc6dd0dc20942014c6df0dc6194c00581ff004218d4013864d0052024479c40298c6a01f41168e831d0202b43fa93450eca203434b872d09b1002e12c80210c6a009c00886df0dba1c64361800b1b8a)))) (q (q (ReplayFast.packedGroup 6 0x280c2768151014a013c0b68725022502960c48a0301fe07cc35d40298b5e326407f90e909c2034c3358029039600540a085730372052c3028189254616ec0a887828053326406989e902da03fc874819b09d602940dc86810052062409e814b136e05442e38826814b066c64c80a5184e0482052c17b02c205b48748c99014a052c0c080331ece0622069c77b037619942c281d7137902fe8748c9921b203fc0c780bf136e066a05fcc9921b2065405f81cf0016052c0e981f102f605b4493812101a627a20c7c1d303e2326486c8195017e073c0b688110f8a063c005814b047e4bac090418f9022208c40b87a103a607c464c90d9032a05b40c7819b03b244a44f441d9839e05ec019814b0e9e27a20e9c665032902fe0ca8c9921b202fc0e7c665017502fe64c90d903720e6405f419583f606540bd81e9031e43a464c90d901fe19ac0e58454832b326486c866b031e03fc0fd90e902fe280c0b681b90312072c3a28811032a4e3440b879103be4bac090862503ca367c558814a832b07ec07f866b03961d14408816d0282066c37789e90f4a182c0f287431332065409082dd0295072e27584ed0282066a0ddc4e1056d06d62248008836711d42e38c6a835702ec86c419599321c4c86c825d0256367c4f480ff1bce064e0fd80738c16093a01acbe30202048a00ac00b002a21ec6f58249037606cc49840158e26002c09581810cd61bfc0dd81b30ae6108401a824d03264154498400b830232640398015024243640b686f1000a43a401984ed00160b640f182f313d207cc45187b90e86183430581f1023f19940fd4015802a01ce17387031932456c6f583a70e9a43641a080330366047c9ac40159932002c38980150e5605c40b0872b029a215c86c89e911461efc3c881cf0cee06d44ec81fa802b002c00280ff0e6e0052005c0731bce0b840ca87131932436401981b31b3e1fec0e5800b002e4d62039cde70e26326486c88570cd603fc4ec81b500e505be0d5816e839700ac176927703a63d8c9ac41c5834209d202ed20b091e14ea002cb5700ba16b42b880050e7506de9ce89e883571cb40b641958ffa06da0c1c26100dd060669b90d882fb0a048fa40bf817e072a05dc0bb0cd619fc09e820101fe1a6c0f789e904e6075c22990da827b095c12e806e818707cc0ec40bb8cd603fc09e80c30176137c41580c106c206e40fb820122aa072c25182590bda075c34d90df1f0e05f431790d282fb11ec522937f101d04f60f889e90c1a03043358361040216ec2ec8267038a075c2c481ee818707c44f4860d09be19ac100867f03ae1a6c06186cf0c2201bc12e8271099a104420f81ab0c7a211c427889903dd030e26f867f0c661dfc1a783f7099a09c412e406580ca19ca05fc1b510ad00ce01981b910ad015612e8182806727a40b380ff00aa4bac8ad8149006602fc6f381e7256502fe05f81950186280c15f8180817f0bfc3e081b50ac500ce6f5823904ae03fc4ec81fb0422182c3be80bf03da00ca02ac25702ce03fc09e89d902fa0dac0ff80552119060e1328b6882fb04f48dc825713b207ec07f9135029205f43c387e711024aca09ec1b5027904de12e826504b615cc09b8ce7002104f609e8de702ee03fc039c073000504f60b380ff027a228c3e0878b036a060a141d0e90f821f646ef41ed83da22b406e41d98312052c5c7819a836b4acc04081ee83631cac0d8413d82421cac0a640ff827a01c407f90e8827b01c40dc810d10ad042e261827281ff06e407f81b50b5a042c6fb80511a8a19cc0df86d118dd042e0dc80ff81fe0764395813d0216043a140d1fb0b0e454213ed13b00f5097e032825f0a290836106920284ef160c2dc42758b06179a139c5831cf509c62c1846e84df160c95440118b3a0042136c59f002109ae2d1801084cf175c00842658baa0042130c5ab0021097e2d3801084bb1694008425b89f6004212bc711002109560b08f3c806b0b9c01a415d88520572129c161168d093e0b082f4848f2e0c676424382c20b8a11fc1610c8908ce0b08232846b058411a423782c208da10ec3c7043908ee07f825c813f19a404f40058a3a0012117c161047d08ae0b0825281430584050414582c20512109c1610a6508460f2899900a908268e8914b0b0e474a102d179043e473a101cb23190e30141368c8c83fb05ac09e817f21cd005600a8a6083f7005446e409f802a027a0f9c015112d072e00a81ca83e3005455741ef802a08ba0f1c0151cbd077e00a8e5883bb005466741d9802a08220ebc01508c9071600a8b9a838700540e241b7802a23920d8c01513b9069e00a89ec833700546964195802a2cc20c7c015198d062600a8a7482f7005457a4171802a2be20b7c0151acd05b600a8d8e82d700546654169802a318a0abc0151a61053600a8bf68297005462f413d802a2dca090c01517e5043e00a8a788187005454440bf802a2bd4578868915f101f600a883e806700545b98033140501b6121824680cb13d4008405f80be2bb41628ab680bf0aec15f8c8e808f16bc023404598960e545f04015802a104a01cc0bb0e2601b200ac0c3002a014401c80150b5e043c33e872906ba1c1439883b513d2011c63080451bce09540bd85570d6205c42a4404580be04f201cc0150402043a00ac10f00721694388812b0072) (q (ReplayFast.packedGroup 6 0x1cac045405780ae1cac00580550eda013c0dc8053013201948708eaf0117045c68940658e5a015e02b804f0372438400580550012155c08880e50ee201940a140698e6e3182032c00b00aa045c032899d065d01965c5811b18610166334800a80af014c04c40558016025c029c00b06ca0082027c00b0afa0022026c00b02360b6401080990012155c088899a80830444072808e8043020401040299fe63f6c3558fee8043058401483bb008200a401f821b0016008405082130892002478c40418082008402a403f8cce002a014c00b009a0a8c01f802900124afc00f82b1026610cc032800b00a6013401f8aa30cce002415182b108862d7423a804f0e5a2fac6ea8d84809f2f4c6ea8d5c809b008402080c90252446401f8029025d0106469800a807f014c8db4029836a002a010c00b00a60164551808107120f2c0768041005200fc010804d00122d740b08449139101360aa927117b50086005805300b22a8c1c483cb01da0104014803f01022d74333833b119e00840d9403f8016095c02c866715460104998800901022d7419d8389079603b401f81770306098418286d905c200440c28669089210f422183091f32079413c82d111e20a2402788cf03320132027c00b00b2199c5518041266211340408b5d07120f2c15a804f00ae01b45de8161153d015e02b872b17d9015e6d58890809f2a845f28b8b04c62fc2026c00b00b2199c5518041266202045ae833b07120c3446780df02c20384722831501ae446c0e6875110d100fe02c8389079603b40298e1505a20c24005805900a60e241e580f129b24e6c1d582570082079413c8e371612217401f830505ca2cdc0b0800b00b20c14029838924d60f2c333923f05ae03b4273825915460104998808116ba0cec070849f009a412c034804f119e36ac02b404d8016016400480531c2a0134040857d0cce2a8c043808b013e11d46608d5f01f235c204fc00b00b2014c70a804d0082113433380810676051c448820f02a5022e6958d81123235d2034c38920962fec393804e80af233c8e0820d0429013e54f91f310ea417a020c00b00b20e241e58aa300a6010409f939b009e28b4135404f801601641c483cb00d20104004857d00a6013c13b8e911c2a03b416882790611013e005805900120e2402980411c2a199c040814f079603b4551830506120b94584815d05a210f41f48b5e808301040c3805704c10106005805907120f2c0768053013e03340208aa3009e06bc04583050db20b940d1408b80160164029809f1546013c136805782c2002c02c8aa300a6027c027800901022d741c48b6b015a0f2c152829f0512199c1de80e100ae112421e8443147e038c045817d01b606940ea8175016202ec0d9820f02aa0e8a05dceef048247da056c00b00b202962198008813f002c02c8009086601641c483cb01da0b4400580590cce02040a7800903ea0c1421e83e8809b01641c483cb01da0132040d2ed001501f63958415173901ce5cf82c517e9019631d89711fc5016e293847480b31cec029d1b90016016c02986671e620164032853b02c2007c1078e990e7210c202cc05900cb01c4005405980b601648dc83b280b3016402dc00b0afe37ca02acb5d00a90166005805311820c1418f805599ee04e2029c00b0afe1302023c1611fc245c411691c280672de43488a8f021a08c200ac5ad00a6002e64c80150016019486c4015a1b203fc00a800b000a00cc6f381b9008e01542e3872b0185015602390d9037200546f380ff021e05a40b09260808f002c86c804713d200546f385ad01fe1c4c0958192808f4acc02381ef00a2002a023ce27002a379c42b808121b203fc0f3890b092900ce005800500f900a6027820a802b43640058015005206c40df40298b5a027c0288c6f0af21b4478f40158016069c0df800b0476043c028816b01fe0e640b880810005002e86c804721ce002c0ab855d00aa07740b08c9901fe469c4db400b8052011c02a814d002a436400581f10cd6034c0b589e9111204da005c0150066011c0b8800b02d20afc33281fb04c627a202ac9270051013e064929e805300a46f34033802a1cac027803321b2439c0b58c990cca07ec07f805506e227a202ac4ed09d605040ab404f83563262023c72b002900ce00a872b0066011c0148de701ea05a4019810f089a436434080fb027a1384354815121aa161422b404793d2439c08780291bce03d40b48681002a436406980fb027a13840fd86a902a2182c73386a7125900ce02c8c988053436401480150e56070c64c80ff006605ac4ec81fb00e627a2019c167002a00cc959818110ae326407f81e7087e016a019c029002a1cac0e18c9901fe0bcc05d80fb008d00a616d818105e6005464c853102ce43a486c872b10ae3abc0ab802902e202ec019804783fa047a014c18105e614c40b3801521b20b6c17c87bf08761cac8748eaf02ae215c02d803302d500560b780bf193200540dc8c990052280c874818902ce19f4023814b040205ec2d780ff27921ee49c6899d0336013c12d826513d22a5c008404fa71a05440db403389c2156402a4015817e00a450185af193203fc87481fb002a06e40c480a5029602b40bd804f04a200cc14180dc814b066c50181f31339005664c81b90cd605040c48c9921d216bc00a814b0052) (ReplayFast.packedGroup 6 0x96a0b1c16301a500ae0a0802a82db18142d8816881c71e6c0714095812a05b45d441b3910e04e20d8c0810869056629380d480fb083c0ac80ae8013002403e4073801201ca019c009006506be0048202806b002401a4039801200e202fc00900bd025600480948357002443040eb80124ef2005c0eb001505e6004817882e700240b941a7801246da0d2c0090845065e00481968347002419f409b8136002a0cfc009163d066e0048940833300249814195801214da0c9c0091439063e0048a0c831b002451a418980124f9a0c3c0091691060e00489fc830325fc005417f801223ca0bec009161d05ee004838a82eb00241664171801230920b7c00917f905b60048bf882d700245f1416980121f320b3c00925690596004816482bb00241d8415b80121dda0abc0090a7505560048a8e82a30024123414f80122de20a6c0092635052e0048c2c828f00243ae414380124d320a0c009192904fe0048964827b002445f41398012078209ace6d001504be460800a82573a1400541258afe002a090c70b0015047e37d800a82371be40054117801231a2089c009145d043e0048c8c821700246054107801228c207fc0091719035600480d481f3002463240f58012319a079c009076503c60048c8881db00240de40e580122c9a071c009165503860048c9281bf002464340dd8012323a06dc0091731034e0048b9c8187002416740bf80120d9a05dc70d001502e6387800a816f002455e40b580122aea058c009190502be0048b9e815b002464d40a98012322a052c009192102860048c84810f1cbc6c2400d801619a400680a51f02028479b8087216e023c1a18317044e04d4853839720f502860058087216e0284333808101e2086476f40a599ee0032043c0090016003450e8e210a6e20dc024400d801600240508667011e0d0c18b870d00ba425405482f3010200340788d9f04320c1c1d980a5214e0b9486490b70446021c29d93e71f02083c2ae8123086e0e4c5e340a9a12a029400490b7015207ac72b40a98012002c333931b21be19a403640a580160ad484a80a10cce08b410f8f81214e39fc2c2827e81430024005866900ba0b3c85b8961014207fc84a858b0e72231a050c00905e600340cb405d801615f400a851b08823e0428a84f921ba001409a87a720f50126004815a801b1cb4006402b8012289a006c00900ae0204006805d0092381401580090016020404780a1013f002404080a88093002c040809f0012002c02e8081011e029402480a187660282052c0090016023c4158c9501431c34905404980120204024800b011e1c344f2405d8016023c1c4805d014202942ca870d001e33dc4f2400f8012003a052c00900160174050808f060202041c588cb0afe3d2c86e810d0d2220dc0528a1d13c902860058081013f199c798405d8012002c1c4808100ba4d2c2ca838b0afe199c8c0821b1e86086405c91d7003208b4929809e80bb0e24015c00b00120204047870d0cce46048d98223043e027c8eb843701d202bc6cf805c801b002400681150aae015c040802b07660284098813511963e042ae82cd086e0e4c0524049801e27f2015cd9f19ee04d4534400d8012015c040802b05c202a46cf8be3220e33dc7ce8227001a03b488a402b8012015c05680810056109492a912b20f601244658507226500ae02b80810162002c04780cf16ba1bec2e5843509fe0184016802b0cd2199c30c40b1a0f604ec7ce400d8012020417080a91b3e2f8c883800d044e4452056c00901020ecc64a82e101522f8c8838d9f001a20ac88a82271f39029667b8306814302948958081084a02847f740a582624322050c13b2191027e005808f0e1a3ffa034c00900d1025e00480b6811f002c0108099011e3f9c04b857723f204ec86140978016002404b819d004202640478fe7024a430c09d91f90afe46dc29b91c9001600ac0478667042e089204bc18d011f002c01080991e0a025c04f857f011d027e004800b236e4ccc9a6819f0cce03ca04bc02101321094861911f026211248fc408f8016008404c91f912fe430c09d81311fce109488f408b805e26ec125837e80f700244b391b7016901c6004873a80d31cbc160406580121f340d08a2280af002472b405580120702029c00b001215d437d825d04b609943d6404f8016002437d86d104ae01ec13e810b0a95013663680098016002438680570016015402980990012155c02784eb0a16206c3ba81430016014c04c804d00ca430403880550a3a14b409f90c680cb0294005404f8016013c03890e080ab013c02a84450016015402780090aea438202ac0550222002c334800b00aa045c038805301320024032825908861124219843d21863ddc86090bf10ea000c034908d03d64c0439b8d1c80d3014c04c804d007e387c584801f044e42ca032c00b022e014c04c805503fe0ae4846405780a6013c07f8850809b019439b800b00d2045c02b81070372015402790e11a2e01345ed40698e56019602781b921c2002c02b81070372012c02a866900ca04440268ba502fe2f82032c00b0cce045c02a8bc303f211d202bc0650e5a0194034806500ae06e437e804f21c2002c02a899d022e0caa032c00b00ae1bf402781b900aa438416a82db00ca3abc08b8d1680cb1bf40dc800b00aa0b6c02790e11d5e))) (q (ReplayFast.packedGroup 6 0x340db40158d0204d427080f70b5e05a40ae81a112e600e40b7400d801a004e02c802e801b019c02b811100ae451c24b80568007000c15a8035007e33dc3f192550b0a016422384370032005c00d827f16f61fe40118075002600340408d9f03620c1c3b782d7066a03342358015004201041d280090165010610291a2804300140a7817502ae0254379875e802b00d40ad806d0165004e05d801506fa4d3a006c00300b2111c92a801900360ad467b858516f600fc3fc805b001a028c04783411de20b9c009807b00a9004e002805b19ee000c2c2803f24aa00643fc8059088e006c15a8b7b001a023c1a082e705ae00d421b8a4f0fc601d413f80230472039c0b7934f0292004c03680b302a206942ae9187043e46d2009c01300ce00840208839271a0dec9fb810a808312ec8a38b3280432d9c62b81eb0191004e02c80130e5e03ea009c72b000a00c401a80b3029602ac065804c801b161467b80a3007e023c01a80690286067430286190041000e0028063009a065c01f87e324aa161402f8447086e005c006872b00a2000c020400d8062161467b82b5006a02040448d9f036201e405980230365000e002805903fe0134028801302220034082800280f301e403240b3a41e44c409890cc803f020400f4089810203cc0a08088816300fc04080bf1e620c1a007c081001e060a055cb7103220392053c005009a157406a409b8d0e03aa04cc72b014102264158d9e80f30afc0aa406580ca398c1b64067800a0132008c11f07fa0042002c071054e0014487402f805e05c4054406582f2034a030c0310d1200fc5f3405d8e561cbc069405191520392021c05901e100de39680b080631cbc347868b01c100060a08000804701e401f86a5055602ac0c68023097e05b2010c0990166010c03040158552059a002c00500e100260048020800b10a400a851509f213a412f8051080a0fd4201800507d600fc1a784410b7606844298065067a3e64511809b0946132c932818f00b6071c018820703a202e473f8ea9237a282402e803700da07ac284876716662d9c1498b70806f01fc1168067006e453406291be80ff3e1c7d18131200501767cc800500ba1894421879d046608d406c80a7006e286c062914280bb0694036891d230e04ec7e24031802a14543658051007e001412f834f00ca026c02d81a11446063c26584a3019a03040bb833d09f2214c2dd8441087217b421486d90daa1b44274840507ea100c28283eb0682059c03f803102920df40c280bd03ca0c6412c805d12b2189407e83d900da02241628ffb1f4605648014089844e01b409d91b480bb000c02e808908ee3dfc85282272169022606b8ae1011100c601892cc8083058402040fb82c206ba067c1610231002e0b0800a800f033c00340938126001a074c5e9000d032e0b08eae8193058460640bf9136001a000c001000d02ee3ad800681730c8c00340998642001a047c121000d022e180800680fb058418e4069864a001a02dc0bf000d01163ee937d0105010e2a18ef0806b02ec003402f8e5e3452012cf3b046d001e0388125000d00866608cc90d0e331200fc1a9006a03ca009c5470085001e08d8007005e0084061818100b207fc0b08013003e162c8b4805f0e5e034c1d680e4803f1cbc07840138e5600ba003c181004202640958013000e032c0944007804a04ac0098df9000e011408d8127025200b408080c903120b0c1c086a3003e08bc0818156804b04ac9858013800e0092004c1bf0d161a2403e4007823601140038189031e0534074819f1346109421b800906fe1b3405c4009803e00bc004812b22324a9c8ee805b23c5001e03880b90d8e03ec03885ed088e023c220843700b233dc12c85850f622dec13f84930c0a039c00980ff000e10940454007811e011400f802f00d2082c43c8b5309a6001c4044069808a007c08d802f004209240ab806902b607ac4a340ff82fa06b2003c00707220e6c07f400982ae083c004408ba3c6477482b91db1186446203ac6810941011608d812f030201d4095802f004208643278f3103724c3c99b80190116058409e8045240245d409991e2827b00bc01091f322e64774099c76703d601640ad4045825600bc01081330ece01148b881eb037501160ab81750d161a3c28f8059008a37bc5f641338256479c0a29124825f060408d837680fb1ce4087402f805e00fc010813d03023d0c00f807d01c500be08d802f01c70294023c7391b0900be02c8021027a00bc00f820f008e018c0e04047808e008409e802f0d36040a023c059004200bc09980cd086e088413482c3025e069a017c133055a03340c08047004204f48e191cb0432076c0178e7f02560dfc161933710fa05d2023c133055a03340c08219005e076c00c82af1cfe008409e807306fe04ac161933700b2011c433808f01c647cc8f3912524020516293817481c701b43558b71015a0d4c6304047a66e3cc409982ad055e00840a2822b008e094c036817501c614846f74133837a008409e801f041e04cc0318059038306045fa8b0d17ca090c05741338452008409e801f041e04cc7ec813b216504ce0c080728207007c09981030c7625c20dfccc319921a3c65f41bd8302086a08dc11b017106ee02c806c8373086410d802f197906de39580a4836b047c2a8854d038a) (q (ReplayFast.packedGroup 6 0x1c00b8015001a00d40028007001e000406a8335060e079403082548003001c007805b001a00440098001006a01c4033803f0dee147400186050016062c6c9835100320c1c16b84eb003618241078b950012265200dc03f000e005e0db80dc800700040088071000a00fc00692550036000c0738019060e0b9400b80890b6216bc12e819b0d3a17dc024816908d20084104401999ee000200bc001001a33dc6cf4015886e0002009c447000100462c28000801f0204006c017000f00fc0388001000e0494223800d001616bc12e872f00ce13b400980670c121ce453b8871199100360008007001a16142d8818b029233dc6cf872f0e7200340408bf506963182005c00101ce05ba003c72f008d00160318001807e000400280970e5e0012000c00500020034040805c800300140008007001a1cbc0338031003a16645e28847107612ec39580b501ea2ffc01b400780b205c4002c013001e02b400780e3001a00140408bf5002200343048a7700ce000400e810d019e34bc01a800b0ace35a400a800700a5002e033880500163322008c01110662bda008c00d01022fd2007c00501c6000400e8739006a00340338609010202bc083806b021a02dc0078567014e028400a80531d8e045a007c00d010202bc03580b7020e019c6dd811700172ffc02a400580b2038c006808100020074002800b0e72019c05786f5041e01ac05b8083022e013458984bb1b4e04b442087c70fb23cac03e400b803a04ec033800b0e72029a005c071006a003430480810b6201dc0058dbf0e72045c057868100d602da005c08109d213b41328010800b038c00686090102000400e8005015a00645fa88330ace04ec2ae8af71ad234bc0418137000f3b1c6644005815a000400e80e3001a020400c8bf50dea20cc10781390106362c66491a51d66369c35c812d0f8e01f2000c03f0002015c0068017006601646b882431b09000600085ed00e10006040803f001e047c000800515de007c791817b089e02147e5803d032a3f6c1628098800b00140008081000e03cc005855700020204002800702f62822003c04b00a900160058557007e003c0008081005606340cc81a7032a04fc02a821b000a06d420e800702f6068c3fe803b048a0f64028807e800f00040ca8199007e063404081a7043600140158040800b0004040803f15de007c791817b1f9600a401e4001801e008c0128001000a0164040800b0aae013c08f8f9101623e3410f8f8b01163dac017806e800b0164007802500460004040800b0aae013c08f803f0362001c01684ff018e0c1a000c0590002047c040800b0aae00fc09a85af09c217642ed8045004e057407681ab0d46086c01c805f15de048c0778f23053602340028fdb1f96087c7dd405f807e3e8c7c8805f00a300c40cb402780b200fc34d80511f2a3e8c010802700d9014602c80810246001c686402180b202040ab815b02aa01e40f48020808b138402280148047009404080c3043a063c024802309c20112011c0c3009202040b281830016155c01f8f43029a06240c7821d009e01440af8273032609ec47181b104de3e347ca8ce11f123e3c7c58f5d039208f40114051810204da012c00b007e04c401280510047016406182b50102059402481830046055c0ad8609004207940bf806501290146012800b026204540408557007e02c47b883d9062a014403980310d3601fa032cdbf09da04da020c7ff0015009600581150aae2824000c0810001003e00580250102003c079800b0aae010408a8a09004615740ba40418102003c079800b00ce15740ba8b5d1f29003e02c808f0e260b840208135005e002c6cf80a7001e03a404f80811d4a0b1403280691ed601be7cb850700cd01a6005803f026214945ec8f7080cb002c7d081311f09010600580a7028e016400585570e26367c00782e101d2023c040803f1d4a17dc16282bb00de0344017874b0d02009c0ae8186804b01042ae9315014d002e01a800a804300946f2400b80d23f440108017010200fc032814d00c2002a032c0691fa201947fc8021007e400c31d80a501ba1a24087400b80b2008401f80df011e01a400b80670ba62db400580f9005e0fb47fa40698042005c040803f013e193c9878ff12006055c018809b0159019602c8021002e02042e9803f00ca027c7a182190126193c9878fdf01223fc4214810900f23fd402686810239019602c8021007e019406f8017014a020403385d308523fd41f680f90016030c10e818f031205344a18bff0c3e0422005c03f0042019c2e9800b00be020c7c1810d022501967e88021002e0204030c20f00b701740574021807e016c7f880610042193c0be8fd11096400c032820f00622fd2032c03f00c2021a010c03f0102015c0068ec90041018602c805b1fe200fc1628fdf043a0534040900300ae090c036405b807e016c032808105c2027c0b58fd11f3e0c5403482c51fbe0534801806102a501a6040816280cb00fc02b800d00ca090c043406580b200fc6b782c51fbe0534036900280b7016401f805b0102015c00680650486311c1c68d7080cb02746c2405b8e720192028c0db058a2fa2019c72f002d00160028032809b00140b94041800a4382017c005146d008e002814e804300146774019800a33ea00bc03f002e003406e4017807e) (ReplayFast.packedGroup 0 0x10e56000a000c001000e010a001c001000e01640544001807e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41710 : (runProg 6 (evenMask 217) (s41710,get4 s41710 0) p41710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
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
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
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
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h94 h100 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s41710 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,Z6878,(R u1 Z6 1)⟩,⟨(R Z913 u84 84),Z4944,Z7765,(R Z913 u84 84)⟩,⟨(R u100 Z1751 100),Z5514,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u80 Z2495 80),Z6100,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z267,Z4060,(R Z7052 u74 74),Z267⟩,⟨(R Z1124 u94 94),Z5197,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1951,Z5633,Z1951,Z1951⟩,⟨(R u126 Z2818 126),Z6370,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4340,Z7217,(R u65 Z427 65)⟩,⟨Z1316,Z5317,Z1316,Z1316⟩,⟨(R u121 Z2128 121),Z5790,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6548,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4608 u117 117),Z7557,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1496 u94 94),Z5425,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2291 u76 76),(R (R Z5865 u117 117) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3449,(R Z6743 u74 74),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R Z6900 u74 74),(R u65 Z26 65)⟩,⟨(R u20 Z972 20),Z4966,Z7845,(R u20 Z972 20)⟩,⟨(R u100 Z1799 100),(R Z5548 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6152 u74 74),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z4190,(R Z7099 u74 74),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5221 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1976,Z5712,Z1976,Z1976⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6412,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z538,Z4383,Z7253,Z538⟩,⟨Z1370,Z5346,Z1370,Z1370⟩,⟨Z2193,(R Z5806 u127 127),Z2193,Z2193⟩,⟨(R u64 Z3219 64),Z6592,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4659 u117 117),Z7596,(R u80 (R u71 Z740 71) 80)⟩,⟨Z1577,Z5458,Z1577,Z1577⟩,⟨Z2346,Z5974,Z2346,Z2346⟩,⟨Z3521,Z6761,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,Z6955,(R u1 Z42 1)⟩,⟨Z1044,Z5015,Z1044,Z1044⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5568 u117 117),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2637 u52 52),Z6204,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4260,(R Z7130 u74 74),(R u71 Z326 71)⟩,⟨Z1197,Z5263,Z1197,Z1197⟩,⟨(R u71 Z2016 71),(R Z5746 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z6452,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u12 Z567 12) u16 16),(R Z4420 u127 127),Z7309,(R (R u12 Z567 12) u16 16)⟩,⟨Z1393,(R Z5379 u120 120),Z1393,Z1393⟩,⟨Z2226,(R Z5827 u127 127),Z2226,Z2226⟩,⟨Z3320,Z6652,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4700 u120 120),Z7649,(R u80 (R Z807 u76 76) 80)⟩,⟨(R u64 Z1615 64),(R Z5477 u117 117),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2404,Z6006,Z2404,Z2404⟩,⟨Z3569,Z6801,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,Z7003,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨Z1897,(R (R Z5585 u120 120) u127 127),Z1897,Z1897⟩,⟨Z2665,Z6264,Z2665,Z2665⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4303 u120 120),(R Z7167 u74 74),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1268 121),(R Z5297 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2067 100),(R Z5770 u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6506,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z628,Z4560,Z7503,Z628⟩,⟨Z1424,Z5406,Z1424,Z1424⟩,⟨(R u12 Z2249 12),(R (R Z5847 u117 117) u120 120),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3386,Z6718,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4726 u120 120) u127 127),Z7736,(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R Z5496 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2448 u127 127),Z6048,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3612,Z6839,Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R Z6887 u74 74),(R u1 Z14 1)⟩,⟨(R u20 Z919 20),(R Z4949 u120 120),Z7782,(R u20 Z919 20)⟩,⟨Z1755,(R Z5518 u120 120),Z1755,Z1755⟩,⟨(R u57 Z2509 57),(R Z6114 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z271,Z4068,(R Z7083 u74 74),Z271⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨Z1957,(R Z5640 u120 120),Z1957,Z1957⟩,⟨Z2827,Z6380,Z2827,Z2827⟩⟩,⟨⟨(R Z436 u74 74),Z4346,Z7223,(R Z436 u74 74)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5323 u117 117),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5794,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),Z6558,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u80 Z693 80),Z4616,Z7568,(R u80 Z693 80)⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5869 u117 117) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3455,Z6748,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,Z6906,(R u65 Z30 65)⟩,⟨(R u20 Z978 20),(R Z4976 u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5553,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2593,Z6172,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z309 7),Z4216,(R Z7103 u74 74),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z5229,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),Z5720,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2887 64),Z6420,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4391,Z7259,(R Z544 u76 76)⟩,⟨Z1376,Z5350,Z1376,Z1376⟩,⟨Z2200,(R (R Z5811 u117 117) u120 120),Z2200,Z2200⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6606,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4668,Z7601,(R u71 Z748 71)⟩,⟨Z1581,(R Z5463 u127 127),Z1581,Z1581⟩,⟨(R u126 Z2382 126),Z5982,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3528,Z6768,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,Z6967,(R u65 Z65 65)⟩,⟨Z1051,Z5019,Z1051,Z1051⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5573 u117 117),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2644 116),Z6214,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4279,(R Z7140 u74 74),(R u71 Z330 71)⟩,⟨Z1210,Z5275,Z1210,Z1210⟩,⟨(R u71 Z2022 71),(R (R Z5751 u120 120) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6468,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4467 u127 127),Z7334,Z599⟩,⟨Z1398,Z5383,Z1398,Z1398⟩,⟨Z2235,(R (R Z5832 u117 117) u120 120),Z2235,Z2235⟩,⟨Z3325,Z6672,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),(R Z4708 u127 127),Z7692,(R u1 Z814 1)⟩,⟨(R u80 Z1649 80),Z5481,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2415,Z6014,Z2415,Z2415⟩,⟨Z3575,Z6808,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3837,(R Z7037 u74 74),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5046 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1919,(R Z5607 u127 127),Z1919,Z1919⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6280,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4311 u127 127),Z7179,(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5302 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z5776 u120 120),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6514,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z635,(R Z4575 u117 117),Z7512,Z635⟩,⟨(R Z1442 u84 84),(R (R Z5412 u117 117) u120 120),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u12 Z2258 12),(R (R Z5851 u120 120) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3425,Z6727,Z3425,Z3425⟩⟩,⟨⟨(R u20 Z877 20),(R Z4730 u127 127),Z7742,(R u20 Z877 20)⟩,⟨Z1706,(R Z5500 u120 120),Z1706,Z1706⟩,⟨(R Z2452 u127 127),Z6058,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3633,Z6844,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R Z6891 u74 74),(R u1 Z18 1)⟩,⟨Z943,Z4953,Z7818,Z943⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u121 Z2541 121),(R Z6124 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z291,Z4092,(R Z7087 u74 74),Z291⟩,⟨(R u7 Z1139 7),Z5211,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,(R Z5646 u127 127),Z1965,Z1965⟩,⟨Z2839,Z6392,Z2839,Z2839⟩⟩,⟨⟨(R u12 Z456 12),(R Z4356 u117 117),Z7234,(R u12 Z456 12)⟩,⟨Z1349,Z5329,Z1349,Z1349⟩,⟨Z2167,(R Z5798 u117 117),Z2167,Z2167⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6570,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4636 u117 117),Z7584,(R u7 Z719 7)⟩,⟨Z1563,Z5434,Z1563,Z1563⟩,⟨Z2323,Z5954,Z2323,Z2323⟩,⟨Z3501,Z6753,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,Z6919,(R u65 Z34 65)⟩,⟨(R u20 Z987 20),(R Z4990 u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u100 Z1851 100),(R Z5558 u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2605,Z6184,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z317 7),(R Z4239 u117 117),(R Z7114 u74 74),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5234 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),(R Z5734 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6430,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4404,Z7264,(R u12 Z550 12)⟩,⟨Z1384,Z5371,Z1384,Z1384⟩,⟨Z2213,(R Z5816 u127 127),Z2213,Z2213⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6620,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4679 u117 117),Z7614,(R u80 Z788 80)⟩,⟨Z1600,(R Z5469 u117 117),Z1600,Z1600⟩,⟨(R u126 Z2390 126),Z5990,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,Z6775,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3805,Z6982,(R Z87 u74 74)⟩,⟨(R Z1072 u117 117),Z5023,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1876,(R Z5577 u117 117),Z1876,Z1876⟩,⟨(R u116 Z2648 116),Z6224,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z334,Z4286,(R Z7147 u74 74),Z334⟩,⟨(R (R Z1231 u84 84) u120 120),Z5285,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2044,Z5755,Z2044,Z2044⟩,⟨(R u121 Z2959 121),Z6484,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z609,(R Z4543 u120 120),Z7357,Z609⟩,⟨(R u12 Z1404 12),(R Z5389 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2239,(R Z5837 u127 127),Z2239,Z2239⟩,⟨Z3372,Z6688,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R Z4716 u117 117),Z7699,(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z5488,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2426,Z6026,Z2426,Z2426⟩,⟨Z3594,Z6814,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R Z7042 u74 74),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R Z5051 u117 117) u120 120),Z1108,Z1108⟩,⟨(R Z1923 u117 117),(R Z5616 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2738,Z6352,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z370 71),Z4328,Z7204,(R u71 Z370 71)⟩,⟨Z1282,(R Z5308 u117 117),Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z5782 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z6524,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z649,Z4584,Z7522,Z649⟩,⟨Z1447,(R (R Z5416 u120 120) u127 127),Z1447,Z1447⟩,⟨Z2271,(R Z5856 u127 127),Z2271,Z2271⟩,⟨Z3433,(R Z6735 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z897,Z4923,Z7751,Z897⟩,⟨(R Z1735 u36 36),(R (R Z5505 u117 117) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u64 Z2460 64),Z6066,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3645,Z6852,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z6895 u74 74),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z4961,Z7824,(R Z967 u84 84)⟩,⟨(R Z1790 u36 36),(R Z5541 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2556 u117 117),(R Z6132 u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z295,Z4104,(R Z7092 u74 74),Z295⟩,⟨(R u7 Z1146 7),Z5216,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1972,(R Z5650 u120 120),Z1972,Z1972⟩,⟨Z2851,Z6404,Z2851,Z2851⟩⟩,⟨⟨(R u12 Z500 12),(R Z4366 u127 127),Z7248,(R u12 Z500 12)⟩,⟨Z1363,(R Z5336 u117 117),Z1363,Z1363⟩,⟨(R Z2187 u74 74),Z5802,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 Z3204 126),Z6580,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4645 u127 127),Z7591,(R u7 Z725 7)⟩,⟨Z1569,Z5438,Z1569,Z1569⟩,⟨Z2339,Z5962,Z2339,Z2339⟩,⟨Z3509,Z6757,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,Z6928,(R u1 Z38 1)⟩,⟨Z1023,(R Z5011 u127 127),Z1023,Z1023⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5562 u117 117),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2630,Z6194,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R Z7124 u74 74),(R u71 Z321 71)⟩,⟨(R u20 Z1189 20),(R Z5243 u117 117),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u71 Z2007 71),(R Z5739 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6438,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4411 u120 120),Z7287,(R u12 Z560 12)⟩,⟨Z1389,Z5375,Z1389,Z1389⟩,⟨Z2222,(R Z5820 u120 120),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6634,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u80 Z800 80),(R Z4691 u127 127),Z7637,(R u80 Z800 80)⟩,⟨(R Z1604 u127 127),Z5473,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2396,Z5998,Z2396,Z2396⟩,⟨Z3563,Z6796,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,Z6993,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5029,Z1076,Z1076⟩,⟨Z1888,(R (R Z5581 u117 117) u120 120),Z1888,Z1888⟩,⟨Z2655,Z6248,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),Z4294,(R Z7159 u74 74),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5292,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u36 36),(R Z5765 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2963 121),Z6498,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,Z4554,Z7491,Z621⟩,⟨(R u12 Z1410 12),(R Z5400 u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2243,(R Z5842 u127 127),Z2243,Z2243⟩,⟨Z3380,Z6708,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R Z4722 u120 120),Z7729,(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5492,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z6034,Z2432,Z2432⟩,⟨Z3608,Z6829,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R Z7047 u74 74),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z5056 u127 127),Z1115,Z1115⟩,⟨Z1931,(R Z5624 u127 127),Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),Z6362,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4334,Z7211,(R u1 Z398 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5312 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5786 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z6536,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,Z4592,Z7531,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),Z5421,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u100 Z2279 100),(R (R Z5861 u120 120) u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3443,(R Z6739 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z909,Z4937,Z7759,Z909⟩,⟨Z1744,Z5510,Z1744,Z1744⟩,⟨Z2485,Z6080,Z2485,Z2485⟩,⟨Z3661,Z6865,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,Z6880,(R u1 Z7 1)⟩,⟨(R Z914 u84 84),Z4946,Z7767,(R Z914 u84 84)⟩,⟨(R u100 Z1752 100),Z5515,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u80 Z2498 80),(R Z6102 u74 74),(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z268,Z4062,(R Z7055 u74 74),Z268⟩,⟨(R Z1126 u94 94),Z5198,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1954,(R Z5635 u120 120),Z1954,Z1954⟩,⟨(R (R Z2821 u117 117) u120 120),Z6374,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,Z7218,(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),Z5318,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2131,Z5791,Z2131,Z2131⟩,⟨(R u121 Z3060 121),Z6550,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4609 u120 120),Z7558,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1497 u94 94),Z5426,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2295,(R Z5866 u120 120),Z2295,Z2295⟩,⟨Z3451,(R Z6744 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,Z6903,(R u65 Z27 65)⟩,⟨(R u20 Z973 20),Z4968,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1817,Z5549,Z1817,Z1817⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6154 u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z4192,(R Z7100 u74 74),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5222,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R Z5714 u120 120),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z6414,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4384,Z7254,(R Z540 u76 76)⟩,⟨Z1372,Z5347,Z1372,Z1372⟩,⟨Z2194,(R Z5807 u117 117),Z2194,Z2194⟩,⟨(R u64 Z3220 64),Z6600,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4662 u120 120),Z7597,(R u71 Z742 71)⟩,⟨Z1578,Z5459,Z1578,Z1578⟩,⟨Z2347,Z5976,Z2347,Z2347⟩,⟨Z3522,Z6763,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z6956,(R u1 Z44 1)⟩,⟨Z1046,Z5016,Z1046,Z1046⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5569 u120 120),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2640 116),Z6206,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4272,(R Z7132 u74 74),(R u71 Z327 71)⟩,⟨(R u20 Z1199 20),Z5271,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2018 71),(R (R Z5747 u117 117) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6456,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R Z4458 u120 120),Z7316,(R (R u12 Z569 12) u16 16)⟩,⟨Z1394,Z5380,Z1394,Z1394⟩,⟨Z2228,(R Z5828 u117 117),Z2228,Z2228⟩,⟨Z3321,Z6656,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4704,Z7688,(R u80 (R Z809 u76 76) 80)⟩,⟨Z1637,(R Z5478 u120 120),Z1637,Z1637⟩,⟨Z2407,Z6008,Z2407,Z2407⟩,⟨Z3570,Z6802,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7004,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5041 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1899,(R Z5586 u127 127),Z1899,Z1899⟩,⟨(R u116 Z2694 116),Z6268,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4304 u120 120),(R Z7169 u74 74),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),Z5298,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2069 100),(R Z5771 u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6508,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z629,Z4562,Z7506,Z629⟩,⟨Z1427,(R Z5407 u127 127),Z1427,Z1427⟩,⟨(R u12 Z2252 12),(R Z5848 u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3388,Z6719,Z3388,Z3388⟩⟩,⟨⟨Z859,(R (R Z4727 u120 120) u127 127),Z7737,Z859⟩,⟨(R u65 Z1701 65),Z5497,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2449,Z6050,Z2449,Z2449⟩,⟨Z3613,Z6841,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z6888 u74 74),(R u1 Z15 1)⟩,⟨(R u20 Z921 20),Z4950,Z7787,(R u20 Z921 20)⟩,⟨Z1757,(R Z5520 u127 127),Z1757,Z1757⟩,⟨(R u57 Z2512 57),(R Z6116 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z287,Z4084,(R Z7084 u74 74),Z287⟩,⟨(R u7 Z1132 7),(R Z5207 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,(R Z5642 u127 127),Z1959,Z1959⟩,⟨Z2830,Z6382,Z2830,Z2830⟩⟩,⟨⟨(R u12 Z452 12),Z4350,Z7224,(R u12 Z452 12)⟩,⟨Z1341,(R Z5324 u120 120),Z1341,Z1341⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5795 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),Z6560,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4619 u127 127),Z7577,(R (R Z703 u74 74) u94 94)⟩,⟨Z1554,(R Z5430 u127 127),Z1554,Z1554⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5870 u117 117) u120 120) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,Z6750,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,Z6907,(R u65 Z31 65)⟩,⟨(R u20 Z981 20),Z4977,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u100 Z1848 100),(R Z5555 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2598 116),Z6178,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4224,(R Z7104 u74 74),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R Z5231 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z5723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z6422,Z2888,Z2888⟩⟩,⟨⟨Z545,Z4392,Z7260,Z545⟩,⟨Z1378,(R Z5351 u127 127),Z1378,Z1378⟩,⟨Z2206,(R (R Z5813 u117 117) u127 127),Z2206,Z2206⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6608,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4670 u127 127),Z7602,(R u71 Z749 71)⟩,⟨Z1582,Z5465,Z1582,Z1582⟩,⟨(R u126 Z2384 126),Z5984,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3530,Z6769,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,Z6973,(R u65 Z67 65)⟩,⟨Z1054,(R Z5020 u127 127),Z1054,Z1054⟩,⟨(R u100 Z1866 100),(R Z5574 u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2645 116),Z6216,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4280,(R Z7141 u74 74),(R u71 Z331 71)⟩,⟨Z1222,Z5279,Z1222,Z1222⟩,⟨(R u71 Z2023 71),(R Z5752 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6472,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z602,Z4524,Z7344,Z602⟩,⟨(R u20 Z1399 20),Z5384,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2236,(R (R Z5834 u117 117) u127 127),Z2236,Z2236⟩,⟨Z3326,Z6676,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4711 u117 117) u120 120),Z7693,(R u1 Z817 1)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5484 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2417,Z6016,Z2417,Z2417⟩,⟨Z3589,Z6809,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3839,(R Z7039 u74 74),Z194⟩,⟨Z1103,(R Z5047 u117 117),Z1103,Z1103⟩,⟨(R Z1920 u117 117),Z5611,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6284,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4313,Z7185,(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z5303 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z5777,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6516,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,(R Z4578 u120 120),Z7513,Z644⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5413 u117 117),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u12 Z2261 12),(R Z5852 u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3427,(R Z6731 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z879 20),(R Z4731 u127 127),Z7743,(R u20 Z879 20)⟩,⟨Z1712,(R Z5502 u127 127),Z1712,Z1712⟩,⟨(R Z2453 u127 127),Z6060,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3635,Z6845,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R Z6892 u74 74),(R u65 Z19 65)⟩,⟨Z958,Z4956,Z7820,Z958⟩,⟨Z1779,(R Z5538 u117 117),Z1779,Z1779⟩,⟨(R u121 Z2542 121),(R Z6126 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z292,Z4095,(R Z7088 u74 74),Z292⟩,⟨(R u7 Z1141 7),Z5212,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,(R (R Z5647 u117 117) u120 120),Z1968,Z1968⟩,⟨Z2842,Z6398,Z2842,Z2842⟩⟩,⟨⟨Z459,(R Z4358 u120 120),Z7238,Z459⟩,⟨Z1352,Z5330,Z1352,Z1352⟩,⟨Z2183,(R Z5799 u120 120),Z2183,Z2183⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6572,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4639 u120 120),Z7588,(R u7 Z720 7)⟩,⟨Z1564,Z5435,Z1564,Z1564⟩,⟨Z2332,Z5956,Z2332,Z2332⟩,⟨Z3503,Z6754,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z6920,Z35⟩,⟨(R (R u20 Z992 20) u52 52),Z5007,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5559,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2611,Z6188,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z318 71),(R Z4240 u117 117),(R Z7118 u74 74),(R u71 Z318 71)⟩,⟨Z1177,Z5239,Z1177,Z1177⟩,⟨(R u7 Z1995 7),(R Z5735 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6432,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4406 u117 117),Z7267,(R u12 Z554 12)⟩,⟨Z1386,(R Z5372 u127 127),Z1386,Z1386⟩,⟨Z2217,Z5817,Z2217,Z2217⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6626,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4683 u120 120),Z7623,(R u80 Z794 80)⟩,⟨(R Z1601 u127 127),(R Z5470 u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2391 126),Z5992,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,Z6793,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,Z6983,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),Z5024,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1879,(R Z5578 u120 120),Z1879,Z1879⟩,⟨(R u116 Z2649 116),Z6232,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4288,(R Z7151 u74 74),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5287,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2052 u36 36),(R Z5758 u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2960 121),Z6492,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z615,(R Z4544 u120 120),Z7367,Z615⟩,⟨(R u20 Z1405 20),Z5390,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2240,Z5838,Z2240,Z2240⟩,⟨Z3373,Z6692,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4718 u117 117) u127 127),Z7702,(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5489,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2427,Z6028,Z2427,Z2427⟩,⟨Z3595,Z6818,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R Z7043 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R (R Z5053 u117 117) u127 127),Z1109,Z1109⟩,⟨Z1924,Z5617,Z1924,Z1924⟩,⟨(R (R Z2740 u54 54) u61 61),Z6356,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4330,Z7205,Z387⟩,⟨Z1288,(R (R Z5309 u117 117) u127 127),Z1288,Z1288⟩,⟨(R u121 Z2112 121),(R (R Z5783 u117 117) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z6530,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z650,(R Z4586 u127 127),Z7524,Z650⟩,⟨Z1459,(R Z5417 u127 127),Z1459,Z1459⟩,⟨(R u100 Z2273 100),(R (R Z5857 u117 117) u120 120),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3437,(R Z6736 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z899,Z4926,Z7753,Z899⟩,⟨(R u100 Z1739 100),(R Z5506 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u64 Z2462 64),Z6068,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3647,Z6855,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R Z6896 u74 74),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z4963 u120 120),Z7826,(R Z968 u84 84)⟩,⟨Z1791,Z5543,Z1791,Z1791⟩,⟨Z2560,(R Z6136 u74 74),Z2560,Z2560⟩⟩,⟨⟨Z296,(R Z4111 u120 120),(R Z7094 u74 74),Z296⟩,⟨(R u7 Z1148 7),(R Z5218 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1973,(R (R Z5651 u120 120) u127 127),Z1973,Z1973⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6406,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4367 u127 127),Z7249,(R u12 Z503 12)⟩,⟨Z1364,(R Z5337 u120 120),Z1364,Z1364⟩,⟨(R Z2188 u74 74),(R Z5803 u117 117),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u126 Z3205 126),Z6582,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4646 u127 127),Z7592,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1572,(R Z5439 u117 117),Z1572,Z1572⟩,⟨Z2342,Z5964,Z2342,Z2342⟩,⟨Z3512,Z6758,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,Z6931,(R u1 Z39 1)⟩,⟨Z1032,Z5012,Z1032,Z1032⟩,⟨(R u100 Z1857 100),(R Z5563 u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2632,Z6196,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),(R Z4251 u127 127),(R Z7125 u74 74),(R u71 Z322 71)⟩,⟨(R u20 Z1193 20),(R Z5244 u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2010 71),(R Z5740 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6440,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4412 u120 120),Z7289,(R u12 Z561 12)⟩,⟨Z1390,Z5376,Z1390,Z1390⟩,⟨Z2223,Z5821,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6636,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4694 u117 117),Z7638,(R u80 Z804 80)⟩,⟨(R Z1605 u127 127),Z5474,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3564,Z6797,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,Z6995,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5033 u120 120),Z1077,Z1077⟩,⟨Z1893,(R Z5582 u117 117),Z1893,Z1893⟩,⟨Z2656,Z6252,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z4296,(R Z7162 u74 74),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5294 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2057 100),(R Z5767 u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2964 121),Z6500,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z623,Z4555,Z7492,Z623⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5401,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2245,(R Z5843 u117 117),Z2245,Z2245⟩,⟨Z3382,(R Z6713 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),(R Z4723 u120 120),Z7733,(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5493 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2434,Z6036,Z2434,Z2434⟩,⟨Z3609,Z6830,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R Z7048 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,Z5193,Z1118,Z1118⟩,⟨Z1937,(R Z5628 u117 117),Z1937,Z1937⟩,⟨(R Z2745 u61 61),Z6364,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z404 1),Z4335,Z7212,(R u1 Z404 1)⟩,⟨(R Z1312 u58 58),Z5313,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2121 121),(R (R Z5787 u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3047 121),Z6538,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4595,Z7535,(R (R Z674 u16 16) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5422,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2280,(R Z5862 u127 127),Z2280,Z2280⟩,⟨Z3445,(R Z6740 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z910,Z4941,Z7760,Z910⟩,⟨Z1746,Z5511,Z1746,Z1746⟩,⟨(R u80 Z2487 80),Z6084,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3663,Z6868,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z6884 u74 74),(R u1 Z12 1)⟩,⟨(R Z916 u84 84),Z4947,Z7778,(R Z916 u84 84)⟩,⟨(R u100 Z1753 100),Z5516,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2501 u128 128),(R Z6104 u74 74),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z269,Z4063,(R Z7057 u74 74),Z269⟩,⟨(R Z1127 u94 94),Z5199,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1955,(R Z5637 u127 127),Z1955,Z1955⟩,⟨Z2825,Z6376,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),Z4343,Z7221,(R u65 Z430 65)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5320,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2136,(R Z5792 u117 117),Z2136,Z2136⟩,⟨Z3071,Z6552,Z3071,Z3071⟩⟩,⟨⟨(R u80 Z680 80),(R Z4610 u120 120),Z7561,(R u80 Z680 80)⟩,⟨(R Z1498 u94 94),(R Z5427 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2308,(R (R Z5867 u120 120) u127 127),Z2308,Z2308⟩,⟨Z3452,(R Z6745 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,Z6904,(R u65 Z28 65)⟩,⟨(R u20 Z975 20),Z4974,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u100 Z1845 100),(R Z5550 u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6160 u74 74),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z4197,(R Z7101 u74 74),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5224,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6416,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4388,Z7256,(R Z541 u76 76)⟩,⟨Z1373,(R Z5348 u117 117),Z1373,Z1373⟩,⟨Z2196,(R Z5808 u120 120),Z2196,Z2196⟩,⟨(R u64 Z3221 64),Z6602,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4663 u120 120),Z7598,(R u71 Z745 71)⟩,⟨Z1579,(R Z5461 u120 120),Z1579,Z1579⟩,⟨(R u126 Z2377 126),Z5978,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,Z6765,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,Z6961,(R u65 Z62 65)⟩,⟨Z1047,(R Z5017 u117 117),Z1047,Z1047⟩,⟨(R u100 Z1862 100),(R Z5571 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2642 116),Z6208,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4276,(R Z7133 u74 74),(R u71 Z328 71)⟩,⟨(R u20 Z1200 20),Z5272,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2019 71),(R (R Z5749 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6460,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4459 u120 120),Z7322,(R u12 Z570 12)⟩,⟨(R u20 Z1396 20),(R Z5381 u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2232,(R Z5829 u120 120),Z2232,Z2232⟩,⟨Z3322,Z6660,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4706 u127 127),Z7690,(R u80 (R Z810 u76 76) 80)⟩,⟨(R u80 Z1638 80),Z5479,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2408,Z6010,Z2408,Z2408⟩,⟨Z3572,Z6805,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3833,Z7017,(R u20 (R u12 Z155 12) 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5042,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1902,Z5603,Z1902,Z1902⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6272,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4308,Z7174,(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R Z5300 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2074 100),Z5772,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3019 57),Z6510,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z631,Z4564,Z7508,Z631⟩,⟨Z1433,(R Z5409 u120 120),Z1433,Z1433⟩,⟨Z2254,(R (R Z5849 u117 117) u127 127),Z2254,Z2254⟩,⟨Z3390,Z6720,Z3390,Z3390⟩⟩,⟨⟨Z864,(R (R Z4728 u120 120) u127 127),Z7738,Z864⟩,⟨(R u65 Z1703 65),(R Z5498 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2450 u127 127),Z6052,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3620,Z6842,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R Z6889 u74 74),(R u1 Z16 1)⟩,⟨(R u20 Z922 20),(R Z4951 u127 127),Z7791,(R u20 Z922 20)⟩,⟨Z1758,Z5534,Z1758,Z1758⟩,⟨(R u57 Z2518 57),(R Z6118 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z288,Z4087,(R Z7085 u74 74),Z288⟩,⟨(R u7 Z1135 7),Z5208,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1960,(R Z5643 u117 117),Z1960,Z1960⟩,⟨Z2834,Z6384,Z2834,Z2834⟩⟩,⟨⟨(R u12 Z453 12),(R Z4354 u117 117),Z7226,(R u12 Z453 12)⟩,⟨Z1346,(R Z5326 u127 127),Z1346,Z1346⟩,⟨(R (R Z2161 u46 46) u58 58),Z5796,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z6566,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z705,(R Z4620 u127 127),Z7578,Z705⟩,⟨Z1557,Z5432,Z1557,Z1557⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5871 u117 117) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,Z6751,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,Z6913,(R u65 Z32 65)⟩,⟨(R u20 Z982 20),(R Z4978 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u100 Z1849 100),(R Z5556 u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2599 116),Z6180,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4228,(R Z7106 u74 74),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),(R Z5232 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z5727,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2898 64),Z6424,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4396,Z7261,(R u12 Z548 12)⟩,⟨Z1379,Z5364,Z1379,Z1379⟩,⟨Z2207,(R Z5814 u120 120),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6610,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4671 u127 127),Z7604,(R u71 Z751 71)⟩,⟨Z1590,Z5467,Z1590,Z1590⟩,⟨(R u126 Z2386 126),Z5986,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,Z6772,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,Z6976,(R u65 Z68 65)⟩,⟨Z1060,Z5021,Z1060,Z1060⟩,⟨Z1871,Z5575,Z1871,Z1871⟩,⟨(R u116 Z2646 116),Z6218,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4283,(R Z7144 u74 74),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z5280,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2024,Z5753,Z2024,Z2024⟩,⟨(R u121 Z2957 121),Z6476,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z605,Z4531,Z7352,Z605⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5385,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2237,(R Z5835 u120 120),Z2237,Z2237⟩,⟨Z3328,Z6680,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4712 u117 117) u120 120),Z7696,(R u1 Z823 1)⟩,⟨Z1659,(R Z5485 u120 120),Z1659,Z1659⟩,⟨Z2423,Z6018,Z2423,Z2423⟩,⟨Z3591,Z6811,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R Z7040 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5048 u120 120),Z1105,Z1105⟩,⟨(R Z1921 u117 117),(R Z5614 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2731,Z6292,Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4316,Z7202,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1279 121),(R Z5304 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z5778 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z6518,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z646,(R Z4579 u120 120),Z7515,Z646⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5414 u117 117) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2269,(R Z5853 u117 117),Z2269,Z2269⟩,⟨Z3428,(R Z6732 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z882,(R Z4732 u127 127),Z7745,Z882⟩,⟨Z1729,(R (R Z5503 u117 117) u120 120),Z1729,Z1729⟩,⟨Z2454,Z6062,Z2454,Z2454⟩,⟨Z3642,Z6847,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R Z6893 u74 74),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z4957,Z7822,(R Z964 u84 84)⟩,⟨(R Z1787 u36 36),(R Z5539 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2547 121),(R Z6128 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z293,Z4096,(R Z7090 u74 74),Z293⟩,⟨(R u7 Z1143 7),Z5213,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,(R Z5648 u117 117),Z1969,Z1969⟩,⟨Z2849,Z6400,Z2849,Z2849⟩⟩,⟨⟨Z493,(R Z4360 u120 120),Z7243,Z493⟩,⟨Z1358,Z5332,Z1358,Z1358⟩,⟨(R Z2185 u74 74),Z5800,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u126 Z3197 126),Z6574,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4640 u120 120),Z7589,(R u7 Z722 7)⟩,⟨Z1566,Z5436,Z1566,Z1566⟩,⟨Z2334,(R Z5958 u74 74),Z2334,Z2334⟩,⟨Z3505,Z6755,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,Z6925,(R u1 Z36 1)⟩,⟨(R (R u20 Z994 20) u52 52),(R Z5009 u120 120),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨(R u100 Z1853 100),Z5560,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2613,Z6190,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),(R Z4243 u120 120),(R Z7122 u74 74),(R u71 Z319 71)⟩,⟨Z1182,Z5241,Z1182,Z1182⟩,⟨(R u7 Z1996 7),(R Z5737 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6434,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4408 u117 117),Z7279,(R u12 Z555 12)⟩,⟨Z1387,Z5373,Z1387,Z1387⟩,⟨Z2219,Z5818,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6628,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4684 u120 120),Z7629,(R u80 Z798 80)⟩,⟨(R Z1602 u127 127),Z5471,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2393 126),Z5994,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z6794,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3808,Z6988,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5026 u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1883,Z5579,Z1883,Z1883⟩,⟨Z2651,Z6240,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z4291,(R Z7155 u74 74),(R u7 Z337 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5288 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2053 u36 36),Z5759,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2961 121),Z6494,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z618,Z4548,Z7489,Z618⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5396 u127 127),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2241,(R Z5840 u120 120),Z2241,Z2241⟩,⟨Z3375,Z6698,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4719 u117 117) u127 127),Z7717,(R u65 Z845 65)⟩,⟨(R u1 Z1675 1),(R Z5490 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2428,(R Z6030 u74 74),Z2428,Z2428⟩,⟨Z3596,Z6825,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R Z7044 u74 74),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z5054 u120 120),Z1112,Z1112⟩,⟨Z1925,Z5619,Z1925,Z1925⟩,⟨(R (R Z2741 u54 54) u61 61),Z6358,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4331,Z7206,(R u1 Z389 1)⟩,⟨Z1302,(R Z5310 u120 120),Z1302,Z1302⟩,⟨(R u121 Z2115 121),(R Z5784 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z6532,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z651,(R Z4587 u127 127),Z7527,Z651⟩,⟨Z1461,Z5418,Z1461,Z1461⟩,⟨Z2274,(R (R Z5859 u117 117) u127 127),Z2274,Z2274⟩,⟨Z3439,(R Z6737 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z907,Z4927,Z7754,Z907⟩,⟨(R u100 Z1740 100),(R (R Z5507 u120 120) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2482,Z6074,Z2482,Z2482⟩,⟨Z3649,Z6859,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R Z6897 u74 74),(R u65 Z24 65)⟩,⟨Z969,Z4964,Z7831,Z969⟩,⟨(R u100 Z1793 100),Z5545,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6144 u74 74),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,Z4116,(R Z7096 u74 74),Z297⟩,⟨(R u7 Z1149 7),(R Z5219 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1974,(R Z5652 u127 127),Z1974,Z1974⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6408,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z519,(R Z4368 u127 127),Z7251,Z519⟩,⟨Z1365,(R Z5339 u127 127),Z1365,Z1365⟩,⟨Z2189,(R Z5804 u120 120),Z2189,Z2189⟩,⟨(R u126 Z3207 126),Z6584,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4648 u127 127),Z7593,(R u80 (R u71 Z736 71) 80)⟩,⟨Z1574,(R Z5440 u120 120),Z1574,Z1574⟩,⟨Z2344,Z5966,Z2344,Z2344⟩,⟨Z3515,Z6759,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z6950,(R u1 Z40 1)⟩,⟨Z1034,Z5013,Z1034,Z1034⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5565 u127 127),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2634 u52 52),Z6200,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4254,(R Z7128 u74 74),(R u71 Z324 71)⟩,⟨(R u20 Z1194 20),(R Z5246 u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u71 Z2012 71),(R Z5742 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6448,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z562 12),Z4416,Z7307,(R u12 Z562 12)⟩,⟨Z1391,Z5377,Z1391,Z1391⟩,⟨Z2224,(R Z5822 u127 127),Z2224,Z2224⟩,⟨Z3318,Z6644,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4698 u120 120),Z7639,(R u80 (R Z805 u76 76) 80)⟩,⟨Z1606,Z5475,Z1606,Z1606⟩,⟨Z2402,Z6002,Z2402,Z2402⟩,⟨Z3566,Z6799,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,Z6996,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5035 u127 127),Z1079,Z1079⟩,⟨Z1894,(R (R Z5583 u117 117) u127 127),Z1894,Z1894⟩,⟨Z2657,Z6256,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z344 7),(R Z4300 u117 117),(R Z7163 u74 74),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5295 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,Z5768,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6502,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z625,Z4556,Z7494,Z625⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5402 u127 127),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u12 Z2246 12),(R Z5844 u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3384,Z6714,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z853 65),(R Z4724 u120 120),Z7734,(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,Z6040,Z2438,Z2438⟩,⟨Z3610,Z6832,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z247,Z3881,(R Z7049 u74 74),Z247⟩,⟨Z1121,Z5194,Z1121,Z1121⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5629 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6366,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4336,Z7214,(R u1 Z405 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5314,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z5788 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z6542,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4598,Z7543,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1487,Z5423,Z1487,Z1487⟩,⟨(R u100 Z2282 100),(R (R Z5863 u117 117) u120 120),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3446,(R Z6741 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R Z911 u84 84),Z4942,Z7762,(R Z911 u84 84)⟩,⟨(R u100 Z1749 100),Z5512,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u80 Z2489 80),Z6092,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3665,Z6870,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R Z6885 u74 74),(R u1 Z13 1)⟩,⟨Z917,(R Z4948 u117 117),Z7779,Z917⟩,⟨(R u100 Z1754 100),(R Z5517 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2507,(R Z6108 u74 74),Z2507,Z2507⟩⟩,⟨⟨Z270,Z4064,(R Z7082 u74 74),Z270⟩,⟨(R Z1128 u94 94),(R Z5205 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1956,Z5638,Z1956,Z1956⟩,⟨Z2826,Z6378,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z431 65),Z4344,Z7222,(R u65 Z431 65)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5321,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2151,(R Z5793 u120 120),Z2151,Z2151⟩,⟨(R (R Z3095 u52 52) u58 58),Z6554,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4611 u120 120),Z7563,(R u80 Z682 80)⟩,⟨Z1499,(R Z5428 u120 120),Z1499,Z1499⟩,⟨Z2310,(R Z5868 u127 127),Z2310,Z2310⟩,⟨Z3454,(R Z6747 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,Z6905,(R u65 Z29 65)⟩,⟨(R u20 Z976 20),(R Z4975 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1846 100),Z5551,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2587 116),(R Z6168 u74 74),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4211,(R Z7102 u74 74),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),Z5227,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5719,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2886 64),Z6418,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4390,Z7258,(R Z543 u76 76)⟩,⟨Z1375,(R Z5349 u120 120),Z1375,Z1375⟩,⟨Z2198,(R Z5810 u127 127),Z2198,Z2198⟩,⟨Z3231,Z6604,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z746 71),Z4667,Z7599,(R u71 Z746 71)⟩,⟨Z1580,Z5462,Z1580,Z1580⟩,⟨(R u126 Z2380 126),Z5980,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,Z6766,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,Z6965,(R u65 Z64 65)⟩,⟨Z1049,(R Z5018 u120 120),Z1049,Z1049⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5572,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2643 116),Z6212,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4278,(R Z7134 u74 74),(R u71 Z329 71)⟩,⟨Z1206,(R Z5274 u120 120),Z1206,Z1206⟩,⟨(R u71 Z2021 71),(R Z5750 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2954 121),Z6464,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u16 16),(R Z4466 u127 127),Z7325,(R (R u12 Z572 12) u16 16)⟩,⟨(R u12 Z1397 12),Z5382,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2233,(R Z5831 u127 127),Z2233,Z2233⟩,⟨Z3323,Z6664,Z3323,Z3323⟩⟩,⟨⟨Z811,(R Z4707 u127 127),Z7691,Z811⟩,⟨(R u80 Z1640 80),(R Z5480 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2413,Z6012,Z2413,Z2413⟩,⟨Z3574,Z6807,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3835,Z7024,(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5045,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1918 u117 117),(R Z5605 u120 120),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6276,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4310 u127 127),Z7175,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1274 121),Z5301,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u120 120),(R Z5773 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3020 57),Z6512,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,Z4570,Z7511,Z632⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5411 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u12 Z2255 12),(R Z5850 u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3422,Z6725,Z3422,Z3422⟩⟩,⟨⟨(R u20 Z875 20),(R Z4729 u127 127),Z7740,(R u20 Z875 20)⟩,⟨(R u65 Z1704 65),(R Z5499 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2451 u127 127),Z6056,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3632,Z6843,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R Z6890 u74 74),(R u1 Z17 1)⟩,⟨(R u20 Z926 20),Z4952,Z7793,(R u20 Z926 20)⟩,⟨Z1763,Z5536,Z1763,Z1763⟩,⟨(R u121 Z2535 121),(R Z6120 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z289,Z4088,(R Z7086 u74 74),Z289⟩,⟨(R u7 Z1137 7),Z5209,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R Z5644 u120 120),Z1963,Z1963⟩,⟨Z2836,Z6386,Z2836,Z2836⟩⟩,⟨⟨(R u12 Z454 12),(R Z4355 u117 117),Z7227,(R u12 Z454 12)⟩,⟨Z1347,Z5327,Z1347,Z1347⟩,⟨(R (R Z2162 u46 46) u58 58),Z5797,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6568,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4623,Z7581,(R u7 Z716 7)⟩,⟨Z1560,Z5433,Z1560,Z1560⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5872 u120 120) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,Z6752,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,Z6918,(R u65 Z33 65)⟩,⟨(R u20 Z984 20),Z4986,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5557,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2602 116),Z6182,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4231,(R Z7107 u74 74),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5233,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z5733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6428,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z549 12),Z4402,Z7262,(R u12 Z549 12)⟩,⟨Z1381,Z5368,Z1381,Z1381⟩,⟨Z2212,(R (R Z5815 u120 120) u127 127),Z2212,Z2212⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6618,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u80 Z787 80),Z4674,Z7608,(R u80 Z787 80)⟩,⟨Z1591,Z5468,Z1591,Z1591⟩,⟨(R u126 Z2388 126),Z5988,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3533,Z6773,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,Z6978,(R u65 Z71 65)⟩,⟨Z1070,Z5022,Z1070,Z1070⟩,⟨Z1873,(R Z5576 u127 127),Z1873,Z1873⟩,⟨(R u116 Z2647 116),Z6220,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4284,(R Z7146 u74 74),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5283,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2030,Z5754,Z2030,Z2030⟩,⟨(R u121 Z2958 121),Z6480,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z606,(R Z4539 u117 117),Z7354,Z606⟩,⟨(R u20 Z1403 20),Z5388,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2238,(R (R Z5836 u120 120) u127 127),Z2238,Z2238⟩,⟨Z3337,Z6686,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z827 1),(R Z4715 u117 117),Z7697,(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),(R Z5487 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2425,Z6020,Z2425,Z2425⟩,⟨Z3593,Z6813,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7041 u74 74),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z5050 u127 127),Z1106,Z1106⟩,⟨(R Z1922 u117 117),Z5615,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2735,Z6350,Z2735,Z2735⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4319,Z7203,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1280 121),(R (R Z5307 u117 117) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),(R Z5780 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3030 57),Z6520,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z647,(R Z4580 u120 120),Z7518,Z647⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5415 u120 120),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u100 Z2270 100),(R Z5854 u120 120),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3430,(R Z6734 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z895,Z4921,Z7747,Z895⟩,⟨(R Z1734 u36 36),(R Z5504 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2459,Z6064,Z2459,Z2459⟩,⟨Z3644,Z6851,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R Z6894 u74 74),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z4960,Z7823,(R Z966 u84 84)⟩,⟨(R Z1788 u36 36),Z5540,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2548 121),(R Z6130 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z294,Z4100,(R Z7091 u74 74),Z294⟩,⟨(R u7 Z1145 7),Z5214,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1971,(R (R Z5649 u117 117) u127 127),Z1971,Z1971⟩,⟨Z2850,Z6402,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z499 12),Z4364,Z7244,(R u12 Z499 12)⟩,⟨Z1359,Z5335,Z1359,Z1359⟩,⟨(R Z2186 u74 74),(R Z5801 u127 127),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u126 Z3198 126),Z6576,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4644,Z7590,(R u7 Z723 7)⟩,⟨Z1568,Z5437,Z1568,Z1568⟩,⟨Z2336,(R Z5960 u74 74),Z2336,Z2336⟩,⟨Z3506,Z6756,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z6926,(R u1 Z37 1)⟩,⟨(R (R u20 Z996 20) u52 52),Z5010,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5561,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2625,Z6192,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z320 71),(R Z4244 u120 120),(R Z7123 u74 74),(R u71 Z320 71)⟩,⟨(R u20 Z1183 20),Z5242,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1997 7),Z5738,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6436,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4409 u120 120),Z7283,(R u12 Z556 12)⟩,⟨Z1388,Z5374,Z1388,Z1388⟩,⟨Z2220,(R Z5819 u117 117),Z2220,Z2220⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6632,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u80 Z799 80),Z4688,Z7634,(R u80 Z799 80)⟩,⟨(R Z1603 u127 127),(R Z5472 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2394 126),Z5996,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,Z6795,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,Z6992,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),Z5027,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1885,(R Z5580 u127 127),Z1885,Z1885⟩,⟨Z2652,Z6244,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z4292,(R Z7158 u74 74),(R u7 Z338 7)⟩,⟨Z1235,(R Z5289 u120 120),Z1235,Z1235⟩,⟨Z2054,(R Z5760 u127 127),Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z6496,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,(R Z4551 u127 127),Z7490,Z620⟩,⟨(R u20 Z1409 20),(R Z5399 u117 117),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,⟨Z3378,Z6700,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4720 u117 117) u127 127),Z7723,(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z5491 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,(R Z6032 u74 74),Z2429,Z2429⟩,⟨Z3606,Z6828,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R Z7046 u74 74),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5055 u120 120) u127 127),Z1114,Z1114⟩,⟨Z1928,(R Z5622 u120 120),Z1928,Z1928⟩,⟨(R (R Z2743 u54 54) u61 61),Z6360,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4332,Z7207,(R u1 Z392 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5311 u120 120) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),Z6534,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,Z4591,Z7530,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),Z5420,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u100 Z2276 100),(R Z5860 u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3441,(R Z6738 u74 74),Z3441,Z3441⟩⟩,⟨⟨Z908,Z4931,Z7756,Z908⟩,⟨(R u100 Z1741 100),(R Z5508 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u80 Z2484 80),Z6076,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3651,Z6864,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z6898 u74 74),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R Z4965 u127 127),Z7834,(R u20 Z971 20)⟩,⟨(R u100 Z1796 100),(R Z5547 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6148 u74 74),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z298,(R Z4119 u127 127),(R Z7097 u74 74),Z298⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1975,Z5711,Z1975,Z1975⟩,⟨(R (R Z2874 u117 117) u120 120),Z6410,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z535,Z4380,Z7252,Z535⟩,⟨Z1369,Z5344,Z1369,Z1369⟩,⟨Z2191,Z5805,Z2191,Z2191⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6588,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4654,Z7594,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1575,(R Z5442 u127 127),Z1575,Z1575⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨Z3519,Z6760,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z6953,(R u1 Z41 1)⟩,⟨Z1038,Z5014,Z1038,Z1038⟩,⟨(R u100 Z1859 100),Z5566,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2635 u52 52),Z6202,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4256,(R Z7129 u74 74),(R u71 Z325 71)⟩,⟨(R u20 Z1195 20),Z5260,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2013 71),(R Z5744 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),Z6450,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4418 u127 127),Z7308,(R u12 Z566 12)⟩,⟨Z1392,(R Z5378 u117 117),Z1392,Z1392⟩,⟨Z2225,(R Z5825 u120 120),Z2225,Z2225⟩,⟨Z3319,Z6650,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4699 u120 120),Z7642,(R u80 (R Z806 u76 76) 80)⟩,⟨Z1611,Z5476,Z1611,Z1611⟩,⟨Z2403,Z6004,Z2403,Z2403⟩,⟨Z3568,Z6800,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,Z7000,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5039 u120 120),Z1082,Z1082⟩,⟨Z1895,(R Z5584 u120 120),Z1895,Z1895⟩,⟨Z2658,Z6260,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z361 71),(R Z4302 u120 120),(R Z7166 u74 74),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),Z5296,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z2061 100),Z5769,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6504,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z626,Z4559,Z7497,Z626⟩,⟨Z1421,(R Z5405 u120 120),Z1421,Z1421⟩,⟨Z2248,(R Z5846 u127 127),Z2248,Z2248⟩,⟨Z3385,Z6717,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4725 u120 120) u127 127),Z7735,(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z5495 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2440,Z6046,Z2440,Z2440⟩,⟨Z3611,Z6835,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z259,Z4059,(R Z7050 u74 74),Z259⟩,⟨(R Z1123 u94 94),Z5195,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5631 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6368,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4339,Z7216,(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5316,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z6544,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4602,Z7549,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1495 u94 94),Z5424,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2285 100),(R Z5864 u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3447,(R Z6742 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R Z912 u84 84),Z4943,Z7763,(R Z912 u84 84)⟩,⟨(R u100 Z1750 100),Z5513,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u80 Z2493 80),Z6098,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3666,Z6874,Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41710 ok41710)
