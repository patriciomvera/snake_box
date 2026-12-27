import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s17344 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128651317035072) (lf 155653) (lf 155653)) (lf 4228259887) (lf 13208400238713586335814) (lf 1053952273028038728)) (node (node (lf 1187975) (lf 1035945568885276758) (lf 1187975) (lf 1187975)) (lf 105015575691422) (lf 3383707) (lf 7896017197248293535772)) (node (node (lf 12282224791) (lf 101164197412872) (lf 12282224791) (lf 12282224791)) (lf 14698537163) (lf 3424597) (lf 7822239241346715402292)) (node (node (lf 88521290514576) (lf 8191237162221244547104) (lf 88521290514576) (lf 88521290514576)) (lf 1558297154224275530) (lf 1026906486007955484) (lf 8633977046484216512566))) (node (node (node (lf 1409359877) (lf 8486484168583169130568) (lf 1409359877) (lf 1409359877)) (lf 12148170899) (lf 1925327) (lf 116556688949255)) (node (node (lf 2214731785) (lf 8634103167064992415834) (lf 2214731785) (lf 2214731785)) (lf 15235375299) (lf 3277077) (lf 819740902141902876)) (node (node (lf 1269787) (lf 828747003226963980) (lf 1269787) (lf 1269787)) (lf 14966972619) (lf 3391845) (lf 98964502741044)) (node (node (lf 1315106069256880132) (lf 909828291207708714) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 53332690001999) (lf 963869285364187188) (lf 981884782378696758))) (node (node (node (lf 1122439) (lf 1053952272424058952) (lf 1122439) (lf 1122439)) (lf 11437512784544503578662) (lf 1859763) (lf 119854821228555)) (node (node (lf 14161240211) (lf 1035953266674679908) (lf 14161240211) (lf 14161240211)) (lf 14295801989) (lf 3162407) (lf 900805695837372444)) (node (node (lf 1279038238836817932) (lf 7305631310497920057364) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14698586323) (lf 3449251) (lf 8486466143189543338036)) (node (node (lf 125906229436549) (lf 122058139566174) (lf 125906229436549) (lf 125906229436549)) (lf 193520556818464) (lf 963870384875814966) (lf 1053952271081603136))) (node (node (node (lf 1155211) (lf 116556286394452) (lf 1155211) (lf 1155211)) (lf 12819194011) (lf 206716307161192) (lf 125352379449355)) (node (node (lf 10537312389) (lf 693629116385280008) (lf 10537312389) (lf 10537312389)) (lf 44535120453701) (lf 3350935) (lf 981870489130188828)) (node (node (lf 12819112095) (lf 8191210135125922136086) (lf 12819112095) (lf 12819112095)) (lf 14295916693) (lf 117656804573195) (lf 1026919679543509044)) (node (lf 101166211170440) (lf 1876069) (lf 6442975243) (lf 117655797940288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486457146985404858440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12819226795) (lf 16577781927) (lf 109960223506504)) (node (node (lf 1302667) (lf 1026938370838528086) (lf 1302667) (lf 1302667)) (lf 175926222913568) (lf 3260681) (lf 8633886960198017777692)) (node (node (lf 1237141) (lf 882780299124572168) (lf 1237141) (lf 1237141)) (lf 8634058124478159274122) (lf 3424599) (lf 8412535051706494795828)) (node (node (lf 6644097059) (lf 87967910199328) (lf 6644097059) (lf 6644097059)) (lf 12765570287405265141786) (lf 1053928081825431563) (lf 954863183003811894))) (node (node (node (lf 2483200005) (lf 1026930672914923592) (lf 2483200005) (lf 2483200005)) (lf 1466531) (lf 128658297176238) (lf 1026938369496236039)) (node (node (lf 5436219409) (lf 1035947769519194202) (lf 5436219409) (lf 5436219409)) (lf 11953940559313576148996) (lf 3277079) (lf 963856087936139292)) (node (node (lf 120407060603027) (lf 101164465848332) (lf 120407060603027) (lf 120407060603027)) (lf 53331750412361) (lf 3441003) (lf 8412616116499787612212)) (node (node (lf 12148056227) (lf 12348882992) (lf 12148056227) (lf 12148056227)) (lf 69825498701855) (lf 1026919680147488820) (lf 8634103147273783115830))) (node (node (node (lf 1122313) (lf 8412679184486756958292) (lf 1122313) (lf 1122313)) (lf 7010591510958326464662) (lf 8523817079) (lf 125351037239307)) (node (node (lf 46731190509587) (lf 126452293894246) (lf 46731190509587) (lf 46731190509587)) (lf 47833655337027) (lf 3178801) (lf 954848890963263516)) (node (node (lf 86321998758028) (lf 8191102047635353419796) (lf 86321998758028) (lf 86321998758028)) (lf 14430134467) (lf 3187075) (lf 8412697181293080428596)) (node (node (lf 10847144907794593103878) (lf 8191246189211708604484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6913040483) (lf 1026920777309929483) (lf 981901273039798336))) (node (node (node (lf 1155085) (lf 1026937271326900308) (lf 1155085) (lf 1155085)) (lf 12752076954) (lf 210015244697694) (lf 126452897874022)) (node (node (lf 14295408773) (lf 720650714149552136) (lf 14295408773) (lf 14295408773)) (lf 44535120453641) (lf 3506497) (lf 85769960816668)) (node (node (lf 14966579355) (lf 82470352060438) (lf 14966579355) (lf 14966579355)) (lf 47834326425623) (lf 128651921014795) (lf 1053941277307781172)) (node (lf 1342097980609806346) (lf 7047258149) (lf 128651921014848) (lf 1053962166686400576)))) (node (node (node (node (lf 1204359) (lf 963880277863219272) (lf 1204359) (lf 1204359)) (lf 1369129474381430800) (lf 57731273498697) (lf 1026937272333533268)) (node (node (lf 1695879) (lf 1035945570495938646) (lf 1695879) (lf 1695879)) (lf 13356277955) (lf 3244301) (lf 7379517370382741323804)) (node (node (lf 12416458901) (lf 8191246156226359771144) (lf 12416458901) (lf 12416458901)) (lf 13557596300) (lf 3440987) (lf 954862082686713908)) (node (node (lf 11476983971) (lf 8191210143922015158310) (lf 11476983971) (lf 11476983971)) (lf 120410684874907) (lf 85770967695388) (lf 954863185017077814))) (node (node (node (lf 13221666949) (lf 109959619280968) (lf 13221666949) (lf 13221666949)) (lf 169328347856916) (lf 811091) (lf 1035945568885194763)) (node (node (lf 1543675923) (lf 1035953265466703968) (lf 1543675923) (lf 1543675923)) (lf 15369543875) (lf 3375389) (lf 1053928081825726492)) (node (node (lf 14698111123) (lf 5903633724897170210836) (lf 14698111123) (lf 14698111123)) (lf 1728595) (lf 3359091) (lf 900818889976905780)) (node (node (lf 1351813) (lf 6979977264) (lf 1351813) (lf 1351813)) (lf 122610245099679) (lf 98965107179572) (lf 1053942376416755766))) (node (node (node (lf 1187977) (lf 8412697198885266473044) (lf 1187977) (lf 1187977)) (lf 9076653869361651826838) (lf 8523800679) (lf 128649974775819)) (node (node (lf 46732801187861) (lf 5903624711100845686792) (lf 46732801187861) (lf 46732801187861)) (lf 56630687948871) (lf 3391797) (lf 8412679153700431380508)) (node (node (lf 2214846487) (lf 891794097059708948) (lf 2214846487) (lf 2214846487)) (lf 1744981) (lf 3383707) (lf 1026919677798645812)) (node (lf 127005875298467) (lf 15772459235) (lf 100064618856502) (lf 1053958868151468096))) (node (node (node (lf 10537279629) (lf 1053958869091172436) (lf 10537279629) (lf 10537279629)) (lf 35738356211759) (lf 3187075) (lf 128650914381835)) (node (node (lf 117110136283269) (lf 747672311913824264) (lf 117110136283269) (lf 117110136283269)) (lf 57729796874249) (lf 3342663) (lf 1026906485001322524)) (node (node (lf 1318945) (lf 891797393983979546) (lf 1318945) (lf 1318945)) (lf 12618104419007622332438) (lf 819740897712504839) (lf 963870381587300406)) (node (lf 15771984035) (lf 125909316706469) (lf 9060728896) (lf 128649974775872)))) (node (node (node (node (lf 1335443) (lf 963880279473832008) (lf 1335443) (lf 1335443)) (lf 3691405347) (lf 1630361895557480490) (lf 1053958868151468043)) (node (node (lf 7600842271574581133446) (lf 1035947767908532314) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 13624729795) (lf 3260687) (lf 819740900531290140)) (node (node (lf 1319049) (lf 999873890375827464) (lf 1319049) (lf 1319049)) (lf 6376005711) (lf 3408225) (lf 1026919677798383668)) (node (node (lf 8338730055520019054755) (lf 891803992664358950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 120410617757850) (lf 98965106720820) (lf 8634040096878999814198))) (node (node (node (lf 73735) (lf 1026930674659786824) (lf 73735) (lf 73735)) (lf 99517749035156) (lf 2023651) (lf 117656804900950)) (node (node (lf 10403094675) (lf 1053968763756265568) (lf 10403094675) (lf 10403094675)) (lf 13490495621) (lf 3522845) (lf 8412616103305648078876)) (node (node (lf 15944730714125) (lf 720657307461222420) (lf 15944730714125) (lf 15944730714125)) (lf 6107619411) (lf 3252619) (lf 954862085505450036)) (node (node (lf 15369281669) (lf 999907981276201030) (lf 15369281669) (lf 15369281669)) (lf 122610177917086) (lf 900819990092513334) (lf 963880277192015936))) (node (node (node (lf 106507) (lf 981901275455766612) (lf 106507) (lf 106507)) (lf 1515703) (lf 7986798647) (lf 1035953265466703879)) (node (node (lf 14295408787) (lf 7305586267904576503816) (lf 14295408787) (lf 14295408787)) (lf 8486430125394151096454) (lf 3359031) (lf 981870487116922908)) (node (node (lf 6375596055) (lf 828753600967917590) (lf 6375596055) (lf 6375596055)) (lf 1531270608053633044) (lf 3539327) (lf 98964503003188)) (node (lf 12416491657) (lf 15504007331) (lf 117656804573248) (lf 117654187327552))) (node (node (node (lf 1286285) (lf 8634058128869695373398) (lf 1286285) (lf 1286285)) (lf 69823350956063) (lf 3318163) (lf 9060728952)) (node (node (lf 10256777031044682629126) (lf 74773770403848) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 110514207752328) (lf 3244363) (lf 1053928082765594652)) (node (node (lf 53330676293649) (lf 8191102054232423186464) (lf 53330676293649) (lf 53330676293649)) (lf 1761481) (lf 900805696441352220) (lf 7822320307239519846454)) (node (lf 1392780) (lf 15369535652) (lf 981894678989979720) (lf 125352782102592))))) (node (node (node (node (node (lf 286725) (lf 7896161336625625464904) (lf 286725) (lf 286725)) (lf 3154468903) (lf 13208400238713586335782) (lf 109960223457352)) (node (node (lf 1302673) (lf 1053959967663194198) (lf 1302673) (lf 1302673)) (lf 35738356162593) (lf 3178761) (lf 8043591149838238384156)) (node (node (lf 14429905047) (lf 7305766411889671651336) (lf 14429905047) (lf 14429905047)) (lf 14698504387) (lf 3490133) (lf 7896026217641687826484)) (node (node (lf 2617548835) (lf 891800692518862880) (lf 2617548835) (lf 2617548835)) (lf 1558297154224275482) (lf 1026906486276390940) (lf 900819989085880374))) (node (node (node (lf 2483101701) (lf 8634058121173113978952) (lf 2483101701) (lf 2483101701)) (lf 1499315) (lf 1925295) (lf 116557293273172)) (node (node (lf 3288473609) (lf 1026940569861783642) (lf 3288473609) (lf 3288473609)) (lf 1613893) (lf 3162391) (lf 819740902544556060)) (node (node (lf 10404098780955983101962) (lf 828750301761896460) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1695947) (lf 3506533) (lf 7896107282434980642868)) (node (node (lf 1351843) (lf 7453376411968333201450) (lf 1351843) (lf 1351843)) (lf 69825498701911) (lf 963869282075574283) (lf 1026920777310273590))) (node (node (node (lf 1237127) (lf 109959619477576) (lf 1237127) (lf 1237127)) (lf 11437512784544503578646) (lf 1728691) (lf 119856096542810)) (node (node (lf 7748434236364146507923) (lf 1035953267077333092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15369543813) (lf 3309863) (lf 8412670146501176623132)) (node (node (lf 1279039888305586188) (lf 720657309608706068) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 14295916739) (lf 3473785) (lf 8634040095779488186420)) (node (node (lf 1368103) (lf 7453376422963449479230) (lf 1368103) (lf 1368103)) (lf 1585320401457250336) (lf 981884783385329718) (lf 109959216431168))) (node (node (node (lf 1269899) (lf 116556689047636) (lf 1269899) (lf 1269899)) (lf 12013887643) (lf 206716307161192) (lf 125353386295396)) (node (node (lf 12147990677) (lf 7305631303900850290696) (lf 12147990677) (lf 12147990677)) (lf 57729259987013) (lf 3375425) (lf 1026906483659112476)) (node (node (lf 14966595743) (lf 891795194960723990) (lf 14966595743) (lf 14966595743)) (lf 14295802005) (lf 9060483083) (lf 1035926878395613236)) (node (lf 12349390984) (lf 57731139264581) (lf 125353386082368) (lf 117656200593472)))) (node (node (node (node (lf 1106053) (lf 8634031099575349706824) (lf 1106053) (lf 1106053)) (lf 1433771) (lf 15503777959) (lf 981901273039798283)) (node (node (lf 1695883) (lf 1026938371241181270) (lf 1695883) (lf 1695883)) (lf 4765294659) (lf 3293449) (lf 810733702887145500)) (node (node (lf 1319063) (lf 882780300735184904) (lf 1319063) (lf 1319063)) (lf 13624713357) (lf 3490135) (lf 8486322028001467220020)) (node (node (lf 11476967587) (lf 999887085186564128) (lf 11476967587) (lf 11476967587)) (lf 122610245066955) (lf 1053928084040663068) (lf 8412670160794827784246))) (node (node (node (lf 4630683653) (lf 1035937872303882312) (lf 4630683653) (lf 4630683653)) (lf 1466515) (lf 974947) (lf 1026938371845161046)) (node (node (lf 10805715085) (lf 1053962167626055770) (lf 10805715085) (lf 10805715085)) (lf 13490495683) (lf 3293463) (lf 981870486714056732)) (node (node (lf 14698127515) (lf 8191246158425383026700) (lf 14698127515) (lf 14698127515)) (lf 53331750363153) (lf 3457387) (lf 8486403092794760036404)) (node (node (lf 15369281699) (lf 891817184522125360) (lf 15369281699) (lf 15369281699)) (lf 69825364451415) (lf 1026919680415924276) (lf 1026920778652483638))) (node (node (node (lf 1188959098322862084) (lf 8486466160781729382484) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 9076653869361651925158) (lf 8121147495) (lf 126452897726560)) (node (node (lf 46732801122323) (lf 128651317149802) (lf 46732801122323) (lf 46732801122323)) (lf 47834058006599) (lf 3244337) (lf 954848891365916700)) (node (node (lf 87971467526284) (lf 101165002719252) (lf 87971467526284) (lf 87971467526284)) (lf 14430134419) (lf 3219847) (lf 8634058110177997701172)) (node (node (lf 12282290339) (lf 909835983359918150) (lf 12282290339) (lf 12282290339)) (lf 7181475939) (lf 1053942375476805639) (lf 116554675683392))) (node (node (node (lf 9887580933094851559428) (lf 1026937271729553492) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 11946770586) (lf 210015244697662) (lf 126451891093515)) (node (node (lf 14295670933) (lf 7305658325498614562824) (lf 14295670933) (lf 14295670933)) (lf 57729259986953) (lf 3522881) (lf 85770363469852)) (node (node (lf 12819095703) (lf 828750302701420570) (lf 12819095703) (lf 12819095703)) (lf 52232641372183) (lf 9060679691) (lf 98964503199796)) (node (lf 1433771) (lf 57731139018789) (lf 128649974513675) (lf 119854821228608)))) (node (node (node (node (lf 1597575) (lf 8412679177889687191624) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 66527500755017) (lf 1026937269984591883)) (node (node (lf 1433759) (lf 1053959968602800214) (lf 1433759) (lf 1433759)) (lf 13624713411) (lf 3162383) (lf 7822239228152575868956)) (node (node (lf 1319061) (lf 891787499989942280) (lf 1319061) (lf 1319061)) (lf 1605772) (lf 3318163) (lf 963869282075672628)) (node (node (lf 15235080355) (lf 882796791798988838) (lf 15235080355) (lf 15235080355)) (lf 122060489244874) (lf 85771236130844) (lf 963870382258569270))) (node (node (node (lf 13221798021) (lf 8486529204579442917448) (lf 13221798021) (lf 13221798021)) (lf 169328347742228) (lf 811059) (lf 1053959969609433174)) (node (node (lf 1812111379) (lf 1053967664244621408) (lf 1812111379) (lf 1812111379)) (lf 125908377182403) (lf 3391773) (lf 85769960554524)) (node (node (lf 8043492070650799079562) (lf 675621314945531924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5839167571) (lf 3391859) (lf 8412670159695316156468)) (node (node (lf 1876133) (lf 104465953521726) (lf 1876133) (lf 1876133)) (lf 122610177982670) (lf 98964502642695) (lf 1053942376819408950))) (node (node (node (lf 13490069641) (lf 8486484175180238897236) (lf 13490069641) (lf 13490069641)) (lf 9076653868811560468630) (lf 8523800663) (lf 9060679776)) (node (node (lf 46732801122309) (lf 7305577260705321746440) (lf 46732801122309) (lf 46732801122309)) (lf 98531217821735768159698950) (lf 3424565) (lf 8486466129995403804700)) (node (node (lf 4228128799) (lf 81370840432660) (lf 4228128799) (lf 4228128799)) (lf 46734814781461) (lf 3408255) (lf 1035926877187604532)) (node (lf 8486322024707295297670) (lf 15369789635) (lf 109960223064128) (lf 116556286296128))) (node (node (node (lf 1187981) (lf 1053958869493825620) (lf 1187981) (lf 1187981)) (lf 35738356211743) (lf 3195139) (lf 128652189565034)) (node (node (lf 7822230220957683957892) (lf 7305676339897124077576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12101532526851584983048) (lf 3457353) (lf 1026906485403975708)) (node (node (lf 35736342749213) (lf 8191246166121964421146) (lf 35736342749213) (lf 35736342749213)) (lf 9076798001593970114710) (lf 819740903148535836) (lf 1026920777310011446)) (node (lf 11476967565) (lf 15369781444) (lf 8456241163) (lf 1035953265466703936)))) (node (node (node (node (lf 1597587) (lf 963880279876485192) (lf 1597587) (lf 1597587)) (lf 12282405043) (lf 129207784521898) (lf 1053958870366240852)) (node (node (lf 2214731789) (lf 1053962166686449754) (lf 2214731789) (lf 2214731789)) (lf 14161600707) (lf 3326223) (lf 8412535038512355262492)) (node (node (lf 1515681) (lf 74773770665992) (lf 1515681) (lf 1515681)) (lf 5302214727) (lf 3440993) (lf 1035926877187342388)) (node (node (lf 1351717) (lf 909818389563260966) (lf 1351717) (lf 1351717)) (lf 1826911) (lf 98960341893131) (lf 963870384271835190))) (node (node (node (lf 188423) (lf 8634112164368642523208) (lf 188423) (lf 188423)) (lf 1499191) (lf 2023635) (lf 1026940568519524363)) (node (node (lf 12013707411) (lf 126451891093600) (lf 12013707411) (lf 12013707411)) (lf 125908377215173) (lf 3211553) (lf 8486403079600620503068)) (node (node (lf 18143888187405) (lf 828750302298767380) (lf 18143888187405) (lf 18143888187405)) (lf 5839151171) (lf 3375481) (lf 8043744285419708792884)) (node (node (lf 12148056197) (lf 108864000032838) (lf 12148056197) (lf 12148056197)) (lf 122609909481630) (lf 954863182198259719) (lf 981894675969933376))) (node (node (node (lf 221195) (lf 1026937269984690260) (lf 221195) (lf 221195)) (lf 1515701) (lf 16577781975) (lf 1035953267949748324)) (node (node (lf 99516339626131) (lf 675614716265152520) (lf 99516339626131) (lf 99516339626131)) (lf 8486466154191170060422) (lf 3424567) (lf 8412697168098940895260)) (node (node (lf 6375858207) (lf 8191102048734865047574) (lf 6375858207) (lf 6375858207)) (lf 1531270608053633044) (lf 85770966892555) (lf 8486529193584326639668)) (node (lf 101166211170440) (lf 15772442819) (lf 117653516058635) (lf 1026938369496236096))) (node (node (node (lf 647215) (lf 981902374564741206) (lf 647215) (lf 647215)) (lf 11732696719070564040734) (lf 3449251) (lf 6715425576528734748700)) (node (node (lf 10671546515) (lf 891813890416492552) (lf 10671546515) (lf 10671546515)) (lf 1663051) (lf 3178833) (lf 1053928083168247836)) (node (node (lf 10625756950164884652048) (lf 999900283084193824) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1745097) (lf 963856091224653852) (lf 7896107283534492270646)) (node (lf 11409850508) (lf 1892455) (lf 109960223260744) (lf 1053968763756265536))))) (node (node (node (node (node (lf 286731) (lf 954873078608461896) (lf 286731) (lf 286731)) (lf 4228243495) (lf 108203214755541699262988326) (lf 109960491892808)) (node (node (lf 1433745) (lf 8486529212276024311894) (lf 1433745) (lf 1433745)) (lf 175926223028272) (lf 3211529) (lf 810733701276532764)) (node (node (lf 118209782145171) (lf 8191210127429340741640) (lf 118209782145171) (lf 118209782145171)) (lf 15772246211) (lf 3539285) (lf 8043600170231632674868)) (node (node (lf 2886000675) (lf 8191246169420499304480) (lf 2886000675) (lf 2886000675)) (lf 1558297154224209946) (lf 1035913683047514123) (lf 7896161326730020814902))) (node (node (node (lf 1409392645) (lf 981894677983346760) (lf 1409392645) (lf 1409392645)) (lf 12282388643) (lf 1892559) (lf 981902375571374166)) (node (node (lf 3288604689) (lf 1026940570264436826) (lf 3288604689) (lf 3288604689)) (lf 46734143692867) (lf 3211543) (lf 900805692213428252)) (node (node (lf 85232590831888008332066826) (lf 8191075021639542636556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1695943) (lf 3457383) (lf 8043681235024925491252)) (node (node (lf 12148056227) (lf 891806190077001770) (lf 12148056227) (lf 12148056227)) (lf 53332690001951) (lf 981883680853491723) (lf 1053942375477149750))) (node (node (node (lf 1368199) (lf 8043744303011894837332) (lf 1368199) (lf 1368199)) (lf 11437512780695877238806) (lf 135255098540210) (lf 119855828156506)) (node (node (lf 1220629) (lf 125352782266468) (lf 1220629) (lf 1220629)) (lf 8412670170696942895236) (lf 3162411) (lf 8486457122796149047324)) (node (node (lf 87971467575444) (lf 8191075026037589147668) (lf 87971467575444) (lf 87971467575444)) (lf 14295916691) (lf 3506553) (lf 963869284760207412)) (node (node (lf 30239724199971) (lf 891817185193279550) (lf 30239724199971) (lf 30239724199971)) (lf 193520556703776) (lf 100064618610742) (lf 109959619084352))) (node (node (node (lf 1400971) (lf 8486529211176512684116) (lf 1400971) (lf 1400971)) (lf 12752142506) (lf 25233924214) (lf 125352782102539)) (node (node (lf 14295474325) (lf 720650712538939400) (lf 14295474325) (lf 14295474325)) (lf 40136939708425) (lf 3408193) (lf 1035913683048071196)) (node (node (lf 10671579287) (lf 8191246163922941165590) (lf 10671579287) (lf 10671579287)) (lf 117112082825364) (lf 125353386082315) (lf 1035926878798266420)) (node (lf 12349374600) (lf 6778806309) (lf 125351036977163) (lf 119853210615872)))) (node (node (node (node (lf 1204357) (lf 954873080621727816) (lf 1204357) (lf 1204357)) (lf 1564847) (lf 1108012517094375590) (lf 116557293027412)) (node (node (lf 1302663) (lf 8634112172065223917654) (lf 1302663) (lf 1302663)) (lf 5033746499) (lf 3178765) (lf 810733703289798684)) (node (node (lf 1237129) (lf 7453376393276635529224) (lf 1237129) (lf 1237129)) (lf 1654980) (lf 3359067) (lf 8633895980591412068404)) (node (node (lf 12013838499) (lf 891813892429758502) (lf 12013838499) (lf 12013838499)) (lf 122610245066907) (lf 85770967646236) (lf 8486457137089800208438))) (node (node (node (lf 10000375941) (lf 1053952271081799752) (lf 10000375941) (lf 10000375941)) (lf 1482805) (lf 974931) (lf 1026938369496236043)) (node (node (lf 87970662154376) (lf 1053962168028708954) (lf 87970662154376) (lf 87970662154376)) (lf 125907571876035) (lf 3326231) (lf 1026906483658850332)) (node (node (lf 10671579283) (lf 891789699013197836) (lf 10671579283) (lf 10671579283)) (lf 1513254010252492816) (lf 3285391) (lf 8633977045384704884788)) (node (node (lf 125906229436579) (lf 108857020432432) (lf 125906229436579) (lf 125906229436579)) (lf 105785658223678075989245982) (lf 1053941277911760948) (lf 1026920779055136822))) (node (node (node (lf 9740205138888510980100) (lf 8634040113371674230868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653869361651925142) (lf 8121147479) (lf 126450683084811)) (node (node (lf 29139004465157) (lf 630578719991365640) (lf 29139004465157) (lf 29139004465157)) (lf 56630687899719) (lf 3309873) (lf 8043744272225569259548)) (node (node (lf 1302559) (lf 8191237155624174780436) (lf 1302559) (lf 1302559)) (lf 14698569923) (lf 3416479) (lf 981883682867068980)) (node (node (lf 15503515811) (lf 999907975907491910) (lf 15503515811) (lf 15503515811)) (lf 7181492323) (lf 1053942375476805643) (lf 1026937269984591936))) (node (node (node (lf 1206973497100812292) (lf 1035944470581657684) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 104465551409306) (lf 1720444884563509310) (lf 126453166309478)) (node (node (lf 99516339626117) (lf 747672310303211528) (lf 99516339626117) (lf 99516339626117)) (lf 57729796874309) (lf 3547567) (lf 8486529180390187106332)) (node (node (lf 14966841503) (lf 8191075029336124031002) (lf 14966841503) (lf 14966841503)) (lf 12618104422856248672326) (lf 810733703893778460) (lf 900819985864589366)) (node (lf 1400995) (lf 6778560549) (lf 9060679744) (lf 125351037239360)))) (node (node (node (node (lf 1204363) (lf 8486466154184659615816) (lf 1204363) (lf 1204363)) (lf 3691421747) (lf 66527500738633) (lf 1035944469373550603)) (node (node (lf 1695903) (lf 1053959969005453398) (lf 1695903) (lf 1695903)) (lf 14161584323) (lf 3211535) (lf 7896026204447548293148)) (node (node (lf 1220745) (lf 909801896888844296) (lf 1220745) (lf 1220745)) (lf 5436465227) (lf 3342687) (lf 981883680853590068)) (node (node (lf 12013887651) (lf 891803991053746214) (lf 12013887651) (lf 12013887651)) (lf 122060489244826) (lf 819754091852234759) (lf 8412679167994082541622))) (node (node (node (lf 7231862348606289805445) (lf 8634103157169387765832) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101167217918116) (lf 679987) (lf 117656804851798)) (node (node (lf 1812127763) (lf 125352379449440) (lf 1812127763) (lf 1812127763)) (lf 14295834821) (lf 3440925) (lf 85770363207708)) (node (node (lf 1286173) (lf 6051252713483388846100) (lf 1286173) (lf 1286173)) (lf 6107603027) (lf 3424627) (lf 8634031088580233429044)) (node (node (lf 12148056197) (lf 107764488405060) (lf 12148056197) (lf 12148056197)) (lf 1004422578034032798) (lf 98965107228724) (lf 100064014827574))) (node (node (node (lf 1646729) (lf 8634058127770183745620) (lf 1646729) (lf 1646729)) (lf 12416639157) (lf 8523800631) (lf 8053850123)) (node (node (lf 10182981046450943836164) (lf 666607517010395144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 127007083520195) (lf 3473717) (lf 8634040082585348653084)) (node (node (lf 2080595991) (lf 8191075027137100775446) (lf 2080595991) (lf 2080595991)) (lf 186922681647172) (lf 3441023) (lf 1053941275965521972)) (node (lf 12416508069) (lf 15369789603) (lf 116557292929088) (lf 116556688949312))) (node (node (node (lf 10537246853) (lf 116556689244244) (lf 10537246853) (lf 10537246853)) (lf 69823350956087) (lf 3227907) (lf 128651921178730)) (node (node (lf 1237015) (lf 891787497708060680) (lf 1237015) (lf 1237015)) (lf 12101532530700077006856) (lf 3162443) (lf 1035913684256079900)) (node (node (lf 35736342732817) (lf 891797395594592282) (lf 35736342732817) (lf 35736342732817)) (lf 14430150857) (lf 819740897712504843) (lf 1035927976698970166)) (node (lf 1392804) (lf 15369781412) (lf 954873081225707592) (lf 1053967664244621376)))) (node (node (node (node (lf 1597603) (lf 981894676372734024) (lf 1597603) (lf 1597603)) (lf 1482931) (lf 876645) (lf 116557293224020)) (node (node (lf 3288473613) (lf 119854821277786) (lf 3288473613) (lf 3288473613)) (lf 15235342531) (lf 3195157) (lf 8486322014807327686684)) (node (node (lf 1515657) (lf 999873891047030792) (lf 1515657) (lf 1515657)) (lf 6375989319) (lf 3490145) (lf 1053941275965259828)) (node (node (lf 55528894275619) (lf 999890383050244134) (lf 55528894275619) (lf 55528894275619)) (lf 53332690034775) (lf 900818890580885556) (lf 8412697182392592056374))) (node (node (node (lf 319495) (lf 1035937873914544200) (lf 319495) (lf 319495)) (lf 30239992635415) (lf 2023603) (lf 1035947767908483083)) (node (node (lf 14161191059) (lf 128650914381920) (lf 14161191059) (lf 14161191059)) (lf 125907571875973) (lf 3244321) (lf 8633977032190565351452)) (node (node (lf 1279039888305635348) (lf 7010483405318030360596) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 5839151123) (lf 3408249) (lf 963869282746941492)) (node (node (lf 15369412773) (lf 111063023288394) (lf 15369412773) (lf 15369412773)) (lf 53332689952801) (lf 954863185621057590) (lf 1026930672914726976))) (node (node (node (lf 352267) (lf 1035944469373648980) (lf 352267) (lf 352267)) (lf 12819259563) (lf 16577781943) (lf 1053967666190827620)) (node (node (lf 117108525670547) (lf 675614717875765256) (lf 117108525670547) (lf 117108525670547)) (lf 8486466157489704943750) (lf 3522871) (lf 8634058096983858167836)) (node (node (lf 10805829787) (lf 999900282413105174) (lf 10805829787) (lf 10805829787)) (lf 186922681532436) (lf 98965106622475) (lf 8634103146174271488052)) (node (lf 12349391012) (lf 15772442787) (lf 119852807749643) (lf 1035945568885194816))) (node (node (node (lf 81605370723245044590002182) (lf 981902374967394390) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12819292335) (lf 3514795) (lf 7379508363183486566428)) (node (node (lf 12282159251) (lf 101164197216264) (lf 12282159251) (lf 12282159251)) (lf 12175256455500754599946) (lf 3375445) (lf 819754092523339828)) (node (node (lf 10805829789) (lf 101165808025632) (lf 10805829789) (lf 10805829789)) (lf 14363033800) (lf 981870486713761803) (lf 8043681236124437119030)) (node (lf 1343628) (lf 57731273252903) (lf 1026930675263766600) (lf 126451891093568))))) (node (node (node (node (node (lf 286739) (lf 8412670170690432434248) (lf 286739) (lf 286739)) (lf 11745452199) (lf 15504007335) (lf 109959619084295)) (node (node (lf 1695889) (lf 8634103164865969160278) (lf 1695889) (lf 1695889)) (lf 175926223028256) (lf 3227913) (lf 8412526031313100505116)) (node (node (lf 10805764245) (lf 7305793433487435923464) (lf 10805764245) (lf 10805764245)) (lf 15772377291) (lf 3359063) (lf 819754094670823476)) (node (node (lf 3422871587) (lf 891800694129475616) (lf 3422871587) (lf 3422871587)) (lf 1558295504352788506) (lf 1053928083772227612) (lf 8043735279319965663286))) (node (node (node (lf 2483134469) (lf 981894678385999944) (lf 2483134469) (lf 2483134469)) (lf 12282388627) (lf 1892527) (lf 117656804655190)) (node (node (lf 5436088337) (lf 1035947769116541018) (lf 5436088337) (lf 5436088337)) (lf 55531042054213) (lf 3227927) (lf 954848888547180572)) (node (node (lf 10537361555) (lf 765688909446594572) (lf 10537361555) (lf 10537361555)) (lf 1827023) (lf 3391851) (lf 900818887963639860)) (node (node (lf 15369281699) (lf 122058139484208) (lf 15369281699) (lf 15369281699)) (lf 69825498701903) (lf 98965106982964) (lf 8486529194683838267446))) (node (node (node (lf 1630343) (lf 963886874932985940) (lf 1630343) (lf 1630343)) (lf 135802505339063) (lf 2023543) (lf 125353386082400)) (node (node (lf 29139004465171) (lf 1053968764695822438) (lf 29139004465171) (lf 29139004465171)) (lf 1630279) (lf 3244331) (lf 8634031075386093895708)) (node (node (lf 87971467575436) (lf 8191093040436098662420) (lf 87971467575436) (lf 87971467575436)) (lf 14698602707) (lf 3539321) (lf 981883681256456244)) (node (node (lf 10846928735012479320070) (lf 8191246185913173721150) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1859683) (lf 1026920777309929479) (lf 963886874261880896))) (node (node (node (lf 1663115) (lf 8634103163766457532500) (lf 1663115) (lf 1663115)) (lf 12752142490) (lf 25233924200) (lf 1053968763756265483)) (node (node (lf 12147925125) (lf 8191075019440519381000) (lf 12147925125) (lf 12147925125)) (lf 57729796874311) (lf 3440961) (lf 1053928081825988636)) (node (node (lf 12819095707) (lf 891795196571336726) (lf 12819095707) (lf 12819095707)) (lf 1761367) (lf 126452897726475) (lf 1053941276905127988)) (node (lf 1400875) (lf 7047258181) (lf 126450682822667) (lf 1026940568519524416)))) (node (node (node (node (lf 1597573) (lf 8043744296414825070664) (lf 1597573) (lf 1597573)) (lf 167129056133136) (lf 66527500755045) (lf 116557561462868)) (node (node (lf 1433735) (lf 1035945570093285462) (lf 1433735) (lf 1433735)) (lf 6644359235) (lf 3195149) (lf 819740898383806492)) (node (node (lf 1515671) (lf 891787498379329544) (lf 1515671) (lf 1515671)) (lf 1654924) (lf 3391835) (lf 900818886352961588)) (node (node (lf 15235063971) (lf 999900283486847014) (lf 15235063971) (lf 15235063971)) (lf 122610245001371) (lf 85769960259595) (lf 8634031089679745056822))) (node (node (node (lf 13221601413) (lf 109959216627784) (lf 13221601413) (lf 13221601413)) (lf 169328347856932) (lf 974899) (lf 1035945568885194759)) (node (node (lf 1204243) (lf 119855224127578) (lf 1204243) (lf 1204243)) (lf 14295802051) (lf 3244315) (lf 1035913683047809052)) (node (node (lf 14698143899) (lf 76972793921548) (lf 14698143899) (lf 14698143899)) (lf 1513262256791076880) (lf 3482023) (lf 900818889574252596)) (node (node (lf 1482917) (lf 999907975236206640) (lf 1482917) (lf 1482917)) (lf 122610245099727) (lf 1053941278180196404) (lf 1035927977907241014))) (node (node (node (lf 1122437) (lf 981901273442500692) (lf 1122437) (lf 1122437)) (lf 9076626847213796245654) (lf 8121147447) (lf 128651921014880)) (node (node (lf 46731190509573) (lf 630578721601978376) (lf 46731190509573) (lf 46731190509573)) (lf 56630687883331) (lf 3375413) (lf 963856088607408156)) (node (node (lf 2214846491) (lf 891794095449096212) (lf 2214846491) (lf 2214846491)) (lf 14698569875) (lf 3359103) (lf 981883683269722164)) (node (lf 15503646887) (lf 15504023779) (lf 100064618807350) (lf 1035944469373550656))) (node (node (node (lf 9731940485) (lf 1035944470984310868) (lf 9731940485) (lf 9731940485)) (lf 1564735) (lf 3162371) (lf 126452293746699)) (node (node (lf 117110136348821) (lf 8191102041038283653128) (lf 117110136348821) (lf 117110136348821)) (lf 44535120437257) (lf 3227973) (lf 8634103132980131954716)) (node (node (lf 8191210140627843104918) (lf 101165405372442) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12618104422856248672278) (lf 810733698323546123) (lf 954863182198341686)) (node (lf 1925291) (lf 13134550210374361710628) (lf 8053587979) (lf 126450683084864)))) (node (node (node (node (lf 1335435) (lf 8634040106774604464200) (lf 1335435) (lf 1335435)) (lf 3557187619) (lf 1925227) (lf 1053958870097805396)) (node (node (lf 1695919) (lf 1026940568519573594) (lf 1695919) (lf 1695919)) (lf 15235326147) (lf 3244303) (lf 8043600157037493141532)) (node (node (lf 1515669) (lf 909801898499457032) (lf 1515669) (lf 1515669)) (lf 5436465223) (lf 3375457) (lf 98962489475124)) (node (node (lf 15235113123) (lf 8191246172719034187814) (lf 15235113123) (lf 15235113123)) (lf 122060489179290) (lf 819754091852234763) (lf 8486466144289054965814))) (node (node (node (lf 1105927) (lf 1026930674257133640) (lf 1105927) (lf 1105927)) (lf 101167217918100) (lf 1666396739890462770) (lf 117655797940235)) (node (node (lf 5570224147) (lf 125352782102624) (lf 5570224147) (lf 5570224147)) (lf 15369576645) (lf 3490077) (lf 7896107269240841109532)) (node (node (lf 18143888236565) (lf 6125039689778361270292) (lf 18143888236565) (lf 18143888236565)) (lf 5704933443) (lf 3506547) (lf 954862085102796852)) (node (node (lf 15369412773) (lf 108863999836230) (lf 15369412773) (lf 15369412773)) (lf 122610177982622) (lf 98964502642699) (lf 954873077803057216))) (node (node (node (lf 1138699) (lf 981901275053113428) (lf 1138699) (lf 1138699)) (lf 12416639157) (lf 7986798679) (lf 9060728928)) (node (node (lf 12147925139) (lf 666607518621007880) (lf 12147925139) (lf 12147925139)) (lf 7896134315035445444742) (lf 3522869) (lf 963856090620674076)) (node (node (lf 4228112407) (lf 720658410730946582) (lf 4228112407) (lf 4228112407)) (lf 186922681647124) (lf 3506559) (lf 98964100350004)) (node (lf 11208532105) (lf 15504007363) (lf 116553870213131) (lf 981902372551442496))) (node (node (node (lf 1155205) (lf 8412697199984778100822) (lf 1155205) (lf 1155205)) (lf 69823350956079) (lf 3260675) (lf 128651317035019)) (node (node (lf 10256632915856606773254) (lf 74772159791112) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 13490512069) (lf 3195211) (lf 1035913684658733084)) (node (node (lf 53330676293661) (lf 8191093047033168429088) (lf 53330676293661) (lf 53330676293661)) (lf 1761493) (lf 85766202163211) (lf 1053942375476887606)) (node (lf 11409850508) (lf 125909249589412) (lf 963880280748900424) (lf 125352379449408)))) (node (node (node (node (lf 7158066364012550996100) (lf 8412697192288196706376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12148170915) (lf 1925351) (lf 116556286296075)) (node (node (lf 5435957261) (lf 8486529214475047567450) (lf 5435957261) (lf 5435957261)) (lf 14161633475) (lf 3227925) (lf 8633895967397272535068)) (node (node (lf 828750302433935496) (lf 6272586616372495335436) (lf 828750302433935496) (lf 828750302433935496)) (lf 13893198023) (lf 3514795) (lf 98964100087860)) (node (node (lf 55528894275589) (lf 891806189405732906) (lf 55528894275589) (lf 55528894275589)) (lf 69825498701915) (lf 954862082686615563) (lf 8634058111277509328950))) (node (node (node (lf 581639) (lf 1053952272021405768) (lf 581639) (lf 581639)) (lf 34638307581975) (lf 1859795) (lf 1053962166686400523)) (node (node (lf 10403111059) (lf 128651317035104) (lf 10403111059) (lf 10403111059)) (lf 15369674949) (lf 3178789) (lf 900805695434719260)) (node (node (lf 1279039888305635340) (lf 7231844334202947633172) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14430150867) (lf 3424633) (lf 8412679166894570913844)) (node (node (lf 15369281669) (lf 12348883024) (lf 15369281669) (lf 15369281669)) (lf 193520556818512) (lf 954863182198259723) (lf 1035937872303685696))) (node (node (node (lf 614411) (lf 1053958868151566420) (lf 614411) (lf 614411)) (lf 12819259547) (lf 16577650871) (lf 125353386246244)) (node (node (lf 117110136283283) (lf 7305604282303086018568) (lf 117110136283283) (lf 117110136283283)) (lf 1646665) (lf 3277119) (lf 981870488727535644)) (node (node (lf 10805829783) (lf 101165136936982) (lf 10805829783) (lf 10805829783)) (lf 14295916741) (lf 116557292929035) (lf 1026919679140855860)) (node (lf 11141415048) (lf 8634112179769926238370) (lf 9060483136) (lf 1053959967663112256))) (node (node (node (lf 1187979) (lf 1026938369496318038) (lf 1187979) (lf 1187979)) (lf 12819292319) (lf 3547567) (lf 7822230220953321111580)) (node (node (lf 14429642899) (lf 999900281473581064) (lf 14429642899) (lf 14429642899)) (lf 13893198019) (lf 3391829) (lf 7379517383576880857140)) (node (node (lf 10805813393) (lf 8191210140623480274976) (lf 10805813393) (lf 10805813393)) (lf 1794139) (lf 85768349646859) (lf 8412616117599299239990)) (node (lf 3288719399) (lf 56631493189671) (lf 1035937872303685643) (lf 128650914381888))))))
set_option maxRecDepth 524288 in
private def p17344 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ec3378a79068217fc31e850f073e29ee28c83be94f3031402d805914f216140a084b50a7e29d253cc0bb0cde112423285450a3a0efc1cd839f14ce18f2534c3d5003d02ee05d86150cde1124232853d096629a4072858494d3031402d805902810e161cf854d0709199e1cf83848bff016c02f8331068229a205dc0c500be0174505863d0176146427f852706ae0d7421882a313e2106433340bb818a282c31e866f0892016c02c8a790176161453d835706ba0ccc31885ff08c214f425981408bff0bb41bc85fe94f719bc2248a289417016c02f81c9066a159e505851081770ef40b8866f089204ac0a3802d08ca031433784490ace015c29e853b09fe27541ab846d066209bc1cc8267017608a4181801e94f30314337805b00b20f041cd839f074618f4318834714ea14f42598a778282299c2c24a75942619ba539c2b7062529c628c851b09fe14fc1ab842d08c929be1ea83d3003d29b61aa82a3062529ae1a0839294d30e1c31e4a6782560e52532ca55050d298e077823894c314fc4e84a5f81a2050251dc26f050d28e61e883f4946b27e40e44a3183de09924f0c05b00b227760bb813e8aa329642a6c511092f14fc23241c9866a0e1a002c497000a07221d7c3af068e0e4a1c6c38d0181055e0ab823f01ed152e1ee8a3887bf0f7c222429d853a0a6c2224549843608d22a0c04302d6026229cc3d107e514de1408531844609aa295c16d0a5512ee210809882f705ec035848f097514be14b82c48a5708344ee44bd87a2106a24fc49f092112a625e817a801312a4004412581f2297c092432f84220cba28fca2f00710a5e14b82950889053e01c8a2f029d144e106828084a314741df4249849210f4128450980b2144a011c1510045122e0a88a3080970544245400782a2001a01cc0390095013601c804c80db0164036412580b60492169c03f05a503e601d80f881ef00ec07b42fd80be0bf2035c05900d513d62a0850889b7150426d44b38a9a12ca23ac53908e9127e29c849e84231524108446f8a9211ba276c54909e913ae27684ea89af13b426b44b989da12e228ec51f0a39142e28f850a8a07147c28144b78a3e12da292c52f0a551456297852489e714bc27944778aa211da270c4e10a2911ce2a58472886f14dc21b44778a6210da004c477001111d623a800888e711cc004446f88de00220a7c0b5007628d2059c14f01650b6602382d88183018c060413380c604ca16dc04705b50b5e02382d683230a644f04123808a0642059c05b016604dc0914a3987b6007a27dc0a31475000e10080a500050cbe27d832e85bb011c16e4a3787720eec1a38398946302c407b453381fa030a296c20b085112660548470839300f40e4407d893201f2289ca3900d9128629684a089ef22b444d83a310f1130e2a584f6892701f451b80f88613019c184432d80fa0cb42494001847e000224dc49b00f9122e01c80f88423124c03e41c78a9a14cc21b4007814207fc000400385060842000c0390002144c26181c7000e000c51840018072122c255800089bf14b426f4a5f894e12ba519c00900fa28cc23944ef8a7213ba52ec18b03f113c627084f0947328e403e4495892a01f252dca550511296619c839d0705295e1ce88b683d301740f44a558a7e139a529c335145511f623e850294a327b41e04a4f8892118a287c54d0a1d14fe2a0853e949b142c28f855689ff153427f4a4b943e08ba524c453074611b2523c4d709da29162a389d09487135c276854708c9153e2a8854f14450c7618e8470898b152426244bd897a121e29c8486947700f451d4a4185260c4a51fc22f147b287c2314a3b8042012a510ca2108c5123e2a5848e9473124c2a4848c892f125c03e447180fa124c23884c9041d0006025800101ed1336266807c894f14e42534a37894e14e424b44cd893212a407b447988f21332251c5490945008e01d8023014228b6025807d145a120a51ac15501ed13062a484c09467152c24a4a3181ee012c517c4a30a92120a24ec54b0939277e03389de8a4f15342934a2d8a92124a4edc9d708c1137622489da88ff11fc26e4a2b86ae28a6281846508fb11f42a24a278902281a512c44914461206240854e944711242364a218462287e29e84d18a9a134250ec53d08c91206240853b08c90cb623884fb0659286e19983569433086c11b4a17818a08c250ac4350461284e22484649423138c5014a0f82ee0f02506c3c10666146c505c50106ad28261e0851d08fa13a62748286940f115423644d98aa21362502c4ff0a9a1462501c177050d134e19c838288f7134c143847b09cd28062a78551099d27f612d89fc93ff085411849fd843a03ac11b49fb896a14062a085008a1b14342a884b089fb13f44fcc5510a1927de28685510a7514d621b85110a8214d2283c5510a0d27d625a854109a527ce15f830c93e30c1c18649ef877e27b629f85410a3527ae22a8275048127a6199835493cf06340c5826a93cb019c18f8299061112a629684a893c7087411a418f831a063c22249e1808e0c7c16b49df86420c224eec32701310ede040808d03010ece1db8095076514862a6852093b7118c4ecc46b13af14ec4eac5510a9d274e22684648183030409949d1889e1192103c343068a007a0e9c42f045d06460c8820703a5273e1ce83390701) (ReplayFast.packedGroup 6 0x9402c80b102a201ac04d8491091a129c23a8211038a03da008c15906d603e2000c2ed008e00044dd82f1136d000608d82ed0002011c4c1804705e2261a000c011016a0bb41788001094202840108479008e010c4b3401180020bb42508043008e258c05880a100420b7c008803881ab02c4010801189061214251849d009603541b3835106f9000617684a10142011c02181370022258c4b881510086011c4b18045132a26b410184fb0002120c4e284c504c206144d2401185da011c02182f112ce0bb41788047008a2664250813505da0bc4254813b008e24b417684a102a20bc405080470406004446c84ab062a272a008c203011a004409982ef008e0c2c1c789c9077a0c642b184aa91b3017402f89a304c200044e14203808e07fc1028203135609844cf44ab82a202840108037145912a609b804712e911e60a884a885db010402384a111f60bb408d847911c502d61de80b488f30104023804311b2054405880f9095611e40228047008223ac47a81ff014a083a035c13b00d5241e012806b813601aa0bdc13b02f5127e012809b093d240e21f836491fb0afc1b2843f07e50bb60208047121e23ec08d88e305da0ef40228047008223ac02188d911f6023c04682590502171411f890285db011c0208367012202341dd891085c7011c02082e3120e243c176891285c70b8c48582e112350b8e17382e2895312a401c435989fe0d6246bc047008610fc21c837291a7141426b82328913010424488d311ae23f2469c48905d22b82244c047136e0104023848911f5153e21e83728a3f153c52744a191a62474250892b0a3d253e09582d892570104173892a923b234c02381170912235c4db4489808e0ba4244451f8082045c48044a191a6147c0238041022e128228fc8d3022e147a46ac53d09a227fa469c8d5008e0104469894f05e2254246ac8d505d224720c4c189030e11da4b2c46108ee14ea46ac04115be2352484c647083a193a171c2e31211254e1e783f49257045c47e491d85d6254a48bc4d10465235e17589be8a3f011c4db40b5808e010446b80b5094323ec244c2f1137502d646b8047008602d448b8964816b235c05a811705e2011c4a8851f05be0cac46b80b506fa0d4408d82ef011a011c00880210162245c4c289c906be127c4958489026a04dc4b9830b072604ca244c045008e265c01080d50942122427d89ae893f04ec24f49178a3e2ba2486c581083a161a23ec47d13d1147e05a88d70656045c1b382f1008e010c4b389510236008405889870a3e012a479c33f1505237e2248468816b235c020804712222434194832b0122023408b811b11a6238c05a8367077502d60208047008623640a880b1008a23ac048808d0926080c10288f312060ee41bf8261016a237a486c041008e0244046805f00b6243446f88e1871e0ee246bc2e905ce0ca4048808d008224744808ae906ce0ee417382e90082045c46b8add123a238408d88e891c305441bf80b1016a03e447084a5071e130c572891695d3024404683ba95cf29442334ae5851a0bf2571c4d1045d127e035849f01a92a86550804c95c3011c02088fb05ce240256fc0470082235c17388d295bb011c021804111ba0b9c46c48e9808e010447482e711c527360b8811e923b011c020891d139a0bc4488491d85d20b9c48e4adb84ea264254bca970a2d094623682510aad2b66111824e95af09d4503828515ab13ac2ac4ad382560512568c22304a50b66111826682ab0c9416c412586020eba05ac155016a04dc0924a6594ca119a280c50109cd0f8e26784d708ee151c1f18460959f0e0c286813e959b112c2304acb867e2ace22f84448533040c22f8379053110be216842f15652b2612b8a1885330d1c1c9829906e52b1e0b08aa2958b0f3c1f94ac3873e0e0215ec07903f10ab615682bd003d2b060a189fb06b52afe13a8286957b018403281bd03f52aee02a81e4957300242454437886e140c1aa4a43948608c255bc1b303ed291e5238230956b0cd41ab4ab386ae2ac611884d70a092abe030806503f1090e227824308ff119423f8546945f0e7c1c14197945e03da0cac195032e1112556c9cf073a2aae2878519078111be01e818308dd153e2a7853a95530d1c5334aa795460264031826a954b29944e84aa380ca082404c4aa188e6121254fc4e5050d124e01d8492830b06140f44a9d8066007a1ebc3d715371174222431f80e607e214cc31f05312a6603c814a952f27542344a8f86662a3a54ac3a314922a4e1e08a918a3a155a547ca4906ae14042aa4235835e08d2529c44914a52a361a3839495170ccc0a089fb06ad19ae1378a48817702ec335466f89661462326c20905010a6614c82d88c7b01e40fe4585873e0f0205dc66f017614f450940bb8a1e02ec545863d096616143264a8b8cde016c02f86670c990e261d58388951313fc1aa4a8786820d922f3c07906251616542858513c2179a542c07902560522541c2bf06c92a060818a7f88be0dca53ec3a3078129ee10a8275048529de15f83f6817702ec3264a7588be040c126463183de09aa30ac39b072917fe1378266817717fc30a80c514e2031405d85ff0c2a18c4505863d077e0e6c53a853d096629da53cc307072529de02d805914ed18c6505863d0cde0cc41a383570c6213fc1d18a7a8bff)) (q (ReplayFast.packedGroup 6 0x4463f686ad0ff21f3408887e6863b1114240831d10aa1b1c42f88730e6b27742868666863b0c7424045e993ee118a18ec52d07ae116c2c6831d0dba1b9c34f833504ea17a218eca5f063a12c451a889a89031ac43f888010fa21fa4088c6670a1a297a083c111090210743a487190ec21a1c083875082231cd43a586890e3a1d543b48107866a05dc1cf8ace817b10743a840a3814602060338303060201e40f5812b03da2a140a38395017a041c21d84430102099c5638161008a0a04088824e8147028c24246b9883a212233ac2cd080119761e684188c9f231424586f28c67222c368888901a21124515448b81a218ca242c395069e110c21f8331151a099c242848a8c671134515448583da07ac24245f585720c4a2cec6b10fbe029c40044e790be1b1c3e88871109a280c226849709cd141606883570a0a13ac26b8a0313fe1dda280c7ff0df2224c0bb80d1050e140450d44858602019c181808104de121400f8aa709f609fc315841d0b0e2124434886b10b616743c5458789e217d437187a30b0e22d22fac6330bea1b442ce869a8beb034454783570bea1e52319c6f1014e2222278c7f9118a22dc3d684f10de518ae30b885f10e621c4426859d0f1d185e2c685e90dce22f42c387a48c2323544e845e98bd2184436a859d0d3d18460688a8f06ae1e642fac50509ae27fa2f4c6f9014e224a2c6c8cb0f661bec2c3c21501a2291a242c26f0082011c0008587083a16b42c685f5090a0be22c6c41d0002011c02085e90b1a130c2fd458d8b1a17f622489d908c9163631a80a70b1917a6484862b014e24322d6c0470082182426186628b0f193c33a86170b0e029c31945a98eaa1a2438e87670e1a13c60bb8aa489170e54221826703da07ac1a7843f151a0c0418180670102122c0338303010209bc180841d09e2002c04c827f09f61d443b0875f0e7e1c242ceca4914c2155227dc2c3037e0fda278c067003e010402383890982130e15b82f8891709bc2d687550d121cd438e87690e86007c5638177151e0e8c03b896d02722492040c08100e6122a051c0a3098613b6181806709da13c40008a730bf513c60f68131003e0b0c18944ed83da04c418180671212122a262c4131161130e0518486898300042ce44ad83660fe2254c1b307e9121e189830300ce04c40f684a9090a130424344a983da04c418982a302420c0c03384a9056e0b0c00f80010b3a15e425685d289530c4c181848703da04c418982a302420c0c03382b9003e12a41c484ad12191306161801f000217d2242c067056e0ae400f84850c2d121e24382c4895b034425589fb06b912ae0bb813c8953178c20e85e889471f3420e87d08943107440b449d81a205dc49d4493817203ca248c15d0301122e00f84898626121e01981fc890b107430840a386020c0c03381f3061601dc03980a3077a193c20e83f90c8d120e42d841d10bd0ef60f5812f0131028e0f980a307791206399841d0e690ef6033813103da007c30b841d07f21842051c1f307f207cc1de8131014511e650a8356814703cc130806701450c760688177128625144988939127a0c6401d82010931028e0f5812f01320604051841d08f1028e0238041006e178c2c086630cbe03440bb8a71127a23444a083c11272056c13b80a3063911e62f4865d0b0e03440bb893507da24fa22bc0010c0210742fe43bd8262019c1c481ed003d0ed63af841d0ecd0e3620e8718871316a420e85ac830b11340c24027804e01b21b8c16307750cbe19c8388809705a4025431b84ea281a18ac03b09150bc60718ac885df05a41c642ed82560e5a175c395088609aa105c32704160262174c9f504610b8e333863e85bf04ac04d42d388ba093c165c44108190b26221824e8407087413341c5864e05b41dc418586660dc20bdc457089a114c46440d588be117416d40b58e52201c06886b8814f0344547409b86820e5203dc445052e0f6400f406b8892276c234404b8642238201cc16b050100160f781f480030014000804300822b7446d40018002001402182e905d625a2012c33506a900462408468800b00042508489000a00440128039023623a400084a109120014008802500720b9c05a8563014e054418b803700960cba01cc2df02360104009800b00d60b141bb809b122a239401c80a511ed00e6058804111ee0544146831b00be02440468041006e07fc06a803906d6130c48c807b05f9026e022804111d901ee1bf83b480d70b7c08d80b1008a010448a88ed11ca0c6c146815100d603e425684f105a60ff448d406b86ce0afc1be402580220014244811b094202c40008045008200dc18581c5030a009447688e502a204ec04d89070922123c253803901f201ec164806a804b128401280050912046c04f88e902a202d40bd4185800a00040208184838b010402c8185919a0b9c46740d582a20294249404b808a010447c81ff11e100e62528495059603e2008c2e3000b000425080210912046c0c280a101aa001401c82e905ca01144c980b10122023424184a309da0044025899d06ce0b24165830b076a266c1bf82fc800b00dc00282e905d626c2002c151014202c427d81ff0906121c25184c100960b34165800481ab0ba4175892f0142008416f8039027603520c2c2e905d626220acc2590b9d03de12c85c480d7) (ReplayFast.packedGroup 6 0x99c06180fd050124be0f5806705f60a8414982ff06ca0314084811511d605bc13f826f04ba111422384650a7a151c268850f09d608c410a87a5139e280c36a48eb813201cc05648e9858201dc1894823812a0a022a6c7c110021fc43fa84150892118429e850f06ee1532292c8230fd222b445084150892118c2a384eb0a4a09bc13a82d90f3d1d7637c87ff1156232c45e817711d20e7c1e085190a2e143c4ea8ac3085a11b2292c7e91136280c36e43758e3a1da43b387550d121d2c3ae8449073e05dc47583750a4a105446ac3c113da1182173c1ed08ae004c033892f040e0b9a2f4c3f703e60c4a2a6c7e9139e1f7a173c457125e004c46a82e7070b05740c08133010e006c18442e78bd20bec20e837b02420ddc1738897116a21fc2a688b685cf0b9c36886db0de61bc4226838485cf24c41738177077e1124232853d0a8a143c28e8667126b0f0439ac3a310ed0efe4458aad11490b9e39a87bd0fb61f9c2248667073e0ce4288850f0a7e13d428c846106da0b9c1df4931914623143fb8667073e05dc55548d583da019c15f83650172220e00f82a107e517a61bd812105f60ddc43c85e911421bbc3fa8817110d21e645e8883113622fc2a6c44d0a9a0cba2f4c9310bd205dc49a8879155a235444a4879904622b443c84150746262a49ac8ab1196199c1cf8aaa8bd31b7435e86fb0bd21be2498c7ff0fd21f0440085e98cce10542f4492f801a003c396c133012a0c22292c5250e5924b6224849688af0d041ca83010606019c0958261077a0d041bd80450086115c1f082bf06ca045c12485d30c0600042d685790bf624ac2dc46038002180a2e9c0010ba524ae0bb892584ea2a92300c0010c010ef609881ed077a007c03982c10625247619a891b80f2246647c84669227244c4384907959a1d920f3c435070d004e00989068147028c47a81e6922b296c2324913883a21a2488c41d1189243e20e88a4921b1074451490b886a08ba484c45504ea11aa0bec17d0131241e048830891f314f427f8a6c91ef155c23448f586460c2414985e691e30f34225896491db0a8414983f291d309bc13a82d90f61234e13b85088cff059405f81328c23119423cc53d09a213fc23c45058c220cd4282447b88f627fa308c0d1115618443cf45018a02119429e85470a1e13ac50188d28acf159c33f48e5883a1d82469c6dd139e1b5245cc39f074621120f3c32303cd1cd620e87f88d73245c29e467f866a2b0a2f4c4490bd10b861aa836d05c20efa327c01f0456185e1a584448b3b234c1ad44fd866a2b0c27e83548a830e7c5114525883a1ca2278c74f0d1a205c3a244e78696041453f44d5914a222c19a864e899f16743f8431d863a22f20f3c0a306120a4c15083f30146133c0f3415f83d60264563815f0a9e099a267c1f30e690c761cf88aa83cf028c184800f063a006c0798293053e004c0f589e500ce0bec0fe806900e602640f38171158e057c13382d9042610f41b9845b0916107425188f910b5128e20e88f710a22ab435c448b920e139c17486e7113622f4245888285d30ba447a445b91d623c44768715155a1c4a0f3c2fb014627941848013053e0a84149801b001e03cc18e81fd00ce07ac0398099029a079c24e826f04ba09fc2a08535099e128c20e84f110b6225c37187a301a20cd44ff858709aa0dcc22d85250cba22c2278c4f110a221ac3c5839f0636275450886c289e3111427884090245128e2518215083a1dca267c9070cfe217c37388b3113622f445f87a5088a034419a8449042a27fc30b84cf08b611dc1e488b88cff19fc439878f10aa1b1c501839f09c6275418d467f888a163433f88cd8dba1be4471869e8cff03440bb88e9151e2514091839f08b621e229ac535071a111405e88cd0d061a2c346867b0cfe238e19a89d113ee2b0a466c84d08b614b229ac74b0d121c743aa875d0ed20e7c0bb897707da260224ec26705b205bc10980f511c62394251841d093a216c44b88b70dc6242445a449d893a1b0c428886b119a1e2a24ec0f5021e1272251c8cf0946242c35586b30d6a1ab419a8449079614d4561490b81a210743b986110fed239648388e510be1b9c44d88bd117e24260688a5291cb2394439878f10aa233436348e581ea163408788e4920f1f4440086b10fe21fd43f480d1073e251c1f6894c91c723ec1c6841d11c523ee3a586890e3a1d5438688cd0ed1139e439878f04ea139a47cc8970dc622d443f848b866a122a47bc41d05d21b6c55686d085d30344174814291eb1b7455686d491e31a14426871691db21343418aad0d0123ae3a58755155a1d0a278c4f1088a111c47486db0de21a6c1cf8a2691d303440bb8945128224fc49c893712860c6401f82e103fe02a419648e182ee0e7c4bd449d893a1bc437988e10d35239624e86f911c21a7a471c7610ebe1c24470c2750485236e1448a5508c50c76051831d0e692366199848a91ab11241c24567866a03442b348d1883a1f32467c41d0fd923361cf817704ea25fa426c41d0e921d4439f881782ee2ab239aca4106110c760518309003604cc0ae8165029a09841318121001e03cc14982a1053e0bec03481f307ee041c18e8445088e044620e8111096a21ac42d86c30e6a214225ac4b514be1b6c378854d039112d625a84b10a7e27e40e484651145))) (q (q (ReplayFast.packedGroup 6 0x4c03382fb075223a42a683bf0892115c36d839f142614ec29f89d50b520c6c111869a88af0afc0fa819b0356081c1b280c506e90efe0b586f287531b8c2bf833f8d7205aa175c2bf0bcd0a861118aca82131074084426d88860d0c1a2872d04d904260408108826b05dc46d4109826a279400582fb021205ac150845b05d6284c29e85470a1e050424e833115861f9a175c449112e2874287814106620cfc1c08231875621fa0a0c4d109660c4c1b28069018a08c40a08213024209aa16fc44104c90a8609a88b70ff205dc24e83bf0a8e27442ae87ac81e72944232409f89461a82040c00b06820e541bd83010606027c040838500ce180c079411187aa069c1fa40f3877a0a8204fc081013e002c1bd8303070a019c22b85d30541027e040811100160d0416f839506f60c0c1f08121070a019c22b82a1006e0bac0798001013e16b2088c00b06f60c0c1c2806708ae1304150409f82ee1124232853d0a8a151c259851d09d612ac4ee83c1078a280c06683190752027c469408181020c0c0058341072a04841c282df0a9a044420e87f68223121c2b28067083a05dc32f811103f208a4034826513ba09bc25b84e881e700041bd857881030c0c0058341072a04bc1c282df0a9a02042b6841d01e51606111827d04c903ce03385e301e515b6181838505be019c2cc856d083a019c2c080f28b331074033864701e515b61c2849d0a8e1074509866301e5020618180670102166407940818606019c040856d01e5020605e830100ce05dc4728081083a0e2649287088103088c132827d071202022f4c177157d16a61cf85110aaa199c2c6ca23024217fa2c3c3cf07e60c8c15883088ad327bc527456789261ab22b2c41d0de115862288468801f08540e38a1c8017002c00782bc8abf05dc23d455d89ce153e111826b090204ca0b2c13302ca09a229bcab106b914d61d184688a0b0b3420984650a861454200450182e228ea276c21508b211da26bc3cd0ce913561fc83f5058629a2170c51d0a16140c229833307460b82267c22309731174127425d84ba274225ac0690285128e10a822e893b135c2448213090a08ba249c0d1091710bc308447b84ea11ea244c4b904d604844ee806903f112160cd81f4870b0d3c098839486b728541ad42e982ee05761d18a0c801705740058485012a23b4184416b836607d20b2c1330a6d0576007800b13ca0bec242809506120a7c149848102ba0ba41c2848902ca059c0b5854f04d505961328269087a05941b9438590aa21c4363885f0fa2219c439878f073e05dc13a898107ce147a174c00f090a002c04a830905260a7c4f282fb070a122c174415d82ba0584134448b89020c4c034848b04de059c0b5826b087a0dcc20e8587066a0ccc43b448b84ca09a421e812102ca0dcc20e84b509aa10b4229863285d3003c240800b05d11206111827f04c90ba604a8309053e279417d82e904de059c0b5826b087a0dcc267862b085a0cd4280889a85d3163404a830905260a7c4f282fb04ca09a4109843d024205941b9831310f201a424082e902ee23321c2c00b090a003c17d838504de09fc24585a8870b0bec132826904460e1447d848b817a10743a4875f0ec2238c3844485801e1214134826b0446144a242c00b090a04ca244c489083a216a244c8d1083a214436188171091121e20e88b4890b006c1918308876f09941c8c16702650bae00085fa854304440d581f48017003c175812f0542002c04784930722099414083b70086010412c811e87230bac0238043072210f41b9804700820df417c845b861607e2150c067001e0bac098830301e5097610a8a4a82bf068c0fa4111803e041e03b81f881e707d40fc80770346007a040c31f0131003e04088f5001d0206040800e81470344505400f801e1214191830905420a4c2f4400f890a0c8c007830900e62902007c107090a004c0f580a300b6016403382fb06460c2404c829f05420a4c18981f3001e09bc12e816104fe111429a8447022219442c485050c31003e184801b001e03cc009806703d6026414982fb093a099c10982d90612006c00780f305260a7c00989e500b2019c17d817102be116c245841d09461922083c48504c6028c02d805905f60c8c184829f0542041c22284470222194431f86770b12159c30c448583da028c02d805900ce0c0c24281310912121c0f9830b00ee0fdc00f88d70aba157c2ad856101a22a2a243c487090912262428131060607b405180670aca007c03b8488890f121c27645658aca10742b446b98146153622b8109002623a40f6807905fe019c103852581ca0d921bac6b908c90bfe033829306c6007c093814882df14f425981428213115c0b7810885cf287c233416f83da019c00988e9040e0afc1b280d9110504260f6806708ae004c474820708ae07ac17388e906ea0ddc0098109003608ac1848267012a0a04089c0d90a65042617d841d0a4a07b40f58067003e0a8414982ff06ca03140898109022a045c475816f04fe097422284470a9a119429e84d10a1e08c410a879d0f46273c3ca454d922222d437888a311c21fda292c687109a1c621bac45711d20b9c0f6801300ce0bec1ba875d0a4a044c08583650526007c11580c28a4b07ac0f688e906ee004c03382fb06f614942a6892f0612007c04a822b01b2) (ReplayFast.packedGroup 6 0x3dc22385d30bbe0dec2ea45df8ba6119429e84ff008e01042d0c8db13d103de2ef85a101ee17ee1bc85d281ef177c2d0844708ca14ec4ea800101ee0c6c2e0c3790c11168622384650a7a134402280410b42170423f84a28bbf00442ef45f98bb209d42e045df88be18e22e2c26f1449169e06889fe8ab7299c2ad4357816e02c41ab456381421d741d1839f0c4911de33c83a30c690ff62e083a30ba10aee1cf85f883c30de4301417f873e184207bc3790b71028600085fb01420de431340a1808a010405081e10b4d028615d864b014203dc2e240a18142085432b83fd047e05fa1fec8e30ca505fe2ef890902fe27aa1b5c047008a26341b5898e8577194c22682bb07fa171423b85a7042a01140208a3f08ff066c0ef4477808a01040f0c25b035e078215dc653008a010420786470576169c0db825b03c10aee1fe85c50ca6104c2fd840f0c8e11fc1b3844d042a119429e853b09fe0aec1e3847688ff0ccc1bd860c87fb096414742d38336004a050c653089a119429d850709b2028400085fb08fe0dec306818507fa192c07b85c5051e096c2ef85a714f6195a147c0450082078a07bc047008a010c12c82d2814300042fd847f0ca6113402184610a76141c1bd860d0666061405080f712bd028646e80010bf60dec306865308c214ec2b18043006e257c12d811b022e06242d389571266003c050802101960a3c55048dd8086010446e48e38bfa195a23fc04500862564329844d04b2096c2e285a7042a11fc12242bb8c4e0fcc15182bb13d21832470c90307ed236e15182f8813b01e41884027813a009a266c03b099907960d781e491af0fcc08882ac91a70e7c50348d180f206cc0fe424d80c2019c18841d5849a075412942218f1a0882466c0fd049d22e616184f0911f11740e7826c85670f4c15983f282f711240bd44098812111206ec3b501b9220e07283a881bb081c06e801e90f3007c09384568693117c1a4429380ce0a4a025c3b9009621de0b6826681b7049c06d8148909b1e344264867804a1c5235cc1290d7121361a38ab2902f28dc1cb47af818a004a337c21d046d0a4e149801e81f302c407c455588da281c2aa417b82f619ba243c48707311e76106842888ab115453d414586060c3206ec0dd0217049c061810b0289185e22e878d0889088622f8616843f087c110801e8f1b0894113801e80231124008476b931e23fc4d3895d000e25ea26dc8b909b51d7632b8645073a18e239ac45f0696089c222472d80f20c3a38eca8106f9155622887ae89b7211c1d5884e82ff136c2aa417d82fe05f2386c42d07011ae61a783948d1304ac1cc466f88a2223a333c08501060a02331c19b03b5197e14882da8c9b114c30c84688c93105438743e3889e0f8a31fc12b04cd18ce1d5858c8c570abc1b24619949a0dba308c3350b1b14f429d850f13aa16341c14437949224b42aa43b182562aa41d8856c87c7085423b843707c614ec11783eb08c1003e227800e81c304ac18180e1076918061cd85ff952611b22f1ca97078116b618d8a0109450b5e1cf82d681c3038403a81488b330a9c01241418282071a2c3c39d078115fe04383ba8aa311342a8434986921112101c121040514461cf8449092e14442aa854d1446048413782028adb09ac32682668acb114440a455d889e28a4012454f879e2a6a2a6c335145d13c60dc83f889d30ac41fb44b7889e112c3c6449d856e0fca120c215089e0902243c321077512161da826488f711ec3a7839d0e8911ee1d1839f0e75116e527890688af099c134806507690ef6031806504d10ed6114822b003d0ea6031806102910e26227844d0ee10cfe11483d508890b9e1bb887a82830cc421a814085af0e8c3eb426d881a0c9416b416f874601aa0a0ca1706c900b6090838680270b9c119400b805a020400581410ece1c743aa88e90a9a1da415e86890026116c13641418102002c01688e902de004c0a086f9117a1ffc46581770a9a116c1b280c5072211ec3d84141801600b4474816f002602040a0854d08b60d941c8833f10021bec3d9849d14890cfe1b280c5089212141ba4141801600b4474816f0026020437388bf0892153422d8141143905be03c800b005a05ba17fc39f141d09b61b281770722249438640138026019c13681ed040d057e15f83f2805b02040058341072a0dec30083010606019c016830b077a07e2016c00b01020e141a0839500ce0c0c180837b0c020d94189802d003e0ef40af4165873e1cd2084c27514910206084808102ca1d5c005854d05fe0bac1da42ff8e9a1dac1cf871f0d1609b422d817706ca0c4c0628069078219bc0a1416582ca01e4005808102df23a4009833f0bcd059620e80810212002c2a6826d08b60d94062839102d6231445a87f70de2157c3d541098102042400c801d0612025c04a81ed057a0592084c00b0102004c03388e9040e042403c82ff0a49042600580810212153420e8067002623a4103816f02d61a1c22d87190ea20d940bb83890723088c2a780b904d505be17d87210ec21a343ac8391057e161c0bb88f306261d940628069089605bc23243918e4213c43ac4109883a042219fc2ff03da0af2136c443068a09b41c8826a8213002c08483a908ae1ab42bb833e87530204084800b0752115e2a682bc877f0ddc40943a98016)) (q (ReplayFast.packedGroup 6 0x1e6a2b5c41d112d14d606c80e9003d100e22884028643114c29a404b8642012a2aaca230aa9038603380e08ad311342824081882e020214dc06f0be90a46148829b06c91596407882707462072164c43b05911526207883a8a5f1d542a487690a5e0e8c3a1839f0e9605661a381588ac70e0417d830c8ab70ccc47c454b873e2822131c3a302122a44507410784c6041c1da4549873614be29787668a6305dc04844ef84b213ba297c0110ed113be13784ee8a3307b4135451783220c3215bc2b70959142e0058a6a84af034409e404384ae010c0738a1888070f3420144f58faa034435a44f1826e2ad2277c22314e9132e2ac846c897b152c20d43a786520e9c2b44089856e0fe2018c0310a5d01fe03f8089030112ee296879d04c90fde53781bd07ed129e1cf85e287070e7c555838283ef07bc0fb4447947200cc29c40ed81da111a156c8d7022229bc15684f088fb128c500890888ef108c25d421f843e08e210dc21b04ae29d205fc1af017d111e0dd838a83cb096c0f2443d9426103619c8632881309d42fe4407833629da0b6c16d07750ffe0f7841a87fb0c1c20d4311803e081c315407580ea0b0418843c38366254a1dcc31902b608421c5c21d04710db6203840885bb102c19282dc82a7054c1008210852f0a5c54e4151864205421b5c9d10f590da63e986b301a21c7a1abc58b0c3603442d742ed81fe0dca07dc0fb01850b46135816704c907e60f781f8859f066c00242cb8772022c04c42bb88a61592154ca0515690a7e07783a883c7073c0f1428b857e0932048c0910635022e045808900ce018c40b427980c201940fd427780ca018c298425180c2019455b424b887a0b2a123c1cf081a11041254245857e238211fc23703da121211bc01f0262115a110c06500ce12f2107c3d5035629da0f0c1af03e9065e290818795c610cc1f741838306061c1174189889e28f4251417987de10cc117415980160e4a0abc6e901a221820a8c29f07160c2209dc221003d04e618382ec823701540ef411382d221da07bc341044604c408940b1873e237a047c4530c3211b201ec0b1007a023a079c4cb041d02fe12a8548816304ec047409195aa2afa047c923026e248201ec13912d500ee01d803d048902362538475067603e2023c3070731010e10f801f01ae08da01bc0330525008e23e8a128043010c22b80bf003d002652889d2800f001c0508009004201342da4007804200240038023006e028412c8046806f002401080a1006e01361d18010806f001c004802100460004304811706f6046c31180a113a614f426884a309fe286c068859101a627a4199853b0a0e00042268ad30ac619141b680f30aa20a2c059800f095e0f9427782a8804702840118037008f0ff400885d0806f274c29e84d1008a010433184a2804701140218ad88043001c00486390bfa0114021826f15a217e2004c635012202341dd8007014201140218009022e00840118ad90b9d008e08b80c501ee19e45478157047e0daa010c47701410026048808d0776028405880010236023c0468047008a010c02080370cf211dc2b585b10c06114c1bd861d0012055c0a885ed02f200840ac823b04ea16b456b828104a207fc4e38023120900862f6804500820d5c47789490476008402680cb032d055e199864c8013239c4a28979130a255401080cb001102c6048808d077602840218041023e05c423b80b101ef0aec30e40b18cf2114c2b58045008600dc19983c10a32146c28b84ff09ea27544f48a1b06de0db4524802b016209bc2f6800904920d5a004c36908a60e8c1e085190a2e13fc4ea818913d22924145800902ad001e0f0800701ee111c33c824707861874199836d0a1623da123c0070c060dec0f080f7000e17b40488367011a0eec167835708ba19a4168823b008a010c4ad86790b6215ac05080410c3a091c137827704f2092408d811712f225240bc80cb0999091e54a8a8f132205c40628247023d0d5e33c808f011a01142e7828115b50b3e04881e106ce02341dd80f7000e19e42f685b10ad60284223808f008601041e1861d059e173c140827515ae16b44828961152a09440ff8023862e008a167c3330ad6111c01b823b08ba19a416783ff08d219342a9855709fe071c28e8a1b06ae085c1e080d315710f0e00382bb86f6180a0f0c0070bda03dc2d88045008218d422f85cf0cf211fc2d640f7800e03dc0f0863481ef001c050836708ed001e07b8007014217ec2ec83a30be103de07b8007014200042b185c106f20aea07bc0a10002001c1cd843b01ee05dc1e1855b06f215ca1e1c0a1000e0e8c07b81770786164207bc0f7000d15ce53385788ab7299c2bd40f7888e0284232854709d60a242a2851d078a02a401b82870402056c18c843b073614f425980f700020cb21e1c43b0736299a07bc9e10ab5001e048808d01ee0d9c1e183bb000e00442f840078476111c232854709d6011402180410ae60a1c14281710ed6091c4c88905000e25822b9c045008609bc12c82488787024407b8367011a0eec050844708ca151428e85d3141e000421e843b078616e42e8857306f616f41998a670b1a170a1e1c5d3088e119407b853b13aa14f427f8001008e010418d860906f61684311433d8a8e13ac2a2851d02f20f0c0548288816302c419e836e8ba7) (ReplayFast.packedGroup 6 0x29c00483f907e614e421f844107a607540aa871d064e1e72053c009158a254c3228033079e1174557837d056609b40e8852a811f1fcc20987bc808710542624009814e023c0218413001220a2047c0a7011e010c209883900130dec004408f80120ddc02180a7082601341bd88128013029c0d2800910fe010c45b844b0446023c4e9843d0a76225c4ea894f04de11aa047c0a70012216c0d2887f0dc6236405f87508013029c0d280430896104c11d8259001220e43fc886b11160154199808f05e21d84232848b0a76151c06280d30a0e13ac10d83b3114a0e742a8833d06de053c47f408f814e222c37988d90491002605381a501ea023c424800913a610dc29d826f0c7206d2004c3a300121b0a047c22304b2010c2258413014e078c17882550e521cfc02a808f04de099c4a781210aa21d2212ac44b09161194062854709d6086c0b28010843714044a741e3814e078c02680a7017e1cfa0f1c493009a1b4207ac04d0fb5023e1d18333011e2a3c2ff80c501ea27320d2c0430826029c0d28379105106d64a78850834b088c0218413014e09641bc8a75107209bc0d280bf0e510696403822d016a28941cd839f1552207a021c0a703c6230c4588043110a0e8c3f9825913a610dc2a2826f0a3a18cc50786ec80870ddc05381e30446230c22488b10fe62abc43282990eb609544f1866f036a06940628511113e177c17880430dda0ba4442404388be0bc4021821b0dda0a7413781770c022a0214cc22d0c4a0964319826f086e2894442839b073e2aa444f40a78532103c0f18379014e22441f38656814f078c14c8379081e029c440864f0dca194c207888105e21d4c2248223087a0d6444c80c51509193e327865386f62172327c8d90ca5029e14c8379014e0dec20781e30c9a088c20789d3086e008c137894f081a214a326c41d0c7e2232053c299014e0de41bd840f03c619341d180230d8a00260bb80088c9b103c0f186d31096124c32740a783c6029c207841d0ff618fe0f782bc814f103c0f183790fba1fbc357863f0446103c0f1864d081e029c137841d04ca07bc3fd465786f621ba329c0bf0ea5193e05f87408c9b02fc38d463f86f61f3a14cc1e3081e105441e822304b2078c207841510561efc50985450a3a0a6440a83a3086e283c13786bb0c7e1034410429994ea09bc512839b073e0a64410464b9072104c46142318462225a2bfc0830afd11161a084448a57081c295464983da07d213ec27d04fe0262078c7ed01621f9a06fc0f101bd0eee1dd81690731078e32281e28c8f1edc20a87cc8c8b073c0818259099d0fae3248718864b105430142918e4e10543a8424f8e46105439f424b8e6210543b04249817e1d82123c80d082a21aa0f1c3eb04b211740e78aaf03c60df408a810d009e093c12582910979040612c81cf08ba2abc1238249064a0404213809900a2078a1f5c25900aa078a1acc46506ea290c29e83eb086a0d62280c50115a50f9e4e9853d09fe1912011c3e7004519161f389e88c730eac4ea88de81bf037c00f4227844e233231ac26f086d18ce111894f04ce29d444f81210aa22212313c8650c4b1d6c24986ec8c4727fc29744f18a9a13c42c2461787521dfa308c565073e0eac408460980f2051a301c41d10810ea620e87808623034451042538cfe094a076c0790292049c1d480ed071606a418845fb82b611c22f8c5ed094502d605a87288bdb066c31e400180021842032c00100c9177e00086028277000409d433f80020cfa2dec0010b7914d600085348b7300042ef40438002010a083c001020d087e000821e87ef00041fb4477800211da14bc001052d00de000803686230004188423f800208fa295c0010c2d08de00082368a37000453742cb80020b2a242c00109090ab600082ac89ab000443c417d800205f206ec00101b90a4e00082928983000442644bd80021e32070c00101c10ed600083b488af000422b44978002135203dc00100f511fe0008aa28133000404c401f8002007a103c001040d08d610e825b0469111e2c3851b089a125a016c079013a052417d802c816b02d424541fb80f207ea16fc41d107d0a3e00083d1060e106c0f8828f088e180a147c001060e0f4420d81f100de27c416182b1046d01be0008047026229e41838261097a14ac037830e81ff07bc16f83fe814308ac07f80c280830c9c51b400781de298c221836480030a3c12c828f000e13040008007008216e2022c19b04b9010600080a1008a0104304847f08f9130612d84c08bb310c41f74007851e096c1bc8006814317c405085fb0bb1028605083a3002217b230ec1f104d5186e1a080c08c330e8c46a433f867e193a2fcc6d90d9e0eac375447b88f617e43a3461591460e7c45a4573889a15ca308c20706c904ee1a4813a8c1b225445f88cb0aa222b2301c34f069a007a105c1f30235030e098834f01850196032820a8bf31d641d5873c846308c445b45f5873e0e7440d45e393ae24222efc3b50ad9175615581448ba70afc25645d181b214ce113853283330f740cc44bf88a20e7c23641a1897e06822e7c28714aa293a2e1c7bb082a1f9a2e0c41d0a5d16f60d181b1003d16d63a8868702ee1c622d8c8cf0fe116be15184ac8b4321ac2c8c4930de5162e09086148af710743ca4579921a22aa2b9c44f0892)))) (q (q (q (ReplayFast.packedGroup 6 0x1d442da8a0f088e0e6c285874881df107422784630a76275429e84d1096606244ff819b018a02dc55781f503fa07b40348077003e081c1da80ef0ada04840c18409116d060e08489dd0de504b6003801b0c7a066c0c4841d08121d82063c44f08c614f4268841d0e321ab42d387cc800f08d40e88007003607540e6844f08c214ec28385430a2a14f427f80c70e261c3c38889e9025a0a8c562871a818f0f8422784610a76141c2a185150a7a13444ff84a3033600a44a981dd0b4e031c3db87c70bae1f3c1e682cd030613b20eec6a50d521a9c09686ae839b174c0ea41a18036113c230853d09a227fc0e684a28307101419d846f030606820eac01b089e118429d89d5083a16c43ed83210ff1074615b800706f60e3420e85670f99007600e85bd0c91001e468801b000e10743e687db011f0ccc48d400783a203940ea82bf048a001c0cd808e83ab006c22784610a7a143c07282bf048a14940038a8703360cc412e87150e260e742b141d18b62006c22784610a8a1474072841d0ff22a6454281710b0a1f9a0e6c19b0383031412241b993be002a0dbc5e705261cb20a0c4d1042a050206fc1b701bd06161728900825b0ccc227812c82a70b340c2412d879a23c41668405047a061207dc2bf07f1037e53b828b01be091200ac015025903be11580fa81db03bc0764007853e001a0a7c3d3029d02de1a1862a811b02dc04640a5814a054a0dac3bd046d00861de8020835f2af41fb4167877a08fa0b2c3bd090904ce34f86d50df60424373412f80e607f2075c09b0f3d00b6151802c81672ad42c280b30a99001e077800706ca0704075410f88ca14f425984b503f903c619983e281871e2c384804389261a6a011c1670a25006e011837b0046010c2f382ab00121cb4557863d0646068c00d85bc810f0594118401b8036003426a8667003600340968127045616e4135816103e6051a042c3c30366046c09181f48107049c2de4043804600245578043010a020c0438281053601cc189830f055608fc18440438086008c191830d061e0aac15c8023084a002404a809705022abc24281230415010e01182b7008501560978055072e110c0894055825e0e62021c023155e010c3ce84290a5a04b4049826904ca04cc2ea81068087008c02a81e5155e010c2138099018606c41da82d1022607cc005830e8187002401183790ae6015402181e5155e2aec0ef81fd039a102c03b82f9076a007c08b810f0546030c07d8465066214f40ea84ff01e2086c1f4886a825b006c006848508ae07ac0968098823b1c8424987d481e307440f140b58376039c1c5408f84ba1c5a021c2ab05aa0be2011c023008600240f081af0246096c0ee4043816a174c02180b50046023c01185491069023e08e840f0c9620a402683be808702d40118043082a104c2e9875a8087008c0218413082a002446887a7089e119429e84d10826105400485f10f4d010e05a80230ba6104c05d8415001219643d386ed0086014404740b581e202d44688023001206d4207877f0c96102404741b59076047620e8832816b03c400480b50ef209b440640b581e2008c00481b5081e047405a40f18826105401180f1037223443ad41b991a2104c20a8023001209543d341ad8a7a13442f840f180460024078811d836605ac09181dd023a077a078c413082a189a011c2470786002401186170532113c232853b13aa03c441c88290f7a042440940f1883a0fa40dc40eb835a081a028c9d10a8e13ac2a2851d089e280c0bb827104e624541e2832b065211c2011c3c300a206bc028802301d60e2a028c4150046002414c857308ca14f429d84d113aa01440cd824b049e237c078839b0a15093e25187ac81e317f446f80f104ea0aca125c0090e121c6412582910212093a028c299004607d40fe81eb03da109414e8050856705943d1429d855e0c340a283b300150146557853500ee081c1da801f01f60db404c805103bd0a661bb802281f704b407d424793fa008e1e1802283c71ce412e8790817f1dbc3c48693017e1e120e8c57308ca14f427f89e90f36078c12e83330e8906e612e852e8047002401181b910721dfc20487bc8373008c00481b90f16091c2048646837306e40e88235049506e60dc8023053200242b984650a8a0a7417084090fd90a7620487da853300243ca89d30a8a0b843d14023882a00241d48023048e09b620487b68047105430181b90046105425041b9846a06e4123824b03a3002419287ad0926095437941b983720744204826c81f327fc07c845484db06e40e887cd07d6284c29e84d10b4e1ab412ac5ed04b9074600487090f16124c509869b0a7a134431e80790336242c47c41b9801210541d48409082a0024509853d09a2112432383eb0f82169c10a83cb0d4a071c19883350b86038634480e10761069e0dc81a7003d037e1e983d501bd029e1e88734801300240e880a68493146c1f9421b804a0d744f480c501861cec24986cc83c728a41aa41d59426004429e8a8909b5074655782ad093a0f4c21c805504b2130c113837905b906d635d880909261caa0d2c01f0a36053e15883f282070fe41588496814f002405380f58ba60df205fc3a3141d029e1bb8009014e117c55780bf05620b0c25e811104b2007c53a834b02aa1c74193879d07a20cfa05fc10308be) (ReplayFast.packedGroup 6 0x2141e28a6505120c6437f832b040217ea013c01b000e004c01d805111a2119c29d89d50a7a13fc26880270926122c2b8857501a6032c042869100fa0d5415182a5158a1a74478821708ea12bc26384f90036119c2a2851d0a86145429e85270a1e13fc040869701661a8a040c37f0d460e9c20182fd09ba08140f4865c80fb0cc421a8335045e1a5c0cd89530d3a1a8c0408560804f022446884670a8e13ac2a2851d0a7a12cc2dd85bf0d2602140bb8a03141e1de41e282890402056c1cd8319065601f424a84df091e003c066850913ba048454680270f0d022637e876f092623443474051802600ec003801b00a21e24383879311b201b6468869880a3119c2a384eb0a8a147429d85070a7a13fc02888d100da16542cb87010e0619ec50d89e902ee283c06482a3078a29941448319074a2b1410080a90e1613340a9832c80db2344036878509261a52036c8d108ce151428e853d09fe01b42d789e880db02fc3c840518dfa1dbc3b884930666246c347403b8026001c00d84670a7a134420e870901861e2c48d84350bda08ba009c00700520a2c15f801b00761c1c1078051018a036407480130a36101a01dc0290036001c23385450a3a14f4259828b057e0ddc107837b05d600ec02880c501b203a4036851b0e060b4c53b405180a22382036c44d0516031406c80e906c2146c53b819b06ea19ec0bb812d088e1c1201dc00707121dc43b68ac50eea0f342824029800e006c20e87730f4600a4016c3770f2900a62e485c708ce151c27585450a3a1134014869b02ee280c5078135078a080418c83a5093100a603c80e502961eb40b88a7c804f161413d400f88ce14f42598013004e050a003c235089e001c00d802908c6151c275853d096614bc0c4819b042a288400781a10076034442f8a0304de07f40348077005a277201dc00700da006c227802908c614ec4ea89090df500a6003852f00da003c0d08215089e006c04486b0801f001c036800f011a14bc10a844f0036003c231854709d6288401480d110be05dc55f88728053113c00d800f08c614f4268852f0dde1b1c10a8a21019606240ce858906ae14ec26c803b0052066c09783e507da0f8c078855d066e1b5436e847303ea049425281eb0df602640a680f8811b0ddc047844f0036118c2a2851d0a5e023444388b302ee283c2c3839b0a162282046c01b0312066c13c8215089e288406280b708c614f40ce83e5038e050416083b5011a09bc13a826702ce0484306408d842a113c00d84630a76136401d854709d60624510802914060a1c1428241048619440ba817303fe0234079408f86ee113c00d84630a762754099400f8a5e0854227801b0d621fd4007808986221f42007c3770fbe1fc4227801b08c614f426884a3042a288406280b707ca050400782c106721fa4400863502cd01b6003844f0036118c29e84d100da17c4297863d035206ec03c8149024e06da036c0c501c6188a028c1bf000100b6090826701de115a012cab5004a0314016402b819e01b2003c007018e2344227808f0036118c29d89d5046a0144015808912121d62015c01b000e023c06388d100a208d422784630a8e13ac2a2851d0a76275429e84ff09660d9c0428089014227840bb8a0f050e0a2455f83c502b609c42d9873101520c6424d84e1075a157419a8ab5054600ac15280c9158a28cc3b2821911e1028634682750636234c1cd81590d05022622784630a7a13440c489ff0b4e031405085930111028622785e308c502260cd8953089e118c29e84d10b4e085437b88f1066a0284370405186ee113c231853b13aa0144484886280a308d41bb844f08c6151c275853d0966036c4f08177157e1ce4310818903360224028880c81b7113c231853b13aa242436540a18142040a063c2350036001c04780c7089e118c2a384eb0a7a13441bb8109083a036c2d384090de50426227801b08c6151c275841d09061b0c0bb8abf10d5036e2da8abf0ec1031e22784630a7a13442f8841d016b0ddc03c80c70212038c06d80b5071606a40db41098e6624743a440e1837a08e407080ef888213a2070c1bd157a08e410f844109f5023e11a808e818f0d1c070408f811e001c1bb88d1089e006c08480c708c614f429d84d109fe275408e88df0736060c1fd8ac501de0a8c4334183856e22e412884ad09520ac40aa843f08720bb428d411d8f9202c43e54109811e001c00d844f11a20ddc231853b13aa031c1a3808111bd03be25185a70336254c35740c7823a1ad2040c39b01020e4a047c0ef0036023c06340ef86ee001a047c44f0c7a066c231853d09a210742518718800f08d4003808f056e0df2003c0ef011e001c00d82eb0212113c23185450a3a060c0d684090eb106b623d8a0e83070afc1458a8701b203a4124412d941e162c2554109889e118c29d89d50d0a1a04084868c81df006c0c4819b011e113c231853d09a207044ff408f81de113c003801b08c6151428e853d09fe023c096841d0d0e1d4439f873313d2283c151839b01020c32096c08f01de113c003801b08c614ec4ea841d025a124c37186d102121bca096c85b10920424435408f883a03bc00d812d0e7e023c399412d889e006c0d6846281df0dec0968007083a03bc368887f0c5218b4028881281df1074227801b08c6151428e80ef0d0e)) (q (ReplayFast.packedGroup 6 0x1d4c20f852f017a01541e1875280ab01543ab801b081e07bc0b5875080ab0fec38b87590eae116c29d89d501a60fec3ab845b0a7627542a185150eb202b4297841d0806158426e8751038609bc468800d00aa117c23d40ad8eae1d6404fc12d021102663d78a86812f09644dd408f812e050a045c00d0371020611a872e80ab088c047400d801a022c1878077015a04c404c81f500aa053c0d34055801a0c3c0398055016a04141658427046a0264006808b061e015405a810500f201dc05682ef0282032c03c81f506ee01cc1658581000e01a41cd809f000e049418682a31226020423485530aae13fc28e835d06d2053450782750d4102060038080813f001c18682a312260204003819b0aaa154c2ab84d109fe14741ae8369029a283c04f868a820b0c9c05a4099801a022c1878077015a04c402a807303da07ac00f8099028a17541d782af06f902b61cc84430a32177a006c00d0606019c2de803183fa07d403b81ed003d003618380b502a20c0c180838f00ce0064006822b036a044c135847f00e607f418985b9006205b4260845f020a02b41f8808d03b2075c26740318456044c00685b90a6608ac089800d0b720dc407b84c108be0fc41bc8030816b02d40a58385016a0e4c1a6830f00ee038a0a6c1570ead052e03782350015009619a80248287218406c80a590c6029442f88610012183c2248a4f0a8614ec241851513aa050c42e83cd0ac20424200839b04de0b1c16c814b09ce040a0a5c60f108e136c26b8131055a20120a1c009149e088c307845d12a62b141e7854f03560a5c019834f108e103442740a590c20394431826f0211000e00180a5099105061dd83b2827f08ac318413985460272099c2350e6503ae004851e80d304fc09982350ec603ac3fe86f5117605dc09c886d095a06cc15181fd00d22b0421a8536827f174c09cc8c111921ff409986f50cda22ec0bb841d118e01bc05f88a704de152a099c63f118e107446888c080fb01f41068a30824b116422887b4823f0cd4068859c810f0d7c162406b953e007627f84d1018d004e09287b91036004c23e877b023e0aec09988131032234400486b708c614f42688233018a034447e88028027047c15d819b002611ac2ac84eb050e18f435b81771021004e13782750ef604e414182230266204c08f881911a2002403580870d6e14f4259839b0266204c11682670242004c12b801d0a16200a09cc2750ef6047c15d81331026206446880090d6e04d440841338942047c40d82bb102a17dc40c840f03de00140cd81f9147e084c16880ce825b09bc0724125846a1c8a08fc3c31026107c250408788c6293c225883c805700ac043888a823b18c422083fe821f064432f830c82170f440f784fb005205941da820d00f900ae043802a8213002426e40c9873e0322083c2a90b09040e08888b9034903e61e8815e80670fcc1fa8033027503ce15882c3097903c60f78a31091209bc2ac8a4881df1be4068887081d721b406886f481d3179c39682a305f613f2038c22303f228c4038827f08ed014e039805281cf08940e5818f032a0662072c2231461005613e801481c7005c00f404794f20ff4023857f02d20192013c341004d03860e784b8809f04dc52c4035809e00d2049c093012a10a206fc0fd0a66124408f403580ee03a4160803480830c1c09c812b00aa010206dc2a307dd03665578007084607bc002807d0052035e11585bc817f07bc0148a31017e09a2069c9090e0d033e039847681671f540598a1b0fc503361e4856880fb07bc03e40cb811601be18383ff01fe10fc03740c987461b32063c0d104660fb41ad401d84420a3a00bc017003900a61ed8028817f018c08340b580c6019c1cb40b389ea1c82050c3b5040e007c1b1810a812f0344217847908c1023e1298266811b063c1ef4089916a1bc40bb87f680a7014c0564085856a0c4a040c911119501f613282d1050101b636882cd0dd9014604b882280771074455402b94ae2292014c3050835009e2438394802718442b285f51061003e44488a307562312003c00700261e943bb80270d3e05dc00780290f1e05dc2e585cd0036119c532853d0a8a151c13784b30a3a13ac1e283c10512080405483b9005500a63d2801b06ee1e6422688d507461eca007c00700261e94013869f0eee14bc249878f02ee172c2e6801b08ce299429e85450a8e12cc28e84eb078a283c144831901520e6c0ad8201092a123c00780cd06ee14243cc89dd088e0484075402791a2004c003802706ee1e3c00d87a90f66293c29e852100f2179c31e88f90546066c2ec40278026001c3cc844d00361e942308545004e1e04014878f05c21eca014c013000e1e643d280e5089a006c54c87b302e21862013c0070026009c1bd878e804f113400d84610a7a13fc4f482a30bcd004e003801b0026009c06f80e1037a031407180d701ce06bc15184670a7a13fc1ae876f0f121a4c0bb810f12a612da013c0290026001c00d84670a7a15142a3841d0966147427587730b8e17243d1878b004e1a6c0bb8a0f078a0a241438319015209bc100815b042200ae246820302ee12ac015813e804f08b405a80790ab615ea009c03b0026001c01387070f12124c0364027802600ec003801b08ce15142a3851d09d6022446880270b2a165c33d8177141e) (ReplayFast.packedGroup 6 0x190c08140658ba600ea02cc02f007700e4451803b0072228c02c805b0dbe01943d0826305cd0196111837701e221ea02cc8570dbe08d43a680d102ee01643d0855f00b50166072826f00d500e601c805901b2088c032845f03de107c072863109020714014867f01820dcc1bc815480cb019402d80d901a6151428e853b13aa01bc0bb849314fa2112032c05b01b2034c29d89d500ca0ddc037c0e50cd61b32032c0d30a8e13ac0968a0280b300bc02c405d811627ca02cc03900b6006c02c841d0dba01740bb837709ee2b9a02cc00701a6151428e86db02ee124c4288377126900e611a80390a5e10740178748807308d4341817700721c14492805a8073002402d812d0b9d00661ee801903e208a401c83fd076d011611d80d8803b08d43b04013802601f4022802e8027011402c8007046a034c29e853b13aa107441688410a5e019435e801d10160ddc190801280cb001c11a852f01a614f42688521003601e4037880b0916019448c406f9082006c1bb816f0025011602c80d9008a027c02c4045808a016431f86c100fa034c29e82350e62007440683770f8a151c27585450a3a0024009844d0c0e20c40bb8a03141e04d41e2815b07420804054809a80cb0d4c082404580b20f8411a80450476019402a873101a614ec4ea800d01621c92022c059046a0f8403788d107a20fd4022819b04ba016402a8731125619f2022c059046a0f84037870f07a201141fa405981021f0c111800d104a20bc04786bf012601f4421839f05be107c02c845100d1024e0408223001a2094302802f07a228e420f84fb1086044429c80f302f60e7c02c408f81021814038883f005e024a040c0810f06023c42187c300fa0034412882f073e16b420e819b000a20fa047c0b5005d012e02a808f0dc500e6114861c8067042c2fc80c90dad00be019802f07860c9c25d4033888212a2017c04b00720444111827700660f3c1e984ad036607f401780e309ce0bdc0aa4039809604441e184ad02d612a40d98123087e10e41e9811b03ea07f40aa81eb005e0dcc01c802080970adc07a400b801a012c005406f81961bfa02bc11300ae221446886d300de212c249806880df015c44280fb00ae06cc44240578c9a1b4c02b806901a6151c27585450a3a1f74317888102ee280c50783c50512056c18c80a9040201ba02bc89111021e5c11a874100ae1f742a9855909a213ac2f885e90da5015e48487dc8023050c3ea8011073e00343e440118fa600443ea400380ae000a04dc0570659020e02b847280df015c238405f936a06144dd405d8dba124c42a405b915e017402d88a500be216446884930dc1017e02f837b104d016e02f882700b60dec42c405f915e017c454841f0786243c456405f846a1d3c02f86e1092621641bb85d310fa0334452405f91a2229402d8859115e1074456837710fa033420f88a880b722bc1a8805f046a016a02fc0d90012119c03c853d11f21484268842d086a017c3a7810507da28fa02fc2f101b1017611a874e80b72164370874f01a2122c4574059946207bc13784890995015e04180570a7a034c0a04057846a015c0cd814480af050402b84d1010602f407c81d30b6d015e02c80570a1e12cc05d80a3010608d402a813106ee01042d1813d0b49016602b854709d6134405d80050176028c0f7805f00ba066c119822f018a084c3188a3105a209bc1438171153207e430d83650616268412c80fe80af02ec02b806f00b2182c08e850f09a2016c02f81450336079c11740598a1e12cc05d808300b6017c02c805d0392026c11a80eb14be07bc06c857d001201e44934145800a02ea04dc09b017702ec20e8144817702ec0a2c05b0cee020c00380bd0a7a143c02f800d05c6194205dc083003602ec294853f08cd02ee0418007028a02ec02d805f028e0f1c2158431086603e429e84d10a1e052c4a9819b070e08bc00682350b49052e02d805f0cca003431d81c9065e184c150862c828f017c02e8418828b017c02e865c811723b404540eb80b6017c2cf81c90b49028e05185eb083a05142f240a38bc2028c2bb808301b2088c0208a310be61774137839f01d5051605188d10aed028e11a859b00b600342ee80a30bae020c1bb85e10aa2176a0a0c0d90105047611a859e8137015c03740838bde020c2c7865513c212c44fc800d01361902041c05700b6016402e807911a2198420e867103de07dc48f80290105026e02d805f14b2072431b83770c3d009e0a3809b02c6009a07fc0ff0046047209ec551139e048417d811c827704f428684d2826327842b7412594ba07f208fc11f003d03ce07983f10275047e0c6818b076e279a085c3670bf20e8c0854113846a1d02085c39d0dc1013e0278586820b18f40cd817881f3002423140d38012119a049c41d00f9021e14a8086802f006400b4065819601f406980f9078606cc09782bf056212a40b5843f02aa024c032871c81f312b403e40d381f2034c11083d104460df41a481a707e9034e053837c819701f44688691019628e41e8853903360a8c006815f0efa047c3bc40cb800e1e0a05ec009149d01f63de80bd106e001c03e80bd106e001c41c877f043a1ca4167847c817b20e441b84490012118c29d89d5105220e400680b1103d02d6110810a815b09f4072402589fe143c012405580aa))) (q (q (ReplayFast.packedGroup 6 0x21c03d8259044d000e003837b00020b0400b808706c6036413c82af0546002c09780d30a8613cc0048377002600540fa82590036012408c82f305ea00fc036897d062e26a44a58137000625bc13089b28037096400581db0396037c00f4001800e0dec1bb851704f2001c06c800906f6004c12c803500be045408683650002072c16440178ba6001a005c007110601e4003837701b2007416082af097a002c01683b30c7a04940138129052d002e0038377002e234400a8025001621fa00bc0070036036400b8367003a0abc4478017003a0f6400382af0582017200bc007003a0abc16088d1002a00c432d801701b900c61b3801b003a197c00982cd0062036412c89b88063001c00d80d9003a0b0415780d30a8613cc1518013001223441b382cd155e12f41798049002a00b4012802b06821ae4222808d003e064c12c81da805b001c00d80d9003a0abc06a801b01b2117c46880d30a7627540098015005a00c4166887f111602c4040403181b2002404b402d81b2117422f88d1002a015c461804d1161009606c8025087610e422f8015008e234401583b301b2002412c89c0804b001c00e835f000e036400e82c1055e039c02e401d800e0ddc18682fb000e14941a080390662234400a80d901a614f4287802b0701006e1bd8007808200b400d800701a614f401880c500f200940a4812b0071001e016801b000e005401d805b0a79006e00d802d0066027c022801d002a010a019c01d002a164200dc02d003608d400a80368037001c00d80d3001a088c019402d8082012c00a802d10d60df4277810880970adc00a886b02860de40268848806705fc01c403189160076019801d00820054099823500621a1a020c1b3147200ba018c0550062020200ec041002a00bc00e4041802a00741e884a8806708d402a801511a20074509853b13aa002c00a82350e3216ac0208071007201bc384401b8036088c00a8a4f046a012c1bb887f001a103401c400b802a0034003803901a6088c396853d0a7e0bec00580250b5203b443540319426151428e853d0a1e13fc278402181a6150c28a80090ce9005606c80d30a7a151427f851d00ea08b401980130112088c00a800d001600e43968599014a004420e887305fe1b1a00ac0d904ee0024069853d00ea026c1518197033607f403982af0062005404a81f5006601ac0ce819f030200841a282610ba100861bb80af03da0b041578351044608ec1338021020202e416d8259129626ec4be808312bd026e2f380d904ee01d4069853d0136066c48b80c5016e2a1c1b28313068a01dc08f409b81b20ddc1118277006600240fe81f500ee07b410380930133045429a801307ae045c087805e80d707ec0f685e7055e01aa049c24d0001020e01f849f062a24a4252830b01060a344de408f84ee01f2019c03301130224039806101b201f621080ac80670364019819b04b22aea019c07501b2034c29e84d1083a08bc006843506f200e406c822306f601d4116807d01a6151428e853d09fe00cc2c680b30df6283c45f403380fa0dec03a80d901a614f427f84d10066031c26d88728113036400480d30a7a01d418982a3032e066c0fe407d80ea0364069853d0a42002431e819b0bce0a8c0c34075846a170406c827703de120406781f880df1d8402a82750a8100de2d08760801f1fdc037803700ea231401b86f100fa22240068039001e22d413187ab0112114c09d808b82420b6413785fe80fb003401c80370de2231445a808906ee21a40688106806f00dc4624075916a003401c86f101a221a40bb8377118a222422984a6806f01d445a807d006e0a1c27284e30a1e2754006872d08da00e417d870c806f05c401b860880eb08d413a87ab044601d4042c00b0e5900de09380790c7a0c4c0928037061d0206006803880fb0e6c1d186151552222203ac26f04ea03943d5406f846a1d7a035c2c10141019603787db00ca0f241e58057083e1f7a032c7e300de1f6c035819b083a0192035c7e1046a1c4c03580d90012034c29e8521083a0fbc3ef82a30fb2039404c82d70b8901be03587e101b2034c29e84d1046a1c4c07d819b0466031447e406b846a1c4c03786a900d61f82037c06f11a21f6a037c41d0c7e1f7a035c4930021019600287de80bb2abc06e402d80ba011401680450f5a01343d1405d846a017402280c280bb0194008803b00ba14f2032c03b0a7a14ec4ea805d0f162424435405d800e016e0208025007100ee509836a807300e406c803a807300e402d841704461cb411a800a80b301e40428235155e18fc111800b013a01d4157805880b700e402d803b01a614f426885210012017411a863f044614bc00581390209017601c863f1141016e4688038807700e431f803a80b3179c03c82c5076a03b4005830e807700e44688578807308d401c87150d561f943f58493002200ec1bb87d701b2039431a805a807708d438a86ab092600443f4841d00ba1f9a01cc2350072015436c889d00b200ec44d823500ba15aa02cc2350072015436c889d0076174c02c8013112e036420a80d30a7a14840f78223083e12041358391000a2264060819b0792036c1b2405981b207bc111848104d60e4415a80c106c900ee2498142807308d401c86df0e9a05dc01d805900b6019442b80d102ba157c43d87a1014e) (ReplayFast.packedGroup 4 0x9c00e817700360ddc00584530672022c1c14015800e0034007802b00420054076806b00b214bc0cd85ad0035007600b8021000e14c4006802a801f02040038017003a03a4003837f0056005c010802702ee00b4007801a805b00840488006801f005c003801d004e00840bb8107018a00b4564852e800300040074031800201a2016c00101dd00ae000831c804f000437c402580021cda010c0010ffd00760008870803700043d84017800222f200ac0010ce5002e00088928013000443a40078002232a001c6c9000300040d881a3000e0364004837b06ee000c1038223002a002c090801706c6026200ac00701b2088c0018259000206cc0cd80d30a7a13441bd8377002608d400a805510fe08cc117844d018a10cc05b80210b7a22c407e80e08017002c00180010366005400380d906ee066c06985450a3a14f428784d10966006c06280b70b7a03dc01c802b009e283c032400b8006001c00081b303360364069853d0a1e13440058377046a005434386e30da208cc52c80c5007202dc07b85bc803708d400a823309561c6200bc0010362068c0038003040e036405b85330b79000e06c8259000206cc0cd80d30a7a13440058235002a018c03085830b5608cc03f803c8003005c00380d906f609e400082c1055e12f4001845d039e)) (q (ReplayFast.packedGroup 3 0x6c014831f011e03fc31f81f90032019c03b830b003e024c05c813e800708d400580030c12097c00b4003801e00140018aaf003600a400580d7155e09ac029807d0045000e00d800302d60002001c013001a00e4137841d000e107c018841107920024001800503360fbc29185030b31000e0a18011000600940bb828709ca0b3c0cb400984de0a9c0a18011000605dc14384e313aa12fc004401b83de003a005c1610016060405581f9001d002e00582090579002e557817d00a201c4468800a802f18fc042400b8016001a00ac41d000d003e003802f001710740004007805e003c0108007001a00e400b802b002a) (ReplayFast.packedGroup 0 0x410002005405f800f0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17344 : (runProg 6 (evenMask 217) (s17344,get4 s17344 0) p17344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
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
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h86 h93 h102 h104 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u86 (R u84 Z1221 84) 86) 120)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R (R (R (R Z2927 u88 88) u104 104) u116 116) u118 118) 120)
  have u128 := (R u120 (R (R (R (R Z2930 u88 88) u104 104) u116 116) u118 118) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s17344 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5649 u96 96) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1137 7),(R Z2634 u55 55),Z4498⟩,⟨⟨(R u71 Z319 71),(R Z5797 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1604 u96 96) u127 127),Z3341,Z4943⟩,⟨⟨(R u76 Z525 76),(R (R Z6846 u28 28) u116 116),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u102 Z1899 102),Z3710,Z5317⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z7465,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R (R Z2316 u46 46) u61 61),Z4098,Z5450⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5682,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1271 121),(R u120 (R u119 Z2854 119) 120),(R Z4585 u127 127)⟩,⟨⟨(R u7 Z339 7),Z5824,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1704 65),Z3417,(R Z4964 u124 124)⟩,⟨⟨Z599,(R Z6922 u28 28),Z599,Z599⟩,(R u71 Z2018 71),Z3776,(R (R Z5351 u96 96) u127 127)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z7646 u28 28),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,Z2406,Z4278,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5704 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1363 u28 28),(R u121 Z2962 121),(R Z4643 u124 124)⟩,⟨⟨(R u65 Z431 65),(R Z5855 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u102 Z1756 102),Z3498,(R Z5001 u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7075,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u121 Z2115 121),Z3861,Z5385⟩,⟨⟨Z910,(R (R Z7766 u28 28) u116 116),Z910,Z910⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z4334,(R Z5594 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5772 u112 112) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u93 Z1487 93),(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4687 u124 124)⟩,⟨⟨(R u76 Z477 76),(R Z6777 u116 116),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1819,Z3613,(R Z5035 u127 127)⟩,⟨⟨(R u71 Z739 71),Z7262,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u108 Z2166 108),Z3939,(R Z5407 u127 127)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2560,(R (R Z4443 u96 96) u112 112),(R (R Z5623 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5667,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1169 71),(R u119 Z2657 119),(R Z4510 u127 127)⟩,⟨⟨(R u71 Z324 71),(R Z5805 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3355,Z4948⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z6858 u104 104),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,Z1923,Z3719,Z5321⟩,⟨⟨(R u1 Z827 1),(R (R Z7481 u104 104) u116 116),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z2321 u61 61),Z4107,(R Z5466 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5687 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 (R u93 Z1279 93) 121),(R (R u119 Z2877 119) u127 127),Z4597⟩,⟨⟨(R u7 Z344 7),(R Z5831 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1735 u38 38),Z3427,(R Z4982 u96 96)⟩,⟨⟨Z632,(R (R Z6999 u28 28) u116 116),Z632,Z632⟩,Z2035,Z3805,Z5357⟩,⟨⟨(R u86 Z895 86),(R (R (R Z7695 u28 28) u88 88) u116 116),(R u86 Z895 86),(R u86 Z895 86)⟩,Z2411,Z4290,Z5495⟩⟩,⟨⟨⟨Z141,Z5755,Z141,Z141⟩,Z1388,(R u57 Z3019 57),(R Z4651 u112 112)⟩,⟨⟨Z447,(R (R Z5868 u124 124) u127 127),Z447,Z447⟩,Z1767,Z3545,(R Z5019 u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7104,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u121 Z2123 121),Z3866,Z5391⟩,⟨⟨(R Z940 u20 20),Z7800,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2509 57),Z4347,(R Z5609 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5777 u124 124),Z247,Z247⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z4702 u124 124)⟩,⟨⟨(R u76 Z481 76),(R Z6791 u116 116),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1825,Z3618,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z7285 u104 104) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2204,Z3959,(R Z5414 u127 127)⟩,⟨(R (R Z1044 u22 22) u29 29),(R u54 Z2573 54),(R Z4454 u96 96),(R Z5628 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5673 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1207 u20 20) u56 56),Z2669,Z4566⟩,⟨⟨(R u71 Z329 71),(R Z5810 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u65 Z1689 65),Z3375,Z4954⟩,⟨⟨(R u76 Z584 76),Z6866,(R u76 Z584 76),(R u76 Z584 76)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3737,(R Z5342 u96 96)⟩,⟨⟨(R u65 Z849 65),Z7602,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2339,(R Z4118 u127 127),(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5692 u112 112) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2945 57),Z4603⟩,⟨⟨(R u1 Z389 1),(R Z5838 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u102 Z1744 102),Z3451,(R Z4987 u96 96)⟩,⟨⟨(R u93 Z644 93),Z7038,(R u93 Z644 93),(R u93 Z644 93)⟩,Z2083,Z3833,(R Z5362 u127 127)⟩,⟨⟨(R u86 (R u84 Z902 84) 86),(R (R (R Z7725 u88 88) u104 104) u116 116),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,Z2440,(R Z4306 u124 124),(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5762,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,Z1392,(R u57 Z3029 57),(R Z4659 u112 112)⟩,⟨⟨Z459,Z6733,Z459,Z459⟩,Z1782,Z3564,Z5023⟩,⟨⟨(R u7 Z710 7),(R Z7156 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2136,Z3881,(R Z5397 u112 112)⟩,⟨Z958,(R u121 Z2538 121),(R Z4366 u127 127),(R Z5613 u96 96)⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z5784 u124 124),(R u86 Z287 86),(R u86 Z287 86)⟩,Z1558,Z3318,(R Z4715 u124 124)⟩,⟨⟨Z486,(R Z6816 u116 116),Z486,Z486⟩,Z1837,Z3651,(R Z5045 u124 124)⟩,⟨⟨Z758,(R Z7378 u104 104),Z758,Z758⟩,(R Z2213 u44 44),Z4061,(R Z5434 u96 96)⟩,⟨(R u93 Z1067 93),Z2596,(R (R Z4466 u96 96) u127 127),(R (R Z5634 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5678 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1250 57),(R (R Z2745 u55 55) u61 61),Z4575⟩,⟨⟨(R u71 Z333 71),(R Z5818 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1698 65),Z3386,(R Z4959 u112 112)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z6875 u104 104),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,(R u7 Z1986 7),Z3759,(R Z5346 u96 96)⟩,⟨⟨Z859,(R Z7616 u116 116),Z859,Z859⟩,(R (R Z2346 u110 110) u125 125),(R Z4262 u96 96),Z5477⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5697 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1339 u94 94) u122 122),(R u121 Z2955 121),(R Z4618 u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z5843 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u102 Z1751 102),Z3458,Z4996⟩,⟨⟨Z657,(R Z7071 u88 88),Z657,Z657⟩,(R u57 Z2095 57),Z3854,(R Z5381 u127 127)⟩,⟨⟨(R u84 Z906 84),(R Z7751 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z2451 u112 112) u127 127),Z4322,(R Z5589 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5767 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 (R u76 Z1428 76) 84),(R u57 Z3033 57),Z4673⟩,⟨⟨(R u76 Z470 76),Z6757,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1814,Z3572,(R Z5029 u112 112)⟩,⟨⟨(R u7 Z723 7),(R Z7217 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z2160 u44 44) u58 58),Z3886,(R (R Z5402 u112 112) u127 127)⟩,⟨(R u84 Z1010 84),(R u121 Z2548 121),(R Z4434 u96 96),(R (R Z5618 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),Z5792,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,Z1563,Z3326,(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R Z515 u12 12),(R (R Z6837 u88 88) u116 116),(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R Z1867 u104 104) u116 116),Z3665,(R Z5052 u124 124)⟩,⟨⟨Z778,Z7420,Z778,Z778⟩,(R u108 (R u76 Z2277 76) 108),Z4074,Z5444⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R Z2612 u116 116) u118 118) u122 122),Z4482,(R (R Z5642 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5663,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1141 7),(R Z2635 u55 55),(R Z4506 u124 124)⟩,⟨⟨(R u71 Z320 71),(R Z5798 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1614,Z3351,Z4944⟩,⟨⟨(R u76 Z529 76),Z6849,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u102 Z1902 102),Z3713,Z5318⟩,⟨⟨(R u1 Z814 1),(R Z7469 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2318 u46 46) u61 61),Z4100,(R Z5452 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5683,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 (R u93 Z1274 93) 121),(R u120 (R u119 Z2855 119) 120),(R Z4586 u127 127)⟩,⟨⟨(R u7 Z340 7),(R Z5826 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1712,Z3422,(R Z4965 u127 127)⟩,⟨⟨(R Z620 u29 29),(R Z6936 u28 28),(R Z620 u29 29),(R Z620 u29 29)⟩,(R u119 (R u71 Z2019 71) 119),Z3782,Z5354⟩,⟨⟨(R u86 (R u84 Z891 84) 86),Z7667,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,Z2407,Z4279,(R Z5488 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5707 u124 124) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1364 u28 28),(R u121 Z2963 121),(R Z4644 u124 124)⟩,⟨⟨Z436,(R Z5856 u127 127),Z436,Z436⟩,(R u102 Z1757 102),Z3505,Z5015⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z7077 u104 104),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u121 Z2117 121),Z3862,Z5386⟩,⟨⟨Z917,Z7776,Z917,Z917⟩,(R (R Z2479 u44 44) u64 64),Z4338,(R (R Z5596 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5773 u112 112) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u93 Z1490 93),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4690 u127 127)⟩,⟨⟨(R u76 Z478 76),Z6786,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1821,Z3614,(R Z5036 u112 112)⟩,⟨⟨(R u71 Z740 71),(R Z7273 u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u108 Z2177 108),(R Z3947 u112 112),(R Z5410 u124 124)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z2563,(R Z4446 u96 96),(R (R Z5624 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5668,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u119 (R u71 Z1171 71) 119),(R u119 Z2658 119),Z4559⟩,⟨⟨(R u71 Z326 71),(R Z5806 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u1 Z1663 1),Z3357,(R Z4950 u124 124)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z6861 u116 116),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R u102 Z1957 102),Z3722,Z5322⟩,⟨⟨(R u65 Z843 65),(R Z7486 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2332,Z4108,Z5467⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5688 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 (R u93 Z1280 93) 121),(R u57 Z2939 57),Z4598⟩,⟨⟨(R u71 Z362 71),(R Z5833 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u102 Z1739 102),Z3428,(R Z4983 u96 96)⟩,⟨⟨(R u93 Z635 93),Z7019,(R u93 Z635 93),(R u93 Z635 93)⟩,Z2048,Z3806,Z5358⟩,⟨⟨(R u86 Z897 86),(R Z7698 u88 88),(R u86 Z897 86),(R u86 Z897 86)⟩,Z2413,Z4292,(R Z5497 u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5756,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1389,(R u57 Z3020 57),(R Z4654 u112 112)⟩,⟨⟨Z450,(R (R Z5871 u124 124) u127 127),Z450,Z450⟩,Z1770,Z3547,(R Z5020 u127 127)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z7135 u28 28) u116 116),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u121 Z2125 121),Z3868,Z5393⟩,⟨⟨(R u84 Z945 84),(R Z7821 u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u57 Z2512 57),Z4353,(R (R Z5610 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5778 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z4703 u124 124)⟩,⟨⟨(R u76 Z482 76),Z6811,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1828,Z3619,(R (R Z5041 u112 112) u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z7297 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2207,(R Z3967 u124 124),(R (R Z5417 u124 124) u127 127)⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2576,(R Z4455 u96 96),(R (R Z5630 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5674,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,Z2674,Z4567⟩,⟨⟨(R u71 Z330 71),(R Z5812 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1692 65),Z3382,Z4956⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z6867 u116 116),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z3756,(R Z5343 u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z7607 u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2342 u110 110) u125 125),(R Z4120 u127 127),(R Z5474 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5693,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2946 57),Z4606⟩,⟨⟨(R u1 Z392 1),(R Z5839 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1746,Z3452,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨Z647,(R Z7051 u116 116),Z647,Z647⟩,(R u57 Z2086 57),Z3835,Z5376⟩,⟨⟨(R u86 (R u84 Z903 84) 86),(R (R Z7739 u28 28) u116 116),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,(R (R Z2448 u112 112) u127 127),(R Z4309 u127 127),(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5763,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1393,(R u57 Z3030 57),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z460,Z6741,Z460,Z460⟩,Z1791,Z3566,Z5024⟩,⟨⟨(R u7 Z713 7),(R (R Z7165 u104 104) u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2145,Z3882,(R Z5398 u112 112)⟩,⟨Z969,(R u121 Z2541 121),(R Z4422 u96 96),(R (R Z5615 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u102 (R u86 Z289 86) 102),(R Z5785 u127 127),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,Z1559,Z3319,(R Z4716 u124 124)⟩,⟨⟨Z491,Z6822,Z491,Z491⟩,(R Z1842 u44 44),Z3656,(R Z5046 u127 127)⟩,⟨⟨Z761,Z7380,Z761,Z761⟩,Z2241,Z4062,(R Z5437 u96 96)⟩,⟨(R u86 Z1108 86),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4467 u96 96) u127 127),(R Z5638 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5679 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1265 121),(R (R Z2770 u118 118) u125 125),Z4576⟩,⟨⟨(R u7 Z336 7),(R Z5819 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1700 65),Z3390,Z4960⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z6876 u104 104) u116 116),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,(R u7 Z1990 7),Z3760,(R Z5347 u96 96)⟩,⟨⟨Z864,(R Z7618 u104 104),Z864,Z864⟩,Z2401,(R Z4263 u96 96),(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5698,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1341,(R u121 Z2956 121),Z4627⟩,⟨⟨(R u65 Z421 65),(R (R Z5845 u112 112) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1752,Z3470,Z4997⟩,⟨⟨Z663,(R Z7072 u28 28),Z663,Z663⟩,(R u57 Z2097 57),Z3858,Z5382⟩,⟨⟨(R u86 Z907 86),(R (R Z7752 u28 28) u116 116),(R u86 Z907 86),(R u86 Z907 86)⟩,(R (R Z2452 u112 112) u127 127),Z4329,(R Z5590 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5768 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u84 (R u76 Z1434 76) 84),(R u121 Z3058 121),Z4676⟩,⟨⟨Z472,(R Z6759 u104 104),Z472,Z472⟩,Z1815,Z3575,Z5030⟩,⟨⟨(R u7 Z725 7),Z7224,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z2161 u46 46) u58 58),Z3899,Z5403⟩,⟨(R (R u84 Z1017 84) u88 88),(R u121 Z2550 121),(R Z4435 u96 96),(R Z5619 u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5794 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1579 u29 29),Z3333,Z4937⟩,⟨⟨(R u76 Z520 76),(R Z6841 u28 28),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1871,Z3689,(R Z5053 u127 127)⟩,⟨⟨(R Z780 u12 12),(R Z7450 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u108 (R u76 Z2283 76) 108),Z4086,Z5445⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z2613,(R Z4486 u112 112),(R Z5643 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5665 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u7 Z1146 7),Z2637,(R Z4508 u124 124)⟩,⟨⟨(R u71 Z321 71),Z5802,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3352,(R Z4945 u112 112)⟩,⟨⟨Z535,Z6853,Z535,Z535⟩,(R u102 Z1903 102),Z3715,Z5319⟩,⟨⟨(R u1 Z823 1),Z7471,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2319 u46 46) u61 61),Z4103,Z5464⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5685 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1276 121),(R u120 (R u119 Z2857 119) 120),Z4590⟩,⟨⟨(R u7 Z342 7),(R Z5827 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1714,Z3424,(R Z4979 u96 96)⟩,⟨⟨Z621,Z6943,Z621,Z621⟩,(R u119 (R u71 Z2022 71) 119),Z3789,Z5355⟩,⟨⟨(R u84 Z892 84),(R Z7668 u104 104),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2408,Z4283,(R Z5490 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5753,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1365 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4646 u127 127)⟩,⟨⟨Z440,(R (R Z5862 u124 124) u127 127),Z440,Z440⟩,Z1762,Z3517,Z5016⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7079,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u121 Z2119 121),Z3863,(R Z5389 u127 127)⟩,⟨⟨Z928,(R Z7777 u104 104),Z928,Z928⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4342 u112 112),(R (R Z5597 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5774,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4691 u127 127)⟩,⟨⟨(R u76 Z479 76),(R Z6788 u104 104),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1822,Z3615,(R Z5037 u112 112)⟩,⟨⟨(R u71 Z742 71),Z7275,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z2187 u110 110) u122 122),Z3951,(R Z5411 u127 127)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R u54 Z2567 54),(R Z4447 u96 96),(R (R Z5625 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5671 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u119 (R u71 Z1175 71) 119),(R Z2663 u116 116),(R Z4562 u112 112)⟩,⟨⟨(R u71 Z327 71),Z5807,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u1 Z1672 1),Z3372,(R Z4951 u127 127)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z6863,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z3733,Z5323⟩,⟨⟨(R u65 Z845 65),(R Z7590 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2334,(R Z4114 u124 124),Z5468⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5689 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1288,(R u57 Z2940 57),Z4599⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R Z5834 u127 127),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,Z1741,Z3430,(R Z4985 u96 96)⟩,⟨⟨(R u93 Z637 93),(R Z7020 u116 116),(R u93 Z637 93),(R u93 Z637 93)⟩,(R (R Z2053 u38 38) u56 56),Z3823,Z5359⟩,⟨⟨Z899,(R (R Z7713 u88 88) u104 104),Z899,Z899⟩,Z2427,Z4298,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5757,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1390,(R u57 Z3021 57),(R Z4655 u112 112)⟩,⟨⟨Z457,(R Z6726 u104 104),Z457,Z457⟩,Z1773,Z3550,Z5021⟩,⟨⟨Z705,Z7149,Z705,Z705⟩,(R u121 Z2126 121),Z3875,(R Z5395 u124 124)⟩,⟨⟨(R u84 Z947 84),(R Z7830 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u57 Z2518 57),Z4355,(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5781 u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R (R u93 Z1499 93) u125 125),(R (R Z3234 u61 61) u64 64),(R Z4704 u124 124)⟩,⟨⟨Z483,(R Z6813 u104 104),Z483,Z483⟩,Z1830,Z3620,Z5042⟩,⟨⟨(R u71 Z751 71),Z7304,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2210 u44 44),Z4058,(R Z5431 u96 96)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R u54 Z2579 54),(R (R Z4462 u96 96) u124 124),(R (R Z5632 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5675,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u57 Z1239 57),Z2680,Z4571⟩,⟨⟨(R u71 Z331 71),(R Z5813 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1694 65),Z3384,Z4957⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z6869 u104 104),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R u7 Z1981 7),Z3757,(R Z5344 u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z7613 u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2344 u110 110) u125 125),Z4253,Z5475⟩⟩,⟨⟨⟨Z87,Z5694,Z87,Z87⟩,(R (R Z1336 u94 94) u122 122),(R u57 Z2947 57),(R Z4614 u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z5841 u112 112) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u102 Z1749 102),Z3454,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨Z652,Z7068,Z652,Z652⟩,(R u57 Z2089 57),Z3837,Z5378⟩,⟨⟨(R u84 Z904 84),(R (R Z7746 u28 28) u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z2449 u112 112),(R Z4310 u127 127),(R (R Z5508 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5764,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R u84 Z1422 84),(R u57 Z3031 57),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R Z462 u12 12),(R Z6743 u104 104),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1794,Z3568,Z5025⟩,⟨⟨(R u7 Z716 7),Z7199,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3883,(R Z5399 u112 112)⟩,⟨(R u84 Z998 84),(R u121 Z2542 121),(R Z4430 u96 96),(R (R Z5616 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5788 u124 124) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1560,Z3321,(R Z4718 u127 127)⟩,⟨⟨Z493,(R Z6832 u88 88),Z493,Z493⟩,(R Z1844 u44 44),Z3661,(R Z5049 u124 124)⟩,⟨⟨Z772,(R Z7381 u116 116),Z772,Z772⟩,(R u108 Z2270 108),Z4063,(R Z5438 u96 96)⟩,⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R (R (R Z2608 u116 116) u118 118) u122 122),Z4474,(R Z5639 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5680 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 (R u93 Z1268 93) 121),(R u62 (R u54 Z2777 54) 62),(R Z4582 u124 124)⟩,⟨⟨(R u7 Z337 7),(R (R Z5821 u112 112) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1701 65),Z3413,Z4961⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z6881 u116 116),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,(R u7 Z1995 7),Z3762,(R Z5348 u96 96)⟩,⟨⟨Z873,(R Z7624 u104 104),Z873,Z873⟩,Z2402,Z4266,Z5482⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5701 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1355,(R u121 Z2957 121),Z4631⟩,⟨⟨(R u65 Z422 65),(R (R Z5848 u112 112) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1754,Z3471,Z4998⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7073,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u57 Z2099 57),Z3859,(R Z5383 u112 112)⟩,⟨⟨(R u86 Z908 86),(R (R Z7757 u28 28) u116 116),(R u86 Z908 86),(R u86 Z908 86)⟩,Z2463,Z4330,(R Z5592 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5769 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u93 Z1484 93),(R u121 Z3059 121),Z4678⟩,⟨⟨Z473,(R Z6762 u116 116),Z473,Z473⟩,Z1817,Z3579,Z5032⟩,⟨⟨(R u71 Z733 71),(R Z7254 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3911,Z5404⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R u121 Z2551 121),(R Z4439 u96 96),(R Z5620 u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5795 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u93 Z1590 93),Z3337,Z4940⟩,⟨⟨(R u76 Z522 76),(R (R Z6843 u28 28) u104 104),(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1893 u38 38),Z3707,(R Z5314 u96 96)⟩,⟨⟨(R u76 Z785 76),(R (R Z7451 u28 28) u116 116),(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R (R u108 Z2289 108) u112 112) u124 124),Z4091,Z5446⟩,⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),Z2623,Z4490,(R (R Z5645 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5666,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1167 71),(R u119 Z2652 119),(R Z4509 u127 127)⟩,⟨⟨(R u71 Z322 71),Z5803,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3353,Z4946⟩,⟨⟨(R u76 Z573 76),Z6856,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u102 Z1905 102),Z3716,(R Z5320 u112 112)⟩,⟨⟨(R u1 Z825 1),(R Z7472 u116 116),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2320 u46 46) u61 61),Z4106,Z5465⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5686 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1277 121),(R u120 (R u119 Z2858 119) 120),(R Z4594 u112 112)⟩,⟨⟨(R u7 Z343 7),(R Z5830 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1726,Z3425,(R Z4981 u96 96)⟩,⟨⟨(R u93 Z631 93),(R Z6980 u116 116),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u119 (R u71 Z2023 71) 119),Z3803,(R Z5356 u112 112)⟩,⟨⟨(R u84 Z894 84),(R (R Z7694 u28 28) u88 88),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2409,(R Z4286 u112 112),Z5494⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5754 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1374,Z3018,(R Z4650 u112 112)⟩,⟨⟨Z446,(R Z5864 u124 124),Z446,Z446⟩,Z1765,Z3521,Z5017⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7092,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u121 Z2121 121),Z3864,(R Z5390 u112 112)⟩,⟨⟨(R Z938 u20 20),Z7779,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2507,Z4345,(R Z5608 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5775,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4695⟩,⟨⟨(R u76 Z480 76),Z6790,(R u76 Z480 76),(R u76 Z480 76)⟩,Z1824,Z3616,(R Z5038 u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z7276 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2189,Z3955,(R Z5413 u124 124)⟩,⟨Z1023,(R u54 Z2572 54),(R Z4451 u96 96),(R Z5626 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5672,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1205 u20 20) u22 22) u56 56),Z2668,(R Z4564 u112 112)⟩,⟨⟨(R u71 Z328 71),(R Z5809 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u1 Z1675 1),Z3373,(R Z4953 u96 96)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z6864 u104 104),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z3735,(R Z5340 u96 96)⟩,⟨⟨(R u65 Z847 65),(R Z7594 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2336,(R Z4115 u124 124),Z5469⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5691 u112 112) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2941 57),Z4601⟩,⟨⟨Z387,(R (R Z5837 u124 124) u127 127),Z387,Z387⟩,(R u102 Z1743 102),Z3445,(R Z4986 u96 96)⟩,⟨⟨(R u93 Z641 93),(R (R Z7029 u104 104) u116 116),(R u93 Z641 93),(R u93 Z641 93)⟩,(R (R Z2054 u38 38) u56 56),Z3830,(R Z5361 u124 124)⟩,⟨⟨(R u86 (R u84 Z901 84) 86),(R Z7715 u88 88),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,Z2438,Z4300,(R Z5501 u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5761 u112 112),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,Z1391,(R u57 Z3022 57),(R Z4658 u112 112)⟩,⟨⟨Z458,(R Z6729 u116 116),Z458,Z458⟩,Z1779,Z3563,(R Z5022 u112 112)⟩,⟨⟨(R u7 Z707 7),(R Z7153 u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2128 121),Z3880,(R Z5396 u127 127)⟩,⟨(R u84 Z952 84),(R u121 Z2535 121),(R Z4362 u124 124),(R Z5612 u96 96)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z5782 u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,Z1553,Z3317,(R Z4707 u127 127)⟩,⟨⟨Z485,Z6815,Z485,Z485⟩,Z1831,Z3635,Z5043⟩,⟨⟨Z754,(R (R Z7360 u28 28) u116 116),Z754,Z754⟩,(R Z2212 u44 44),Z4059,(R Z5433 u96 96)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R Z2584 u58 58),(R (R Z4463 u96 96) u124 124),(R (R Z5633 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5676,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u57 Z1244 57),Z2719,Z4574⟩,⟨⟨(R u71 Z332 71),(R Z5817 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1695 65),Z3385,Z4958⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z6872 u116 116),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R u7 Z1984 7),Z3758,(R (R Z5345 u96 96) u112 112)⟩,⟨⟨(R u65 Z856 65),Z7615,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2345 u110 110) u125 125),Z4255,Z5476⟩⟩,⟨⟨⟨Z88,(R Z5696 u124 124),Z88,Z88⟩,(R (R Z1337 u94 94) u122 122),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4615 u124 124)⟩,⟨⟨(R u1 Z402 1),(R (R Z5842 u112 112) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u102 Z1750 102),Z3456,Z4993⟩,⟨⟨Z653,Z7069,Z653,Z653⟩,(R u57 Z2091 57),Z3840,(R Z5380 u124 124)⟩,⟨⟨(R u84 Z905 84),(R (R Z7749 u28 28) u104 104),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z2450 u112 112) u127 127),(R Z4311 u127 127),(R Z5588 u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5766 u124 124),Z194,Z194⟩,(R u76 Z1423 76),(R u57 Z3032 57),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u76 Z469 76),(R Z6746 u116 116),(R u76 Z469 76),(R u76 Z469 76)⟩,Z1813,Z3570,(R Z5028 u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z7200 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3885,(R (R Z5401 u112 112) u124 124)⟩,⟨(R u84 Z999 84),(R u121 Z2547 121),(R Z4431 u96 96),(R Z5617 u96 96)⟩⟩,⟨⟨⟨(R u102 (R u86 Z292 86) 102),Z5790,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,Z1562,Z3323,(R Z4719 u127 127)⟩,⟨⟨(R Z514 u12 12),(R (R Z6834 u88 88) u104 104),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u108 Z1846 108),Z3663,(R Z5050 u127 127)⟩,⟨⟨Z774,Z7408,Z774,Z774⟩,(R u108 (R u76 Z2272 76) 108),(R Z4071 u96 96),(R Z5439 u96 96)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R Z2611 u118 118) u122 122),Z4480,(R (R Z5641 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5681,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1270 121),(R u120 (R u119 Z2852 119) 120),(R Z4583 u124 124)⟩,⟨⟨(R u7 Z338 7),Z5823,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1703 65),Z3415,Z4962⟩,⟨⟨(R u76 Z593 76),Z6920,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u71 Z2016 71),Z3763,(R (R Z5350 u96 96) u124 124)⟩,⟨⟨Z884,(R Z7636 u88 88),Z884,Z884⟩,Z2404,Z4275,Z5484⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5703 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1358,(R u121 Z2961 121),Z4635⟩,⟨⟨(R u65 Z424 65),(R (R Z5849 u112 112) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u102 Z1755 102),Z3488,(R Z5000 u124 124)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z7074,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u121 Z2112 121),Z3860,Z5384⟩,⟨⟨(R u86 Z909 86),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u86 Z909 86),(R u86 Z909 86)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4331,(R Z5593 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5770 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u93 Z1485 93),(R u121 Z3060 121),(R Z4686 u124 124)⟩,⟨⟨Z476,Z6772,Z476,Z476⟩,Z1818,Z3610,(R Z5034 u124 124)⟩,⟨⟨(R u71 Z736 71),(R (R Z7255 u28 28) u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u108 Z2164 108),Z3935,(R Z5406 u124 124)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z2556,(R (R Z4442 u96 96) u112 112),(R Z5621 u96 96)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5796 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u93 Z1591 93),Z3339,Z4942⟩,⟨⟨(R u76 Z523 76),(R Z6845 u28 28),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u102 Z1898 102),Z3708,Z5315⟩,⟨⟨(R u76 Z795 76),Z7458,(R u76 Z795 76),(R u76 Z795 76)⟩,Z2295,(R Z4095 u112 112),Z5448⟩,⟨(R u7 Z1135 7),Z2629,Z4495,(R (R Z5648 u96 96) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17344 ok17344)
