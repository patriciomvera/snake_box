import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s25393 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351036682251) (lf 90117) (lf 90117)) (node (lf 12416589961) (lf 837768493180338228) (lf 12416589961) (lf 12416589961)) (node (lf 15369543813) (lf 7453277332776530870314) (lf 15369543813) (lf 15369543813)) (lf 62129856897103)) (node (node (lf 11611021453) (lf 1053968765970890854) (lf 11611021453) (lf 11611021453)) (node (lf 11745452199) (lf 9150611983537613340730) (lf 11745452199) (lf 11745452199)) (lf 15906414733) (lf 25233924214)) (node (node (lf 14429905043) (lf 819749693805658140) (lf 14429905043) (lf 14429905043)) (node (lf 1396180759832092722) (lf 828739306377019400) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 16577650887) (lf 3211553)) (node (node (lf 87046201075363972919820304) (lf 1035945568885194780) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405471) (lf 7453205263087864905748) (lf 106115691405471) (lf 106115691405471)) (lf 195719848296484) (lf 3342673))) (node (node (node (lf 1597579) (lf 1053936877918584843) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 1035926877187604532) (lf 129205167038635) (lf 129205167038635)) (node (lf 127008023044291) (lf 909834889216999492) (lf 127008023044291) (lf 127008023044291)) (lf 16040943791)) (node (node (lf 1302667) (lf 864785690750451736) (lf 1302667) (lf 1302667)) (node (lf 16174686383) (lf 1116998268757999680) (lf 16174686383) (lf 16174686383)) (lf 7449862223) (lf 140753999085790)) (node (node (lf 50031738740763) (lf 963869282075574300) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 891813890416492552) (lf 12416639157) (lf 12416639157)) (lf 122610245066955) (lf 3391789)) (node (node (lf 15235080355) (lf 1053967664244621340) (lf 15235080355) (lf 15235080355)) (node (lf 175926223028272) (lf 7453205266386399789082) (lf 175926223028272) (lf 175926223028272)) (lf 131407143526567) (lf 3441003))) (node (node (node (lf 13221568645) (lf 981886979388424203) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 8412679167994082541622) (lf 97318390292645) (lf 97318390292645)) (lf 14027399367) (lf 16174948529)) (node (node (lf 9731940489) (lf 1035930175722176536) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 1053959967663194198) (lf 3557187619) (lf 3557187619)) (lf 12396716465226540187664) (lf 3449251)) (node (node (lf 18143888187405) (lf 1053942375476805660) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559979) (lf 7010429357724455305228) (lf 105016045559979) (lf 105016045559979)) (lf 12913148743045081579550) (lf 3424567)) (node (node (lf 12148056197) (lf 8633895976193365557292) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545776) (lf 828752502127362080) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2040009) (lf 3375481))) (node (node (node (lf 109960827576452) (lf 1026940571136852058) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488437388) (lf 8412580091001303466042) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 99740291233317385788735498) (lf 2023543)) (node (node (lf 12013707411) (lf 119853210615832) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 8855473103149164445786) (lf 169328347856916) (lf 169328347856916)) (lf 14430134467) (lf 3211535)) (node (node (lf 1564831) (lf 1026926274868150300) (lf 1564831) (lf 1564831)) (node (lf 12953559213) (lf 8781388846397831544844) (lf 12953559213) (lf 12953559213)) (lf 15504023779) (lf 3522881)) (node (node (lf 15503646887) (lf 981879283209945132) (lf 15503646887) (lf 15503646887)) (node (lf 15235342531) (lf 8781559994178788212768) (lf 15235342531) (lf 15235342531)) (lf 1071986469458493610) (lf 9328918552)))) (node (node (node (node (lf 286727) (lf 128649974218763) (lf 286727) (lf 286727)) (node (lf 828759099600830600) (lf 8043645206227906461748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630151028807) (lf 7453376411968333201450) (lf 56630151028807) (lf 56630151028807)) (lf 13503521126143666798638)) (node (node (lf 253969) (lf 100059182235672) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 900825485033406528) (lf 16040452263) (lf 16040452263)) (lf 129755929673868) (lf 2039993)) (node (node (lf 14362787986) (lf 963864884028997660) (lf 14362787986) (lf 14362787986)) (node (lf 105015777091751) (lf 828747002958528520) (lf 105015777091751) (lf 105015777091751)) (lf 14967038151) (lf 3162407)) (node (node (lf 12886220958) (lf 119853210615836) (lf 12886220958) (lf 12886220958)) (node (lf 12953575599) (lf 828755799856988180) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 3277151))) (node (node (node (lf 873787397950750852) (lf 837768490630152203) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8633859947400709554314) (lf 8486529193584326639668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575462789314) (lf 936857586492899398) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1974385)) (node (node (lf 1695919) (lf 1053936877918584856) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 9150666030031676768320) (lf 16174686381) (lf 16174686381)) (lf 16040730831) (lf 135255903944894)) (node (node (lf 85232590957989897410068490) (lf 1035926877187244060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 7453340364479616499720) (lf 16711622839) (lf 16711622839)) (lf 122060489244826) (lf 3178801)) (node (node (lf 1351717) (lf 1117019159478976540) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 828755800259641370) (lf 106115691421881) (lf 106115691421881)) (lf 15504023753) (lf 3260783))) (node (node (node (lf 11074183301) (lf 1026922976333217803) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 8855419040162426601526) (lf 95119232770189) (lf 95119232770189)) (lf 13490512009) (lf 974899)) (node (node (lf 10805715081) (lf 981890277923356696) (lf 10805715081) (lf 10805715081)) (node (lf 12550840499) (lf 8855464093750886432854) (lf 12550840499) (lf 12550840499)) (lf 14027399313) (lf 3383707)) (node (node (lf 2214846491) (lf 900822184887795740) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 7674512144379207122956) (lf 105015911276699) (lf 105015911276699)) (lf 14967070879) (lf 3391803)) (node (node (lf 125906229502117) (lf 8486340038001930223660) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602263833815416992) (lf 828755800662294560) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1630363545429098570) (lf 3473785))) (node (node (node (lf 352267) (lf 1117012563684425818) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 981886979791339578) (lf 4228259887) (lf 4228259887)) (lf 14698504387) (lf 7986798679)) (node (node (lf 1728659) (lf 125351037239320) (lf 1728659) (lf 1728659)) (node (lf 103915996995733) (lf 1053967664244621408) (lf 103915996995733) (lf 103915996995733)) (lf 1728709) (lf 3326223)) (node (node (lf 35736342749209) (lf 1116998268757737500) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356244535) (lf 828759097855049740) (lf 35738356244535) (lf 35738356244535)) (lf 15772475619) (lf 3162439)) (node (node (lf 12416508069) (lf 9150566939844758159404) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 909828290805055524) (lf 1613893) (lf 1613893)) (lf 15906726117) (lf 100059182235659)))) (node (node (node (node (lf 548899) (lf 819749693805658123) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 900818887963639860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687948871) (lf 7453340386469849055280) (lf 56630687948871) (lf 56630687948871)) (lf 16175194347)) (node (node (lf 385031) (lf 117653515763736) (lf 385031) (lf 385031)) (node (lf 62126769446929) (lf 981890278326222912) (lf 62126769446929) (lf 62126769446929)) (lf 5436465223) (lf 17181802684)) (node (node (lf 153933775577108) (lf 1035922479140667420) (lf 153933775577108) (lf 153933775577108)) (node (lf 105015642841255) (lf 7674566185375712411656) (lf 105015642841255) (lf 105015642841255)) (lf 2040009) (lf 3309863)) (node (node (lf 2617548835) (lf 1080983764853276700) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 909828289731313684) (lf 12819325111) (lf 12819325111)) (lf 16040911075) (lf 3424613))) (node (node (node (lf 4630585349) (lf 1080962874132037643) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 8412553067204515938358) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 1071967774337515594) (lf 44535120453701) (lf 44535120453701)) (lf 202317723467824)) (node (node (lf 2214731789) (lf 864791188308672536) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 1035937872303882312) (lf 12953460881) (lf 12953460881)) (lf 14966972615) (lf 17249018049)) (node (node (lf 981871590588432522) (lf 837769590141796380) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711688377) (lf 8781559980984648679432) (lf 16711688377) (lf 16711688377)) (lf 794715) (lf 3309873)) (node (node (lf 10773132750418740527108) (lf 810742497369554988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197744825) (lf 891813891624452122) (lf 141300197744825) (lf 141300197744825)) (lf 1892553) (lf 3408241))) (node (node (node (lf 73735) (lf 981890281211904064) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 1053942375477149750) (lf 130304007577741) (lf 130304007577741)) (lf 1712329) (lf 1666396739890462770)) (node (node (lf 14027071633) (lf 1053947873035026456) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 1026940568519573594) (lf 12282388643) (lf 12282388643)) (lf 6107619411) (lf 3260681)) (node (node (lf 6375596059) (lf 1026922976333217820) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844221082) (lf 6272586616372495335436) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332689952801) (lf 3277119)) (node (node (lf 56628540203047) (lf 8486367059599694495788) (lf 56628540203047) (lf 56628540203047)) (node (lf 5570601027) (lf 882806692772347936) (lf 5570601027) (lf 5570601027)) (lf 13355938164155175485482) (lf 3219847))) (node (node (node (lf 1400971) (lf 126450683084811) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 9150566947541339553850) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 16712130743)) (node (node (lf 15944596496403) (lf 136347495694360) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996881045) (lf 1117021358502264928) (lf 103915996881045) (lf 103915996881045)) (lf 14094467220) (lf 3490073)) (node (node (lf 53328528777241) (lf 1026930672914726940) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356211743) (lf 7453367388276404027404) (lf 35738356211743) (lf 35738356211743)) (lf 15772442787) (lf 3342663)) (node (node (lf 1515687) (lf 1080958476085887020) (lf 1515687) (lf 1515687)) (node (lf 13490495683) (lf 7453250308979743342630) (lf 13490495683) (lf 13490495683)) (lf 1974509) (lf 109955994845195)))) (node (node (node (node (lf 1335429) (lf 94564442800135) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 8412697181293080428596) (lf 102816082665643) (lf 102816082665643)) (node (lf 98531217821735768226848774) (lf 8191264192615101841456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16175194319)) (node (node (lf 1187979) (lf 126450682527768) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 1026926274868412480) (lf 11879702701) (lf 11879702701)) (lf 6375989323) (lf 17248805055)) (node (node (lf 1269787) (lf 819754091852234780) (lf 1269787) (lf 1269787)) (node (lf 16577454263) (lf 828755799051681800) (lf 16577454263) (lf 16577454263)) (lf 6107521051) (lf 3244331)) (node (node (lf 12013838499) (lf 128649974775836) (lf 12013838499) (lf 12013838499)) (node (lf 12819292319) (lf 8191264177221939052564) (lf 12819292319) (lf 12819292319)) (lf 16040911047) (lf 3359079))) (node (node (node (lf 4630814725) (lf 1026920777309929483) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 864791190456238134) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477220814650114056) (lf 8191264200311683235902) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 132507191877809)) (node (node (lf 5435957257) (lf 1116992771199516696) (lf 5435957257) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 981902372954128470) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62128917192783) (lf 3195139)) (node (node (lf 2214830107) (lf 981884780365135900) (lf 2214830107) (lf 2214830107)) (node (lf 1414164371814629418) (lf 6124985642184786214924) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332690034775) (lf 3473717)) (node (node (lf 125905692565667) (lf 7379517379178834346028) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115288670369) (lf 7453376403172240179226) (lf 106115288670369) (lf 106115288670369)) (lf 2040037) (lf 3539313))) (node (node (node (lf 9740205138888510980100) (lf 109960491696200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486564) (lf 8634103147273783115830) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 1859795)) (node (node (lf 1812111379) (lf 981902372551442456) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 1117012562409160794) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1794259) (lf 3195149)) (node (node (lf 14966595743) (lf 900825483422728220) (lf 14966595743) (lf 14966595743)) (node (lf 12953559227) (lf 7453205258689818394636) (lf 12953559227) (lf 12953559227)) (lf 7181475939) (lf 3375425)) (node (node (lf 12282290339) (lf 8043681230626878980140) (lf 12282290339) (lf 12282290339)) (node (lf 14161584323) (lf 7453340377673756033056) (lf 14161584323) (lf 14161584323)) (lf 131407411765419) (lf 94567328481304))) (node (node (node (lf 9887580933094851559428) (lf 136348770959456) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702699) (lf 1080966172667281466) (lf 11879702699) (lf 11879702699)) (lf 14027415693) (lf 16577781975)) (node (node (lf 12147925139) (lf 1053968763756265496) (lf 12147925139) (lf 12147925139)) (node (lf 846776247694688404) (lf 8855491123045232099428) (lf 846776247694688404) (lf 846776247694688404)) (lf 1540295949585891398) (lf 3277083)) (node (node (lf 53328528744465) (lf 1117002666804314140) (lf 53328528744465) (lf 53328528744465)) (node (lf 11732417495893667069982) (lf 8781559983183671934988) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 195719848542276) (lf 3260747)) (node (node (lf 1450149) (lf 819754094670823476) (lf 1450149) (lf 1450149)) (node (lf 1646789) (lf 7453340380972290916390) (lf 1646789) (lf 1646789)) (lf 1941677) (lf 119856096296988))))) (node (node (node (node (node (lf 155653) (lf 125353654517788) (lf 155653) (lf 155653)) (node (lf 1515697) (lf 8412553066105004310580) (lf 1515697) (lf 1515697)) (node (lf 15369543813) (lf 909828291207708714) (lf 15369543813) (lf 15369543813)) (lf 61030076833871)) (node (node (lf 11610988677) (lf 1080992560946429963) (lf 11610988677) (lf 11610988677)) (node (lf 12819226795) (lf 8634112156672061128762) (lf 12819226795) (lf 12819226795)) (lf 129756332376260) (lf 25233924214)) (node (node (lf 14429905055) (lf 837764092583575580) (lf 14429905055) (lf 14429905055)) (node (lf 1396180759362289702) (lf 7453115184498247565320) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 1761479) (lf 3244321)) (node (node (lf 87046201075363972919787536) (lf 1053959967663112220) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575611) (lf 7453223277486374420500) (lf 12953575611) (lf 12953575611)) (lf 15369789637) (lf 3342675))) (node (node (node (lf 1335443) (lf 1080958476085461003) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 1053941275965521972) (lf 129205167055019) (lf 129205167055019)) (node (lf 127008023109831) (lf 936856486981271620) (lf 127008023109831) (lf 127008023109831)) (lf 16040911055)) (node (node (lf 1695883) (lf 981879282806915096) (lf 1695883) (lf 1695883)) (node (lf 132504104607919) (lf 8486529200181396406336) (lf 132504104607919) (lf 132504104607919)) (lf 14027448523) (lf 140753999085758)) (node (node (lf 85231410240267290920763402) (lf 981883680853491740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 909828288926007304) (lf 136901614297269) (lf 136901614297269)) (lf 122610245066907) (lf 3440941)) (node (node (lf 12013887651) (lf 1080989262411497500) (lf 12013887651) (lf 12013887651)) (node (lf 175926223028256) (lf 7453223280784909303834) (lf 175926223028256) (lf 175926223028256)) (lf 135805726941383) (lf 3457387))) (node (node (node (lf 10000375941) (lf 102261024309255) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 8486466144289054965814) (lf 103915728511147) (lf 103915728511147)) (lf 114912455614601) (lf 141303419117745)) (node (node (lf 10805715085) (lf 1053944574500093976) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 1080981565830070358) (lf 3557187603) (lf 3557187603)) (lf 14027448521) (lf 3482023)) (node (node (lf 2214830101) (lf 1080963973643681820) (lf 2214830101) (lf 2214830101)) (node (lf 105016045559963) (lf 7231790286609372577804) (lf 105016045559963) (lf 105016045559963)) (lf 122610245099727) (lf 3473719)) (node (node (lf 15369412773) (lf 9150404810258172526636) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595545760) (lf 7453223284083444187168) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1117024664420122824) (lf 3408249))) (node (node (node (lf 1138699) (lf 1035947770391609434) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8043681238323460374586) (lf 1433647) (lf 1433647)) (lf 13893198019) (lf 8121147495)) (node (node (lf 14161191059) (lf 1026940568519524376) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 9150639022727563657306) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14430134419) (lf 3244303)) (node (node (lf 1826975) (lf 1035933474257109020) (lf 1826975) (lf 1826975)) (node (lf 12685058221) (lf 7453232280287582666764) (lf 12685058221) (lf 12685058221)) (lf 15772459235) (lf 3547567)) (node (node (lf 127005875298467) (lf 8412697176895033917484) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 7453232293481722200100) (lf 14161633475) (lf 14161633475)) (lf 1062978719843958954) (lf 94560953008135)))) (node (node (node (node (lf 286731) (lf 131948911755275) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 864790090944610356) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 7674755355251759988778) (lf 56630687899719) (lf 56630687899719)) (lf 13503521126143398363182)) (node (node (lf 385041) (lf 102258473926680) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 963875879816708160) (lf 16040583343) (lf 16040583343)) (lf 129756332327052) (lf 2105581)) (node (node (lf 14362787998) (lf 981879282806915100) (lf 14362787998) (lf 14362787998)) (node (lf 12819308727) (lf 7453178234893030866952) (lf 12819308727) (lf 12819308727)) (lf 16577650887) (lf 3211559)) (node (node (lf 105563922088080) (lf 1026940568519524380) (lf 105563922088080) (lf 105563922088080)) (node (lf 12953575583) (lf 7453250299084138692628) (lf 12953575583) (lf 12953575583)) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 872488965) (lf 963869282075574283) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810634) (lf 8855473082258443518004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035945575865450695) (lf 999907981276201030) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 62129856716849)) (node (node (lf 927837191354318986) (lf 1116987273641295896) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 106114751766673) (lf 981894676372734024) (lf 106114751766673) (lf 106114751766673)) (lf 13893198023) (lf 2105593)) (node (node (lf 120409073901723) (lf 1053941275965161500) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 7453376393276635529224) (lf 12953526453) (lf 12953526453)) (lf 122060489179290) (lf 3211569)) (node (node (lf 55528894275619) (lf 1117021358502264860) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421857) (lf 7453250302382673575962) (lf 106115691421857) (lf 106115691421857)) (lf 1892581) (lf 3285391))) (node (node (node (lf 13221666949) (lf 1053944574500093963) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 9150566945342316298294) (lf 103915460059277) (lf 103915460059277)) (lf 114912455598217) (lf 811091)) (node (node (lf 11879456905) (lf 105559559241752) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 9150611998930776129622) (lf 12148170915) (lf 12148170915)) (lf 16174948497) (lf 3178761)) (node (node (lf 4228128799) (lf 963872580610506780) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 8191020978444014092300) (lf 105015911211163) (lf 105015911211163)) (lf 14967038159) (lf 3440955)) (node (node (lf 125905692565637) (lf 9150422824656682041388) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 7453250305681208459296) (lf 1597507) (lf 1597507)) (lf 1630363545429098538) (lf 3506553))) (node (node (node (lf 614411) (lf 125351037239303) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8412697184591615311930) (lf 7449485359) (lf 7449485359)) (lf 15772246211) (lf 7986798647)) (node (node (lf 12013756563) (lf 126450683084824) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1080989262411497568) (lf 99517816152213) (lf 99517816152213)) (lf 1728661) (lf 3195157)) (node (node (lf 53328528793625) (lf 963880277192015900) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356244527) (lf 7453277316283856453644) (lf 35738356244527) (lf 35738356244527)) (lf 15504007363) (lf 3227975)) (node (node (lf 1368229) (lf 1026915279752134700) (lf 1368229) (lf 1368229)) (node (lf 55530236715075) (lf 7453340379872779288612) (lf 55530236715075) (lf 55530236715075)) (lf 1941739) (lf 102258473926667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764092583575563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 963869282746941492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98530627489893313900199942) (lf 7453367408067613327408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507192090831)) (node (node (lf 647199) (lf 119852807454744) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 8412697187890150195264) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6376005711) (lf 17249001711)) (node (node (lf 153933305774088) (lf 1053936877918584860) (lf 153933305774088) (lf 153933305774088)) (node (lf 12819292339) (lf 7453223270889304653832) (lf 12819292339) (lf 12819292339)) (lf 16644751560) (lf 3326247)) (node (node (lf 2885984291) (lf 1117012562409111580) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 7453340371076686266388) (lf 12819325103) (lf 12819325103)) (lf 15504007367) (lf 3457381))) (node (node (node (lf 1409392645) (lf 837769590141796363) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 9150422830154240180278) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 999913478834339920) (lf 40136939708425) (lf 40136939708425)) (lf 16175194349)) (node (node (lf 3288473613) (lf 100062001020952) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 1053952271081799752) (lf 16174817457) (lf 16174817457)) (lf 16040714439) (lf 17248952513)) (node (node (lf 981886983952621706) (lf 864791188308672540) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1116998273120780468) (lf 5682263784414951669772) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 745501) (lf 3375413)) (node (node (lf 11611185315) (lf 8412526040109193527340) (lf 11611185315) (lf 11611185315)) (node (lf 106115691323553) (lf 909828290133966874) (lf 106115691323553) (lf 106115691323553)) (lf 16712081637) (lf 3441009))) (node (node (node (lf 319495) (lf 105559559241739) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1080963973644025910) (lf 103915460010125) (lf 103915460010125)) (lf 14027399305) (lf 2023651)) (node (node (lf 14027202705) (lf 1080969471201902616) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1035947767908532314) (lf 12282388627) (lf 12282388627)) (lf 5839151171) (lf 3293449)) (node (node (lf 6375858207) (lf 1035930175722176540) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 828747003226963980) (lf 855787295844155546) (lf 855787295844155546)) (lf 6510223393) (lf 3309887)) (node (node (lf 10846928735012479320070) (lf 8633941012189639344172) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033746499) (lf 891813892027105312) (lf 5033746499) (lf 5033746499)) (lf 131407546245291) (lf 3416479))) (node (node (node (lf 1663115) (lf 128649974775819) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1026922976333529146) (lf 4228243495) (lf 4228243495)) (lf 8634058124478159274122) (lf 2023655)) (node (node (lf 29138736029715) (lf 1035953265466703896) (lf 29138736029715) (lf 29138736029715)) (node (lf 846777897163571364) (lf 1117024657037197408) (lf 846777897163571364) (lf 846777897163571364)) (lf 1761367) (lf 3162395)) (node (node (lf 53328528777233) (lf 1035937872303685660) (lf 53328528777233) (lf 53328528777233)) (node (lf 34638576148527) (lf 7453376395475658784780) (lf 34638576148527) (lf 34638576148527)) (lf 8634112179769926238370) (lf 3457353)) (node (node (lf 1368201) (lf 1116987273641721900) (lf 1368201) (lf 1368201)) (node (lf 1614019) (lf 7453277330577507614758) (lf 1614019) (lf 1614019)) (lf 16175177901) (lf 109960491499548)))) (node (node (node (node (lf 1597573) (lf 94564442800139) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 8855419039062914973748) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217821735768159698950) (lf 8781560002974881234992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175194287)) (node (node (lf 1302673) (lf 128649974218776) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 1035933474257371200) (lf 106114751783085) (lf 106114751783085)) (lf 7449731147) (lf 16577847519)) (node (node (lf 32437673631771) (lf 837768490630152220) (lf 32437673631771) (lf 32437673631771)) (node (lf 16577388711) (lf 7453250292487068925960) (lf 16577388711) (lf 16577388711)) (lf 52232909840411) (lf 3260715)) (node (node (lf 15235063971) (lf 131948912312348) (lf 15235063971) (lf 15235063971)) (node (lf 7084410014100092207262) (lf 8781559987581718446100) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16040911015) (lf 3457383))) (node (node (node (lf 9463472261) (lf 1053942375476805643) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458404) (lf 8043681236124437119030) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490512069) (lf 8781560010671462629438) (lf 13490512069) (lf 13490512069)) (lf 16175177937)) (node (node (lf 3288604689) (lf 981886979388424216) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8855419057754612645974) (lf 1466419) (lf 1466419)) (lf 62128917192777) (lf 3227907)) (node (node (lf 15944730714125) (lf 100062001020956) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 6272559594774731063308) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332690034767) (lf 3506485)) (node (node (lf 12148121765) (lf 7896026213243641315372) (lf 12148121765) (lf 12148121765)) (node (lf 141300197695665) (lf 7674755346455666966554) (lf 141300197695665) (lf 141300197695665)) (lf 1876169) (lf 3359091))) (node (node (node (lf 9740205143286557491204) (lf 119853210615815) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707655931444491223180) (lf 9150611981338590085174) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12175256455500754599946) (lf 1859763)) (node (node (lf 5570256915) (lf 117654187327512) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 8486529214475047567450) (lf 1482805) (lf 1482805)) (lf 1728707) (lf 3244301)) (node (node (lf 1302683) (lf 963875879145439260) (lf 1302683) (lf 1302683)) (node (lf 12685107381) (lf 6272631652368769122316) (lf 12685107381) (lf 12685107381)) (lf 6778806339) (lf 3408193)) (node (node (lf 15503515811) (lf 900814489917128748) (lf 15503515811) (lf 15503515811)) (node (lf 15235326147) (lf 7453376406470775062560) (lf 15235326147) (lf 15235326147)) (lf 129207851638955) (lf 102263909990424))) (node (node (node (lf 9887652990688889487364) (lf 1035953267949748324) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 1116994970223116346) (lf 11879702695) (lf 11879702695)) (lf 13624713357) (lf 16577781943)) (node (node (lf 12147925125) (lf 1117021358502264856) (lf 12147925125) (lf 12147925125)) (node (lf 846777897163456660) (lf 9150639028225121796196) (lf 846777897163456660) (lf 846777897163456660)) (lf 1761491) (lf 3293467)) (node (node (lf 53330676293657) (lf 981902372551442460) (lf 53330676293657) (lf 53330676293657)) (node (lf 11732412989545260630046) (lf 828747003763834900) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 195719848542244) (lf 3342667)) (node (node (lf 12416491657) (lf 8412535051706494795828) (lf 12416491657) (lf 12416491657)) (node (lf 13490495621) (lf 7453376409769309945894) (lf 13490495621) (lf 13490495621)) (lf 1957999) (lf 6442680331))))) (node (node (node (node (node (lf 286725) (lf 126450682527755) (lf 286725) (lf 286725)) (node (lf 1450121) (lf 9150422829054728552500) (lf 1450121) (lf 1450121)) (node (lf 1630279) (lf 7453340383171314171946) (lf 1630279) (lf 1630279)) (lf 61030076833839)) (node (node (lf 774698310208405636) (lf 94560953008152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 9150666026733141884986) (lf 16040452267) (lf 16040452267)) (lf 114362766885004) (lf 25233924214)) (node (node (lf 12215107730) (lf 864785690750451740) (lf 12215107730) (lf 12215107730)) (node (lf 105015777091763) (lf 828743704423596040) (lf 105015777091763) (lf 105015777091763)) (lf 2023639) (lf 3277089)) (node (node (lf 105563922088080) (lf 1080981565829988380) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691372719) (lf 828753600833699860) (lf 106115691372719) (lf 106115691372719)) (lf 125909316706469) (lf 3359063))) (node (node (node (lf 1597587) (lf 1080958477897957420) (lf 1597587) (lf 1597587)) (node (lf 129205167022243) (lf 1080962874132398132) (lf 129205167022243) (lf 129205167022243)) (node (lf 963883583378350274) (lf 999906881764573252) (lf 963883583378350274) (lf 963883583378350274)) (lf 16040911023)) (node (node (lf 1433759) (lf 94564442800152) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 9150611986836148224064) (lf 12953460909) (lf 12953460909)) (lf 14027448519) (lf 140753998954686)) (node (node (lf 85232590831888008332066826) (lf 98962489376796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 936849886690279432) (lf 12953526455) (lf 12953526455)) (lf 122610245001371) (lf 3457325)) (node (node (lf 15235113123) (lf 1117018059967332380) (lf 15235113123) (lf 15235113123)) (node (lf 1441187619047604256) (lf 828753601236353050) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 135805726941351) (lf 3539307))) (node (node (node (lf 11074117765) (lf 102261024309259) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 981884780768084022) (lf 97318390292621) (lf 97318390292621)) (lf 1646791) (lf 9445818464107209818288)) (node (node (lf 11879456909) (lf 1116994970222805016) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1117010363385905238) (lf 3959873587) (lf 3959873587)) (lf 16174948559) (lf 3514795)) (node (node (lf 2214830093) (lf 1116992771199516700) (lf 2214830093) (lf 2214830093)) (node (lf 103916399583387) (lf 7305577262904345001996) (lf 103916399583387) (lf 103916399583387)) (lf 14967070935) (lf 3522871)) (node (node (lf 15369281669) (lf 8043618180232095678508) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595480224) (lf 828753601639006240) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1925227) (lf 3424633))) (node (node (node (lf 106507) (lf 1053962166686400523) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 900822186498523194) (lf 3288719403) (lf 3288719403)) (lf 14698537163) (lf 8121147479)) (node (node (lf 1269907) (lf 1035947767908483096) (lf 1269907) (lf 1269907)) (node (lf 169328347742228) (lf 9150666044325327929434) (lf 169328347742228) (lf 169328347742228)) (lf 14698569923) (lf 3260687)) (node (node (lf 14966841503) (lf 1053947873035026460) (lf 14966841503) (lf 14966841503)) (node (lf 864795044787683500) (lf 828755799320117260) (lf 864795044787683500) (lf 864795044787683500)) (lf 15369789635) (lf 3178821)) (node (node (lf 1035927981531652258) (lf 8486484153190006341676) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15235375299) (lf 7453250307880231714852) (lf 15235375299) (lf 15235375299)) (lf 1071985919098699946) (lf 94560953008139)))) (node (node (node (node (lf 548875) (lf 136347495137291) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 8412580087702768582708) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630151012419) (lf 8191264189316566958122) (lf 56630151012419) (lf 56630151012419)) (lf 13503516619794991923246)) (node (node (lf 647185) (lf 105557411463192) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 8412679173491640680512) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 2105533)) (node (node (lf 117659959279762) (lf 94564442800156) (lf 117659959279762) (lf 117659959279762)) (node (lf 12416639143) (lf 828750301493461000) (lf 12416639143) (lf 12416639143)) (lf 1761481) (lf 3227943)) (node (node (lf 12886220944) (lf 1035947767908483100) (lf 12886220944) (lf 12886220944)) (node (lf 105015911309487) (lf 828759098391920660) (lf 105015911309487) (lf 105015911309487)) (lf 13208400242012121219142) (lf 3375461))) (node (node (node (lf 1409359877) (lf 98965375418420) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 9150639001836842729524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035945575865442498) (lf 936859785516154954) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 202317723713616)) (node (node (lf 1187857) (lf 864790088797028376) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 9150566955237920948296) (lf 132504104607917) (lf 132504104607917)) (lf 14966972619) (lf 2105585)) (node (node (lf 120409073868947) (lf 1080962874132037660) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184565) (lf 7674755336560062316552) (lf 136902151184565) (lf 136902151184565)) (lf 120410617757850) (lf 3244337)) (node (node (lf 55528894341157) (lf 1117024657037197340) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691389105) (lf 7453277323980437848090) (lf 106115691389105) (lf 106115691389105)) (lf 1974503) (lf 3309935))) (node (node (node (lf 13221798021) (lf 1053944576715079738) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1026920777310273590) (lf 97318390243469) (lf 97318390243469)) (lf 1646789) (lf 811059)) (node (node (lf 14026940553) (lf 1026926274868150296) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 8634112172065223917654) (lf 12148170899) (lf 12148170899)) (lf 1080978823360086160) (lf 3211529)) (node (node (lf 6375612447) (lf 981886979388424220) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 8781316788803793485836) (lf 102816351084699) (lf 102816351084699)) (lf 14967038111) (lf 3473723)) (node (node (lf 8412526040113556504708) (lf 864785692898099244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 828759099197227040) (lf 4765294659) (lf 4765294659)) (lf 1630363545428901930) (lf 3539321))) (node (node (node (lf 1155211) (lf 125351037239307) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 8634058113476532584506) (lf 3154468903) (lf 3154468903)) (lf 15772377291) (lf 7986667575)) (node (node (lf 14161240211) (lf 128649974775832) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1117018059967332448) (lf 103916265447573) (lf 103916265447573)) (lf 14161584277) (lf 3408153)) (node (node (lf 18143888220177) (lf 981894675969933340) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356244511) (lf 909828289194442764) (lf 35738356244511) (lf 35738356244511)) (lf 15504007331) (lf 3260743)) (node (node (lf 12416589991) (lf 1035922479141093420) (lf 12416589991) (lf 12416589991)) (node (lf 1459205866317692932) (lf 7453367401470543560740) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 15906726061) (lf 105557411463179)))) (node (node (node (node (lf 1138821) (lf 963864884028997643) (lf 1138821) (lf 1138821)) (node (lf 90068884532267570048622602) (lf 8486466143189543338036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98531217785703672605851654) (lf 7453376415266868084784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192090799)) (node (node (lf 647215) (lf 6442680344) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 8634058116775067467840) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7449747535) (lf 17248936159)) (node (node (lf 153933775577096) (lf 1080958476085461020) (lf 153933775577096) (lf 153933775577096)) (node (lf 12282388647) (lf 828753600028393480) (lf 12282388647) (lf 12282388647)) (lf 1794139) (lf 3162411)) (node (node (lf 2886000675) (lf 125351037239324) (lf 2886000675) (lf 2886000675)) (node (lf 12819325087) (lf 7453376399873705295892) (lf 12819325087) (lf 12819325087)) (lf 15504007335) (lf 3506533))) (node (node (node (lf 2483134469) (lf 981884783653765174) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 7379562420672666271798) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453641) (lf 7453367415764194721854) (lf 44535120453641) (lf 44535120453641)) (lf 17248952559)) (node (node (lf 2214731785) (lf 1026920777309929496) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 1080973869248675912) (lf 16174686353) (lf 16174686353)) (lf 16040845519) (lf 3162371)) (node (node (lf 18143888236565) (lf 900819985864507420) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 5903624713299868942348) (lf 1531963) (lf 1531963)) (lf 794653) (lf 3391797)) (node (node (lf 12148056227) (lf 8486313016404165951532) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744801) (lf 936849887898239002) (lf 141300197744801) (lf 141300197744801)) (lf 16175112393) (lf 3457393))) (node (node (node (lf 581639) (lf 1035933474257108999) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1116992771199860790) (lf 130303739076749) (lf 130303739076749)) (lf 14027399305) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 1116998268757737496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 1053962166686449754) (lf 12550824099) (lf 12550824099)) (lf 12470404365078690807826) (lf 3326217)) (node (node (lf 1319071) (lf 1053944574500093980) (lf 1319071) (lf 1319071)) (node (lf 846779546229620890) (lf 7453178237092054122508) (lf 846779546229620890) (lf 846779546229620890)) (lf 1859683) (lf 3326271)) (node (node (lf 10847144907794593103878) (lf 8855301941074556616748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13356277955) (lf 909828290536620064) (lf 13356277955) (lf 13356277955)) (lf 131407411962059) (lf 3383707))) (node (node (node (lf 1155085) (lf 131948912312331) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1035930175722487866) (lf 7449468967) (lf 7449468967)) (lf 14027415749) (lf 2023639)) (node (node (lf 29139004497941) (lf 1053967664244621336) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163571348) (lf 8634112179761805312100) (lf 846777897163571348) (lf 846777897163571348)) (lf 12618104422856248672326) (lf 3195163)) (node (node (lf 53330676293661) (lf 1053952271081603100) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 7674755338759085572108) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1876069) (lf 3195211)) (node (node (lf 12416589989) (lf 8486529189186280128556) (lf 12416589989) (lf 12416589989)) (node (lf 15369543875) (lf 909828290939273254) (lf 15369543875) (lf 15369543875)) (lf 1941733) (lf 117653515763723)))) (node (node (node (node (lf 1204363) (lf 94567328907308) (lf 1204363) (lf 1204363)) (node (lf 102815948431523) (lf 9150566944242804670516) (lf 102815948431523) (lf 102815948431523)) (node (lf 113812943986883) (lf 909831590682116158) (lf 113812943986883) (lf 113812943986883)) (lf 16040943847)) (node (node (lf 1433745) (lf 131948911755288) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 1053947873035288640) (lf 132503030849709) (lf 132503030849709)) (lf 6375989319) (lf 16577847487)) (node (node (lf 50031738724379) (lf 864790088797028380) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 7453277314084833198088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 50033349713947) (lf 3309867)) (node (node (lf 11476983971) (lf 136347495694364) (lf 11476983971) (lf 11476983971)) (node (lf 1581121) (lf 828750302701420570) (lf 1581121) (lf 1581121)) (lf 16577781959) (lf 3359083))) (node (node (node (lf 10000343173) (lf 1080963973643681803) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510458380) (lf 900819987475267638) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 13490512069) (lf 132507057660081)) (node (node (lf 5436088337) (lf 102261024309272) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1026938369496318038) (lf 3691421747) (lf 3691421747)) (lf 62127843385361) (lf 3318163)) (node (node (lf 1946378261) (lf 1026920777309929500) (lf 1946378261) (lf 1946378261)) (node (lf 1414162721943142426) (lf 6493920523659648335884) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 12913153249393756454942) (lf 3522869)) (node (node (lf 11611185285) (lf 8043600165833586163756) (lf 11611185285) (lf 11611185285)) (node (lf 141300197630113) (lf 8191264180520473935898) (lf 141300197630113) (lf 141300197630113)) (lf 2040049) (lf 3391859))) (node (node (node (lf 9740205143287027277830) (lf 119856096346202) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709976289488486540) (lf 9150666024534118629430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12175328513094792527882) (lf 1728691)) (node (node (lf 1220755) (lf 1035945568885194776) (lf 1220755) (lf 1220755)) (node (lf 29140480991253) (lf 8855464095949909688410) (lf 29140480991253) (lf 29140480991253)) (lf 1728659) (lf 3293453)) (node (node (lf 12819095707) (lf 981890277923356700) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 7010501415318493364236) (lf 12685107373) (lf 12685107373)) (lf 7181492323) (lf 3440961)) (node (node (lf 12282355879) (lf 963864884700430380) (lf 12282355879) (lf 12282355879)) (node (lf 13624729795) (lf 7674755349754201849888) (lf 13624729795) (lf 13624729795)) (lf 1071986469458690250) (lf 6442647559))) (node (node (node (lf 9887652997286160605194) (lf 1053967664244621323) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819243183) (lf 8486529196882861523002) (lf 12819243183) (lf 12819243183)) (lf 14027366541) (lf 16577650871)) (node (node (lf 98966046916740) (lf 1117024657037197336) (lf 98966046916740) (lf 98966046916740)) (node (lf 1499191) (lf 9150666053121420951658) (lf 1499191) (lf 1499191)) (lf 14967038151) (lf 3326235)) (node (node (lf 87045020344130017658339344) (lf 117654187327516) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691405495) (lf 7453178241490100633620) (lf 106115691405495) (lf 106115691405495)) (lf 1603336999258325028) (lf 3178833)) (node (node (lf 1515685) (lf 9150404814656219037748) (lf 1515685) (lf 1515685)) (node (lf 1876165) (lf 7674755353052736733222) (lf 1876165) (lf 1876165)) (lf 62129856929895) (lf 9328918556))))) (node (node (node (node (node (lf 548869) (lf 126453166161948) (lf 548869) (lf 548869)) (node (lf 1515657) (lf 7379562419573154644020) (lf 1515657) (lf 1515657)) (node (lf 56629748359235) (lf 7453367404769078444074) (lf 56629748359235) (lf 56629748359235)) (lf 110620845065368920025317422)) (node (node (lf 139275) (lf 98959536390168) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 8043681241621995257920) (lf 12819226791) (lf 12819226791)) (lf 129756332376204) (lf 3080313)) (node (node (lf 14362591378) (lf 900814488306286620) (lf 14362591378) (lf 14362591378)) (node (lf 12416639155) (lf 7453151213295266594824) (lf 12416639155) (lf 12416639155)) (lf 122609976631495) (lf 3227941)) (node (node (lf 10805821584) (lf 1117010363385823260) (lf 10805821584) (lf 10805821584)) (node (lf 12953575607) (lf 7453232284685629177876) (lf 12953575607) (lf 12953575607)) (lf 1062975421309026468) (lf 3391835))) (node (node (node (lf 1597603) (lf 819754091852234763) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 1116991671688233012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035941177416278210) (lf 909835988728627270) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 8855513644349823500462)) (node (node (lf 1695903) (lf 1026915279751708696) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 8634112159970596012096) (lf 11879686289) (lf 11879686289)) (lf 14966989007) (lf 140753462083774)) (node (node (lf 85232590957989897477251082) (lf 1026919677798285340) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136902151184567) (lf 999900281473581064) (lf 136902151184567) (lf 136902151184567)) (lf 122060489244874) (lf 3522861)) (node (node (lf 8338730055520019054755) (lf 1053968763756265500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926222913568) (lf 7453232287984164061210) (lf 175926222913568) (lf 175926222913568)) (lf 9076870067985174806694) (lf 3162479))) (node (node (node (lf 13221601413) (lf 102263910301754) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 8412697182392592056374) (lf 103915460059301) (lf 103915460059301)) (lf 13490512009) (lf 974947)) (node (node (lf 14026940557) (lf 963875879145439256) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 8486529212276024311894) (lf 12282405043) (lf 12282405043)) (lf 16174948553) (lf 3547567)) (node (node (lf 1302559) (lf 864793387331960860) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 7453151215494289850380) (lf 105015911276715) (lf 105015911276715)) (lf 14967070927) (lf 3359035)) (node (node (lf 99517413499013) (lf 837764095133827116) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933327044768) (lf 7453232291282698944544) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 61030076604459) (lf 3449251))) (node (node (node (lf 221195) (lf 1080983766665396314) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 963872581281824826) (lf 3288719399) (lf 3288719399)) (lf 15772278987) (lf 8121147447)) (node (node (lf 1466515) (lf 1080983764853276696) (lf 1466515) (lf 1466515)) (node (lf 101716973740181) (lf 1035953265466703968) (lf 101716973740181) (lf 101716973740181)) (lf 14698569875) (lf 3293455)) (node (node (lf 18144022470681) (lf 1080969471201902620) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 7453250294686092181516) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 3227973)) (node (node (lf 11879637157) (lf 8855419034664868462636) (lf 11879637157) (lf 11879637157)) (node (lf 8338874188302428700867) (lf 7453277329477995986980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177963) (lf 98959536390155)))) (node (node (node (node (lf 286739) (lf 810742494416699403) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 8855301945472603127860) (lf 58827831861283) (lf 58827831861283)) (node (lf 56630687883331) (lf 909828291610361904) (lf 56630687883331) (lf 56630687883331)) (lf 132507192090855)) (node (node (lf 385035) (lf 109955994845208) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 8486466149786613104704) (lf 62126769446957) (lf 62126769446957)) (lf 5436465227) (lf 1941693)) (node (node (lf 18143619751945) (lf 1026915279751708700) (lf 18143619751945) (lf 18143619751945)) (node (lf 16577405111) (lf 7453205256490795139080) (lf 16577405111) (lf 16577405111)) (lf 2040023) (lf 3260711)) (node (node (lf 1335331) (lf 1053962166686400540) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 7453277320681902964756) (lf 105015911309471) (lf 105015911309471)) (lf 13208400242012121219110) (lf 3391845))) (node (node (node (lf 2483101701) (lf 1026919677798285323) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 837769592691966006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646665) (lf 999910180299456586) (lf 1646665) (lf 1646665)) (lf 202317723713584)) (node (node (lf 1140957193) (lf 98962489376792) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 1026930672914923592) (lf 132503030833297) (lf 132503030833297)) (lf 16040714443) (lf 2105537)) (node (node (lf 837756402512576650) (lf 1116991671687872540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16711622837) (lf 8191264170624869285896) (lf 16711622837) (lf 16711622837)) (lf 999919527894007962) (lf 3260721)) (node (node (lf 55528894275589) (lf 7379508371979579588652) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691389089) (lf 882806692369694746) (lf 106115691389089) (lf 106115691389089)) (lf 2040039) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 1080966172666970123) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511117) (lf 1035927976699232310) (lf 103915728511117) (lf 103915728511117)) (lf 13490495625) (lf 679987)) (node (node (lf 11879587985) (lf 1035933474257109016) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 9150666042126304673878) (lf 12550856883) (lf 12550856883)) (lf 1728595) (lf 3227913)) (node (node (lf 4228112411) (lf 102261024309276) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844221098) (lf 6051225687487578062860) (lf 855787295844221098) (lf 855787295844221098)) (lf 1004422578034032798) (lf 3211583)) (node (node (lf 1368103) (lf 8412580083304722071596) (lf 1368103) (lf 1368103)) (node (lf 5033730115) (lf 7453277327278972731424) (lf 5033730115) (lf 5033730115)) (lf 1630361895557480490) (lf 3187075))) (node (node (node (lf 1269899) (lf 125353654517856) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 8855419042361449857082) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 2040055)) (node (node (lf 1220629) (lf 131948912312344) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1117019159478976608) (lf 101716973625493) (lf 101716973625493)) (lf 1613973) (lf 3424537)) (node (node (lf 35736342732825) (lf 109957605818396) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356211759) (lf 7453340366678639755276) (lf 35738356211759) (lf 35738356211759)) (lf 15772442819) (lf 3293511)) (node (node (lf 1450151) (lf 1053936877919010860) (lf 1450151) (lf 1450151)) (node (lf 13490495683) (lf 7453376408669798318116) (lf 13490495683) (lf 13490495683)) (lf 16175177957) (lf 109955994845191)))) (node (node (node (node (lf 1204357) (lf 981879282806915083) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 981883681256456244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821732469624815622) (lf 7674755358550294872112) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194343)) (node (node (lf 81605370723245044590002182) (lf 125351036682264) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 9150566950839874437184) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 5302214727) (lf 17248936127)) (node (node (lf 1261025489527668744) (lf 1116987273641295900) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819292327) (lf 7453232278088559411208) (lf 12819292327) (lf 12819292327)) (lf 6107586587) (lf 3195179)) (node (node (lf 11476967587) (lf 126450683084828) (lf 11476967587) (lf 11476967587)) (node (lf 12819292335) (lf 7674755343157132083220) (lf 12819292335) (lf 12819292335)) (lf 16577847527) (lf 3539301))) (node (node (node (lf 2483200005) (lf 100064887046198) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 8043645207327418089526) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 7453376422963449479230) (lf 44535120437257) (lf 44535120437257)) (lf 16175194321)) (node (node (lf 3288473609) (lf 1080963973643681816) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 1117002666804510792) (lf 132504104607889) (lf 132504104607889)) (lf 1712209) (lf 3187075)) (node (node (lf 18143888236557) (lf 963870381587218460) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 6051198665889813790732) (lf 34638576050203) (lf 34638576050203)) (lf 1826911) (lf 3424565)) (node (node (lf 15369281699) (lf 9150395803058917769260) (lf 15369281699) (lf 15369281699)) (node (lf 106115557105825) (lf 7453340374375221149722) (lf 106115557105825) (lf 106115557105825)) (lf 1974501) (lf 3482023))) (node (node (node (lf 9739988966106397196292) (lf 1116998268757737479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6936768500368374268044) (lf 8486529194683838267446) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1646729) (lf 2023603)) (node (node (lf 1204243) (lf 109957605818392) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1080983764853325914) (lf 12550824083) (lf 12550824083)) (lf 1761491) (lf 3178765)) (node (node (lf 12819112095) (lf 1116994970222805020) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 828750301761896460) (lf 855786745484361882) (lf 855786745484361882)) (lf 6913040483) (lf 3350935)) (node (node (lf 10847144912193109417990) (lf 9150449846254446313516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624713411) (lf 936849888300892192) (lf 13624713411) (lf 13624713411)) (lf 131407411962027) (lf 1879244811))) (node (node (node (lf 80999653353768227677749252) (lf 136347495694347) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 1053944574500405306) (lf 7449600047) (lf 7449600047)) (lf 15906513099) (lf 2023607)) (node (node (lf 10182728842672787832836) (lf 1117018059967332376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 828761849185206420) (lf 8855473108646722584676) (lf 828761849185206420) (lf 828761849185206420)) (lf 1540295950055694418) (lf 3244315)) (node (node (lf 35736342700049) (lf 1080973869248479260) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732417495893935505438) (lf 8191264172823892541452) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 55531981545509) (lf 3244363)) (node (node (lf 11879620745) (lf 7896026217641687826484) (lf 11879620745) (lf 11879620745)) (node (lf 15369543875) (lf 999900283486847014) (lf 15369543875) (lf 15369543875)) (lf 15906676909) (lf 119852807454731)))) (node (node (node (node (lf 1335435) (lf 1026915279751708683) (lf 1335435) (lf 1335435)) (node (lf 129204227498147) (lf 1026919677798645812) (lf 129204227498147) (lf 129204227498147)) (node (lf 127007486189767) (lf 891820490707484740) (lf 127007486189767) (lf 127007486189767)) (lf 16040943823)) (node (node (lf 1695889) (lf 136347495137304) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 1080969471202164800) (lf 12953460911) (lf 12953460911)) (lf 7449731143) (lf 16040845503)) (node (node (lf 32437673615379) (lf 900818886352863260) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115288719541) (lf 882806691161735176) (lf 106115288719541) (lf 106115288719541)) (lf 12765570287405265141786) (lf 3375405)) (node (node (lf 12013854883) (lf 1035953265466703900) (lf 12013854883) (lf 12013854883)) (node (lf 35738356162593) (lf 7305631313796454940698) (lf 35738356162593) (lf 35738356162593)) (lf 131407143526599) (lf 3391851))) (node (node (node (lf 11074084997) (lf 963872580610506763) (lf 11074084997) (lf 11074084997)) (node (lf 1351104630041640972) (lf 963870382258569270) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14027399367) (lf 17248952529)) (node (node (lf 5436219409) (lf 1026922976333217816) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1035945568885276758) (lf 3959857203) (lf 3959857203)) (lf 12396644407632502259728) (lf 3326211)) (node (node (lf 1946378253) (lf 1035927976698888220) (lf 1946378253) (lf 1946378253)) (node (lf 11584834533905444192282) (lf 828743704692031500) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12913153249393488019486) (lf 3359031)) (node (node (lf 15369347237) (lf 819749696624312364) (lf 15369347237) (lf 15369347237)) (node (lf 7121298999747529801888) (lf 8781559990880253329434) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1974473) (lf 3252619))) (node (node (node (lf 13490069641) (lf 1026940568519524363) (lf 13490069641) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 864793389479493690) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12175328519692063694858) (lf 135255098540210)) (node (node (lf 10403094675) (lf 1053959967663112216) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 9150612001129799385178) (lf 169328347856932) (lf 169328347856932)) (lf 14698602707) (lf 3162383)) (node (node (lf 14966579355) (lf 105559559241756) (lf 14966579355) (lf 14966579355)) (node (lf 12953559221) (lf 7453223273088327909388) (lf 12953559221) (lf 12953559221)) (lf 7181459523) (lf 3473729)) (node (node (lf 15503581351) (lf 9150548925446248644652) (lf 15503581351) (lf 15503581351)) (node (lf 14161600707) (lf 8191264183819008819232) (lf 14161600707) (lf 14161600707)) (lf 1071986469458690218) (lf 6442647563))) (node (node (node (lf 9731940485) (lf 1080989262411497483) (lf 9731940485) (lf 9731940485)) (node (lf 16040468655) (lf 8855464078357723643962) (lf 16040468655) (lf 16040468655)) (lf 15906513037) (lf 2039929)) (node (node (lf 12282224787) (lf 810742494416699420) (lf 12282224787) (lf 12282224787)) (node (lf 11437512784544503578662) (lf 5460866824533992112136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1827031) (lf 3178785)) (node (node (lf 87046200935750735069642768) (lf 1026938369496236060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691405487) (lf 828750302298767380) (lf 106115691405487) (lf 106115691405487)) (lf 1603336999258325028) (lf 3244369)) (node (node (lf 1351817) (lf 8043618184630142189620) (lf 1351817) (lf 1351817)) (node (lf 1613957) (lf 8191264187117543702566) (lf 1613957) (lf 1613957)) (lf 62129856929871) (lf 125351036682247))))))
set_option maxRecDepth 524288 in
private def p25393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a419b82170e3a1e2c36e8d4b000601da6c0c2691b01360e5ac813b1702037407e82db05de2f0c01a81b08d7b35a40ca806904d20cdc10b80c10d7a08c410387170fa21cac1348bd51b0302ec1cf82929aff08d41198b5e9ad3081c5d94d4b80d2053c19b8d6902451c065f88ba718ba2f1c1cf80bb066e09a46bf8bf48deb01a438287010f561f4438d86f51a9535fe03481fb17c6064c1198747042d336e66d87169a4b349410a4d7d846607ec5f54d7b97d607ec60e4d79840e30726bbcbe503f6300a6bac207180535ce2fc84829ab3014c0fd8d5917c934e65d181fb176531a601d8ba71a7202fc05d8bfd18d22f1a69ccbf1066e030413486bd1ae208c438b87d10e560a4c1ce839f03122f1a671c53102fd0176029805d085a1b2c2c487cf19c530d60138c8f0399017602b805d006210bc69c8c3499db01b4118823319da2faa6b8c06900da085c10a8193046233b45f14d6f873e0dda6b6c39d030935ae38b87d10e9e0dea6b4c6f9042d359e1ae83529acb1a343524d278c221d4e35686a68df3349c37c43c78f161d4a1dfc3c70d1a0efa3bdc7570ef5358e26384828de71f3c379471184ce02cc65f82350e2135860aa80aa998f331c10b4c5780e2315a225c0410895075602981d48dcb1b9404b4d5f81a612940554d5d81a6356e25380aa9ab306440e9429f853e02aa150c2a10155355e3b486ca9aab1ee43b18761074d1dae1e980970ed61b826a9c06d00e6121a69fc3d31a7d336666c80969aa309b465f4d4f81a63536038827901551dd602880970dbe1f3c3658059000a330a157c2af01551dae3e8877508b51b8e04b86df0dc61f3c3df86cb0ed63534209447380e611ca260c62b0981353600380589a97085c00781229a9308d403dc02b00f5351e68287189a87123c02883d31a8535160288d43886a105265dccbb012d1ba637480969a83025c36f87cf0d96016269fc5c708c134f636f80969a4310d425f4cc3998607523dec7d30f7a1942388c0771a421c42635c04918d534d60288d349a7734143964d3987aa109269bc05100b934d601780569a670e7c14b4cd999b2075a3a8c7ab0ea134c63c5871c9a5f058c27f81068ecf1efc3b34d2d81ba343a3b8c7570ee134ae3708096999b0cdc04b8ccd024534a637f83a69a0f341c0be46db9a0a1b6a108c06904211d263e987489a4f1eac38d4d2580ee348e38e8d218f161b7268fc06d018a093467646ff8f8a1d720c0c6ff03011e1e3e987868f8b1f1c3e246e78dce025a63fc2bf05c11d1e38a8c7f05251b261d086c90e8d079e0f3831c9a3b32c416f4d1b857e0b7a68cc3c91a2f030c66a4d158e8e1f543e086829a2712a40554d1181821af23dac09b01421ed2687c16106160412686c3af01920612680c2bf1a01331e04b8cc70e2d342e3e787149a131efc3864d078e0634163df86ce99e3014c6784d038e520a5a680c2df0e660cea67fc7d50e8d33f6068818a99f70f5c2454cf985be33de658868299eb1c5c66d829499e700f42ce4cf1805a015a36cc7d10db132f665e829499df031c676c045010933ae0348053032a337c109870b19d31f4438b4cd999b21c3266bc05319bd1c2604b80790dbe1f3c36b46bd80da00ec04246b78e121c4435b86bd0d961dbc66b4ce78dc6025a66bccd700b133963df876a99c71c2466f4ce18e221e2c3b74cdf832a075266ec07705261b6466dc7d10e5533663df86e28e631af43984cd7800e105266ac06d0f69334e3d586f899a31f3c3844ccf8fa21bd23b4c7cf0ed1333637a8cc78fa21b8265dccc70dcd1bfe04b8cbb0dfd04ce0378132999703740824cc98fa21baa660c071198131b60398c6c998f074c662c6bd0e211e7e3e9879e99871c4404b86bd0dcd3306141822a997f06540e94cbd812e1ca465dc7cf0dbd1ed602180848d871b0c3da4cb9896e120a3a2c6ad0c2e1a8a363c6c70e891cce3998746833f067c0d0865e996f198c3404c9f993e1d1a65ac2bf19671a141708cb18f861cd63e987348d831f14360875d074132be14683a0995b0b1c17a4cab81de0b82654cc7100511b263648758994f05ec1d14ca58eb21cfe3ea873e8e671f543994ca3857a0b82650c4cb0c891bc633786a28d8b1b143784c9f8faa1f023c2c7d50f0932761a8835305aa08a264dcc990cbd1cde3e3873685470adc15180aa8c6718cc3484c99804600942b94c97834a0a1411444f78cda13da64ac283044d324e1488177074d32461408228991f17d41fe84828ecb0fb400987650f9e1ad2646c5eb191711b42414c8986a20d540388197050608a2643c197048e089a642c38306a1320e1958c8186be0bca63fc7cf0e5131f61ae835498f712c40b185090a9d31e63578c7786c21a4263ac09f014e061a2cec0c900c1164e2c9859d0cbd31ce1ad82c905e531c60cc819b0cbd31be255842498db12b42394c6b85de03f2634c0d118cf114c0304c658192318e0aa818498c312d40554c5f82b2153a62ec0c902aa061a227c0c9031b113c0304189831a026c0c44c5b894e133262cc3d5084d112e066844b00c1315e142822a98ab06741134c538d0615ec628c7c30f1f1f4c3c74c4f8bf21a42626c6650d09312e07681309893199c3424c4789b613740144c458d0a192416f4c43851e18c2620c2c506d20ce261fc19d0502079261ec28f0475) (q (ReplayFast.packedGroup 6 0x15435b47af84de352a3d6c2691a651eae0358d3e8f4f12446a2407b80ca01ea3d1c26d19d50166028805880af014402b405b80a2016a091c0670245074e02981d2842701a4109412580ce0492094c0670251105e02a8416882b015420a407780ca01da22ec06b08b9104e02a84128837015420d441980aa1062093c067024d075e02981d688b701ac22d445f80d6117a03cc06500f101f6032807c842f01a410b446180d6118210ac06904291d063e387408ddf1f1c37747918f8e1e42390c7d30e411aee3df86ba8e0f1efc383479d8f9e34f235ac7cf0d691d8e3e787a68ec31d8c3b0473d8ec61cf2393c7630e4d1e6e3db87a28f331edc3cd47738f6e1dca3c9c7b70f2519463ea86508f171f543ce47578faa1e6226ac75709a91e263ab87ae8f031d5c3c047838f161eb2382c7ab0f111afe3d587048d731f4435c46518f76194226ac78309a9004e35f80128d771aec00946b98d72004a35ac6b50025305605a80511829321e19b814f04de0dd2637c051029202dc087802d026a305262ec0531aa11cb60a4872c98ab055c6864c4b80e2325a5bbc07119211d1e0388c948e5701c4643422f80e208ba113c071044d08a60388228845701c4115471780e23152116c0710459021603680848df701bc625413180de04c2097c06f025d1b3e1ee8c6e889f010422742ed8516344a04bc2ed17f230443678bd9176e052460280671af22ca438a809717251b863a38212812f037405d81050212058c61c8097046208cc5f58cbf1839025e0ca826700a6084c38b87d10dc2025c24e86fa8e2b02ec06c810f026a00b438a471d9afa307237dc503186d1b3e6058b93176e35e45948c1102aa301408586cf02a213fc61c46cf805a02dc06c819500ce099c029850309fe30dc36f8c388d7b17d434842ed8d7a0bb43678bad163a2fcc6008b6b00ce053c1398337032a02bc10b871d0f161bec6ba8c0f1b1e2f3c09b872d1b0a2e3c1188237197e2f9a367c2690d9e1cac5d38b5517562e840328235032a3602395c26900ce053c3958b7716362d9c5e580b700560e7c09b8c5d19ba2e2c118823917ca300c65fc2ef0092037408281090142140c27d850518e213bc0e680290aca0f9a60acd0700ad2dde029814f00ce09a419b81951b12085c08281090e2e1c740b187d10f161b8436e8c15016e025c05b80671a922ddc24e850316e530561348b0f1b162c0a395c06704d22fc458b8bc716c60cdc05b8137005608d469246cf8d9e2eac5f88b1b18162e2c0aa810b0e5606445f281fd18051cae05b8053029e019c01680d904d2140c27f8c09181a1b7e24e809719861b7c37087cf0fa21b2c35c8059080e004a386c0b7005a036438a46cf981605541348069182a2df45d38b0b16aa00b40298195016e08d410987190e2e1c743df87d10f161b3c386872b0dba365465f829300ee03c41b88105004a364a60acc0b02aa09a40a78337182a04141348069066e065410b87170fa21b8438c87bf0e1a1b3c35d8053029e009406b8d4b19de02dc04b8cdf091a1624678813b005a004c02c840d085e109c5b94cf18b1212345a3802b00260164206842f084e2e52677cb0702762c0a60ac06916c62e1c11a80d90276085437c81229817055466542ed8d7a0bb45d68b1d17e63004033814f066e01441398195042e1c5c38e87d10f161b8437d8d91179e02d404b872d171e0374082810902c6306424e850318291cb603380d9026a048a176c6bd05da2eac5f88b1b00ce053c0298c0b17960e7c62e872d1715301e2b780288e5b037413481090e5a00c42778c0698bb02dc08781351a0e33c2605cbf102aa041406e8b8b005a042c029814f00ce09a4396c0b70a0613fc6048c0d093a025c36f87cf0d96016421a8433181611f46034725816e1c5667886eb8d9a1f4437580f68e071edc39242ed8d7a36446cb8d6f16162e843818b7d01ba04145d980dd008603f43da82ef05da3172381c39f029602dc0ca805300d209a4036810f19e21b2c36787cf0f7e1b7c38a87030e5a025c10981831a6608c411984b9174633bc5dd4d6f832a014c0348269029e0cdc10b87170fa21b843a78d991ade0374082810902c6366c05b80971b3a0e7c5ef849d0a062f6a6cec14f04d20dda6cdc163029e09a45878b2f0176025c24e8503165536661348069032a0cdc10b87170fa21b8438c87bf0e1a1b3c35d814f00a603646a58135161e02dc016809719be004c02c848d0b120f2c203842f084e2f6a6b7c26900d2065419b82170e2e1f443a7814f1ade2e026cbc269162e2e9c5e380b7029e0cdc1cf817d170e0374082809b1b2e1f4438b8d709b2f1d3c1bb417d821e04d437a817c9b2b02dc6784d93832a014c03487190e2e1efc3e886bb0d9e1c34370801300b2337c04b8407085e16242468427177136460aa87018186061a35ec6bd0e01363e0aa81049aeb019c06b80dd024604ec5c74701840e303a35ec7010d7a35d26c6c1fb17c9360e1b18c5d8bf2096235ec26900d2065462e86bd1b062d545d082351b03084c38b87d10e5636026c1c19504d2360c5b68bd51b1702cc11a81371b09362606b80dd1a96361e6c38137026a2d1a6c3cb5902762e026c1c1951b0608d411981fb16bd360e1348069066e085c38b87d10e561c643df87071b022d640598d850276360c01e8b809b0b) (ReplayFast.packedGroup 6 0x330c35f8731073a060a618ccc30d952e5e6968149015a026c029826500d22e5c0ff810f0616042c28184f3172a124421a86e2983704fc5d04b978e2a2e5a25ccb13040e025c10a84b917072c2c5c18c199a5a2df25c1c19504ca043c6ca86e10d962e8c6858045192d12e610a8b13012e060469681490176014c132806900da07fc0878b970616058408584b909e6140c3ce86e9172a1b2c3b8843500b2001c20941ff83fa1b840ff81351705085604b813f042a2e82589c009174d1c76249871d02ca306238ec48d092a02ac1458c1a8303025c004813f1a5a060225cc48d172e124c24a8b991736059425c4181817605240ca805304ca01a438e809d013603040638b07165a04d406c8c6f066a0c2c085839b0a0613fc1ce8b2b165e12742a881808e3b06541328c31042608c41198d110e3a2c4a65fccbf073530c603680bb02920654029826500d21c646748d311a1234ac0e982fd19be338c0b0810b09fe30c459784a11661338e01d8c6699bf065413287191a12074c17e8053017601a40a48ce91a56081c5968493165e33760b08cd989fe042a36fc5e30ac615c40e6413f80120654132813f016e1b7c66e8cd916b1337636f813f0012025c05b819504ca0ebc5b68cd9846a084c69886dd00f50ebe1d781889997015c0158b6c998706546688d0b03a6085c17e833507351c06284842c8dbf04fc05b8009032a099403480970e021b7c5c08d2d17a91f3e66287ce992f084c11880848dbf014c06c802d17aa0c2c0b0810b0a0613fc5ed8bdf02a21b7a637c1230df2085a380c701012d1c3668280588e03055c38046e1816e099411987d083ff07fc119870d170507fe05b819504ca1f441098b830e3234146ca413f8dc204fc0598b03040e2db209fc26503fe2c0c11a813f164607f458941ff840e07fc1328d7f16da04fc5f446e18dc22c3c1038bd48dc3025c3708c6f192d32fe14586a098df025c061803b00c202fc0be8c6e8dc3025c3708c9782fa2c8a618c28b0156123425a86e702a22cba370c097001207fc0ab817d0dc208cc5f446e18186065403486e08d2f1a5c6184c958cea1a82637c4551859096e0b08cca84af096c347825698d71a5c2f046e19ada1b8260ac26519ea084a608c0450186094c0424c058bd61a423e7c49d0dcd12e614580aa842b055c1d7818a801300245e38097042a2c5c3e78bf48307060c25c829696c7052409a802d18291f3e3e78d2d170d1f4e02b86cb0da21bcc35f8ce302491f460c9802f0426351c02b47cf817604d408780d9005a1bae37580568f7f17b412e4709806a064c1ecc0771a46084a10ac20717e9002604b821516c602cc11a815704ca01a41ec8b87027600cc03b86d71a16084c0048bf50616042c27f850317fe2fec0a8849d0f390f665fa8157075e062c06884ef090904fe01a8193042634c436e813e86f30f6c1ec865e842b2fd404b817d875e030c0ab818a812f025c0be8215175a3004608819504de0cdc17e87d086eb04ec3ea4215842a05f41bc8375180a300c5b38bcb073e2eac09b870917ca1efc58d8c6f0fa51efe5b38bcb073e2eac09b8d8d0e13099c059803504721efa1bcc09702fa0dd45d5821516ce301417e87cf1636300c01580b306f21c2c36c870917ca31ac03c4709805602cc38586d9047204fe09f807686f3053c13382fd03a6075c0c88be518d600ac059806704ce014c384802b01660de4648c6cd0db201e21bcc37900b131ae09d87d38f8e2e2a3e7cd770166099c0c8823903a633443948293073a31923e3c0dd18d50dd60be819504ce085404b82fd06ea2d5411a82130e32342462e4375832a099c3e7821704260cdc11a8b6e842b05f404b82fd0fa605f404b8215175630140a787c717960bf4602826718060dd40e9819118d307f45f24375873e0dd23e3cc0301860554192818a86f312342c4842f08123024281842a842b05f4133821500a6025c17e8069032a1f1c1bc8b29176e2f6405b81490e2a31745c9870b198a33a4373821304662fac06e804300da34bc61c849d186e307406e830f060e13ac32f8c7107c200a23a7c21719d21d3a1bcc19504ce0bf462e870b0e1e33a43a88217066e2e841cf814b06f130d633e831c8f8f065413382fd01861f1c62e870b19d233b410947c785fa030c0ca826718ba1c2c674821704260cdc118823317461c760228084842b05f404b82fd0fa608540be809705fa1c745e58c0518062eac0a4839f0f8d1c7638e8d688fab03643d7471d832a099c62e870b19d2085c10983370e3908560be809705fa08543e9cc11175a30041378337032a1f4610b87cf8e3234240e94215818205f404b82fd042a2eac60281551ada300c0a787c784ce35641bac70f0ea20de210ac17d04ce025c17e819518ba1c2c6748217042608cc6bc83371a7105f604b82fd174e2fe45f88bf3066e09bc0be8b63046a02cc10a871b1a621d4436e8c87073a0e7c5e38c6500f62c5a0becba717f2053c5f8826f066e2fcc04b82fd00da1f3c58b80b70fa22f1c1cf837502fa1d3c5c38ce90086037410b8215031e064c118802917c635c406387c705de2fd23e8cba702aa053c19b80c304de06146b8839d0e361d441ba47cf97f231a45f9417d829205f2370c2650dc11f1e00d8c348f7f019466e471180ca1c423ddc05319851ede0298cd88d6f))) (q (ReplayFast.packedGroup 6 0x34146848d2b00ae34dc66b848d006200ac21784090b122dc462c8b7280bb002436e80030e0e09b4126805d17b2103466a8b928e5b17ac2f1440d81b200b409a87d280bb01b4136819500d2014c0aa8d171726036401680570d9633443ce86b519ae12341e5840d015630dc13f805d187614242508c388e0f09b40ca806900a60cdc10b871919d2347c6828d091a5634d402b8d3719ae1234018842f081216245f68c5917dd14ee09d807886eb0dd45c8424d846209343e88bea80071b7400480030a76049a37ac4a109262efc31c8bba8a7709b40ca853b019603140678b03161e04dc0a486d7964634b414d8b07066a0364637453b84da06541028b2302c20eb4696829b160e0cd410b871b19a61cb40c58b0e888704dc5ea429b82c209f41d6830b0735093e2f381b18c2217820bfc157006b0ecc0c540038dba09b40ca8009006a032c06280cf16162ca45878b03163a0cdc09b800318dd00d60048035024f01d4585412387722eca03ac201176500d636e81950012049c0bf803500ea2ca43d780038246000c36b807880eb09b411c81f704022fa201ac07504da065409b8d87161e2f6401e8337042e1c643838d8903ee03f45e182db006a08dc0d8417f84da06540bf824f16520cdc1ba8217160e094638c829b1815093e13682391af609b40ca83370f5e085c06b87191a1208d46c7417f80ea09b40ca813b02fe2ca46778337042e110c38d417f8fb609b40ca8337042e1c6c3a88c6507721c945c841278dba09b40ca806900a600241278251163a230c5948b03161e0cdc03686f5042e05fc38d8ce919a634ac093848d0a2a14ec597816318f602ac595827f093e2cc2461c2050011094612786dd04da06541288b29066e1ebc10b80d90e362c1c221c1550ea21c940c2429b9a1208d2128c29b0885093e00486dd04da06541288b1d040a2ca45818b0f066e2c6c10b824f0e360d4c3a8837702ea22f23edc2011839190e1528d1084a3094436e826d032a01a4029844316522c0c19b814f00da085c6748d2b091a3582221c6dd04da065403480530012110c5b78337029e085c6748d2b091a055463280ab0fb60edc1a944439a220a9463242518dba002413f829b08862ca458183371636093c12883530bc2230a221cb1d04fe09b40ca806900a6190c5898b6f16f2361c19b803d042e33a4695849f16e6110c030464384fe09b40ca80531626190c5ba4b1d829e05245ec4b1b9a2202145878043026a2c1a14dc009053602940c24b138532344214dc29b07722db46888b228c8701a45b78b79066e053c24a8cc68c7b190c31e86908f9f02bc01580568e8314540944725873a321c17e8c0a8e131abc35146f382ca0e6a091c33704de1bcc6858123001e085a380c3b304fa0314608824d05721bae2f886e18d5a1a42091c337029e048a36ec00904062fd203bc07717e90e061c080aa8d7f09f40b28d5c8d2f17c4348463b82ca04fa309c5690bc518061e684128973184c05540778402002603b8009181d0bb60b082ec84a7041c0128424846b0bf462e400980ee0024601418389621c0209fc28b18c1025e2b185e280fb179c2f1400980ee2ecc004819504ce025c11a82131a621b74059813f026e01f204bc077176601dc5b6813f029202ec034800904ce014c03b809704a62c8c0c1810f1722058406e8105020e34bc17e8503185e07fe62e87cf184d060e0a484b90176058406e81ff013a031c61681831a6e10d40838503184d07fe3708be9008602ec042819500d2099c029823103fe084c60a87a319d234ac3008696830702ec034826700a6060a25cc7151721094e06082158076060622b806080ef025c0c08077175a30045b583af179e094c58e863b0d7e0852129cb6b17e609b45d68bcf026e02c411c81fb17cd08e611b8708842b04ec06c802b015e1baa03bc181012e0024133807704722eac5aa8195183202ec0a08033042908e625c823916ce1c9408782528e4b00ac09b80bb1922015a38ec2bf067108e613381950e3a00ac11c471d8e2a34b45a344b98972081c58d44b9832a02ec1338207160608d409b82131a621b7403e4239817604dc10ac23507b101de00482670302025c03b8bab16aa2e840ca82350166084c69886dd18aa01ec58540778012099c0298181012e019c09f8b67179602cc0ab8207163600ac1858d2d02162e2c09d84ff0a0630346048151093a1e7436b8077047231a2004cba700122fc20c0c097040e06045f98bad18022c740be8bcf0d7e085425c8c168da3129421244b98d7e02d425c80570d9a33246968b8f01b204d407b44b9806212e235fc10f0c7734b45c7421580da05846968b8f005a02d40a4806704da2d8c02b839d0d96085404e8cc2897311f460942558c7e18ec3484215817209b402980570d961c743ce4181840e025c0c08bf116360854129cd2d171508565d580d9005a05f45e58135021e1c920ffc25504a61a420c0c4b9018e2c4c1038097042a2e0c25c80c7042a2c4c04b81811a5a052405d80c7032a0994034806d03fe043c1858161021613fc2818b99172a12743dd858b05da2e6a1d8c3b10d2112e625c80c31626081c04b8c1b0d7e2c2c60c819504ca0d9c0878d950d96334468581d319ae085c33582c506761d2c3a083008d7f12e40618c1b1626025c5cb818083071b2c36886d30f3a) (q (ReplayFast.packedGroup 6 0x150c03a408782b6039409740798bf2122203bc5230df501d627d852680b709b40ca83d8806b17a404b4009825e04cc076852680070024001805a801f019c0298273029e32ea001c009006a000c05a80b9015e05f4007808700f22db2007c0871859000e0048127023e00d40078003001201d40588205011209b40ca8201161e05dc6968077165102c613681950302080422980ad00c200ec0584075823e00d4004853b00ea080405e8b2c823f0024128837480eb08045874035801e09b40ca805300d2000c0048075006a047c5d0810f17662df406e8d2d1a5e2edc5de814b03ea2eec09181ff177212743738cc51a621e0c109823118ba0bf40848505042a2efc2c5860c842b0294069863905720eec35241ff8a0610fc084824d0da1048e06e8d2f177a09b40298069020e140c5dc849d0dce331409141f59766043c5be8d2d176e052c06e8d2f177a09b402980690926154437386e5198a1c1462e82fd021213cc29f412381ba08d4082411f806a01d4007826d00a601a400180090246047c10a80dd1a5a05840828107185e2f5417e8503029a07fa08fc0090006003c03a8035046e047c1018c1c823f048c06e811f163a09b40ca833703ea085c17e871b02121d4428286a506ee1a340b7817b06a6253a08fcb1d04da06540298bd917be0cdc045849d042e2f6c38c8d0918ba0bf408f41f584da065419b81f4846f00d40048003046e01d211cc571180d08de091821581ba34ba0fbc59f0b46197a09fc4d90a59048e1018b91021e2f5203bc337042e1c6c3a88376806b002401a8123027d00d6004800f006a01dc09fc155027d07d66b5821680ef09b40ca83b300ed046e2b9865e80ef0ee41de8c1c806b033c0aa8035010e30740ca8d91023501d6004807700ea110a0c0cb0f029207d436b823680eb002400780cb00ea00f40c0407580ea07dc065826d040208546c3823880ef003c13681950012033c03b829b080e2c2c1e58c62880f1154679429b8536021c591429b80ea08040c483b30c860a6a1e5c3b316520ef619b874f0e4908e65b6823917d101de004800f00ee08164618b2280ef01dc1008b0a80ef0ee403b80cf032a014c100818b028e055c0ac8b29040a2cba03bcb2d040230b2007c00300122e9c03b8b1700a20ef45e380b5021e2fd45c380dd1a5a34bc5fc8bff001e1234249849d17fa2fec281843f02121094126c307061e05fe1f083df0cbd003e5e381490116003c0c9817f17c6347c12643bd84a22fd21dbc771082509460438008840b124c045417f80d209bc666408b80d209bc19b8cc680070024001805b8406300a001c0030012081405a80b9015e016c5d08bbb16aa01e623f83b70311016e0018205015e02d404580ad0dba002402d8b5900f205fc0ca833704a2085a03cc07902ff05fc5b74079832a01e408d405b80b6000c10280b50dba022c004817d032a345c11882510425021e1dc818880b7000c10286dd0012021c05a805b02fb080c5ea405b817205f45c88c2d04fa055c0368d5f01160ecc66186cb005a016c613843308fa3082043c003040a02e405a86dd032a021c0458053077a2f645c08bdd066e036401682170e32341468486bb0796016c66b842f080e162436c8bda877b000c10280b9010e022c05686dd00121ad41018b9101b200b437a8c1c876f0ef41db86908deb06540298337042e1c646828d090d76016c66b83cb085e101c2c48c270db3129421346b580f230b2058cb6d01622f5229dcbd5017a30b2102c009040a110e1018b2286eb0814591429b983a065408d423796521f5458341f5960e04d458741838c321a8209fc0cf0315000e0018c030406002208fc5030211017616382f280071b74004800300ba047c09f8b55005609b40ca80570d96342c11b413f823e2ecc062827d04da0eb40fa8ba31a6a04fc3658147198504fe13e826d00d2014c3e88d3504621b2c15c879d19861bd40b28bbc823f0a6c0a8814904da06540348053027e0dd45ac8bdf0056015c3658cd11a16335c10b8589023e1ad434f83cb17c2162c0c18bda881312c42164375827e080c14d814704fa09b41d98408827f080c14d844306ea031403681510292024c0a3827d04da2f7c380813f0d7e12c45f08bdd17b6162c21a86b719ad110e0a4814704fa09b469a86cb19860ecc5ea440d887a109a14dc40d08860a6c66586cd0db22db45ea802b0e0d110e206829b04fa09b41d981570813330c3658cca853706541368409042e0cd414d440d888609b429d86cb032a342c109823104062f543d7840d17211ebe0628cd48e030584055453b9a6a080c0fc8be8888709f413683b302ae30c469a820306eb1c045f4405d80ba0dd40044237842608dc5d181f517650dd61018bb280bb000c36e800900ba0314067837516de2f6409b826d04722fac0fa8c1c86eb2c741368195066e102410b424d9b0e09343e3844316d909365af81371785046e1ba8b6c80f3055403c40f782c6041203cc3b90309017600186dd04da0654004805d029e03dc5b7802b00ae1b2c3668d0b0db2085c08d807881ef053c58e826d032a093468b8b9301b200b402b86cb0d9a342c6648217023603da02ec6dd000609b40ca805d0812085c19b8b6f0056015c36586cd19a21b6462e82fd0a762e4c6058bd90e0f04dc03c440984da01a4029871919d2) (ReplayFast.packedGroup 6 0x197a6bdcca31af32c2c1d34d13898a12bc6894d5f8d5e357a6bbc04904c135d6205858c9ae30a941304d6f8802072c2c34d6d8e9231026b5c171119935a60bd8886833b0674140822e9abf1a9c35286730d6d356e33786a49a0f0a9c1304cfb843204ac05540c181720302045c14f01151c46029871099db12bc6834767879e1d9a66fc5ed19f52ffe0298cde971f05445ff47ad84fa2e3a3d5c0bb0f59116e24b87aa848b123c22d40c582be33b2057c0c5048901ee057807a990b0d646424d458d5e351269fc2c91a7d1cae141872a97b30d8c5ec4bed8d5a2fb203bc15f00ed312e2eb8c4a8de31aac378471785021c5a36ecd5b00ca01a440d886d0dba21ca1dec06500d220243f283bd10010f5e1eb84f09ab7206c0d6886c9ab30dd44244d578b16048a1bac06700d20dd26a8c657069d352e0d6823e8f4b1e9440f85e910411e962fb85ed10f90ef614d81ad077a1e9236ec23f0dba0a6a6a4c2cf0639351e1c186a29a8b0e1c6004d3f86b60d3a69ec6750e1134ee3ce800d082534e63188d3796e21a1a69ac2c906b60d4235bc4af050a1764313412382461ada699c545100932261aa824119112f762c08bdd0c5d34c60c8827303a534b626c85289a57057c3ed4d258cbe0de4691c56d0051344e359864488b70f3c22d4d0d8b32301a683c5d91725319e0668c6696ef06745bb4d0581ca343a681c5eb0ade11ac2ee431580e60c6c18a819f0cbe0f940144cfb84420962122c24519ef011c042418d808206325f8c6630aae2fc4341470d8b161c3267ac0ef199133c6294847299df1c2c0ea4ced8a4a04c2395c3410e5533ae35686a0972f08446988b968dff1bfc3434ce3851e0e9a66fc069032a1ae266dc65909e1335e3e48680999b18742d34ccb8a26332626b84f0998f1f243434cc385fa1eda65dc19103a532961068c40992f06543dd4c91977a1602643c26d19ad31ee30e80ec98df199c67b8ca298d32f5c21a8bd298cb1a0432887c098c71acc5f74c238866308a630c55917e21a1a62cc4d70e35315623685dc982706446094c3b885e144a61cc73505bd30de2ab857897872f0c3434b21983e2c82091c011000a048a60fc435086e307a618c6cb0ed2104a617c5f70d21306e3e38b02983334ec14a4c1786b61a4260ac3590789304e13387ba8d6f1adc0ea4c11994a0e8a606c6590cba069a605c22f04523026167877f86ba0d423bbc503020d1c3613a81d4818312fc386877e807700ec06080608ecf123c1f6c45b07da1d9c3bb4c078966109a601c5690bc9060e3568182980319dc3514bff8a3604a25fec15304ee0dea061c0c301092fee2708bf987ca197a04bc465012d2fd60bd844388861a1a093c127090d2c1e1ac8b0697e7041c00e80aa97e31f0c3c7857897df0d643484bed8c2e2fae33986a097d3135c33e865e97cf15642bc4bb98cee0e1c5dc4be388da12223e8c5590fa217225f0c2cd01f20be25efc5fd0aba1722309c07300e2184a5eec7910f652f6e2ac857b0f8f1f1c3cb4bd980da01c42fb81c904bd2f3e0dd8256979706ec17d4bc786ce1d16339874496f70d9c35147fd96f61ff42998b7b027e21720d8c5e703612dee29a813f0a621fe209bcb7f16f604dc59f4bc38f861cd463f4bbf8af62ef63c98738906f0af407a82e0906b20dc09f8531106907fe0ff8d029777028404c818690f315642bd466d8cda0c0209fc07300de04fa434c07300de21e4298813f10d12ee635786a48b23164432f4ba786c62e9a5dbc20d067a172c5d6c79b0e9906c6039807103612e9e0dd825e8d8f199c18086850d8e1f325d0c4cd090d230e1b088c29737184432241a38346069432f4b998cbe06941aa4b9780d20994373440d87aa10325cac49b07a6162c20d4b93900a11ca5c8c06b09321e725c7c0cf02ae02aa5c3c0cf02b202aa5c1c4b308552e060cb8226807f00fc0304b7998a21a0a5bac5590afd2d9e5b380ab00de0d5211bc2370b952dce3178b718d861f225b7c44318912db606880c316912dae1ea848496cf01c414180aa96c717ac2ef4b5988ea2d1a598c6b90d992cbe0268028965b15ac595c67b0cbd2ca615583610bf2020412e4b1d84ca0a4c66d8210963709940c98233042504360ad80e502192c5e258842a8fa712ac3e94b1382ba0d2c141839a961f0d2c3a34b0b8e6e1d72583c37d059e0d3a581c5570af5230e15283c890e306ec17946b18d621a42402c4df0a511f6e06f812e8fab179c34847d387ba109a3e8c5790f221e823e3c73d05bd1d4616483548e9f1364278472589b21c6e1fe84f08e0f0d7c3484701858e0bda37ac35f05e91b763c5871e8daf11b429646b587fa161a321c74b0e6e31fa2e6c22118f9167e23685268a871acc15983c88a7f159c2b280288a771364293425184a221c2157c06b00d2173214ec29d055d11f630d80aa88ab1a14221c6ff074510ee3e28684880f0a3c11e43d98bf20f2e1ae8690877b1c9c11f43bb86861a421dcc2210bbd0dde110834e86eb0afc19e429b80d601a410a42518a6a2012126c681046f1f143d04235854a0f0210ac5590b9d081633a86a88017014c3b78ce5198a339c00581d483ff01ac24d879c83eb01b406180aa83031a3c241417d87aa10ec212412799f611ca091c4151aae016208fc15901a2356a076c5690bb902c60728d8e812f)))) (q (q (ReplayFast.packedGroup 6 0x82c2fd85ca9c9f1a04628cc5110f139363c287c096ef0b3c5bb8d489c6f1e5c3c787610f620e8471b862e9c9714445084e498d56356c71e854e9bcf06b46f34e478aae1ef2722c0ef022115fe1f4857e8ecf00e43b34e438ab2172a6c2cd85047d2e665cc8dc49c8306b45ed4d559aaa18c271fce390741329e2ae89f49617329c58582e08ddb1cd43764e3d8d561bc425a8d5a9c7712b42a74da3895e2fe423944c38986368a71cc6c30ebd38de2fd83670de138d62708dba9973116465c44f789a214e427b4e33851e18ba64ec383193938c60bd83a69c5f19d47034b2b8ac22caa716c28f0d8108de11b86829c570af433382fe974301b4039809901462e82714ce19069d389e2b381b70b0d389625684af1ba5388e2ae85fd0b9527de333866513ed38861a8835300e2386270fc06f00e20d4a70ec4d71b75386e04f854e9c330b5416b8028993b0d4c1a880710cae32726e1cdc31c0d385e1c183c29c2b12ec6214daf9b5e1222709c489018e1332708c28f074128fe2688a3e993b1abc1c18c9d06a6383e14286a29c1b19943338a3e9c171a2c3514e098152153a625c34f1896197a703c6af07061a92655c5ef0dc1133e267864f195538162598424995732ac2784e038b76144a6c2cd850e453806167839106a137fe1058dfd859e0e441a74dfb851e12ec69c4df98eb60e9a692c6731a49378607a82e49ba71aac6e94d5f86b2357c3578de09bc732c41724c39862e0d5a52ccc530f86193461c47c78c921f1a1a1c5f50d5e2fba138c271068627064e08a238a6a378a4e0cad50a662662454c9c1106e22a2495ca59106e23d238cc92b0a6a288a1a1c7190685131e2f983ca8687136429485f1068619d426c8529098e144a4a0c535128137de29a89aa84e316f4138471989b214a433785f1068509c613887191be137ce2b6865e9be337c456c8533133937c6298853513251c6638c827116e92dde5bb834e9ba30ffc2454dc586aa0d44141822896eb2dd44928533142d2dd629889a58a6a248a38cc9a504e217c45ba85590d5a2fb41e58dc50a62242c38c898c9b8b243438c899696eb09c44d285b716e936a64ae853112bd33ee1678be896eb262c2988994934b17c44d2855904e21ab45f68dc1079614cc29a89e1148a374456949a584e22692550c65b069d269629985350b6e2b424b4c5f118c51f8e39b879105c637142bf475387d213c238cc663035a314a138c5b704e10eee550853512d10d0e35683bb0d4909c667d82711b7a1b7438c845909b2245c0d685590ea617241a187a08ea717c46f8471999f609c46de86dd0a6a27cc0d685f10ab2136422c83430f4237ca36ec9a50a6a2bb21a1c7370f221d4a138ccfb06861b741de84d90a52131c19a84591b5237d42ac84d90f1e1cd43cf8b75042a17240d581ad035e09c43f1890704221c645f383e907d613c435d80ef05860b826d4cdf7196e36a26fbc5f108b21f0c3cf8df30aba36a65f6899e8dbb14d426c852919f60d0c263833508b21b746d448198cf2197a36ec6dd103206b45ba8df58f861a1a5bac4d916e920662ac84d91032276c34387c30f1e1cd43cf857b0af208542e481ab035e0fa41f5827109e20844077871905c20b0c35d4da98a6a17c46d4855d1be936a622c8da89beb2fb45734da98d0e1f0c3cf8df296eb1e3c39a875396ea3714172434389b214a42f884c71b52249c48f85590d5a2fb43a98691125217ec1a186631bb624826d4c5351b52287a6f9c5c91be317ec3a94da989b214a426385f10ab228443568bed0ea61a4451085fb0686198c6ed8a12898f17c41fc8da9098e13c4021848a9b8b0fa407784f09b7b289c29a892e99f713642948dc508ca11a42f9812b00e633ec6de4def923a14d45054dbd8be60d740398dbc9bdb13640268deb809213c26f4c2cf0ce2197a6f3c7371b991b0636086829bcb0b3c1ab4b7996f22f9a6f1c531131d319615e8c649b9307846e44de1870635426edc40b1bb5377e09583950a5219543524ddb9bb61a126eec7570f81376e3e487990b190d0e33a8d3306861a926ecc5570cc6314a335c2bd0cd619423a9c6ad0ea61a8432a83bb0a5132be1b38cae9baf0acc1e04d1d9a3a3122150c2b5054137560ba816f115d374e33786a09ba306b43358c529b9f06b46e6c2bd05bd2fe61f18bf89b970d64167837d06a1372633d8d489b8f0a3412c43e587ca15ca6e2c4e7025a14a26e1c657190937061c886770d4936fe1678b2c9aa335443524d1d857a34726dec29d04b2097404181b3005136ee33a865e9b7331fc17082bd146136de0ba816f11d136d633c85a69b6714c44714d7186c235c2658ccb10d0d36c625d8bd69b5f11cc251848a87af01cc01480fd07ad35ae6b589609b5b05d444d46b186c21ac26d5c0df01f936a61fc8d7701be13c26d3c36916dd36963558d5a9aef0fe407e84f099f704b410e835d09b233ec014808107fe122c27880d31aed368e26480aa9b4313840144d299a521a126cfc3e508e536661c88d989b3b1abc3504d9b8aba198c6324d998cee1aa26cbcc9f0e392f7e257828517bd365633985a697bf08bc0138472849b198c1268bde9b27056c6c8c0e50261363668e86869abf0e0c6af4d8b8f4236263e2868697f72fec2394d87897618b26c2c73705c9360637f83a69aff00a416b8d7d89c6) (q (ReplayFast.packedGroup 6 0x22cc7838667057a1f0c3e08b790ca21cd438fc3e9099d08f62d588e90ab222f411e88af0e3e22cc783866718c31f0c3e08bff96f21d661f48eb88e3f08f445788bd0b5623a43398e5503c21d645f383e90f16196438f478b863a05847418be9020d1d665f383e9117a197438fc4f107a303bc5e143a58ce6169c35485b10a1212c40b18252846b1abc1b08387046908f60a288a5047a22cc1638870847b05144528363117a16ac474855916f6162411e879317ce15ec0d4803905e60e9463c88ca874b0b1433383690d061f0c3e087cd0e921ef439f876118820cec1e882ff1d3609940ca80db17fd08f63338cd6828b31842d588e90ab216b447786730fc2359445e820d1e26192433386651166236c3c5878d0e3e1d642bd81ad115e07841638f05063a232c44a8367051e0e940a2823c8f1733fc3c58e0e9e270fa42d588e90ab216b44778b7b0d02393c3e187c9035a1e7c36188af0b9e116424184b718863c4646586af0e0d359611885c50b5623a433988950a6623846b28e4f035206b463988ae9acb199c33288b311b60e442a28d6516ed31862d58c6111d13c2e1c88dc89c1f083419e85cf0232146469988e09a5714b4695852696f717e445285eb11da1a3c34585ab11d219cc7888e0f115e16bc4788f0b0352017463982f3116622f415d8667041a1a043e187490f3e0ce45bd8e429c1f17e445285eb11da16ac70788e89e2317e445285eb11da16ac4748f11115e383e72085f90bd61a3c345867305760afc15e88bd116637047008dfd1c1e01dc0d182289e233c4419788f09e2317e4452868b0b5a23bc33986870f921f3436187610656232c787c28f0c5e0e845bdc5fb16f53c360d68a589e1716ac47485eb18a223b2784c61d1a893c1e62488b29d370b1c16488b31d3622f26becd7d00513c161af8f038d5e0e1c5dc8d4507860f045c3c4b5170d3c0633a854d0d493a4e25a84ad01d9361e0af8e9296231a8c2fd8d86817702dc05d80bf16212e7626c86d68d7f374c35f86f096e317b41108353069e196c07580c50bc505060a08b7117393bfe190805c8c1f183c076414182822e726abc49f1aad3bf631384b50d493bee142822e8857129421546c998820da436443859dde0e146004b9d96ae04d45a94b7182762e72318cb710c613be601180fc9def038407e4ef582ba0d2c0044ef383461d1a19dc2c506753bc60af812e9ddf058c0854b5180d2019c5a84eed8b0a3b6a58ec19304662c72775c997113205ec4b14e8f81ca3a3a774c10b0212026c00b80609dcf12ac1ee842c9dcb0034771c0110f75231e463817b02ea2242463c8c702e2256a766c5e91d993b86250860c99df014c1814bff97fe33ba76fc03b04113b7606e81089a9b0584085438186b20e0469f8d4d0781296652c87c78c8e1f1a52cca590d05306605b8c1900b13b6e02681cc9db30d6c17c4ed586be3b5276bc31f19593b5618f805c9d1b15643c9879b1d1a15ea769c361055a1acc1e24ed18a8a01d2260c0bf098135060288d409d9f125c1e98412876b03640a48124845708ac11381a50bb90eae1da83ab0d213b362b185de9d873b0c3ad4ecb8c22177a764c5f318f13b1e05b8058996b199465a4ec58ad20ee20e8c1d10b1d35de6bb85129d871d2475f4ec1857a3a9a75fc2bf06753af6359869696e32dc43414ebb857e194275cc735057e133c3284b319662016275bc6ad18010bfe162836905fd3a3672181a90416096270bc65f09d60be21bbc35d06ed0ee62f683b898170a140d18c0a9adf1abc70b4d5b8bf235ba5efc5d917bd1ad62fa86b499bf0d7466f4be38bd62f8a670c6ab1ab52e561ad8e8c83af162c5ca8ce103ad3ad627585269af335e463f4d5b8cde1a841458d5a9d6700f403047898dd21e24306487186c621c2758c6730c4a1a8a757c363189d3ab61b186909d5706ec6394ea98d460a14707835301d604c21d2c28f07493a9e07a8cb288fb186423e4ea588ca149a5c3c27f170d3a8e1c583890155385e1ac8e169d43177c38b85a69d3f01b403984889d3b01bc039852c8db31f4c36c84829afb39fc6be4e9b86d20e8274cc1d9034d1b3666786cc8b4b169432f44e189c20f9a187c30f0cbd08ee106823a9d2f0fdc26d84f09d2b01bc03883549d2705941a84e91841a0ce2747c15b020d3a3616482f48eab056c07281048c1318243c487549d170ab41304a3f947e2912744c283045d28b651689b69d0f0c740b081069d0b11a42414c6998d22c32741c0e90cbd28b6502820d145935f633e8d7c9d030b2c16680289cff0b4473f4307860e197a73fc2d3005139f65f082f9059600a273dc67d09c60b4c32f4e7985b2197a070c0e101c6197a73bc2d3063939d615f82bd145d022e0ca808a9ce71a7432f438186fe0e02738c559035a314c3248bda88ef11dc3484c9199220b7a737c3d5085139b62ac85c89cd739641794e6987d22fc26bac5fd1ae9383e1c98e0f069d1f1e3e3857a9ccf19e4732c65f1a4715ac6914d638be20fe46b14e6389b639726ebce550af51e4619286b31bad1cde1478c430aa60e9a2bfc7910e6e0b9416f80ef0c9a15fc2784e61872219dc5bb4e5f988e39761f984f09cb719d42894e59836a07040144e578be2122a596c4e1165939563c98cc69ca708cc7214c5198a21a1a5cbc265172d31963338c649ca3) (ReplayFast.packedGroup 6 0xd34747831716662d040a78f188983350c5a384af09822d32007c3d3092e3b3c20a800f169a162c0f98b38801f13cc2ce81550192041c747810b17e6005c59982fd04fe0a2c142828918ce2cf45a08b3b16722d2405f8195001d167627980a708ae041c00b859c9b8b02e402c4cbd84d22d02100cb3d04022cfa227c43508622bfc2278b42898f1ab4263429584660a52186c30d167d130621a84c086130c2459f47bb80a61ba43dd877b0022118264bc069192d182e3d1860a961f004438647a3817e09d421a8d568e5708cc3d1460788ea2d0a0c7c26700a61eec3738c13197a063c0ca8783166e08c459d86070e562c3c3a385c5068e3712305caff03f707ec59f44c189221304135862b0922182a3b1c3af167d13063b1877d09811e0659e826b017e10d46ab8b390f0207a459f4781967a10d424880bf166e00bc02c86d50f021302792c1f1167d0ebe7928b351b1e0394599814f075e2d02792c1490eaa2cca2cbc70d1689081e1038b3e8b23165c2c84f238cee1ab41c8835b0d4618445bb41418be60aa468a4137828204da63ec35d18f93c86285865e9e3f0d943484f1d89be167a1efc3df09e13c6e3568f009e3309a46a04f1789421e7278ac86104bd34d60958d3498fb31f40ae834e81d703ac09740cd819a3aca6bdc0f51af5206626b88189e2701cc038807c9e2301cc038806f06ae197429646c9841a0a3c3644f058bea3c12785cc49193e31025d3c06d00e217cc5d34f0780da01c45d34f0587fa3a7a430c015003e3c12401c8610a66200a782c2a903993bc603680710d161a3412f4e9586b23a52601c07300e2300a75ac4d10cd5318e05180a1027e143c2a745ef8bde318a755c6b30e0d3796038806f0722379274dc07100de3a6a6b3c07100de359a74dc35906a51d46038806f06b61d42738c027004a0b6266dc3fd19b61ad26f9c6731be5395601284e51c4314b477885269ba302041ae85f904be098410e80d31ba200a26facda914d214d44a64da98a6614c44a74d979b5214d42998a909adb0d746b6821d1c5135b6014812d1c4100d60388073006906e62b381b90d6935960df86b49a2b0d8c0dd825896f7151464a46db8b621b3a03dc6db00f51f8622c8e6c8fbb12bc29344d58c9a0b7a062c0c511d5004e26a80128f1307bc6da44bf892212fa283c1e504110f8e2a58182869b041401181e4860b0afc11bc20d067905162ae85fd046d04f61a68077189503162d788f1028a2dec2d688ef0b5623a43398589018a23b42b4861d01da1e2445287dd119604f434683630d461a84199830506123a4c32f85a707c6141c2d884248fbb23b430e85890b5623a42d688ef028a16bc4788b7b0ad2177c1058789114a3b1445e86730d5e0c9419586a3115e0d9c6cb8f06827b0314476861d0b1216ac47485ad11de05142d788f116f615a42ef820b0f12229476288bd027a0c843ee88b31ada1d6a09ec5af11e222bc6fa80c511da18742c485ab11d216b447781450b5e23c45bd85690bbe082c3c488a51d8a22f415f87350e9231fc19e813d11291f7619081bb116636443338d148f131f743ef8f0d115e0c8419588b31196199c14786830f921f34361876119c6310c31783a1029602f424a836f0f1103162d588e90b5a23bc2d788f1028a2dec33985591aca1a3435788cb0fc20c8445986670d062de462987c90f9a0fa40d486c30ec23954452828f188618bc1d08e9b096e17ec1b3836905f21aa445e84831a6a037c0624e558fc2359435788cb0d1a39542d588e90ab216bc4788145064222cc3338c5303522dec34187c30e921f343b08d91117a0b2417c879f1b8e082c2e78459112a14cc47085451d6939566b2868d0b5623a42ac85af11e205143f083211166199c62981a916f61abc46586830f861d243e687611b2222f45bc879f07d2371c10585cf08b2120c22885129b8f09646578d3e9b230da462083a10416371a3f0c5ab11d215642d788f1115e1f8445e8cc70f2615e41f486870f861f0439a8c7f01de3ae4278866509ae236a3f0c8af0b5623a40a285af11e235943578e71114a0ccc34686871c02056c74787c90fc236642a28d909acb16ac47485af11e2051472a8325065635944574e558b5623a42d788f1028a2dec72a8321115e39c445288af079622f444a8c610cca236c6fa85590f1e1cd4299857918fe23841f480ef09be13c2630c55918c21a0a72ac8cb11e222cc19986670d061a443e1836306b61d244528ca51179383e0b2854e8fc31b0c2d688ef16f616ac47485fb0c3a18bc4768709851a3a320a2c1450b5e23c2290c3110cbd13f6043852e874b13f4367414596f619cc3f0814511da15a430e85df01da0e94457870911660b1c32f83e31c1e1a342904e0f80ba32b402481970e3b038401445218ad219cc163865f16f6187407686a30d420e64749852117d2153a384c3a5115e2dec0a288ed0c3a15a42ef85ad11de3c44333820b0d061f0c3908749188222f41108c73114a06a461e43a5828a23b430e856916f6177c10585ab11d219cc1d288b31e0e0af478687c3114a1d2411088bd067231041b3870911950e960a288ed0c3a15a45bd85df041616ac4748f0d114a088445e823d06ce1c746c4874a847b078430e8569074905160a28e0f115d05160a288a51d5608f2707c23d0b5623a47858d658ab2))) (q (q (ReplayFast.packedGroup 6 0xd9c06b802316960aac5a3851b171e0cdc59d81550bae171432f846107a62d142858f2685572ccc678826f80a617142ec808b81162cea100c26f1696127424c8b45168e3c9c1008f2084df09bc5a2849116920aac24b8b468557132c155426f8a123c9a131c08d048a0394599814f01222ce4029806701d2039c04780250dca09bc5a582630922123c5a28b470a1207dc7734263804a039c074808d01ca2ccc0a78067011e024459c8053048a1b9400e803f091a02ac1378b4b0e5e1c3c1b3802316922db46ae8b35167a0e7c14b862904c62d1424b8b47055616246438b3b0bb20552155c6270baa09d634d865e84df124c24e8b4504c707dc25f8c06848b007401f80ad017202ac2548b48811b0394599814f06ce024459c80e7011e035c00e8023007e2d3412280ad017202ac5a484a5094e128c5a28b4b168e162c28d808d0f521de4770845b02e717140aa8b3a811b02e45a484a71696128c5a3851b011a334c38281250a7a05cc63a8b34848b2d340728b33029e024459c805300ce023c137827519ce339412284f30a062d142c58ee3083509160728b3300ce023c0a780911672014c13a86e90ef61b9c3c1802505562d2c131858b168a3b9c214815b168e10f45a4851b048a2d0a131c08f1dc2171413142ab84ea00942048b451dde024459c858b01ca2ccc033808f029e330a13ac4a1093e126c5a58b45168e1424773426f8ce609ba131c0e51666053c1b380911672039c047802304c509be2c48b4d01ca2ccc0a7836701222ce407480e7011e008c32f856904c7055459d8c970483009400e803f0942125424f8b4b16922d1426185090da10556117877f04510246186809081971184060c3350699024607480e70046079401f810b0cf2165432f408f84c602440608b4d0046023c065861d03c9032e0478f2b167a09a418440c19e32023a05fc5eb01d9024604780911e322d32048c023011e098c04881e501ca03a418d83171682302c0aa4095886a3cba048c623011e098c00e8023007e02ac048822f1676099459e859b056a189a048c01d04c600fc055808f004a005c0118e1901d202440f28627056a0e4465e8b3c812316842d2408f84c6009400b801d004600fc59c827504e6099c1368b4d16822cf459d80bf1692023c3d680cb166a2bfc0488e1906960d04120822919120a7459b869f0c4e00bc5a5855101d202540fb8b45086a0302120cb3904e62d0413a8b4d0f022ce41368b3b04ea2d342ec8b470b8a09cc5a0809106962ccc19a809501ae146c5c786fd0ef6117a048cb3904ce2cf401f801d04c6023c1398b41015609b459d8275169a008c117874705560e6c16980e904dd023e59c8275169a12bc5a384b3168a0f4c25a8b4b04da2cec1338b3d04e62d04048808f04c6035c011861f045208bc120833506962cdc5998191171e1bdc35d802f1e5d02fe13a8b4d007e12a405f426f8d3a175c32f417d892614dc01f8d050616343c599810b01ce138c27985030a0a2d1432f843502fa2d1c28d8ecf0eda09ae382854082fb343c012803f0616042c682817d167a08045a6827503da2ce2100c4af0baa2e4a0bec26b04ca2d346768b3a82b71104368415584de2cea020c2d301d20c3a01fc44702fa2bfc0aa842f0f562d2405c8041168a3c9459c8147014e026c249803f00c22cdc00d84270b12056c100417d82aa1eac5a48041168a029c21b8b430a0605f20aac7ab16920554249844782c62d2a0aac60115fe01045a284470f562d2405c815502b63c9459c8147013600fc59b820198260802300c60102b7019c0ad8b328c031eac5a480b902aa3c9459c81470efa1dd205cc0b91e5d05562c48041168a055457f844700822d143d580a7084e1f4c5b541558b1201045a28147014e342430084270fa60f545a38b4300d60552684cf2516721df61398f168c0301042228b4482ab00c46a040418f562d240aa8b35017a12440ad8b3300ce051c7928b3900a605845a082730f3a1df40b18b4b0aa201046908afe80833c9459c80530f562d240aa8b35017a12440ad8b3300ce051c0b08b4104e6339c6848ce50136115c698806105fa01047748b4309e610c43004d319e4a2ce404d803f1a610f7624e83dd168934c66988b368f573cbc3d58f1782c22d021eec4a109322d341ee8b468f571eac6a743dd87ba34323d5c155166a02d40ad8b3300ce058c5a580a701363cb47928b3904e6014c0a386290c6e1eac5a68f170e5118e631c84cc9e67068c1174741845e11cc19a87409e6302dc797c20715fd0c261848b409e5b11442664f1984d63c62795c1ed167d3ca605c8d409e4f12cc2164d61819e358278cc1ef1679353e59e8bf384062cfa597c33702511e0634f8b4a8b3b039c74144c18a122d2a25fc43f169107a659f81e9166d0d362e2822e83f707ec59b40cb819602aa05fc26704da2cf46a78b3a81630de4597405582c6041a007c19104ce124402a80bf013e12d42578b4b168e01ac0078b35029a15443ce877d097e10c40c68b42801f01ac2488055089e003c3b78ce5198a339c0e9815105fa02c4599410d889e015459e80bf005e0164365876919a20d3459c826703221e8c0e98b4d05fa12d42578b4b168e2e44767815109e60434599434d889e2cf405f802f00b21b2c3b4848d098216243c08b4d095e2d1c0358ecf09e6) (ReplayFast.packedGroup 6 0x1dc466286d501ae0012007c267051a12bc5a384b51696025403580b9091a02a401f800f15fe00bc0868d4101d3053459a40d785fa0412065c5630b0d023e5f98b3d167e032c0f88b3903fa027406b8b350c6e12a4018803f08a21a24047812901d22d12094c599081a343431385c307c217a42c340e981d2162431385c30ac6041c08284fb0a0a0c1a074c2671e6200c401f81050616041c5a084f30296002a047c031011e34bc5a540d781a2032e31b84a91e590306018803f012313cc083408f893a2d1422083dc811b162c005c00b1dca106a045c4a70a9d0016002805881133b1c002c00503a5014e7958b388063022c0188b4d050a2cec04e827f167a0a2c5a08b3f01ca2ccc19b8f31007e07f459b808d163900c60458031167a09e413d8b3b1672014c38580890b12321a044c0530e16022c0188b3d04f62ce413c8b3b032a165c0458031167a09f42fd80a9004a10b4284820480a70394599808b00622cf413e8b4104f22cec19b827b1672065404480a9011e035c0128ce9199e085c09485c50b8e14542398b46806300c459c80e51666022c1438b4105022cec19b809d007e014c046c39d073e061459a40539e622c740f440319e62022404580a901ca2ccc0338025011a2d2c250803115fe02445a280530b12112421340539e62014a048cf310b16014e60981fa8063022402980e51666019c0478ce719ca1b9c662803f00622d142c5870d0f6e004417e841b09e6042a018c08901ca2ccc033808f011602a401f8031085e140c12940318eea35042c48031081a2d0a046c025011a125424f8b49168a14240ad408d9e623cbc04480e51666019c047808b0152009401f808d168a162c3db82fd19b10236284842d084a162421787748113022c054809d01ca2ccc07480e7011e009400e803f011205440a4814f16962cd45a0863b040e1eb41438b4d15fe2cf459c8091168a355c3d1842f1692133427f8cfd0c7e0e12045c0e5166603a40738025011a05545a2808b02a22d2c048c50903ed022e00e803f011a02ac0608b3516da032c5a68d61167a18ac24a80ad01162d040488b3901ca2ccc0338173031d03060658b4d04820394599814902e603045a380cb169a007401f808d015602b40488b3900a6019c04780d7004a008c37286e719a61e0c64b860d167617143a0417382aa2d140608b470b12140c773415581822d1c0658b4d003a00fc04680ab015a022c5a080911672014c0728b3300ce03a404780250b16127c1008b3502921b9c0aa878319e2171430640c181962d3400e803f011a02ac056808b1682024459c805301ca2ccc033808f01ae008c24d8173168a162c1008b3502921b943738155192e334c3c18b4b16762e3c060860c840302b41038b6d089e355c57f4173811a03a4073802502e607de2c9842c82e7032c5a6849b003a00fc04680ab015a024459c805301ca2ccc033808f09e614245a581510a3609ac372415580ce1edc17e8cdc8197007401f808d015602b40458b4101222ce402980e51666019c07480e7011e035c01280230d3a1a7c32f8b4b02a2032c5a384991722146c37286e70dd21ca46698705198a1dec5c78541066a13cc0aa822f1676325c62e858905fa189c1cd8629073a0a8c14b8b3c82ab17142b484611e4e0f4c5a240cb8baa33c2046c091167205540468b3b091a014c0728b3300ce023c0b98b45096212ac2598b4b168e2d340a8851b0b8e1ba43bd80ca82e707dc5a48091167205540468b3b091a014c0728b3300ce023c0b98b4d096a12bc5a58b4702a2146c3b54173832a12340728b33011e005c386858b0e26325c3b8815102e62d2c1e984ad168d07de0aa808d1676123404f808b1682024459c80e51666023c00e84a505da129c5a28b4d1696162c0a88c9682ab022c5a0803f01722d241038aff016e02d459e8b35076633f2046c08b1682023459f830b075d023624680911672014c0728b3300ce023c00b86e50dce339c3748cd3198a33943bd808d169a055425584a3168a2d242c58b0f02e7123404f84150f4e05ca0aac0e51666019c047848d01222ce402986e519a61ba43bd808d169a339c672809f01ae005c0118b4702aa08bc19a8b8f169612c42538b451692162c1e98d43082a05ce57f842f00c105565a3848d00ce023c02986e90ef61714065851b169612c45a283d308b9032e246845e811b123406b8023096612d42578b4516962d1c28d8b8f07a6032a045c0911672014c0728b3300ce039c04780d700460d9c0a7808d048a098c669808b091a12cc25a84af0dd22d145a58b470ef6146c5c783d3066e05cc230408b84c6334c046824501ca2ccc0a7836701222ce403380e901ce023c011808b0b1207dc5a2826f1676055410085c50bb22d2c5a3849d0a361eea137c14f011e035c0128195066e325c6438129092e1c2c28a8b4719d211cc2e28216840305542eb82748117007401f80ab04c6334c046824501ca2ccc0a7836701222ce407480e701ae009401182010556022c5a3826f02aa31b459d8515165d022e012808d055609140728b33029e024459c80e701d2007401f80ab0402098c669836701ae008c045815516760cdc28c81288117014c2e2869b0cbe175c04542ab811a09140728b3300ce023c0a780911672014c01280e701d2007401f80ab04021ba43bd826319a6)) (q (ReplayFast.packedGroup 6 0x123e3328dda891b0d84745446186b2327222fc5491bbd0f7e2f88d1287ab0f541ef413b8a4a04ea22ec049195103de07b82050211116e5908c28889f113c0b8817b12c9113e6d688d0889317ec102444786d2105a220ce250c4d10f632e86551c0e148c642442d864a0e12213c7c30e920cea1c2c6af0709106e30b8d448307151c0c14419823214b20f1c1e3034d105e162866c882b364c700441396e61a0a206c5610d690f8621883e08813136c0a78e5c87c3155c2c6412586c21acc09243dd8cc62fc41f48cb70f863ae43e042e38af62ef417143d3895218e21e4c46d0d16178c2f086590d2a149a1e1c5490a56149c0ae86550d510f0605585470c3e14ac29380090caa19647038d990d522c4c2f243b78c3a03b42f285ed0e2d0ece33b8e86875f08940d342e3857e0b8a143c28703c90c8e191805c870b0a54352434d87060a5470340cb8bd2032a1a0c2c50f790ce62a28f1c866f06b43c7873509aa15ea187c08f0cb21b5a03ec23900f90c3627f8e8e86130ac41e4430789fe3bba182c14f0ae6326400c80fc85db0afc64842b589b211b469584f0855711b469540898ac6023c2fa80cb17c6065c022824901110a8e7518f1b08f90a5e3318cf8852b1abc1e183c1170e1a8a149c17f08490a063088d4484f719cc3524279997e1a9213ac161050e0e6a007c00f092230c2071c0e31b4109be2e58bad067109ae197887084c714fc0e480ce84a7037c098424581ea04443768ca28483184410bc6750d5a1a8a108c5e308f6097a103c5eb18a908060138227045a0a1468141fb88da093a0fbc571011d07a60b2874483cf17b4110835d04bd075e30886a283a70da40b78b6e838f185425c419f86c639f20c9c3ff09e1063e1af8ed500923b5a0b9c16f01ea35e20a8c6651572199c522866315a605440b985ab15a2300434686490c8e1a1c6eb87c303521e3c39a8eff0af2285c1f48cf505c105ce0a88667148a3514548836711c2110c0b7898882b705bc22141558d0e044436287ca82a317ec0a881550c4a188c30b8ad715aa063c0b9868b0d1a1abc548815b198d063e42e8667148a19243238399070e02ac548818f051a0a3c4f085ab15a202040be8a1717b606a412b820b1b16172a0c7c667148a0e1c54883671c7e18ba0b9c15102aa185c56b8ad50cce29142fd864702e6063c31787b10f3e172c1058d3f14d2083475789e0831f19840be89e1030a0a3c548417d86c606ec77f417382aa18940a8861715ae2174311866515723c040558ad50bf6192450b817d152234dc316862f096e0a3414789e1010216ac56881730bf2095c130835d17be121a0bec66515723c043338a4502fa331a0c2c35f058e3b5418f81e7078105f642e80ab0c8e1e6c2e5820b160e29a41068b2913c105ce0d48bda82b71b0c317828d051e278474685ab15a1049e347812682ab198c56941518cc61874569414f804a006c07e414d87f2144a0a4c8d90a62236a09dc15f1c7504a61fc848a824b0ab41e041238ad2158c2e1410d81a6316a074c2bf035a0c141068d4b02760b8a06bc5fd0c59033e2fb8586818317ec76640b98df2049204ac5ed0442178a049c0290ae20894047409181f637b4002408f88da1cb2046c1c701f60be2044c085013a031c646822880a7397c014403f8d1600c6241801189120036063808480170d7c76b400789f614140cf400585923b62000c005015a081c57f8051006200fc04784f3000e034c0678b49166a00043b4800b020a0c3459f8b390616140c5a08b45029609cc21a8d3a8017001400380d31692023c248849309822d12000c00700a61b2c0028007019e2cd40698b49011e13cc1038aff0a0613fc5a28b4b092205340008273167e05f45a04007811e023459e8f251672099c04784f3000e1b2c3b48cd10016003404a81d50022105a006c08f09e6001c365876900162cf47928b3904ce081c0028cd100622d2406a8491082600440e982fd1b1d002e00386cb167a3c9459c8267011e13cc1038aff086a2d2404a84ff001a2d2a003c031007e041459e8f251672023c27982fd000e13fc5a5400784ce081c57f8005093a00040a68b3516da113c0078089000e0edc3894001800a02b41038aff00a2002c04a8b49086a1b8c000800e801b12743b48005015a081c57f80510832106c21a800d16da03a43ce408f806200fc083408d8a062d12002c005168a00c401f8776800b00c401f800501260232002c031007e035c0028b49040e2bfc6a78f311e4a2ce41338095011e2d340918433168603040eb8b58811b024404640958b160252046c08d092e02e45a3408d800a2d246a78f251672099c798808d012902e60028b49040e2bfc05c84330c0d02e60028b491a9e3c9459c8267040e2bfc7988d57012b023c5a64005880a353c7928b39040e2bfc01f87a3000a2d3404a8b3b00e20a1405540959e4a2ce40ca80690922081c57f84351a9e099c7988051006200fc04a80910dc50256248820715fe10d46a78f251672099c018803f012a074c3898cd10d963b1c003810709e60eda04ac2fd0ec501660348051005e08cc0c980590d961b4c68587311636084404a829306da17fc3ce409584ca0a52007c4351b8900165a28b39000a2cdc0078b4d0f463cba002c2670172182c5a684af168e0254018803f040e030457f8ecf0ede) (ReplayFast.packedGroup 6 0x25b426c846912b2247c15f87ab0b5e241c4b984290bf2155c60d8bd30d2206ac0d78411081e045407784ef161635e4229836d06d60a446a08b0c822b2dfc27880f307d215e43ca8e370d8a0a44598811492b325dc1638eaf120e0a3c3b7cbcd03f207bc38080f9076511262898aaf089225c43b789588a5714ac1948aff95fe144a55ac53515692bfe4698aaf0ede11262248535156d112634387c30f3e14cc29a8aab11ae0ce42a2853b02b62acc22c83670ab211242e4476f92f225bc447868717ea14c43e1836712da1e7c19c85450a7625d43b78204955f25c429a8aae8a5714ac550c50f0c452a264b7888f0f5225aa295c5130ef614ac469c9590a6a2a22295ca3b11b21a1c3e1874911a614ac19d4a3b926a14d451e48d9929214d453248d38d0e1f0c3a48df511b20da419d88d308852666106821491b324d42998a3a87370594704839a8ef71dec55b48d3827212ca44ac299054e02aa402c65f1b4613a424147e18d1a1a8a3eac6730c3a1aa22e5c6770b951f4e3fe8ea28f7f0fcc01447bb87d21ede2678c648f5b1b1408844419ba63384220853a8f5706b4671857f0eb91ea61b4817b1822105a3d3c67715622acc0f08ccc8ea711b43a947a394223c344ed41db83b630323cecc510e310a4e32c865d05250a8e1f182a2887b10f46af85268f073a6c14fc2b1053d01de03b813105ae312a20cc45908311e0635687d48efb06a4581477b8a6a25e2399c1f90c8911be0ba8ce2878315bc71a421b8e66373a0fdc5f10d5a18440d8846d03f611bc3bc83c304360a7465083c08ef317c4308846d03f6081c11586530506075a3bbc6cf0b4d11be054809f014e11ba3bac5eb08da384c646452b823234ca004c0090a551dce2fc8c78885b19dc2164771851e05f44ed476f8bf61f823b6c6570cb60b2c0eb87470939106e558841b14791dae1178efb05061a8a34ac6ad0d291da62b48ea08d6317e435847638d9e3a823a9c5eb18f510b61c3842c8e131b0c384862e8e83194c0eb42958cee0a522f2c5690c3a1792398c6730c3a382c63d469f8cb61a7c2ef472f80fe121a04ac22115420252394c72906961b5a394c5eb08da1a7c2f0470f8b3e1964387471d81de0012389c7b11c651c3e236808f1dea14aa1a4c66f09b2374c6d28d2d0a7617541a4865e8e1b247c0d6897081271b5c0968092879317b411083c907951c1611c865e8dfb187476244e5836a39642b784e488df11bc1e046f999c638e471946f78bd62fba060c20b0181139e30e8bea825f11b42cf852b09ce04ba376c0dd020d16762ce81068dd315746ba46e58bd61c1a371c5f10b85145e28b82f88dab17c475546d385921682368c5fd1c651b2e66886cb1d8d145e32e84f081b719fc289401381b6145c00944138cc617f420946cd81de336a35dc3631b8d1a6e25b86308d2b17cc75646478ad218746ca463f840e19642cf40e98f1a1e5c67f87270e7a03a231dc4d90df50d361ac83831c3e0d322c0c7530b0118e625684af1b3918ae75183848c4b0b1415f89f88c470c1c6a68da48c2f0e6478d42a385463a8c10b460f8722075a306c06500d62d52305c35d069d181e62384f089cb197c27384e50051172e347868b072237f472886a2876b1a0c3e1879f082608cc2e541458cc60512067c563019d09b607a8bc2842707641044195832a09b41094057876a1b3402b460186ba08843df45e986c62f2a2e3c13106ad0d260ae834901d5169604d80a7099916861c18359069d166e138853a816b00f438e4057805a02d408780568b33034c2664297835a0a5a14acbb9070e0c7c14a459784423b322c9c48719ee120a2c5ce930a9d033e0df80ce8b0f087c2b88e98834f087c0d342938526169a285c1190a151546202851284af020412b45038a6a2882202c4050a06143c6f8451982be04ca202c551080a2f0c28c4561932a14cc56845518a060d8c5ba453d89521332202c50306c610145ba45399cfe00a42b88be8880b0d8420285031b2d101628684048a173b0c1d144058a16140c34684050a7214f42a0853101de24e44b6898b0d0e19f426b84f10f861f241f48bf50f1e1b0c1b38be71622263c12089908a8303bc62c453d8a7210142818531112514e629a84058a06101421cc8e10a662252202c0ef01ea135c278840507fa2652202c0ef01ea142c49d896f0a7a043c26b84f107d20d8434387c30f921e3c3b98be7087226642028c371dd607842b485391b6914f633e868d08860d9c27f86a48a7318744cc86870f861e3c5f38c591329148e4a780f511791466281835d1be9142e1ae850b0a0637d2285c50306c2365c284c2c506d21b1a00ec01d01f9141653d853512ad140e1ae84aa86770da419d44fb81d6326c09744d588a2120a260c17b02de253a25fc1ef033a095a007cbd117a62c345e08bd718d20f3401c800e88a71a3c229803b0915113e2278a9d133205bc47644b991de234c0ba889c8967223c4ac817b12dd12ae27f80871009129e32b865d1e65129630e8b628947199426885390d02393427a43b78ad20eda234c4691ca9127e1ae8b7087a7034c1e94275862e09d20ebc6ad03ad02361b1808c846b0c9411a419b83363bb21dac135076912762f38eca891b17cc246445388a603321f1c67507c512662f3860e892f01945a8449387263aa2248c2d31d05))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2e07c8e6a957b259429a8a9c81ef16c406d80f70b620b1c596832102022af403680730132028c09f84cd024e12142778cac957b396455e48358a66228a2b0c5610a6214d44c547d98cba397452846c793de14d448940f781ee18962d880da89c31f343b087c90d863c3a224c62512a103de07b867306561ff41af8449059a2c2a0e9c7631cb20bea07bc4d701ee1d4416488191be615ac3b1800503fa2e5207bc8350fb21b1c26b8b0f0cb60b34528842103a603dc1f9846909c237d422c86870f861e7c10a820d12f3240429a89be81ef108433986670d022de43e183e90f3e138422c8e6d0bf603dc2d341d393b6134c0ea84691b2e25e40e9890e961f135c33988191be616442b5876305ea1a3413ac3070d4103de13a80f694a30b2c3b181931d0125064a08a50957b135c40c8df305ee15ac3b146c78d8e20d625589c08d8f1b1c3ecc13f106a365c6fa897906d220745fa87d88d8f135c36388b385960b3417381931cba00a2363c6870f861e3c26b88191be615ac3b184f107d22f9c4ed81d5058a12ac36383691b2d1fbe54e8ac1088e29da385c39507262d9a224c67308911ae62348e8088930cac64186f503821122336cdf30ec5105e4448535116504e64bc833b06d2369c09c84171211194618184d28a9734f42a58ea281e703cc0c8455f8fde2af2269c8e90a6a225a181c303132a2584298817b04e6262a181c5350a662a645688db704e739143a741d592a214d453941918e7e19b4181819104e6075438586b90abe134c3284b0b870a0e2c0824237858a08da581c68b0d1a0962529c53511dd250e52985351285087610e8c4695ff14d450f4ab987f2143455c8a1f149a26547068ec111d12ae629885351316249c55c893c95b7266c2998ad695731d3c0778c6e956f19943338a40843b08740ed4ab581fa00a41f886068a9b153464a4ab38cce198c52b40578a36015a129c25317312ac63568f0108fa085a557c3951e35247e331891e87f70fec1f88e80948705bc459491f8cca199c52143b5876a247a544c93f0a6a293a03bc15f00ed29ae29a8a9893b724f429a8a4c92ff2ba429a89a092f3083478549779cb200124bac0dd00a925ce0528e088c370e5c30d8eb692e314d451248eb8a6a23aa4b7c4db12d713744acc1c5036e00a24a4c5650ace1d8a1fac08509150ec61fa8d7c87530ea41d849358ac639ea483ceeb02de05d447548d98a6a2a6a46bc4cb098a02aa469cc9901c1223e56d8533133d21662fd8eb68fe7326473d47ef8a6a25fa3c8c535124d0df61ac837d0f2108ae11585e08f5b136469547ab988e197a3d3c4d90cbd1e8e01e84f0871f0e5c055438d871a0e3c0554795880a097a3b1c0fb0ec51dde2998ab88eeb14d4448477188b2358a3b7ca990a6a258225acbb9096a35123b1c0f900511cee2998adc8e1b14cc56d46258a6629aa2c5c9610a662a4a296c37d064a37221b6c67707220db420a452b8a6a2baa137c36704dd13962488e8681c70cac5ca82c9190606d40e080e301f2399a24cc46b007d106e09c8b6e87bb0a9476f8d70856f0cac2f440ed8eee03b208ac1a3045903a608a85bd01d10a5e2a78278827b0e0c1ac8677177204f46a24185856e3282074c0e90ef504f609e8b0681d32bfc0748969022903a65578aff022a1ab414b82fd0cee0a041c38235030a0f7429a8a6513b6106c5088ab30aae06b4074857a87bb04543568aff0cee08d41c381850e8a0a044ba890712e61c343318e4e852f14ac5578aff022a0f74272873b11b214d44ed8aab0c4a28f4508858b035a136408c857f052e34cc29687a1093211644cc8ab287bb045457f8aaf0e763b241ee473b95fe1b5408a452b8a6614aa2c5c2c513b628440d68297178e340214bc9db15620a5c508452b8a6225ba24cc5e70c2219cc2b4876309311396764811487bb14ac48f43b58a6a28420f4cbed03d2162a198c55707b90c9e447853511ad0bb61068e42822b0ed408a82fd154109160b8824485c70cc41a64115822a0ed433784e5155e28ec3b98327070e35141a6850f1c7a236417685350a66284446b89db155603d40d6846905c638142aa85590aae1e9a176c8d9123e25bc48385310e1a25b415f82ed1c820fa43ba897489cb139408a429586be2ee46318294876b0ed438fcab512ed0ed655781150e760ed438f8535156e1dcc3d1471f92f2247c33382bd0d063c343e189070e6a31e42f689750ab22de4383c71f0f790ed639d8aaf022a1abc38387730bd61dbc29a8533156e276c5598aab0cce15641da8c528edf25e44b7890712ea199c29885591c9e25b41dac3b50bf62dec289473b955e045427287730e7614d43d18ab68e7728ec2728979123e08d4295cf0d120d13961af84e50a6a28ec42c829489cb0d7c3f98295126912ce77e86a288a7135c7334115822a234a224c4eb01f239921b6c4e516ed045608a8aaf0892143c2298ab50cde1aac29a88d702de14cc1ec8aab13b613643d5836d1421114e224850f0cde1aac557811512ee25bc259853107b225b448384d90f56247c1b6c35b059230147478b9886d705bc67142918ce6399208ac8d315fe14ac0c48aaf022a2ad408a850f0a6a299446b816f0c460a4450880f518fe1eb439d4291858e1dc43b741158a1e1aac4a489770fe21fbc4b7888f12d612cc54489350a62) (q (ReplayFast.packedGroup 6 0x3c5444051923214d44fc400f83121a043e1878f17ce0fa443c803903521e7c14d85590cfe0ccc21787cd0ec21cd40d586f5074e133c222845108ae1ef45e980bb001e2c34161840f00a1044e01b810b926614d451c40f18aba19aa01bc0db0b76036c312891f0d021f2c3628037021603c417781550d021f243cc836f03a210bc3e586c50f821e143e1879f0f1e21e45f3829b00720fa409c81670d021f243cc836f03a21f2c362811301de1d3c6cb413982d62232078c10b01e200dc06d8625123e1a043e586c50272051c0aac3f90ca1051e48f86810f921e641b781d1085e1f2c36287c10e7e1b0c3e1879f0e6a1e3c43c8be7053606a401c83e90aee05540a38535114a1b44208415582d205dc077874f16e9051e44286d10b7e227209cc6810f921b0c09c853513ba1b442df8ac28273242436885bf1309042e4bf8abd0c4a247c07882a50e3200dc34087c30f1e113c6d3810b056e03bc5f883e90e9e2702085c77d027103c6085862501b600dc07881551571042e33f862501b600dc07881550666247c34087c90f32074421787c30f3e1cd43c7887917ce0a6c01c857702da0dbc0c484bf08a2115c5eb8b0d1e52051c085416d8c4a247c34087c30e6a1e3c5f38577124214d4509415583220bbc3b781bb06c610bc48f86810f861e7c3c7887917ce0a6c1f4803902aa22340b3c5351195055634087c90f320dbc0e887cb0d8a1f043c2816b1162044e0aa811302ce05b46a0416b92be13dc4ae874f01de0554089817902d63502177c95b0a6a2a2a0c8c91f05de064426986810f961b1422683028323247c34087c90f320dbc0dd81d1085e1f343b087cb0d8a1f0439f87c30f3e1e3c43c8be705360fa401c8177032214d428485f9117a1aec1058e23082316fc4774191837616fc44e81450826082c1468d8282ef111c0c8816982aa044c0b481771a810dbe2ae860308221632177c1bb085e247c2af83630d021f243cc81d104621f343b087cb0d8a1f0c3cf878f10f22f9c1f4803905de14d428b88db0a1203bc2fc816f14ce045c35d83a70416388c60c42ef8d021f2c362889112fa231c6d3894b1c8a00120e8c55d0c0a0742078c0f10e320bbc4b287bb11a10bbe078871918de237c0778625123e1a043e187350f6e34740d780370aae19fc19980db085e1f343b087c10312113c1d1866b089a1114228845706e20dbc268874f17a62f5c586886508223ca2078c0db0c4a247c34087c10f0a03c417788d1089e2a740aa84f7089a03bc3a78a9485df189406d81bb01e20d8c48f86810f821e1439f844f1b4e04e417780ef056d0bbe00282f9109a1fbc27b83fb0e9e29b215bc1550a6a23b209cc89b0e3a2552078c9830a6a2b0201bc625123e1a043e0873f0f861cd43c782ef006e03c409c88d912c504e609c899f0a6a2b9a09cc6810f821cfc3e187490f1e21e45f381a907d204e4475819181de00143a78df4806f247c34087c1032200dc52182b70a0506464c08a150f762372078c625123e1a043e1878f0e6a1f0439f82ef04a20d8c0dd888111e6258c4678855154621e45f3803911f203bc07882f90576064247cc15502e22a6a479c625123e1a043e1878f0e6a1f0439f82ef03760d8c47c899f11e62b1c0b7871c91f32f9c1f4851701de23ae483815511d62262440c9810a6a2afa177c9a7154e2bd444088f9150620dc0b7871902aa294407781b503822e5462382ee945337343668ca2806f0944479803714512b1e563844714f92b3612c8261187e3b7a541cacd088e2a0a0a1c14319c52c4e68e8c6f0d9b06a436640379a3a00dc6374b118386252635a8f051292336a528cacd11f22a9c223816f0e3a2a0a521c929056e267a4cdc3e904ab116412a84829257259c0bd899a84c70d8c5f0826301f6145a3dbc9a111ea20dc38c45779a3a0fa42bb87b691bf260c07a88de8f131e246db8d6b15311c7638e815487c317f41f080d6916303bc28b48a98cba29420c2c5f10309038e3a880e2812b0d7404a460d80ce1832132c0991ba101460288b3080b3099402c43818ea20e02249c0a509251eee3338ec084c72f6413146e99ace35b2334ce1f1c51156e33486e882133b7408480f389ba13c201bc0370e7e0af467780f287d70fac2ad85788f13258444b817b13291bd655c82b70d371654458893302e228e22cac5950a6a290a2cac93b02f6222225fcdef094f37546b48924856f1a1c3e187350f1e15643dd8be6854b1a1c3e18735054a3c3449589a0854b22a448942998b2a0822149cedd02120b3437a42918caa0a4a0efc1df0532082210ec5f90102341a0cfc01b0106012c6d7419d8bf2020c025826109160a3434d40f781ee06ec0ce800505921d441b18be101f60874148419d81ee06ec2d8819f06560adc152819d008600f425f8208845f098412f8299045d067e07b85f91e0e06ec1b18be10c4a135c0cf8cc901f6348c2298a5108d210841f384590f1106760dd8d83033a129a3c4c5f902fa06ec1b185ab1b2e27046fa86870f861f343a4879f0ec236444ed82151cda082c2fd87891b0522ce32e88b2894f21c40dd8209007601845e7809d094d067e1b18be107e60ffc7408d2509da067a3d5c6730f5503de2d580f6961f197426e84db1cb20bda07bc5ad01ed1eae69187aa8b030b1c0808b2d1cb10bbe0d482ef0b01) (ReplayFast.packedGroup 6 0x393c44743859382393c0ef40b58656017c0da81c10ffa0d7c14a805f1cc6038c195835f0ffa0e141c58389038206ec1758bf901690fbe35786e4865b14cc4f340b587de02d217dc56f03390ac62388e20833b11ac39640b5807e130c227848480bf0cac1af82fb1902195c32d82cb0ffa067405a80e300be1974315841d07de118c1f3428788d237c20cec0e30656320476a82cb033a08242d88286852714c4451419d86560d7c17d80fb05620cac640865b0cae19743fe835f01c63a041fd862b083a18e41f340e38526143c071417f8bd62e8411c40e381c61b5414984d706560d7c3fe819d0a02332c07c844d065a1174175817e889b108422640e38daa038c19681c30b850cb64a485c281c70cac3fe835f033a0a4c26b80e3089a0cb423483e708d603dc6f8444d865a206416682cb03a50a1e143844d03c9115e2b48818870317ac244422d845208b404e80a501520e02227cd1f1a310a4e1498512889b10dc1df42959d020a52113c285044d110e2ef85e100e608e221bc09d014a061a184cd1706120212207c45b081e308c592419d89de0fcc0ce4431915239aa196c65b0ad615b414ac76305e90a4e19682950525108e58b8b831ba510462dc80e8881f307c2188b1e87db37dc57843eb89d6197a1b8c53f1cfe2fa20dccddd0d05011666d8f0507fa17d474b8daf008a181c0dc8085013e031c2398c8e86df04fc40143039346047456e4301842a390c1e7849b07d90bbe3318665151d0ade0a6874e84a719dc12942a5835208fa14cc93b0a662912134c1a919b5072e66d83fd0372072c30342638a6a24b212fc07100da097a12ac5f300e201b478a825c84a71ab4352420f89c20816487853313c5077e39d89a283a30dc418041c986d20cec09a8b6e83570a84322419d91520bd20c8c835110905a63bb897c822707244a4410b87d2332201bc1711399004e0b7892a801f004c4a081131622004c01b810b0d0e1f343b0869b001e25e46718942801f044c01b8013001e042c34387c30f9a1e3c3cf869b0ec2276c4bc85f117ce21e426b83a707d208cc278821501f61164244848309960212089c03700260624007867f06661a1c3e587cd0d8a1d84089869b0b6e16ec2d5897914760ff462c85f517a203bc0a786d917a6042c2198ce3022e22da089c9db12f23c340284037801e00dc0898bd90376135c131840307ee160c7408dba8227044c01b80f70339044e3438013001e00dc2db87c30f3e1e3c0a0820b080a17cc4ed8be71336085201bc00f080a004c0c4867f06661a1c3e187cd0f1e1cd43b08191006e044c2d5810b13b616542fc821d0a1a2f9c1d380e9051a05a4130803b1619044e33f800f080a004c34387c30f1e1cd40c880370f9a1d84199819d022617dc20285950a1a0e9c1468acc833b19fc0aa800e832306a40df8879127a27ec6f088b482ef14d44f741558a1a170a009c00f002605ac4e04139993236ea01bc5ad006d004e0098b110026003c33386810f861cd40b58b750a82328a089c16b1b2d00de19985bf006d004e007811301ee04e40aa801302d61582098c5351205004e3338b7907d2135c27880f90a1a393c01c8c490f861e7c14d85590f1e13cc074867502d60fac0098df506b60b245cc8177026202940538d87072a05e63138204802731243e0873f0f861d2433382c506763c2c107834119de004a0bbc67505922abc129415581ee003c286876f0cce1a043e1878f0f921e643618be702aa1bac074817712c60f844b3417791b214d41f08a9e82d71d5469941559b2e0d6c2554139801e05ac09c815502ee03dc33f85c282ef06ec1b18ba70f12110c1b3821d156104e600780f70cfe14342e1866702721a020b5c6670ede1a0400780f70a1a19fc2e181398f861e3c5f383e90f3e0d8c0a085f30416095410a41138272003c089816b02da199c34087cd0ec21f0c39a87891b4e134c0ea88370ac2243c67185450b36268a0b5c4d70cce1a043e586c50f861cd43c78be707d215dc27884a701de04440a3c8af0a6a221a089c6670d021f0c39a8147022623320a3c6670d021f0c39a8def1b9e328c45080f5120904e600786670d021f343b087c30e6a19fc199814702aa05ac09c816d95fe249a09cc5f909ae101433f8dcd194606a4077821d1cc6064c0308789074e1a4409c828d1de219e40ef82590532068c6bf8f3282d7101433386810f861cd43c7867f06662f9c43c83e90aee06a425381891992087409c85ad01d205a47598b0c82d310cc21b8bd317ae108c26641558a1a003a0a3c6670d021f0c39a878f001e14340a388ad119a0af42ac870717cd051e20286670d021f0c39a878f02262f9c43c83e90352051c2d68cc902aa06740b3c0dd01f905564b387bb141d051e3e1878f10f206a4202867f066604e601b85c28227283441b8960806f0aa42f98acc801f036c2dd8037128200dc4ed800f022600dc06d8625123e1a043e1878f10f21f343b087c90d861e7c544813912f2165436883a70466085422c8d63128504e61b18231123e1a043e1878f17ce0fa443c8039035210bc3e687610f961b143cf87c90b2a145c2fc83a7074603bc14682691b063a3410585fd042a306422c81171ac622da007c113006e189448f86810f961b1400789fb127a22d40b780bb81ea0442007c113006e036c312891f00a2))) (q (q (ReplayFast.packedGroup 6 0x574052817882670ac4089805f007e0c840d381330bf23c1c1b181bb11660be46f884d91a5611b41dd8295054214d45778ac514f6295457885fd088e1c243a1411382260ac601f82b107df12ac6f84091836215c404842b189e6017c1908213807e144c1fc81a71be20ad410983bb056212fc15086f90a6a2bc42fe8aee87b7026403043c19a560f9432f4385858e1c040da81c303820e12107c1b5041d042e35686110216075a1cdcdd307361bc21d9c67700aa1a921cbc03f1be10a5e04d809f052d04e6271813886df10c44d642cd860e09e2158c9c3093227ca150c945130e255c3d4899c84eb0da44e5421798ae33043514213918a23f445588b911aa1b2447d413382662a920f6c6110d5a191423c85dc834f2a1447e8aa914ba2b3c3d48af282bf174c13a413388c62bb2066c13302ba057c352403f80be00fc0be81bb06c6003c2f68f07019a18740d383fb05e50336066867f03da170c01f83630376069c17982cd0596017c0be800f0bda3c1c0e982b108d613520f6c695007d069e01f805f02fa003c2f683631e0e06ec5f088b3011a08e410b81ed034e084a10bc03f00be05f400785ed1e0e22cc04681bb083a087c109c363189e2f8445982390052105c70b410b8de61a82066c113007d00366d78043001a0214241809f1b3d00fe588803f0b5a085c066810b1e4600fa066c0cd042e0b1c01f810b06de084c00f80210ae62fa2109c67d0be20b1c30d86ad07c6185c25587f30d2e2fec05582a111ae121c0c08d1100fe0fcc0148e5904250dbe01f80db8b7e036a0efc0fb01f2077a0b4c1691e2501f6014847100f9033601f85e7042e19dc30d86110d5a06c40eb8399019a235c39940cd819a00fa113c0fb01f2141a10bc3ef00be003c01f86110bce1ab41b78733038206d40d88779188e1a5c11382f10cea085c2788ef308ea093a1b7c03f00be003c066c5e70d5a18440858c730eda0bdc07d80f908861c5c2df80cd0f5e19042778e56819b19140668208863b1d0424e42278d5a18442628227093a194c0eb8e0f0d41089e5c08747014a153c69340f78cee0e5c0ee831c812308e40148bf9044d00fe04882c7021600fc33d81e101ee15a43c5420f8cbe13c41ed857283bf1a3c15c85730052197c2768e9e816305ec269403f81220b1c085803f0ea20d6c5ca83c1161500fe0488677058e017c22783b3035206d40e083eb06de311c32f855519320f940588dd70b16077c01f820f0d0d0e1658786070cbe32641c243eb89b21e9c1f583e51a550fae09f87a70e9e326405843b3812219dc08582c7089e1c041d9801f004215cc1f543b38216024433f81558e0203e407d8eff0cee0b1c15c876303b205541d942b98d1e0fcc5fc82b8889f113c28481a90a2e0dbe1b78dd9100e14cc4314517812214240e081b502160b1c33f8507188e03e427881010299113e28481c1012219dc163867f0956113c07c82b68a13024408582c70e023bfc07d80f90d1e141c03880730bc615541b786870f861e3c2bc83e91d3d141e33b82390cbe1e2c0ec8c46889f04fc22743c19cc238041e08e8e8613155418444f781ae32e4126436d98e60d6c3a882c706d9116e1f484b7191905a632c8e9c817f0cec22d8c408123017c007809102d2187460180bf08ae0fee68188a882d3017c007867f01220fec0aa816887f7017c33f800f01220d3e19c834e84eb3bcc351422d89b208b409f86730ad21e9c16587630e9e0fec289410b80be0c84007810b0d5a184433f84f30cea09d2279c5bf0a25042e190810b07df017c048800e82170c8402f810b0f1207544ed8da70edd042e02f8321001e19fc08580bf02d20d3e15a84ef056d05a648f86850f9a1d843e0873f0f921b0c6cb8df5069e14d42998169088e29121a7c34f0a62242c39b8990869f05a4223893a8217003c2f5850d09ae2e844598687078236ec3e185550ae21e3c3b1810b0af102fe2f586730c3a02fc36d876881230d6c3c082c907de0d6c0488367172a0d3c112825b86b61d4407d825b0ec50fbe164835b01220d9c1a8834f044a0fbc0fe800487df0d6c06f85eb01f60fba12dc5eb04b5105e3498d028123017c048841709e6004c1d1875d0f8a31244a144f397ea13cc49d89790a6638b452283391c1913ce5fa866716de38b4269c16f1219105e20b8667099638b4529889c8997229429a888481230d6c16484cb069e08941a885eb09a604b404883ef84b60fba269c05f1b2d132e02f835b1b2e1c3c34c8c04897f05ec0b7899c89370fa415a4499939622ac3d489de88c723dc52d8a810f522b2a22dc20b02320c3a227c2390f4d113615b8df0886314d45794355869e05741aa441d8bda34521f8c5f9045d0fbe3a8876312ed09fe74f827e870b02c417b435f836a070430342b980220602144c755060e34b213fcb0f09e1034e069820904033444066848a81a71ebc15c80d3091502d613f80b5051208220cec56f0402067213fc27f05710cae31a8632861317ac113c72d044e177217ac00f1be10ac61f98430852b227c29a88f084b70fcc24c8690845b009415840e38eaa096c1a840b58572141a02fc7fd06be0cac02f81b503820a5419580b506be195c17a86730cc21abc02f81bb07de06d411686d30382070c07185c107e216fc357830908d206a4228848508b237c41c289c1049a) (ReplayFast.packedGroup 6 0x327c19d41c183ce08140418e18836b155c247401381a6003c2f586ad016e30141b281c103a609ac00981b50d05004e069800f03f609ac3e080d3001e02dc13c8535002509ae356861104820f8c2a6839302a907ee47f85351361074e069800f016e074a0e0c6ad09ce070c3a281c108ad074e7868b74816f18440fd82070cb2194c05b81d6836b09ac4fb41778d5e313a069c00501a5046e6468be309923352069c77302ee17140da81d306b2118408d8f0d01a6199433389ba81a706d40e9835902ee1714230811b0cfe3c345bc822d07d2034a0e9c1b51e1a074c333897883a705dc0da8f0d18c204c609889c6836b05dc2e2867f036a0d64230811b13ee2de41f48b7501a725a4069838306b21abc26c845f087a04b43a785470a2635dc02184850992061c6b781d3078906d60da866700a106d60bb81b50d062de45ba87c307d213643cf84f1042a116469541b584fe14d40da89b084ff246c10688fe84d71994333826b1375096e2df80e882ef1dcc143827f1e1a05dc12d427f9e1a1abc2f58bef045a0ce4236827f18f61e4c48f8cd6850f1c642f586af17de0a1c4fb86830f861e3c13f8b74850f0ce45ba404592362464491892912420b14022427f89b211b415a8e2107d2008c184857884f327b44df89dd03f22782135c1ad0f8d096e38c8f0d1225088e14c8535044508b611385310a662432113c9e10a6a242a111c5311271087e356821283c70b540f1421d880a0d92109c5e71735084633b861d03c216c405a420f8cee183a102c377195e337a100c929145626d42378a2083f3155c75a41ed8e9e29a20f4c32503c201520f1c571075d05e62b6817883bf15a425241858d6606120edc7a71009074e1d68782827b04f46e541c38bce07a20e0c3470d3d02de394870e80b302dc02c415f98f6057c2f2415d870e0d8416781a702ba04320ddc221093e35420dac20d140106ae7388bf8834f0b3c7478350834307641d7417d88060fdc1b840f381e6041a0bcc2d103c5015673b805482bb15145dc41418a8a38ba099c5f704c1046e1c186751c5e34f42a28076822b0d74110821080f701ec3e7410d9b261dfa07dc21f042103e61bc8096814b19dc0528399096503b61cc838e81c7026c70d40d38276357a05ac56901d902862fc808108f602442f0409d844602aa04bcc7102350246310861f0155017e339861d09ce1a8c02f8e0e811b1abc1c48eb0810f0ce433a84df0a8a2dec352828b0c4e12bc27e405f8c3a15a402f408581de00fa02fc41f095a0edc6ca404589a2391a01fc7250089004e48685311215001600280130ea20d6c164803f064219ec0f08cad1dfe03742c08e86807f00142d7805e8027004c287803e80bf0a241cb403f8266004e00285af00260e5c09f803f03760d8c4388be1059611a40e9403f872e0adc1cb84d9000a19cc02f8115027e03e407d86b9007d017e1cb822d000900fe0028d230ce61eac32f81b503b5004e01f801305ce1132009c005072e11a426c82b7027e19b2002c0050a1e0234002832f002631cc0da82c904d62e5412d80868027004c02f8085010f001433882c702fa0cbc2dc80f91d0e07640ef81eb06450216002805f0ce216f4009832f195a1a3c2e08ba10709017e002866f0d5617042de80130b72017c7578091010e03e407d84ef09d6025c0da82eb08ba0f045fc839b052e021429e8484812f004c002866f00be0cbc0488087012e1a3c07d86ab1d5e17042de82f3059622a4234839b052e018405a4097800a0cbc27585b90b8213bc07d86ab1d5e19bc2de805f0d22080417882e903be197c15c81a1001a034c1048441013a04341fa40918cde1aac0508c6304f1021e002832f0b721f6458781c28027001419785c1011a16f416385eb1742089c002808d0b7a17ac2e08ba1065e16e40748423058e03dc0be819d00be19c4380815d161e06a40fc8e5917020fa432f80ff0aaa021c36b80e30bf6365c0488189012e2f345ee80130971025e2be878f0f62025c088cadb0a6a14c44c84097851e18b425d809681c7374c2f08e250a9d025e486853313c102460c48789012e2f340718a9312c229845468aa3023a0242071c28f0409025e53f8af706062b24048c40b173d02363118005812200141ad8eff03820c840be8e0101ca0db2002c09106b61bac04882c906b602340dd80e300090236046867501220b241ad84d7012e1d545cc4097807e0ce46f8408d812e0e5c048835b037608740a682c9011a0d6c627851302220e541c9869916ce119429d41118bf21d4469f86e91a6a08642618e84812f017c01f83bb007e02440a6809701de0a5425f811306de04446714113922e14d44f941118eba1bbc08840978ea20d7c0024091812e044c35685f1012206ec1b1887102820aa432b865b05961dac0f6826082ab17c435686110362235c0d540918226055433a85f10d5a1a5c25584d702f203e407d82e9057236ec04884ef001905e608981550cea025c2db84d702f2069c0e1c20f05ed069e3fe87d882f319d4356861109fe1a820aac4f30227025c08985e910e20b2c01f85f91e0e0a1c3b1411382aa070c0da81130cee0b1c1cb834f07d50576656868f04fd05564a4803f0226025c43481548227044c099c03f07dd044e02f8212812f0ac434a81330cea044c1cb8339012e137c699854509f6)) (q (ReplayFast.packedGroup 6 0x6ec259410f82de35ea07fc00f1bfe051207bc5631ac9038e19b871281ab37f41c887e0819b00541ed40b584ce32ea056c5351139011e33786ab060e011c6d240a194b21e72048cb23164e146c584408b832e00140e6407b8bfa1c22030c35d0792158c2cb82211ab60bec3348e190b9a31f437d8e7280b718b414585c880af1014130863d0b31011e0b082cc8067055c0ac8da4805b187405a402b853210a2001c0030b5e144a001c0e903b2000c28981670846012401e804b0412103c1e986be8007076428982890cee070c015800303b219dc0e1803b0a260a2433b84090326018473f8c670052038c27282f91ba617ac2ea84868007076428982890cee070c001802b8812064c014821305f1000e28986ab03b20a2433b81c303a208d42788003008e19dc204848100521a4407f82f906ca092c050400383b2144c11a818903a219dc35580cd026e0a2427881c3046a10240c98e7f005203dc07f82f90b8a17ac6028365046207e410480d5048e11d404580030bc20244056802b00ae00b45808b190066016a016c02d16ae2da438a8b52805b00b403d805b021e2f2202bcb1517ee2e9402b8bc480570bf45c28b89171a00040158b0483f3090c1538895012238942f041d983b207be2de851283b30bcc0f0851303d607bc0f9842301d21aac33881dd03b210240fc84ef09d6103c18185a504fe392404583111ba6197c04885d704ad07e60f0851303d607cc355867103ba07640fc84e906060a1c1ff8309005107e60fc82f685e707840ee81d9046a07cc0f585c308460bfc07440d5890e03541794309862e03fc72442ff8d560bfc26e8c4709d613a41d9840f009e0e4423f8f1e85ff10243558671060630141b283911bd21bc42eb82fe860712cc2b9852085ff0b3c7478c3885f30b4c64d423580aa16ec11a805485ef013c30342358b72144a02ac3250cee0e1c5dc805503de0c9433b834d046a0e1c5dc80550e2e07a425a83bf18be0564747830f0636041a015c02b0e210186030818d0f450bce71280aa85e306cc2b180cf1ab60ec2175cee7085639bc24142e98d021f2436184f68423235c243415f83c2084430e86470d162fac258815e85cf067401489590802032a103c563040d0b560f781d08597073476d8dea8593235c72b42b986ba3802158c3611e050a8646b83df09090a660a783d4852f047450e41078b3a32640834291896a153c5dc41b385a206ca145c4b708b235ca144c6710cb21974272428789b2084a13fc349191a2f8c0638c5a82bf078433b82110c8e18742d885ed0d9e0a440af425d83ea097213cc2cf06ed074633b81d084930b3c1c88376836706cc2c342139d1e1b5a102c0490399068616781a0840301c4036825c83f3020c30341ed8732235a0f3c45907d21f420e9c2fb07e611ac124848882cb1ab4308821303ae1a840b288d683a30e446a441c380460b440ec8e86832b07340cb86de832311ac01440d3888a169a05cc4d900a102de6238704813b053424240518a8e3a92022cd0316c608940144013800a034c0078013008a014405b80b90cce1a0c6378f0d1a3a03d40d480d9032a06443e486c30f861e3c2f5846d013a31ec1f48c370a6a27b20cac0d3001e02dc02880451a3a06a406c8c6f01de3c3400980b9104a0cb40aace6309b2064c04940b98cce1a0c7868d1d0f861f240d4878f0d86036448a822d0bd611b404e8c7b07d230dc48840b7816e0144022866701a6003c3418c6f0f8603d43a481550172072429988ba82ab199c34187c30e9231bc07785eb0a2a11b463d8155039214d453a8e6903d9055629a8a5f06622a6a05bc051008a199c069800f0b8a1a0c68e87c30f821d2439f80b7017237d41b482ff18820cc439586c08173034c6cb40b78cce1a0c3e187490bd611b463d80b7017e254c24d8bf0816f251c198896280a3011433380d300261a0c0078051016e2dd43e486c30f861e3c2f5846d18f625c404e83e9186e140a04ec46d0bd632345f18e9f096e031c31685fb0c7e0f0c2f08547013902de02880450cce034c00986830f9a1d843e486c3001e24745ba892d0bd611b41e48c7b11fe0804621845b17e101460698045001e014433386830f861d2405b853313fe28241b4841b067502de33386830f861d2429a8a01017e282a028c0450cce034c007891d12361a0c3e18749017e2dd2022c0d300a23c340078045016e29640d480b901b214cc4de40d98bd60d7411081e70106020417d806d1c3219a41aa870b0122119c2f040b99e1a034c00783c912f102de069800f12020f2411140458446034c0288045001e17ac2368c7b0a6a28bc1988a4e808b24c411180d3001e17ac2368c7b066224fa009c0d3001e004c356804506ba08840dd824f072a0e4c2338154808b034c00780b7002608c42e281fb0386247c02281f90d061f0c39a820503a60af465185350d061f0439f87c30e9214c44a68c4106760bfc0e8819501b202e20e9c0d3001e02dc0e1891f03f21a0c3e08535126224dc49c893f09a2074a102c0d3001e02dc6cb41f9923e034c73a8d970d0632cc3e187c10e92081413c81c914d2299c0fc8a7484f326244cb81f912f908165178a4f147e074e2ab8eba808b034c00780b7002607ec0e1891f03a61a0c3e18535008907ee202878083a7285c4fc892514162804333811d0d06) (ReplayFast.packedGroup 6 0x289c65b8dd90f9206a41ae85f901b201ec38c41bb8a22289c04480c717e232dc1f487c90d8617e45ba82b50375031e2dd8a1e811302245138e4b018e10bc0448a27105a08ac19485b9000508ae0448623144d071e2d78a26818f02242878a26811326c411e8a210112287c063871905860bc45128145082608cc6ec40c78112287c0098677136208f451086630cfe031c51282750d062fc4505825707d213843188b750d1612dc64540c78112287c0098677047a288441686ad0c22179c107861b1d6e08ac3508399095a2fc40558b7507d2031a044c1c716ea0ff404441c7847a288433189b10e320b34505868316ea1f2436186d1144a071c65542cd8bea0b3435789b10e3208f45108145041a2fbc05d40c18d061f0c3e487210d8630f40608e32859b16dc512423d8b56287c009823d0b5a0b32178c16916e908f62b481e1105a191c2d882f102be1084252823d0e8e0064011853885e3187432383911b320e9439842cd944a26c41668a0b094e1bfc67142cd8b5614b4161cb75143e1c642ac89b10176083426c8d890f42173c22c87ad1da213c450983e90cca0ab2160c5ab14410a4e109871884eb15d413a8f09144109d650f8b75144e07bc24d8bf1144d031e2f58c8b018e2f8a138c82d0b72062619481598b82000a05dc271017616ec5398159031109c605d85bf02a7054c53d81598a2202ea0a9ca79000a280405d842f108621140ac8a5f04e214341fc8a670cca1a0c65987c30f821f34326864f05820b0c3c787350f3e1e143b082e50b7629cc78681af0af21d941e683cf129e37d415a853314ee22f4736830102b6130464984f50bfe054c5cb8d2884e300142918a0082b302ec28682348177056453d80bb000a28041388b13145d09c605d85ab017629d413885b714f109c60ac8a7b017609c453386630d021f2436188470bea0ff427b8e2714ee0bc449a82e684e3056453d86630d021f043c287c90f321f0c39a8005140202ec532840b0ab629dc2b186b503520b7c32784f882b316e405dc8bd000a09c453d8a0102b2297c34387cb0d8a253c26080ba82b309d40028a7304e229ec5008159138e0cdc3e185ad0d02198c53a415994e609c453d8159002509d61388a7b000a29cc0098a011e1a271c2fc832514b206a41ee81e10b8509c60028aa10652211c2878002834f10146274189802629ea0a4c9c304ea275a09ecc1b0b62098209dc2ed15c5046e2888df081e303d44ce40ad8a2202b414a40c58a1a14441fc811b056d02b607880c50b7e02b2062c0f111de03146b1846d0871031607888ef018a16d447440c5818a23b428688db0cca1a043e180130f3e03c447787711cda08542fd820b000a19dc06a8147066222f2078c50d01e2236c62687c30f921b0c09d88ed018a001412680d7028e12dc09e88e900260cdc19888a5117a0d740d3413d88b2323a09dc0f10a1a16ec47480c511b631343e18dd9035200140a383370662229406c88bc81e303c409d85bb000a1a1c3e187c90f9a1cd43618761028e346c52c88bf1a3a22d412481f9114e1cdc466413b8d0e04ec07885bb000a0fe40fb8db2827706a41fc8511000a03c40a3813b0a1a04f40a488dd118232d429882f2829303c4002813d028e0cc40fb8df4827b00140a387c3066e07bc09e80d9114104f600281470f860cdc09e81f7052504f666f828d031504ee00280f10b5204f42b4850d0c3a19cc0a4813b01a5052633980f10ad2187406981e1002504ee0e781470cca1a043e0873f02760d9c71581e1116904ee39887d5027614c45ce88e2827b03c42868753029103c6078850d0ee903c628881890cca1a043e486c3000a051c298853511361f0c39a87c10a1a0fe416684cf05ee03c41388899027a2214368888c81e32264078888885ef0afc2678cb51b360bce07782b711c90b361fc85f905d222620c4c50d0b520fe40c485351135062600281470cca1a043e087c3031209c465a8eb90a6203bc2ac874f11c509c629a888a831300140a386810f8606242658535066e225a0c4c77306ba069c007402b80560624253868917a507de5f184d90e9e097436b41ef83f2004a086c2cf0219071e1b281698d5a01f6166807d03dd01d6747830d00e901f62f8846d02d20c3c0fb85e100fa04ac30a81c711ae1cba0f7c2710b7e3b440f742718be2305c138852505e50b362f882cd05e716f42df8d330a250b361a28690822b06fc08a42ad96f21c62131c26314490a9e08280e7027109760218daa83db0e4416785c6839b186c35685f10c8a07b460041b98cc606e42c7401f803e01c400a8073039a17b42f1401b804e006c0e641a78722069a0cbc1a91835056615685f306c20e1c25a8bb90cee186c1408ed302b2065c12e4133880a04ca151c54b03850a661a58e888517001407e418b9a72154c6c040338066062a144c5b90b76154461742879cfe30d213fcc7f0d9a346a03ec12d00f9099e15186110309085e1ac86bc832f1acc30d84b517721dac10b8163032e3b4c0fa848c84c326a429a8aee84af282c512828f1361092e21b81e4848f006477c4213846a084c01a82f0842700d40fc8235126a0b9c01a8235126a0064013837083f30d641678e950859076613b84a10c122ff20e1c6751b3906ee27b871882cf158c35a415792de197a08ac5f70ac60454065413786ba)))) (q (q (ReplayFast.packedGroup 6 0x1fec058806300ba1fd43eb87a90fd202d40ac40d18a6a001402d8095000a016c07a87de819301c405cc0b910a5031600287e6817314d43f640b1901a14d443b40a9983a2f541cf8c0e8143019c034830b1751025e19d8826812b190c1ba40758a6a1faa038c07100ea14d44064075800a013403a85350cde025417187ea812b019403483750e9a1c0c6a585b9100101e62fa85eb077901d629a86b10fc901c643b80710d62206a038c00500b61fec032806900e21f7c07a8d8480e306b42dc886c807b08842f68c6b01290076786803b0d0e1f343b087c90d8600f4002801d123a2dd411880050e6e098c0b4806d86ca1baa01ec6870026351400285fb00763c343e1878f0f3e00f413187c90d8618bc03685750c5a12ec074801d046214c4062892280db1c647298164807b004c7868d450bf6001400e82810e321a1c3e1879f1c860bb41058b07123500ee0028f0d00b5007678685350161006e1bf84371829001e4b480070b7a16fc00ac0fb0a25001e00385bd0076006c2df8513177616dc2d680150fe610dc26b8c750206061c0fa80d10be2064c731848707560c541434007803610dc2de803b002a16b42df85b70566144c75e8361003a082400381e4803b135c27882cb0336066470e4015802a00f42d685b70566049412382050496082200ac5b7056600f40928d17048e081410481dd002a08d427781030591005600a801c807b17c41d5401b807616b42db82b30d66230c1df8161007a0c5c18983190412041c00d84d7012d00f60b082a71a9900ee2d685bf0b6e16f4159806d00e2150c1df803b060a3acc01e8ef70d3a061201dc03b1996112c09384ab056d01c62df85bd019233cc0c68cca80db16fc01d80cd056602a404f80a7031a0a82026c5350fcd012e0dd805a8033012c04982aa802f0124036804d03f6017433a80050a1a101426b80170032048c70e82d901ce387200ccc710ae2028200bc50d009a01740fd8123002e19d400284d71dee13c200bc06d009a001402484d70032005c16c8dbb03260ffc03c406d809a012420283390442364c2e6835305ae0e54082404d809a017635581a6809b0124202804d02ee003a026c0490eaa013202bc5f30dc1014e14b8a04809b34cc6f840498a1a015c029804d0092007c33e84d717d203e4002830509e1015e02981bd020210142fc804908a6354c100863d1741014e28685f9080a097c02b804909ae014c080819308a5015e202804900a60134287801f0b8617cc15482590cfa135c5f481a30ae60de427840538bf2040400f80530956067c145405380922fa4080840504be013400f805300ba091c07e830500861e54202801f09fe105469682991b91014e0248be90202013400f867d09ae343c0868c090c1601d40d180b907c9013602484050bee2fa42b2804d037e097c080837100a6010c101813280a706fc2fb840504be04040be8cc8809b01245f485670bee007c20284d7037e013420184f1008608bc16a8132809b01245f48565080a17dc0df825f02020dc2024c04d05a60b4416782c7003e012407e8cc8809b013416882d300a601b43df405385a2013416782c7003e101428684ef07e217e462c8e631cfe2e844308200809b0b44167801f0093101426b85f90106064c024822e803f0014026865b05a20b4c00f80530bda015c2f18071029e00a202bc0730321014e00f85ed00960124021850d0912122c2338056803f135c0c9804d05a20b4c20285ed003e097c029401f809a196c00280d5006a007a06ac04d05a20b4c06a8028809b074c28681cb17d215bc2b18571000a101426b84f1009a0404014825502fd074e2f6867d080a135c12f81d302021c120e9c1cb09ae064a0e5cbe9000a040427780798bda03f402480430f2a176c03c41c7800a098a0ddcc7f01750686204800c8163001402d4037806e22144508175114900de0588037120904d675f813518fd059643c871882b700141994159865200142878158828f19dc2a284df09563b446e082cf0722366435b868d0c16312a096c1a90d6903ee0d8826681ab17e40e940cf8ae20682063c67701a902d678281ca80ef01dc28c40a18bda03ea017c02f0d9602d2044c28f0315016e01587730111011e1c68278805700ac51081c7019e011c34387cd0ec21f2436187c30f3e1e3c51280c7143e00ac510867314160224416892516ea1d4c38c80a10ab22f9c0d483e90e9e016c2fd80b90f5a11640a384a7042a056c1d3820b06ce0a3458186a28173136405c835d057237f46df812d0256086413280aa808f031c50f80470026289a023c0890bf21aac1e58046819f00ac2d68a20818f0b04015c0c7005616f451240c7944e198c0158a250d5a282c044882d0b6e287c2ab8013196e19dc30d87c30f9a1e7c3b0869706ba01ec38c82ad07d22dd405c874f0f5a11642e485fb039a3adc05fc399053901ee0eb8caf02c900ae044802b143e17dc03d8a270cc60ff417480cf0e3101ee01585b9143d00ae063807b1422282c015878d0f2633fc3ab87c9017e32dc51340bf8176143c5ba8a1304e2156c4fc80bf0e3100ae063807b1422282c2c481bb0a1e284c205802a837730dc1f48a270cc632dc3e487990d860f8438c82b516e9031e044835d03761c6462786ab018d06ee04483c916e9031e07f8a2680f7031c04481bb0a22) (q (ReplayFast.packedGroup 6 0x8c00080d900e900063a4800b00ce007c00080971051000600f80010e9201741ba8c491065007e01180010e9201743418665003e0dd400b883e803f01d400f882a804b009401380230e6a01d402e806300c2004c07340278046092403a402580020174012868280470014015802300021d24390807500ba009c01e880f06ea32dc409868304a2199c3328569102233ec40a403d801601940348407106206b443f40278e42009a015c72100ea158c35a81a9000a009e05880010e6a0174622880e804b1d2439a806700d2192419e82df1051008e000805d196e01e2000c00100160e74002804d005500063a4872100ea019403482db06ea000401188131a9603542b180d10d69008e00082db0e9201d401181a9004a059c06a4025800201d402e867f0026007c0a680750e920dd415a8da91081008e3a4805d05b61cd417282df01de193432480b518a60352000c03d05b601d403280690bd6000401183ff07fa0654045847b03fa2d92011c735000206a417280ef1cc6018c01e84f10e9e13744ac8022800301d401e800107fe032c012846d00471c840328069004500961ff80750e420194034838100861d3c011c0231a960322011c85f0a662002000c0630e6a023c03a85eb0002009c01284db1a0611ac2b783f307ce02dc24185a30a0210fc175400180c61cd4005808f007a1d241ba87870e421e3c03a85c500ce01ac03280690082193432782bd00460894623804519b6181c1f480930142000416e857d16be2d3c40f885f0bb20d2c203851f16c207645ae40a180c601d401182250c0e019c03580f908f62df416e8ba2808b018c03a808f0046089406e802880470af4326807500c6011405780a1092e037c11c80290d6a008c05440af80ea018c033806b00d22eac39680df0471028603a806308f6032c05480230052037c0508356815302bc02e4045857a193402e806319b60114054847b0c0e008c057c013107102a6035806917ca0b745c5404580ca01a45ad82dd0001008e02e807500c6008c0f1857102f201140e782510bf606e2020c03d0e6a1c8403a806305c203bc66d80410cb2311c11280cf00ea002c02e806500d2004c40f8407093a21fa020c7350016017417080ef00c600f403a839d0cfe13c41fc80b9044a00a4020847b0152056c08085128153002c033806b1766030c1a580af015101060318075044a00a40338065008203945a9404180c601d41128029001601741ce867f01f218342ed804102b503e60318075044a039401440b98e6a0b8407784f1017201d403180931b26125a05cc07500c6019c035806908f62eac39680e50471023e32e82bb05c203bc73181931c3100f600587cd0ec21cd403a806304420bec0e0807506ba3014005822103520b9416f80ef057617341bb835506ce0e8414686010c7613c423d803c80eb01d402e80f91b160a6a03ac08f00ea094403887c30f3e017403480b9028a03e64398535101102e62db806b00d2220c2ae85ce811f01d412880710f861e7c3a4800500ba002c1ce800f00d601a443e80d5028a15741c8887f10b2174203ac0710f861e7c3c3874900ba002c1ce800f0cee0014033806b00d216ac43e80d5059e0e4415785fb0b9e023c354864b00ea217a047c0710f861e7c02e800b073a003c33b806b00d213643d38b2b0aaa173c43e40798b5a094203ac5370a3d002e02e868701721f0c3a4807500f2023c00287491d9203e43a4805d0026007400540f992d20352073c8391b9a20ba06acd59105d023e02e887f03de213c1ba81c680f3001403c87c30f3e1cd4390808f0bde20c4514883c811f084c1be8883011e0574411408f80d6019403485cf047e15740d4840d04a101e6047807881a3204c390806500d20a92047c0050f861d241ba804d00b501e62db884e80eb1f0c05c805d00f2004c04780750d5e08c43d28c76812b04b46e640758f3e01ac03485cf1c460abc32682510bf61d2403380690d5e19cc351836707060cfc03a80ba811f017400987c30f3e1d240338069011e388c15782510bf6025441c881f046e1abc3398d47109102563cf80691c460252058c06500d208fa047c05d00261f0c39a872100ca01a4047883b10fa2084002871919461b3411f408f80ba004c058881f0ac61ad404780c9902e14c440d408f8ac6081c04782851702031635786f68163031400280b0818b017400987c30e420194034823f0352031406487c30e4201a4032823f03521d241ba805d00261cd403181671072212465180ef02a903260b3885e818b14c40b3886c8163017400987c30e420194034882f054a059a03cc05d017201e400e80b9064a02e43e1874900f2002c03182b0801715d402e806700ca01a40f7881306ea203c0c7831f1daa002c0458b6517521ed43ed4079800a1f0c03c80b105261f0c03c874906ea0314109884a818b018c1ac842c816301740348145012b16ac12840798e920014417837503f22122038c68700bb032403c805d00e214d440d407980f201c405885350b7a21d203cc07100ca01a420387030ebe14d41b587de80e3031405886ab012a1fdc03887ed0ff60b6c02e87e500ca01a403c86910a220d943f881691016101c39387b91c29025629887fa80bb025429a80b10d5601741ec80ba812b017405887eb0d560f6202ec0c901a200143f3809501de) (ReplayFast.packedGroup 6 0xd42b1805d0d6900d60348563006a01ac3bd86870f861cd433b86b503520b7c15d815680d700142b18d65135d01a62db80690ef61c7c0358a3d01ee02244dc406b80d21dec38f80050cce158c35a81a9037e347406089ae80d31dec002856300d201ac3e1873500120254503406b8ef63124034c0091469014600286ad0c22075c2f3810b0d4209f4141824f00d211b410e89728037002400740118ca6195c1bb869d07710036078805a8013006c3578289001a002427f8bb88013004400d800900d601d40388077013e014464740778022006c00680750ffa002403885f500d60a8c2c984af00a1004600d800d0ffa16dc00882a3095216ec266401180ea01ac038801b00fa006c0388009000a01e40358071003601d404f800900a217d40e2858500210036038801b001201dc04385650bea022c2c2800d007d022e002807880ef006c2d58076810f006c03a807100d601f600286b5007e06dc07084eb1cf101de038801b00121abc2db807680f317d435a8cdb07fa068203bc0a5052101d6038806b00121abc1ac83831c0e118403b86a280e3006c109801b0d5e085c00d85630d6a006c0db819d003600d44b5801b0ac601ac002865f05b2038438d406b8ca6006c004800500d61ad407781a91bc62dd2035c6550e36006e035801b00ab143402a401b803619cc0358387177213fc0f4406b801201aa00dc0710cfe170c004800500ea0c940098ab30d021f0c3a4807913f62864493801b0ee60ea450189b3058a047419e823704160c7438c407980262acc34087c30e6a01e44b488bf146220dc4a840798f3e1d2439a80131566002433f82bf18fe1dcc1d4807901ea24f4487899f131600544d0820d046e15741a0851d0b9d01e645a889711c6229c08e8237067a23d4105831c80eb001433f80070b8501c633f86e280d7004c2b04051800a06ac239401b8cfe25a42e1400b8d5e1a8c0c28ea28013002400580ef0a8a01c2005c0090a8a006c035800500aa004c55b86850f861cd40258db90f21002635780090036002c352838b025d002e00486550b3d00263b986af001234b400585fb0d4e1a840c2865500a21f4a005c00917da2ee400d801300d6046455986810f861e7c3a484d90a4e276c4bf81d508b201d2004c01b1772004c03586af09b214a408c852708b2002c2fd8009011a021c48f86810f86276c4bf81d50e921e7c03ac237194e1722005cbb9002601ac00d86af03861a9c55b83670d02276c21381d48013006c26c86af00160e2c00484650c4e006c1c5852901d61642038c67f056d002e13d86a50c4e1954005401b8d5e006c03e843c803701c40628461028201d41c18f110cfe1abc2a38525053e305400d81f5023e027203ac5490256370a038c6af06b2313a016c673005901ae33f86af0d7a0d642558e0280d311dc32240678c8218dc0e640658a92094a031c6ad180202fc32240618296125405e837b00030f1c000405f903a0074437405d846219dc2b18035036e07f40f581d109220b9a000c0010dcd015e0248512806f00dc00e8788809b06b45df8dcc808b01140b8816f15210116464817511c100ce2de8025804a238429a8892804b0094344850f008a00cc311801f0aea10bc00280028067007c21780990146214442e8033099a05ec6d840458aea2a845dc8c6302b100962ba886702b2239c524800514362b5c1228990803f007c012804515ca144438f4045803e0094022811b01d101162da85b31559009e2db825a804b009402280e90b7e00140138005143629bc15f8017157619944c88ea70159011601280050b6e286c537871f057e16a4570866319661a0c07787c30e6a09a468d4025804a0d7402b804501d216fc0884025800a009407485bf004d009601280458b761c7a012c5b50049009e50d89e71e1a2b7200fc01f0b760096555853512d9007e012801f0ac2004c01380451bea092402686870f861e3c5f38a22809b008c52c81af0026011434387c30f3e37d41ae8dfd04160c0451140458046054405d868306ba09246fe87c314b22b54105879f035e0c045bc40278026008c19a802702a21a0c3e187c1002e0cc4569815f15aa00f62ac8bfe804f008c074803d0d160cd40098677178614d4077801706620fe44c684f103c2057c013403d866a004c33b85f9178614d4077801706620fe44c684f103c2017c013c6590cba034c22881da803f007c08d8aac804b007c013803d155a16ec00f89e9152e00940118adf008a292c6e787350eb6338c56c8175132501164f481ad051e0114063820b187a2b64381875f1c620a52022c9e90bf6038a01ec0270046089c01e85bb008900f6543828f03162aaa012c01f004600f401285bb13d22b7c53881ad057e04f2012c023007a16ec01280459e1a2a4c1478a9303162b42012c02513c501066588d1a807b27645438a6300460a3c4b68173064d009e011801f000a009c55680e9007a298c02081a90d6a17d41fe8cdb0812158c0064041857e25b416f873d0a6a1f340a88682807b0d0c07440278b76009c015c98b0a6a2b42013c0270026292c15e89e9035a04f2013cd450bf60c9433b834d004e27a453881ad057e346c60d873904c21e6c784813a804f3c34012c9c50b620cc44f24023800a2dd200fc5110821002e2a387dd0d4d000600087c300e1000600280250352))) (q (q (ReplayFast.packedGroup 6 0xec01b4041803e0024009853512c2243c6fd89a2807f136400040378d0e1f0c39a80050cfe00da01ec2fd0d0e1f243e686c30ec238cc6218ce31c2209dc030403981da0194055402f9d3e181a009c013003f19fc00ec0170065004e00480128033149c0004013803a004c00c81308027004c33b86870f861e3c002801f0072000429a802f01de2f0c47f402f89b204fc3a78e6303260fa473f802f0af100ee01183390a2500e6298801e806f0034025401f80321a1c3e18735003a24344528005009603d402d40198aea007400f803700be006411640378a62000409f8019800a006200fc01d0d8e00741168575099600dc34387cb0d8a1f0c3c78be707d209ca00dc023003d003600d800d0529006e04280ef0012006c343805f09b21d3c33b87c30f9a0fa43c7876107e6064c73f865f0aaa00e4014c02900d900e62bc89eb132a2a640a18aea8067008c289402f8aaa1e9a016cc251842146c5d7402b8b76007a011c02307f2143408440258b4202341144023805600bc1fc802b1d3e008c2dd85b1000a00941238043156a19dc4694025800a102428683f90056008c3a78451090611cc05380248047114401c83f900563a7c0948483191a0004233802d0d0e1f0c39a8005006606cc04080470c0e03bc011403387f232342dd8033005900e61fc802b025216ec0168083191a00ce00085310ac200ec116402d823600ac016802f88a204a2016c3f90e9e0014286825d12ea34b2015c02b001200ac2f885f90bd616c400285f5005a1b1c217850d0bea17e42f585f10d0e1f2436180330f821f0c3cf868f07f200bc44089f5136a19942ac8eb90b962722017c02f13d614d4487402f805e016c4f8833101fe02ea017c55d1bae2fc401c86870f9a1d843e586c50f861e7c17e83f9085e14c400083010e9e02b4077817b1c622fd408b802f00b206e2019c9d105de274c4e789cd13aa155c5bc8dd70a6209343b380d6805b00743b7801d0d0e1f343b087c90d8600b4019803f0e6e2bda019c6d115d614d44d1402d803a1a1c3e687610f921b0c57c873715d100ae2d885eb0be217d4288800504c200b401983bb00561c6457e8afb15e226ac147833700ad00ae2f8836f0bfa00aa019c5f500a900b62fc8511022500ae2fa86d10df21ec4015817b052900ae576833700b5009637680f2804714c4025401f8046001400f867f003610241fe8f050ac607140db89590c0e396c0704023803e059c00d401f8026276c004802c801f184467540018002003c2db80330ac1003e02e8d97001e2b6400f80010b6e017434387c10f862b540a8800500b60004568802916f215643ac80ba803f003c56c81511312001402d805d000216dc308802b00521a1c75b80bb0f860d9c39a8749009d003e6f8800f0046007c6fa40238b6e000200fc05d00520002007c005134a003c0d480411be1003e6f8800f0a6a00ac00087f9131600744858049055225ec00f85ad039a26342fd81b480030004088400f87a2336a000c05d1b2e00145ba8001001e14d44a682bf003e12ec01189930d0e2f0c6c687c30f921f0407781a90d86310c66d890b1316005c009833112f62634332815f007a263a011c00f0a6a00cc034400f8002001402d89890176003c568802515b209b4470400f80022384002805b131203d4025873d0f9a1a1c2dc8ad880030174002800f004600040358a9100b62b5c0388ad10cde1aac02288e1106e043c39a828f0eb627841d1835d0b560d9c249813680e300cc011406b8a6a003a000c0010445008e011805d00020bd2011c005001e00040118a4915ca098c33382bd1d4e239a011c05d000a008c5048a97146e2c4c01640238446007c02e8023057a01ac0168adf15b205d425d8d55051a0a3c4f486fd19be065c130406b803e2c4c56c806b097604543af89e90d86310a035cad902ea045467189e8801f000402e895d127226244c8806b1326003c016866708761ecc08a890b1c2a007a035c02500d316e44c54001800237c401985b90ac1000600083910219000619a801f0d0e1f343b087c90d860bf402e8d97022208b46218e3319c6384470a8495097a09dc0a5837b10b6000202ec05d00d200142dc850f1772318c0c4402b802600aa034caa100bb00246f8405782ea37e2014c0570cee083c1c8825302c6379475b847d0c321d1430d82cf0d5a17c40b4869111ae049c6d1807f03020fcc2a78de5059e04e467d81ed034a00a202bc02d001e004c0b48a4704d616b42df8a4114ae00d420584a3149900b6002802d05fa004c4b08a0d0f762332016c2fd001e199c33f802d0b121a0c3e6876100ae14342e18675000a06c4375824100f60e4c10e405781b60bf4016867f0b12170c1fc8108809f04d422a402d85fa004c00786670d061f0c3a4805718de03bc016887b133e072453e81550e1900b617e800f1a3a06a463780ef0cce004c34187c30e921cd40ef87530416310422481df0ce617ac3098569011e089470e865f188e13a42d885eb18f600d4367802d03e607c40278479081d015e17e8005002605b201fcae7003a27b201ac411000a0ed43bd80e9162600d402b8a3a806b00d4074877b00ba001434387c30e6a01a401f80ef05ca06a420680790a2616dc0a34069800a0ed202ec03500361dea01ac03501d1006626c8155081200640fb403580d2) (ReplayFast.packedGroup 5 0x360168091001a0052005c0110122002c00acc2b1762146c61340138a1e0022008cc2d1866146c5da400f807e0062006c4330069002e21a8034800314bc00040098046012c0048513000e051c0b54009800a016402587530036007402a85ab0012002c72082bf00ad002e00e805500961d4c00d800500b2001c26c8559035a15fc3ae87b31c8215ec15d87971be61cf401282e5009e003429a8737008d001e003800b02d2005a003c00f000a0c94003400f80260cac008800f0b6e19dc2d686ad000a0d946e0816309fe041a009c00f0d5a00146008d45072201b2008c00f000a083c14083650f01003e2f9801303620054356869100ce004400781b10c2217cc10f8063048612b412740118cee00440054013802619dc00a401380260056263800a8027005c2de8015030616dc004813f0c3617cc033801300c6026c04085fb1cae079c10840178b7a012a00ac5bd0035004e33b81830c3600e2005c5bd0016006c2df80150016006c2df8e5b00a1002e00b8005003e00ac0218041058a171402d80130ffa16b402e855d0d5a13cc1f1867500ca151400280430b5a01742ae800b005217ec0298bb6803f005c00f802f008a00f41228060803f16dc00480691c81004e00980370a6a007a009c027006216dc00b85ad00ba18a4019803d0076017c0094033801200cc02480090aba01340008de7006606b410682bf0e461d2c3d08d4b047608dc7488e43133202cc090837303fd01360d682bf09b21f8c3a587a1046e10644cc403384363292018c00500b1009e00b80050b5a01740218033004e16dc0044027806215740264017804e005c61d4069857e0af401840659b3a1a942fd826e8013002436e406180120a52029c00900a5017e004814880bb0024130405b801228b202cc0091b79015e004850480ab0024089404f80120eea025c0091be101260048856808f00244d640458012245a021c0091409010600489fc807b00244f9403b8012275a01bc00914a900ce00489ca80630024519402f8012270a015c009136d00a6004892e803f00244a2401b80120fb2009c033001214c400082951a6605ec2854009802616dc0048013003e0014014401380260ff42d580230056007c002867f0036032c03c81470a25006e00985f507fa389c782801f000a07140178031188e03741eb4013803600240098037066a007c01d89610ffe243c01e89a280770024009804114d6004c01d852a8083007c009853513d500ee00d8023006a00dc19a80131bf621ac01e4037803619fc01180370956144a01bc0010a6200dc34387c30e6a00140a9827f00b500de0098561004600d4020801f0cfe)) (q (ReplayFast.packedGroup 2 0x2c002801300110006001800700de008403980990146133400884e90026005c00c84250001000e0098003002601bc01080730146005c066800f084a0032001c00b000a004400140198016001406680028017004c00c400180160002004c189001100663118008802f318c00440158d120022008c5b90011) (ReplayFast.packedGroup 0 0x5401180110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25393 : (runProg 6 (evenMask 217) (s25393,get4 s25393 0) p25393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h75 h76 h78 h84 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25393 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4099 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1013 84),(R Z5333 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1757 102),Z7637,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2831⟩,⟨⟨(R u102 Z289 102),Z4696,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1167 71),Z5575,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u102 Z1969 102),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u75 Z535 75),(R Z4922 u78 78),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z6721 u28 28),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u108 Z2223 108),Z3470⟩,⟨⟨Z782,(R Z5024 u78 78),Z782,Z782⟩,⟨Z1582,Z7076,Z1582,Z1582⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4239,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,(R Z5398 u112 112),Z1058,Z1058⟩,⟨Z1805,(R Z7742 u28 28),Z1805,Z1805⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z324 71),(R Z4771 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),(R Z5636 u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u7 Z1997 7),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z615,(R Z4943 u78 78),Z615,Z615⟩,⟨(R u84 Z1422 84),(R Z6841 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2332,Z3528⟩,⟨⟨(R u65 Z853 65),(R Z5043 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7301,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2652,Z3805⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4391,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z5475,Z1103,Z1103⟩,(R u116 Z1850 116),(R u116 Z2923 116)⟩,⟨⟨(R u71 Z361 71),(R Z4821 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R Z5798 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2053 u38 38),Z3333⟩,⟨⟨Z663,(R Z4962 u78 78),Z663,Z663⟩,⟨Z1475,Z6892,Z1475,Z1475⟩,(R Z2427 u63 63),Z3575⟩,⟨⟨(R u84 Z904 84),Z5218,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1654,(R Z7401 u28 28),Z1654,Z1654⟩,(R u116 (R u84 Z2712 84) 116),Z3858⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4628,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1128,Z5515,Z1128,Z1128⟩,Z1897,Z3018⟩,⟨⟨(R u65 Z421 65),(R (R Z4876 u76 76) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5829,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2123 121),Z3384⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4985 u78 78),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u126 Z1541 126),Z6958,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2535 121),Z3619⟩,⟨⟨(R u84 Z952 84),(R Z5285 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1701 65),Z7478,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2769 u125 125),(R (R Z4024 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4107 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1017 84),Z5344,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1771,Z7667,Z1771,Z1771⟩,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z304 7),(R (R Z4736 u76 76) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5591 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R u102 Z1975 102) u110 110),(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R Z4928 u78 78),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨Z1372,(R Z6769 u28 28),Z1372,Z1372⟩,(R u75 Z2233 75),Z3498⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z5029 u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R u127 Z1588 127),(R Z7108 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2613,Z3754⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4259,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1072,Z5403,Z1072,Z1072⟩,⟨(R Z1815 u67 67),(R Z7749 u28 28),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2878⟩,⟨⟨(R u71 Z332 71),(R Z4780 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),Z5650,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u71 Z2013 71),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z625,(R Z4947 u78 78),Z625,Z625⟩,⟨(R u84 Z1429 84),Z6850,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2344 u110 110) u125 125),Z3545⟩,⟨⟨Z864,(R Z5049 u78 78),Z864,Z864⟩,⟨Z1633,(R Z7333 u28 28),Z1633,Z1633⟩,(R u116 Z2695 116),Z3822⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4399,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5485,Z1108,Z1108⟩,(R u116 Z1854 116),(R u57 Z2941 57)⟩,⟨⟨(R u71 Z365 71),(R Z4830 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),Z5804,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u102 Z2069 102),Z3341⟩,⟨⟨(R u7 Z707 7),(R Z4967 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z6896,Z1485,Z1485⟩,(R u127 Z2443 127),Z3591⟩,⟨⟨Z908,Z5230,Z908,Z908⟩,⟨Z1658,(R Z7424 u28 28),Z1658,Z1658⟩,(R (R Z2740 u54 54) u61 61),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4644,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5559 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u102 Z1902 102),(R u57 Z3032 57)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4883 u76 76) u112 112),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1320,(R Z5839 u112 112),Z1320,Z1320⟩,(R u108 (R u106 Z2164 106) 108),Z3390⟩,⟨⟨Z764,(R Z4989 u78 78),Z764,Z764⟩,⟨Z1554,(R Z6982 u28 28),Z1554,Z1554⟩,(R u121 Z2544 121),Z3642⟩,⟨⟨(R u84 Z998 84),Z5290,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1712,(R Z7525 u28 28),Z1712,Z1712⟩,(R u126 Z2803 126),(R Z4063 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4195,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z5356 u112 112),Z1044,Z1044⟩,⟨Z1782,Z7699,Z1782,Z1782⟩,(R u127 Z2853 127)⟩,⟨⟨(R u7 Z312 7),(R (R Z4742 u76 76) u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1202,(R Z5625 u112 112),Z1202,Z1202⟩,(R u7 Z1984 7),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R Z4932 u78 78),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z1378,Z6788,Z1378,Z1378⟩,(R u108 (R u106 Z2282 106) 108),Z3505⟩,⟨⟨(R u1 Z814 1),(R Z5033 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1592 127),(R Z7131 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u116 Z2640 116),Z3778⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4303,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5425,Z1076,Z1076⟩,⟨Z1819,(R Z7758 u28 28),Z1819,Z1819⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4800 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),(R Z5688 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u71 Z2021 71),(R u126 Z3303 126)⟩,⟨⟨(R Z647 u78 78),(R Z4952 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 Z1438 84),Z6873,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u62 (R u46 Z2351 46) 62),Z3550⟩,⟨⟨(R Z885 u20 20),(R Z5201 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1639,(R Z7355 u28 28),Z1639,Z1639⟩,(R u116 (R u84 Z2702 84) 116),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4440,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5490 u112 112),Z1118,Z1118⟩,(R u116 (R u108 Z1861 108) 116),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z369 71),(R Z4834 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R Z5817 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2095 57),Z3355⟩,⟨⟨(R u7 Z720 7),(R Z4973 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1496 u125 125),Z6920,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2463,Z3610⟩,⟨⟨Z935,Z5242,Z935,Z935⟩,⟨(R u1 Z1668 1),(R Z7445 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2745 u61 61),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5564,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z1914,(R u121 Z3048 121)⟩,⟨⟨Z441,(R (R Z4887 u76 76) u112 112),Z441,Z441⟩,⟨Z1331,(R Z5848 u112 112),Z1331,Z1331⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3437⟩,⟨⟨Z771,(R Z4996 u78 78),Z771,Z771⟩,⟨Z1559,Z7010,Z1559,Z1559⟩,(R u121 Z2551 121),Z3651⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5295 u112 112),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u106 Z1740 106),Z7572,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u126 (R u102 Z2812 102) 126),(R Z4075 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4225 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,Z5391,Z1051,Z1051⟩,⟨Z1790,Z7720,Z1790,Z1790⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z318 71),(R (R Z4746 u76 76) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),(R Z5632 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u7 Z1992 7),(R u127 Z3247 127)⟩,⟨⟨Z599,(R Z4937 u78 78),Z599,Z599⟩,⟨(R u75 Z1386 75),(R Z6819 u28 28),(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R u46 Z2304 46),Z3521⟩,⟨⟨(R u65 Z845 65),(R (R Z5038 u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1598 127),Z7160,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u116 Z2645 116),Z3784⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4347,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,(R Z5436 u112 112),Z1088,Z1088⟩,⟨(R (R Z1842 u44 44) u52 52),Z7784,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z2914⟩,⟨⟨(R u7 Z341 7),(R Z4811 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1232,(R Z5789 u112 112),Z1232,Z1232⟩,Z2038,Z3319⟩,⟨⟨(R u46 Z656 46),(R Z4958 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6888,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2402,Z3568⟩,⟨⟨Z897,Z5210,Z897,Z897⟩,⟨Z1649,Z7377,Z1649,Z1649⟩,(R u116 (R u84 Z2707 84) 116),Z3832⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4488 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1124,Z5495,Z1124,Z1124⟩,Z1871,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z392 1),(R Z4868 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,(R Z5821 u112 112),Z1282,Z1282⟩,(R u121 (R u106 Z2115 106) 121),Z3373⟩,⟨⟨(R u71 Z740 71),(R Z4979 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1530 126),Z6940,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2512 57),Z3614⟩,⟨⟨(R u84 Z945 84),Z5250,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1694 65),Z7455,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4668 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1158 71),(R Z5569 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u102 Z1954 102),(R u121 Z3058 121)⟩,⟨⟨(R u106 Z476 106),(R Z4894 u76 76),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1339 u122 122),Z5857,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R (R Z2213 u11 11) u44 44),Z3446⟩,⟨⟨Z776,(R Z5000 u78 78),Z776,Z776⟩,⟨(R Z1578 u63 63),Z7026,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3666⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5320 u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z7599,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4092 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4100 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5334,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u106 Z1758 106),(R Z7646 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2837⟩,⟨⟨(R u102 Z292 102),Z4711,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1169 71),Z5577,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u102 Z1971 102) u110 110),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u75 Z538 75),(R Z4923 u78 78),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R (R Z1365 u11 11) u28 28),Z6725,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,(R u108 (R u75 Z2224 75) 108),Z3471⟩,⟨⟨Z783,(R Z5025 u78 78),Z783,Z783⟩,⟨(R u127 Z1583 127),Z7089,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u116 Z2589 116),Z3706⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4243,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1064,(R Z5399 u112 112),Z1064,Z1064⟩,⟨Z1808,(R Z7743 u28 28),Z1808,Z1808⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z326 71),(R Z4776 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1217,Z5638,Z1217,Z1217⟩,(R u71 Z2007 71),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z620,(R Z4944 u78 78),Z620,Z620⟩,⟨Z1424,(R Z6842 u28 28),Z1424,Z1424⟩,Z2334,Z3530⟩,⟨⟨(R u65 Z854 65),(R Z5044 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7314,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2656,Z3806⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4393 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1104,Z5476,Z1104,Z1104⟩,Z1851,Z2924⟩,⟨⟨(R u71 Z362 71),(R Z4822 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z5799 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u102 Z2057 102),Z3335⟩,⟨⟨(R u46 Z665 46),(R Z4963 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1476,Z6893,Z1476,Z1476⟩,Z2438,Z3577⟩,⟨⟨(R u84 Z905 84),Z5220,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1655,Z7405,Z1655,Z1655⟩,(R u116 Z2713 116),Z3859⟩⟩,⟨⟨⟨Z194,Z4632,Z194,Z194⟩,⟨Z1129,Z5524,Z1129,Z1129⟩,(R u102 Z1898 102),(R u57 Z3020 57)⟩,⟨⟨(R u65 Z422 65),(R Z4877 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5833,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u121 Z2125 121),Z3385⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z4986 u78 78),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u126 Z1544 126),Z6965,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2538 121),Z3620⟩,⟨⟨Z958,Z5286,Z958,Z958⟩,⟨(R u65 Z1703 65),Z7495,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2770 u125 125),(R Z4053 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4111 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5345 u112 112),Z1023,Z1023⟩,⟨Z1773,Z7673,Z1773,Z1773⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z305 7),(R (R Z4737 u76 76) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5618 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R u102 Z1976 102) u110 110),(R u126 Z3201 126)⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R Z4929 u78 78),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R u75 Z1373 75),Z6773,(R u75 Z1373 75),(R u75 Z1373 75)⟩,(R u75 Z2235 75),Z3500⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5030 u78 78),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u127 Z1589 127),Z7112,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2632,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4279,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1073,Z5409,Z1073,Z1073⟩,⟨(R Z1816 u67 67),(R Z7751 u28 28),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2888⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4782 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1222,(R Z5680 u112 112),Z1222,Z1222⟩,(R u71 Z2016 71),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z641,(R Z4948 u78 78),Z641,Z641⟩,⟨(R u84 Z1431 84),Z6863,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2345 u110 110) u125 125),Z3546⟩,⟨⟨Z873,(R Z5052 u78 78),Z873,Z873⟩,⟨Z1635,Z7337,Z1635,Z1635⟩,(R u116 (R u84 Z2696 84) 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4407,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,Z5486,Z1110,Z1110⟩,Z1857,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4831 u76 76) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5805,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u102 Z2072 102),Z3351⟩,⟨⟨(R u7 Z713 7),(R Z4970 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,Z6898,Z1487,Z1487⟩,(R u127 Z2444 127),Z3593⟩,⟨⟨Z909,Z5233,Z909,Z909⟩,⟨Z1659,Z7428,Z1659,Z1659⟩,(R (R Z2741 u54 54) u61 61),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4649 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5560,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u102 Z1903 102),(R u57 Z3033 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4884 u76 76) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5840 u112 112),Z1322,Z1322⟩,(R u108 (R u106 Z2166 106) 108),Z3413⟩,⟨⟨Z765,(R Z4993 u78 78),Z765,Z765⟩,⟨Z1555,Z6986,Z1555,Z1555⟩,(R u121 Z2547 121),Z3645⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5292 u112 112),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1715,Z7533,Z1715,Z1715⟩,(R u126 (R u102 Z2806 102) 126),(R Z4067 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4199,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5383 u112 112),Z1046,Z1046⟩,⟨Z1787,Z7706,Z1787,Z1787⟩,Z2854⟩,⟨⟨(R u7 Z315 7),(R (R Z4743 u76 76) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),Z5626,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u7 Z1986 7),(R u127 Z3242 127)⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R Z4933 u78 78),(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨(R u75 Z1379 75),Z6800,(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R (R u108 (R Z2293 u76 76) 108) u112 112),Z3506⟩,⟨⟨(R u1 Z817 1),(R Z5034 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1594 127),Z7139,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u116 Z2642 116),Z3780⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4315,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z5429,Z1077,Z1077⟩,⟨Z1822,(R Z7760 u28 28),Z1822,Z1822⟩,(R u116 Z2905 116)⟩,⟨⟨(R u7 Z337 7),(R (R Z4806 u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),(R Z5689 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u71 Z2022 71),(R u126 Z3305 126)⟩,⟨⟨(R Z649 u78 78),(R Z4953 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1443 u76 76),Z6885,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u62 (R u46 Z2358 46) 62),Z3563⟩,⟨⟨(R u84 Z891 84),Z5202,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1640,(R Z7356 u28 28),Z1640,Z1640⟩,(R u116 Z2703 116),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4443 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5491 u112 112),Z1119,Z1119⟩,(R u108 Z1862 108),(R u121 Z2955 121)⟩,⟨⟨(R u71 Z370 71),(R Z4835 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z5818 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2097 57),Z3357⟩,⟨⟨(R u7 Z725 7),(R Z4974 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1497 u125 125),(R Z6922 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u46 Z2469 46),Z3611⟩,⟨⟨(R Z938 u20 20),Z5243,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1672 1),(R Z7446 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2749,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4659 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5566 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z1923,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z443,(R Z4889 u76 76),Z443,Z443⟩,⟨(R Z1336 u122 122),(R Z5850 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2189,Z3441⟩,⟨⟨Z773,(R Z4997 u78 78),Z773,Z773⟩,⟨Z1564,Z7016,Z1564,Z1564⟩,Z2556,Z3656⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5296 u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z7582,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u126 Z2813 126),(R Z4076 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4227 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1053,Z5394,Z1053,Z1053⟩,⟨Z1791,Z7722,Z1791,Z1791⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z4747 u76 76) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5633 u112 112),Z1210,Z1210⟩,(R u7 Z1993 7),(R u127 Z3254 127)⟩,⟨⟨Z602,(R Z4938 u78 78),Z602,Z602⟩,⟨(R u75 Z1387 75),Z6823,(R u75 Z1387 75),(R u75 Z1387 75)⟩,Z2310,Z3522⟩,⟨⟨(R u65 Z847 65),(R (R Z5039 u78 78) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1600,Z7162,Z1600,Z1600⟩,(R u116 Z2646 116),Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4355,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5446,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z1846 108),Z7786,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u7 Z342 7),(R Z4818 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5793,Z1235,Z1235⟩,Z2047,Z3321⟩,⟨⟨Z657,(R (R Z4959 u78 78) u112 112),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),Z6889,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2403,Z3569⟩,⟨⟨(R u84 Z901 84),Z5213,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1650,Z7383,Z1650,Z1650⟩,(R u116 (R u84 Z2708 84) 116),Z3833⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4621 u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1125,Z5497,Z1125,Z1125⟩,(R Z1893 u38 38),(R u121 Z2962 121)⟩,⟨⟨(R u1 Z405 1),(R (R Z4869 u76 76) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,Z5823,Z1288,Z1288⟩,(R u121 (R u106 Z2117 106) 121),Z3375⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4982 u78 78),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u126 Z1533 126),Z6947,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 Z2515 57),Z3615⟩,⟨⟨(R u84 Z947 84),(R Z5251 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1695 65),Z7468,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2764,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4676,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1161 71),(R Z5570 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u102 Z1957 102),(R u121 Z3059 121)⟩,⟨⟨(R u106 Z486 106),(R Z4899 u76 76),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1340 u122 122),Z5858,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u108 (R u75 Z2219 75) 108),Z3447⟩,⟨⟨Z777,(R Z5021 u78 78),Z777,Z777⟩,⟨(R Z1579 u63 63),(R Z7058 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3670⟩,⟨⟨(R u84 Z1010 84),Z5321,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u106 Z1753 106),Z7612,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2825,(R (R Z4095 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4103 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5338,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1765,Z7654,Z1765,Z1765⟩,Z2838⟩,⟨⟨(R Z294 u78 78),(R (R Z4734 u76 76) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),Z5584,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u102 Z1972 102) u110 110),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R Z4924 u78 78),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨Z1368,(R Z6738 u28 28),Z1368,Z1368⟩,(R u108 (R u75 Z2225 75) 108),Z3472⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5026 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1584,(R Z7097 u28 28),Z1584,Z1584⟩,Z2596,Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4244,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1067,(R Z5400 u112 112),Z1067,Z1067⟩,⟨(R Z1813 u67 67),(R Z7745 u28 28),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z4777 u76 76) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1219 84),Z5641,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u71 Z2010 71),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z621,(R (R Z4945 u78 78) u112 112),Z621,Z621⟩,⟨(R u84 Z1425 84),(R Z6843 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2336,Z3531⟩,⟨⟨(R u65 Z856 65),(R Z5045 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7322 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2657,Z3809⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4395 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z5481 u112 112),Z1105,Z1105⟩,(R u116 (R u108 Z1852 108) 116),Z2928⟩,⟨⟨(R u71 Z363 71),(R Z4824 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5800 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u102 Z2059 102),Z3337⟩,⟨⟨(R u46 Z667 46),(R Z4964 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1481,Z6894,Z1481,Z1481⟩,(R u127 Z2439 127),Z3579⟩,⟨⟨(R u84 Z906 84),Z5227,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1656,(R Z7413 u28 28),Z1656,Z1656⟩,Z2719,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4635,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5525 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u102 Z1899 102),(R u57 Z3021 57)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4878 u76 76),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5835,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2126 121),Z3386⟩,⟨⟨(R u71 Z751 71),(R Z4987 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1547 u78 78),(R Z6972 u28 28),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u121 Z2541 121),Z3632⟩,⟨⟨(R Z969 u67 67),Z5287,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u65 Z1704 65),Z7506,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2771 u125 125),(R Z4055 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4115 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,Z5346,Z1032,Z1032⟩,⟨Z1777,Z7675,Z1777,Z1777⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z306 7),(R (R Z4738 u76 76) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5619,Z1182,Z1182⟩,Z1977,(R u126 Z3203 126)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4930 u78 78) u112 112),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u75 Z1375 75),(R Z6783 u28 28),(R u75 Z1375 75),(R u75 Z1375 75)⟩,(R u108 (R u106 Z2270 106) 108),Z3501⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5031 u78 78),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1590,(R Z7118 u28 28),Z1590,Z1590⟩,(R Z2634 u52 52),Z3775⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4288 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,Z5413,Z1074,Z1074⟩,⟨(R Z1817 u67 67),(R Z7754 u28 28),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z334,(R Z4786 u76 76),Z334,Z334⟩,⟨Z1223,Z5685,Z1223,Z1223⟩,(R u71 Z2018 71),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z644,(R Z4949 u78 78),Z644,Z644⟩,⟨Z1433,Z6869,Z1433,Z1433⟩,(R (R Z2346 u110 110) u125 125),Z3547⟩,⟨⟨Z882,(R Z5054 u78 78),Z882,Z882⟩,⟨Z1637,Z7347,Z1637,Z1637⟩,(R u116 (R u84 Z2699 84) 116),Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4408,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5488 u112 112),Z1114,Z1114⟩,(R u116 (R u108 Z1858 108) 116),(R u57 Z2946 57)⟩,⟨⟨(R u71 Z367 71),(R Z4832 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),Z5807,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2081 u112 112),Z3352⟩,⟨⟨(R u7 Z714 7),(R Z4971 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1490,Z6900,Z1490,Z1490⟩,(R u127 Z2446 127),Z3594⟩,⟨⟨Z915,(R Z5240 u112 112),Z915,Z915⟩,⟨(R u1 Z1663 1),(R Z7434 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2743 u54 54) u61 61),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4651 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5562,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u102 Z1905 102),(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4885 u76 76) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R Z5841 u112 112),Z1326,Z1326⟩,(R u106 Z2171 106),Z3433⟩,⟨⟨Z769,(R Z4994 u78 78),Z769,Z769⟩,⟨Z1556,(R Z6995 u28 28),Z1556,Z1556⟩,(R u121 Z2548 121),Z3647⟩,⟨⟨(R u84 Z1001 84),(R Z5293 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7540,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u126 Z2807 126),(R Z4071 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4219,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1047,Z5385,Z1047,Z1047⟩,⟨Z1788,Z7712,Z1788,Z1788⟩,Z2855⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4744 u76 76) u78 78) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),Z5628,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u7 Z1987 7),(R u127 Z3245 127)⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R Z4934 u78 78),(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨(R u75 Z1381 75),(R Z6808 u28 28),(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2295,Z3517⟩,⟨⟨(R u1 Z823 1),(R (R Z5036 u78 78) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1595 127),Z7152,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u116 Z2643 116),Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4340,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z5431,Z1079,Z1079⟩,⟨Z1825,Z7770,Z1825,Z1825⟩,(R u116 Z2909 116)⟩,⟨⟨(R u7 Z339 7),(R Z4807 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),(R Z5690 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u71 Z2023 71),Z3317⟩,⟨⟨Z653,(R Z4954 u78 78),Z653,Z653⟩,⟨Z1447,Z6886,Z1447,Z1447⟩,(R u62 (R u46 Z2364 46) 62),Z3564⟩,⟨⟨(R u84 Z892 84),Z5203,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1642,(R Z7357 u28 28),Z1642,Z1642⟩,(R u116 Z2704 116),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4449,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5492 u112 112),Z1121,Z1121⟩,(R u116 Z1863 116),(R u121 Z2956 121)⟩,⟨⟨Z386,(R Z4836 u76 76),Z386,Z386⟩,⟨(R u121 Z1279 121),(R Z5819 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2105 u42 42),Z3359⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4975 u78 78),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R Z1498 u125 125),Z6926,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2507,Z3612⟩,⟨⟨(R Z940 u20 20),Z5244,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1689 65),(R Z7447 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2757,Z3881⟩⟩,⟨⟨⟨Z247,(R Z4663 u112 112),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5567 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u102 Z1951 102),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z452,(R Z4890 u76 76),Z452,Z452⟩,⟨(R Z1337 u122 122),Z5853,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R Z2210 u44 44),Z3443⟩,⟨⟨Z774,(R Z4998 u78 78),Z774,Z774⟩,⟨Z1574,Z7022,Z1574,Z1574⟩,Z2560,Z3663⟩,⟨⟨(R u84 Z1007 84),Z5298,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1744 102),(R Z7591 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4087 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4228 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1054,Z5395,Z1054,Z1054⟩,⟨Z1792,(R Z7735 u28 28),Z1792,Z1792⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z321 71),(R (R Z4748 u76 76) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,(R Z5634 u112 112),Z1212,Z1212⟩,(R u7 Z1995 7),(R u127 Z3255 127)⟩,⟨⟨Z609,(R Z4939 u78 78),Z609,Z609⟩,⟨Z1389,Z6833,Z1389,Z1389⟩,Z2313,Z3524⟩,⟨⟨(R u65 Z849 65),(R (R Z5040 u78 78) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1606,(R Z7297 u28 28),Z1606,Z1606⟩,(R u116 Z2647 116),Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4359,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5447 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u116 Z1847 116),Z2920⟩,⟨⟨(R u7 Z343 7),(R (R Z4819 u76 76) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z5796 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2049,Z3326⟩,⟨⟨(R u46 Z659 46),(R Z4960 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6890,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2425 u63 63),Z3570⟩,⟨⟨(R u84 Z902 84),Z5214,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1652,Z7385,Z1652,Z1652⟩,(R u116 (R u84 Z2710 84) 116),Z3835⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4624 u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1126,Z5506,Z1126,Z1126⟩,(R Z1894 u38 38),(R u121 Z2963 121)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4871 u76 76),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1296,Z5825,Z1296,Z1296⟩,(R u121 (R u106 Z2119 106) 121),Z3378⟩,⟨⟨(R u71 Z745 71),(R Z4983 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),Z6950,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2518 57),Z3616⟩,⟨⟨(R u84 Z948 84),(R Z5278 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1698 65),Z7474,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2766 u125 125),(R (R Z4021 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4679,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1163 71),Z5572,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u102 Z1963 102),(R u121 Z3060 121)⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4901 u76 76),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1341,Z5869,Z1341,Z1341⟩,(R u108 Z2220 108),Z3449⟩,⟨⟨Z779,(R (R Z5022 u78 78) u112 112),Z779,Z779⟩,⟨Z1580,Z7062,Z1580,Z1580⟩,(R (R Z2584 u52 52) u58 58),Z3689⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5325,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7618,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2826,(R (R Z4096 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4104 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5340,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1768,Z7661,Z1768,Z1768⟩,Z2848⟩,⟨⟨(R u7 Z302 7),(R (R Z4735 u76 76) u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5590,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u102 Z1974 102) u110 110),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z4925 u78 78),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u75 Z1370 75),Z6742,(R u75 Z1370 75),(R u75 Z1370 75)⟩,Z2226,Z3491⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z5027 u78 78),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u127 Z1586 127),Z7101,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2611 u122 122),Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4255,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,(R Z5401 u112 112),Z1070,Z1070⟩,⟨(R Z1814 u67 67),(R Z7748 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2874⟩,⟨⟨(R u71 Z331 71),(R Z4778 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),Z5643,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u71 Z2012 71),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z623,(R Z4946 u78 78),Z623,Z623⟩,⟨Z1427,(R Z6845 u28 28),Z1427,Z1427⟩,(R (R Z2342 u110 110) u125 125),Z3534⟩,⟨⟨Z859,(R Z5047 u78 78),Z859,Z859⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7326,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2665,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4396 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z5482,Z1107,Z1107⟩,(R u108 Z1853 108),(R u57 Z2939 57)⟩,⟨⟨(R u71 Z364 71),(R Z4829 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),Z5802,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u102 Z2068 102),Z3339⟩,⟨⟨Z705,(R Z4966 u78 78),Z705,Z705⟩,⟨Z1484,Z6895,Z1484,Z1484⟩,(R u127 Z2441 127),Z3589⟩,⟨⟨Z907,(R Z5228 u112 112),Z907,Z907⟩,⟨Z1657,Z7417,Z1657,Z1657⟩,Z2735,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4640,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5552 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u102 Z1900 102),(R u57 Z3022 57)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4880 u76 76),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1317,(R Z5838 u112 112),Z1317,Z1317⟩,(R u121 Z2128 121),Z3388⟩,⟨⟨Z759,(R Z4988 u78 78),Z759,Z759⟩,⟨Z1553,Z6976,Z1553,Z1553⟩,(R u121 Z2542 121),Z3635⟩,⟨⟨(R u84 Z997 84),Z5289,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1706,Z7516,Z1706,Z1706⟩,(R u126 Z2800 126),(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4191,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1041,Z5349,Z1041,Z1041⟩,⟨Z1779,(R Z7691 u28 28),Z1779,Z1779⟩,Z2852⟩,⟨⟨(R u7 Z309 7),(R (R Z4739 u76 76) u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,Z5620,Z1197,Z1197⟩,(R u7 Z1981 7),(R u126 Z3208 126)⟩,⟨⟨Z557,(R Z4931 u78 78),Z557,Z557⟩,⟨(R u75 Z1377 75),Z6787,(R u75 Z1377 75),(R u75 Z1377 75)⟩,(R u108 (R u106 Z2271 106) 108),Z3503⟩,⟨⟨Z811,(R Z5032 u78 78),Z811,Z811⟩,⟨Z1591,Z7122,Z1591,Z1591⟩,(R Z2635 u52 52),Z3776⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4291,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z5424 u112 112),Z1075,Z1075⟩,⟨Z1818,(R Z7756 u28 28),Z1818,Z1818⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z4792 u76 76) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,(R Z5687 u112 112),Z1224,Z1224⟩,(R u71 Z2019 71),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R Z646 u78 78),(R Z4950 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u84 Z1435 84),Z6871,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2347 u125 125),Z3548⟩,⟨⟨Z884,Z5196,Z884,Z884⟩,⟨Z1638,(R Z7354 u28 28),Z1638,Z1638⟩,(R u116 (R u84 Z2701 84) 116),Z3825⟩⟩,⟨⟨⟨Z87,Z4411,Z87,Z87⟩,⟨Z1116,(R Z5489 u112 112),Z1116,Z1116⟩,(R u108 Z1859 108),(R u57 Z2947 57)⟩,⟨⟨(R u71 Z368 71),(R Z4833 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),Z5814,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2083,Z3353⟩,⟨⟨(R u7 Z719 7),(R (R Z4972 u78 78) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1495 u125 125),Z6918,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2449 u112 112),Z3608⟩,⟨⟨Z917,Z5241,Z917,Z917⟩,⟨(R u1 Z1666 1),Z7438,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2744 u54 54) u61 61),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4652 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5563,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1911,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z440,(R (R Z4886 u76 76) u112 112),Z440,Z440⟩,⟨Z1328,(R Z5845 u112 112),Z1328,Z1328⟩,(R u108 (R u106 Z2177 106) 108),Z3434⟩,⟨⟨Z770,(R (R Z4995 u78 78) u112 112),Z770,Z770⟩,⟨Z1558,Z7003,Z1558,Z1558⟩,(R u121 Z2550 121),Z3649⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5294 u112 112),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1739 102),Z7546,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u126 Z2809 126),(R Z4073 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4223,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,(R Z5390 u112 112),Z1049,Z1049⟩,⟨Z1789,Z7718,Z1789,Z1789⟩,(R u127 Z2856 127)⟩,⟨⟨(R u7 Z317 7),(R (R Z4745 u76 76) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),Z5630,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u7 Z1990 7),(R u127 Z3246 127)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4935 u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u75 Z1384 75),Z6812,(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R u46 Z2302 46),Z3519⟩,⟨⟨(R u65 Z843 65),(R (R Z5037 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1597 127),Z7158,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u116 Z2644 116),Z3783⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4344 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5435,Z1082,Z1082⟩,⟨Z1831,Z7776,Z1831,Z1831⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z340 7),(R Z4810 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,(R Z5691 u112 112),Z1228,Z1228⟩,Z2030,Z3318⟩,⟨⟨Z654,(R Z4957 u78 78),Z654,Z654⟩,⟨Z1461,Z6887,Z1461,Z1461⟩,Z2401,Z3566⟩,⟨⟨(R u84 Z894 84),Z5206,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1646,Z7364,Z1646,Z1646⟩,(R u116 (R u84 Z2705 84) 116),Z3830⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4461,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1123,Z5494,Z1123,Z1123⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z2957 121)⟩,⟨⟨Z387,(R (R Z4842 u76 76) u112 112),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5820 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 (R u106 Z2112 106) 121),Z3372⟩,⟨⟨(R u71 Z739 71),(R Z4977 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),(R Z6936 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2509 57),Z3613⟩,⟨⟨(R Z942 u20 20),Z5245,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1692 65),(R Z7448 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2758,(R (R Z3975 u76 76) u78 78)⟩⟩,⟨⟨⟨Z268,(R Z4667 u112 112),Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z5568 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u102 Z1953 102),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z462 u42 42),(R Z4892 u76 76),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1338 u122 122),Z5854,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2212 u11 11) u44 44),Z3445⟩,⟨⟨Z775,(R Z4999 u78 78),Z775,Z775⟩,⟨(R Z1577 u63 63),Z7024,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2570,Z3665⟩,⟨⟨(R u84 Z1008 84),Z5318,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u106 Z1746 106),(R Z7594 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u126 Z2816 126),(R Z4091 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4231,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1056,(R Z5397 u112 112),Z1056,Z1056⟩,⟨Z1797,(R Z7741 u28 28),Z1797,Z1797⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z322 71),(R (R Z4749 u76 76) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R Z5635 u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u7 Z1996 7),(R u127 Z3257 127)⟩,⟨⟨Z611,(R Z4940 u78 78),Z611,Z611⟩,⟨Z1421,(R Z6840 u28 28),Z1421,Z1421⟩,(R Z2321 u61 61),Z3527⟩,⟨⟨(R u65 Z851 65),(R Z5042 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1614,Z7300,Z1614,Z1614⟩,Z2651,Z3803⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4387,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5474 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u108 Z1849 108),(R u116 Z2921 116)⟩,⟨⟨(R u7 Z344 7),(R Z4820 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R Z5797 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2052 u38 38),Z3327⟩,⟨⟨(R u46 Z661 46),(R Z4961 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1473 u61 61),(R Z6891 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2426 u63 63),Z3572⟩,⟨⟨(R u84 Z903 84),(R Z5215 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1653,Z7387,Z1653,Z1653⟩,(R u116 (R u84 Z2711 84) 116),Z3854⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4627,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1127,(R Z5514 u112 112),Z1127,Z1127⟩,(R Z1895 u38 38),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z418 65),(R Z4872 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5826,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u121 Z2121 121),Z3382⟩,⟨⟨(R u71 Z746 71),(R (R Z4984 u78 78) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1539 126),Z6953,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z2524 57),Z3617⟩,⟨⟨(R u84 Z950 84),Z5283,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1700 65),Z7476,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2767 u125 125),(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4683,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1165 71),Z5574,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u102 Z1966 102),Z3071⟩,⟨⟨(R u75 Z531 75),(R Z4921 u78 78),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R Z1363 u28 28),Z6713,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u108 (R u75 Z2222 75) 108),Z3469⟩,⟨⟨Z780,(R Z5023 u78 78),Z780,Z780⟩,⟨Z1581,(R Z7072 u28 28),Z1581,Z1581⟩,(R (R Z2585 u54 54) u58 58),Z3691⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5332,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z7620,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2828,(R Z4097 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25393 ok25393)
