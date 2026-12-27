import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s28376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646433181707) (lf 57349) (lf 57349)) (node (lf 12953460909) (lf 864785692092792876) (lf 12953460909) (lf 12953460909)) (node (lf 48934106505241) (lf 137997836664840) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249067233) (lf 8560226073697495678984) (lf 17249067233) (lf 17249067233))) (node (node (lf 95118293049477) (lf 1117002666804314136) (lf 95118293049477) (lf 95118293049477)) (node (lf 69823350956087) (lf 139646433181748) (lf 69823350956087) (lf 69823350956087)) (node (lf 17248821457) (lf 1103489670912180246) (lf 17248821457) (lf 17248821457)) (node (lf 3162411) (lf 936830091722801172) (lf 3162411) (lf 3162411))) (node (node (lf 1261056275853262856) (lf 85767947452444) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 98530627489893313900199942) (lf 900825484630753344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093896) (lf 1130507971483648042) (lf 136355080093896) (lf 136355080093896)) (node (lf 3277145) (lf 8781623053369664536624) (lf 3277145) (lf 3277145))) (node (node (lf 56628540137507) (lf 112163608428616) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886871693) (lf 123151745499220) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 134705744511046) (lf 2040053) (lf 2040053)) (lf 85767946993675))) (node (node (node (lf 1597587) (lf 1116978477548142616) (lf 1597587) (lf 1597587)) (node (lf 1387137825643986964) (lf 1144008871808499756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15034163400) (lf 1130488178260787212) (lf 15034163400) (lf 15034163400)) (node (lf 3326211) (lf 8781316788803793485836) (lf 3326211) (lf 3326211))) (node (node (lf 5435957257) (lf 123151745466392) (lf 5435957257) (lf 5435957257)) (node (lf 175926223028272) (lf 918834385582129206) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139018789) (lf 1130514567479771162) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 1044936278686892054) (lf 3424565) (lf 3424565))) (node (node (lf 1946378253) (lf 11543461932) (lf 1946378253) (lf 1946378253)) (node (lf 48933703852101) (lf 9371954901322555981888) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 134701986136112) (lf 15906726117) (lf 15906726117)) (node (lf 3342697) (lf 972891881070067792) (lf 3342697) (lf 3342697))) (node (node (lf 12550774955) (lf 704596) (lf 12550774955) (lf 12550774955)) (node (lf 6375989319) (lf 1144042956669141076) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 1103512765085892696) (lf 17114783975) (lf 17114783975)) (lf 837764092583575559))) (node (node (node (lf 11074084997) (lf 94563637493784) (lf 11074084997) (lf 11074084997)) (node (lf 9076626847213796245654) (lf 100061329932340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794701) (lf 1103509461450686476) (lf 794701) (lf 794701)) (node (lf 3162383) (lf 8560081960708442816524) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 10469408796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5570601027) (lf 1035927976699183158) (lf 5570601027) (lf 5570601027)) (node (lf 57731273252903) (lf 1103496268921569316) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 7969786163542802956324) (lf 3375425) (lf 3375425))) (node (node (lf 1573020) (lf 15704342580) (lf 1573020) (lf 1573020)) (node (lf 119311039013001) (lf 1117002666804428872) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718443) (lf 138002669437008) (lf 17114718443) (lf 17114718443)) (node (lf 3424627) (lf 972891874627551302) (lf 3424627) (lf 3424627))) (node (node (lf 1351106279510409228) (lf 15435874394) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107603027) (lf 1144037459110920282) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360888) (lf 8559955857719852957704) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 100061195714571))) (node (node (node (lf 9740205143287027277830) (lf 100061598367768) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 9224227824150620029098) (lf 5772050484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1835231) (lf 1130514567077117972) (lf 1835231) (lf 1835231)) (node (lf 3424537) (lf 828753600833699860) (lf 3424537) (lf 3424537))) (node (node (lf 10470203524) (lf 774704903452196892) (lf 10470203524) (lf 10470203524)) (node (lf 97926681115941660810297348) (lf 918836584202731578) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274597) (lf 1103492970520854566) (lf 7047274597) (lf 7047274597)) (node (lf 3162443) (lf 792726997603581994) (lf 3162443) (lf 3162443))) (node (node (lf 29140078338083) (lf 12482936890) (lf 29140078338083) (lf 29140078338083)) (node (lf 13691871426) (lf 1053954470104957004) (lf 13691871426) (lf 13691871426)) (node (lf 1666396739890462770) (lf 1103512763341062206) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 3408255)) (node (node (lf 8707709976289488437388) (lf 136355146301546) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775721031) (lf 1130485978969063432) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153058959936815292) (lf 882806691161735176) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 112156226453515)))) (node (node (node (node (lf 548871) (lf 1053967664244621323) (lf 548871) (lf 548871)) (node (lf 3959857203) (lf 900814489514475564) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 1130517864806744072) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 6124985642184786214924) (lf 17248821441) (lf 17248821441))) (node (node (lf 94568470126724) (lf 1008918473160097816) (lf 94568470126724) (lf 94568470126724)) (node (lf 11732696719620923899934) (lf 7379535399074901999670) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 7181475939) (lf 1103500666028621846) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 8560226080294565445652) (lf 3309867) (lf 3309867))) (node (node (lf 50031738740763) (lf 1116978477548601372) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768159698950) (lf 105559156752448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 1130514568553513002) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3277151) (lf 972881985465417790) (lf 3277151) (lf 3277151))) (node (node (lf 10847144912192639614982) (lf 125357748158536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062963875027697860) (lf 136347495645268) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147495) (lf 1130517869235929162) (lf 8121147495) (lf 8121147495)) (lf 11543085063))) (node (node (node (lf 872488965) (lf 12885426200) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503578662) (lf 1144008871808516140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087627) (lf 1103475376589717516) (lf 6376087627) (lf 6376087627)) (node (lf 3514795) (lf 738667309400621068) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 136347495612440) (lf 1812111379) (lf 1812111379)) (node (lf 12953575609) (lf 1008906378532257846) (lf 12953575609) (lf 12953575609)) (node (lf 1603338648727093284) (lf 1103473179177041956) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408183) (lf 7969930271034297679894) (lf 3408183) (lf 3408183))) (node (node (lf 86322065875085) (lf 128654404042796) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 918844281186779208) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1103496269726875696) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 1071975470918910040) (lf 3457387) (lf 3457387))) (node (node (lf 129205167038635) (lf 15435874388) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465225) (lf 126450683035734) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 1103512766159634536) (lf 2039929) (lf 2039929)) (lf 94564040146955))) (node (node (node (lf 13221601413) (lf 1116987273641295896) (lf 13221601413) (lf 13221601413)) (node (lf 12886417590) (lf 102260219002932) (lf 12886417590) (lf 12886417590)) (node (lf 630813) (lf 1103472078591655956) (lf 630813) (lf 630813)) (node (lf 3293455) (lf 909804095509413900) (lf 3293455) (lf 3293455))) (node (node (lf 29139004497941) (lf 112160655638556) (lf 29139004497941) (lf 29139004497941)) (node (lf 15235326147) (lf 9371954895824997842998) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 1130534359360454692) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522881) (lf 828755801064947750) (lf 3522881) (lf 3522881))) (node (node (lf 15033958556) (lf 105565330604086) (lf 15033958556) (lf 15033958556)) (node (lf 972891882211803272) (lf 1144024264971337800) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449944113) (lf 134705745166440) (lf 7449944113) (lf 7449944113)) (lf 3375481)) (node (node (lf 103915460059301) (lf 125359358771296) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107586627) (lf 1117021358502264922) (lf 6107586627) (lf 6107586627)) (node (lf 2089211) (lf 6272631650169745866760) (lf 2089211) (lf 2089211)) (lf 918836583665713163))) (node (node (node (lf 13422895236) (lf 102260219002904) (lf 13422895236) (lf 13422895236)) (node (lf 9224227823600260169882) (lf 126450682986548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2080991) (lf 1103509461987557396) (lf 2080991) (lf 2080991)) (node (lf 3277083) (lf 7674638249566820237332) (lf 3277083) (lf 3277083))) (node (node (lf 84023517438318590189256710) (lf 1035913683047710748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125907840311491) (lf 1008908577555513402) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032805) (lf 1103500667102363686) (lf 8121032805) (lf 8121032805)) (node (lf 3293515) (lf 882806693846089776) (lf 3293515) (lf 3293515))) (node (node (lf 55528357404677) (lf 128655343566906) (lf 55528357404677) (lf 55528357404677)) (node (lf 15705137346) (lf 1008918473160212556) (lf 15705137346) (lf 15705137346)) (node (lf 2007219) (lf 1130517868833275972) (lf 2007219) (lf 2007219)) (lf 85763786211339)) (node (node (lf 1958065) (lf 94563637559340) (lf 1958065) (lf 1958065)) (node (lf 52232641372183) (lf 1103473177297993736) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640382) (lf 999900281473581064) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 6040485899)))) (node (node (node (node (lf 286739) (lf 10469212184) (lf 286739) (lf 286739)) (node (lf 12550856883) (lf 8486421102795223040044) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769417) (lf 1130525561388253192) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 7010429357724455305228) (lf 3195139) (lf 3195139))) (node (node (lf 253969) (lf 6040485912) (lf 253969) (lf 253969)) (node (lf 140200686117047) (lf 9150422830154240180278) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772459235) (lf 1130493676758532122) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 828753600967917590) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 11543150636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259987013) (lf 105559156768832) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962059) (lf 1130525563669954602) (lf 131407411962059) (lf 131407411962059)) (node (lf 3514795) (lf 936856486981271620) (lf 3514795) (lf 3514795))) (node (node (lf 126456052375714) (lf 13690896460) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062963875027648652) (lf 1117015860944044116) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523800663) (lf 1130534361910591562) (lf 8523800663) (lf 8523800663)) (lf 12482723851))) (node (node (node (lf 1409392645) (lf 737304) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957911) (lf 1053936877918961708) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107521051) (lf 134702523580428) (lf 6107521051) (lf 6107521051)) (node (lf 3227913) (lf 765688907164893196) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 136347495645208) (lf 10403094675) (lf 10403094675)) (node (lf 12953559217) (lf 1116992771199762486) (lf 12953559217) (lf 12953559217)) (node (lf 9003074085041039229124) (lf 1103478676735262756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 7453250302382673575962) (lf 3440955) (lf 3440955))) (node (node (lf 846763051944411276) (lf 12482723892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874249) (lf 1008916274136907848) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960551) (lf 1130525564072607792) (lf 7449960551) (lf 7449960551)) (node (lf 3375473) (lf 8191327250706466537534) (lf 3375473) (lf 3375473))) (node (node (lf 1417261) (lf 737366) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1117015860944044118) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307046488) (lf 6272523563778688778248) (lf 206716307046488) (lf 206716307046488)) (lf 100059182432267))) (node (node (node (lf 73735) (lf 5771788312) (lf 73735) (lf 73735)) (node (lf 136352328261814) (lf 1008911876090232884) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 1103478675661520916) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 8781559983183671934988) (lf 3227925) (lf 3227925))) (node (node (lf 46732801122309) (lf 125354795368476) (lf 46732801122309) (lf 46732801122309)) (node (lf 1613893) (lf 9150639002936354357302) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 1130500274633703462) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 882806693175001126) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 12214550582) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8634112164368642523208) (lf 1663051) (lf 1663051)) (node (lf 202317522337840) (lf 1130511271360757822) (lf 202317522337840) (lf 202317522337840)) (lf 3473785)) (node (node (lf 130304007577741) (lf 139653010145376) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 9150639029324633423974) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056429) (lf 7969759126551875895304) (lf 2056429) (lf 2056429)) (lf 1053944574500093963))) (node (node (node (lf 221195) (lf 105558888153112) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 6040502324) (lf 12953559213) (lf 12953559213)) (node (lf 6510288977) (lf 1103472078725873686) (lf 6510288977) (lf 6510288977)) (node (lf 3227941) (lf 882806691967041556) (lf 3227941) (lf 3227941))) (node (node (lf 12215050386) (lf 819740899725983772) (lf 12215050386) (lf 12215050386)) (node (lf 125907840311429) (lf 1026922976333479994) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757368004680) (lf 1103509463195516966) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342673) (lf 1044936280431722544) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 12885606464) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 1144026463994593356) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 1103509465208782916) (lf 2023603) (lf 2023603)) (lf 112155286503435)) (node (node (lf 1564839) (lf 819749695819005996) (lf 1564839) (lf 1564839)) (node (lf 53332287348821) (lf 1130500272620437512) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310388959) (lf 882780298453483528) (lf 140204310388959) (lf 140204310388959)) (lf 139646433132555)))) (node (node (node (node (lf 1204357) (lf 85767678558232) (lf 1204357) (lf 1204357)) (node (lf 12550824083) (lf 1026915279752036396) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 1130534357481406472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260675) (lf 7674512144379207122956) (lf 3260675) (lf 3260675))) (node (node (lf 1140957193) (lf 128649974677528) (lf 1140957193) (lf 1140957193)) (node (lf 17114325179) (lf 9150449851752004452406) (lf 17114325179) (lf 17114325179)) (node (lf 15772442819) (lf 138001058578458) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 855785094336987158) (lf 3244337) (lf 3244337))) (node (node (lf 102265051635858) (lf 109962706092076) (lf 102265051635858) (lf 102265051635858)) (node (lf 44535120453641) (lf 1026926274868363328) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234498218) (lf 138001058758704) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3457381) (lf 118759604551750) (lf 3457381) (lf 3457381))) (node (node (lf 58827831861283) (lf 125358016593996) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 1144039658134208596) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 1103512764549021776) (lf 7986667575) (lf 7986667575)) (lf 15435874315))) (node (node (node (lf 4630683653) (lf 15704342552) (lf 4630683653) (lf 4630683653)) (node (lf 105015642841255) (lf 9371954890327439704108) (lf 105015642841255) (lf 105015642841255)) (node (lf 745557) (lf 1130514566540247052) (lf 745557) (lf 745557)) (node (lf 3178765) (lf 828759097855049740) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 1035953265466703896) (lf 12013723795) (lf 12013723795)) (node (lf 9445602264933595545776) (lf 1116992771199778870) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041038983332) (lf 1103489671851704356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244351) (lf 7969759141945038684196) (lf 3244351) (lf 3244351))) (node (node (lf 4228112407) (lf 704564) (lf 4228112407) (lf 4228112407)) (node (lf 128107668906181) (lf 1144024264971288648) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438324327) (lf 134703329247300) (lf 69826438324327) (lf 69826438324327)) (node (lf 3482023) (lf 7969930296323065118788) (lf 3482023) (lf 3482023))) (node (node (lf 26941055082509) (lf 16643981398) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027423944) (lf 1144040757645852758) (lf 14027423944) (lf 14027423944)) (node (lf 141303956185273) (lf 7010429355525432049672) (lf 141303956185273) (lf 141303956185273)) (lf 6040223755))) (node (node (node (lf 9739988966106397196292) (lf 126450682724376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1414164371814629418) (lf 109957203165236) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364418639) (lf 1130507970007253012) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 6493992585651732906004) (lf 3227927) (lf 3227927))) (node (node (lf 85771907383428) (lf 139648446742556) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042054213) (lf 864793388674187322) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108013067185963174) (lf 1103489671985922086) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3227975) (lf 972878685722574886) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 128655075131446) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 112156226519116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 1103496270666399806) (lf 974899) (lf 974899)) (lf 3219847)) (node (node (lf 8707709976289488486564) (lf 139653278580836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973385237) (lf 1130480481410842632) (lf 5973385237) (lf 5973385237)) (node (lf 2105533) (lf 7674638242969750470664) (lf 2105533) (lf 2105533)) (lf 109956800512011))) (node (node (node (lf 80999653353768227677749252) (lf 109956800512024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356244535) (lf 125351037190196) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321425) (lf 1130500273559961622) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 999900282278887444) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346069) (lf 864776896402423836) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026930679425286276) (lf 8634112156672061128762) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 1103478677137915946) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359063) (lf 936845484885590064) (lf 3359063) (lf 3359063))) (node (node (lf 125355399856260) (lf 126456722931776) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 126450683002964) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 134704133701702) (lf 1859795) (lf 1859795)) (lf 774704900767711243)) (node (node (lf 35737416605713) (lf 837764094328520748) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348809) (lf 1130507969201946632) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099733975230) (lf 936823494653034504) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 125351037190155))))) (node (node (node (node (node (lf 155653) (lf 1026943867054456843) (lf 155653) (lf 155653)) (node (lf 12886352044) (lf 864785692495446060) (lf 12886352044) (lf 12886352044)) (node (lf 66526426882073) (lf 1103492968507588616) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249067201) (lf 5534689831825006821388) (lf 17249067201) (lf 17249067201))) (node (node (lf 112710479093893) (lf 1144024264971190296) (lf 112710479093893) (lf 112710479093893)) (node (lf 69823216705591) (lf 1144037459110920244) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564909264) (lf 137998776188950) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195179) (lf 1044916484390305812) (lf 3195179) (lf 3195179))) (node (node (lf 1261056275853246472) (lf 1026906483659014172) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 98531217785703672605851654) (lf 918839882737614912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 1130511270018580522) (lf 136355080077512) (lf 136355080077512)) (node (lf 3342681) (lf 8781695110963702595632) (lf 3342681) (lf 3342681))) (node (node (lf 1324087979878400006) (lf 13422461000) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 114912724033677) (lf 125351037190228) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 134706147213382) (lf 2007269) (lf 2007269)) (lf 1026906483658555403))) (node (node (node (lf 1597603) (lf 11543085080) (lf 1597603) (lf 1597603)) (node (lf 169328347742228) (lf 94564040491052) (lf 169328347742228) (lf 169328347742228)) (node (lf 16644833497) (lf 1103472078054785036) (lf 16644833497) (lf 16644833497)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 125351037157400) (lf 5436219409) (lf 5436219409)) (node (lf 21475369022) (lf 9371864823832450269238) (lf 21475369022) (lf 21475369022)) (node (lf 1603338648727339076) (lf 1130517866014703642) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473717) (lf 855766397270605846) (lf 3473717) (lf 3473717))) (node (node (lf 1946329101) (lf 123156845821996) (lf 1946329101) (lf 1946329101)) (node (lf 57729796874309) (lf 9150639008433912496192) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726093) (lf 138000521019440) (lf 15906726093) (lf 15906726093)) (node (lf 3359083) (lf 1044949475108126800) (lf 3359083) (lf 3359083))) (node (node (lf 15772000427) (lf 737364) (lf 15772000427) (lf 15772000427)) (node (lf 7449731143) (lf 1144050653250650196) (lf 7449731143) (lf 7449731143)) (node (lf 17114783927) (lf 1130534362850115672) (lf 17114783927) (lf 17114783927)) (lf 837764092583575563))) (node (node (node (lf 13221568645) (lf 94563771711512) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651826838) (lf 100061598367796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794653) (lf 1130534357749841932) (lf 794653) (lf 794653)) (node (lf 3211535) (lf 972878683977744396) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 1053942375477100598) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1103500666968145956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 8560081973902582349860) (lf 3408193) (lf 3408193))) (node (node (lf 1835164) (lf 16643981364) (lf 1835164) (lf 1835164)) (node (lf 128107132035209) (lf 1144024264971305032) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718439) (lf 134704671424600) (lf 17114718439) (lf 17114718439)) (node (lf 3473779) (lf 1044949469739221062) (lf 3473779) (lf 3473779))) (node (node (lf 97318390292645) (lf 15704342618) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1053967664244621402) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812229816) (lf 828744803935240200) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 100061329932299))) (node (node (node (lf 1122436) (lf 1008906378532012056) (lf 1122436) (lf 1122436)) (node (lf 9224227824150620029082) (lf 6040485940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17047486687) (lf 1103496267847827476) (lf 17047486687) (lf 17047486687)) (node (lf 3490073) (lf 7969741118750436147220) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 900805692213329948) (lf 1237015) (lf 1237015)) (node (lf 97926681115943860034904068) (lf 918836584605384762) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 1130514568285077542) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195211) (lf 7969786166841337839658) (lf 3195211) (lf 3195211))) (node (node (lf 55528357404707) (lf 12482986042) (lf 55528357404707) (lf 55528357404707)) (node (lf 128656552321218) (lf 1117004865827668044) (lf 128656552321218) (lf 128656552321218)) (node (lf 2023669) (lf 1130534361105285182) (lf 2023669) (lf 2023669)) (lf 3441023)) (node (node (lf 1450155) (lf 139653681234026) (lf 1450155) (lf 1450155)) (node (lf 52232775720983) (lf 1130488177992351752) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089087) (lf 101164197134344) (lf 2089087) (lf 2089087)) (lf 1026932871938015243)))) (node (node (node (node (lf 155659) (lf 1144039658134208523) (lf 155659) (lf 155659)) (node (lf 3557187619) (lf 8486403088396713525292) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865737) (lf 1103500665089097736) (lf 66526426865737) (lf 66526426865737)) (node (lf 1157564758855778496) (lf 6272559594774731063308) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 112160656171140) (lf 1117004865827602456) (lf 112160656171140) (lf 112160656171140)) (node (lf 11732696719070832541726) (lf 837769591886659638) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 7181492323) (lf 1130525562327777302) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 8781587009179482718228) (lf 3375405) (lf 3375405))) (node (node (lf 85231410240267290920763402) (lf 85767947468828) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1646665) (lf 1053947873035190336) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098538) (lf 1130517867088445482) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3318163) (lf 1044939579503476798) (lf 3318163) (lf 3318163))) (node (node (lf 15503515811) (lf 126457259802696) (lf 15503515811) (lf 15503515811)) (node (lf 936861435992506508) (lf 139646433181780) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 1130525565817438282) (lf 8121147479) (lf 8121147479)) (lf 11543085067))) (node (node (node (lf 1409359877) (lf 13690830872) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578646) (lf 1008900880974168108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087579) (lf 1130496974353940492) (lf 6376087579) (lf 6376087579)) (node (lf 3383707) (lf 7969732107153134878732) (lf 3383707) (lf 3383707))) (node (node (lf 5570207763) (lf 139646433148952) (lf 5570207763) (lf 5570207763)) (node (lf 12953575601) (lf 1026920777310175286) (lf 12953575601) (lf 12953575601)) (node (lf 128108474425541) (lf 1130494776941264932) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424567) (lf 7969732114849716273178) (lf 3424567) (lf 3424567))) (node (node (lf 10537312397) (lf 136350985551916) (lf 10537312397) (lf 10537312397)) (node (lf 57729259970569) (lf 8265060189303468556360) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 1130517867491098672) (lf 15906480301) (lf 15906480301)) (node (lf 3539307) (lf 1044957171689521246) (lf 3539307) (lf 3539307))) (node (node (lf 12550758563) (lf 15704342612) (lf 12550758563) (lf 12550758563)) (node (lf 5436448841) (lf 136347495645270) (lf 5436448841) (lf 5436448841)) (node (lf 1693419988264484952) (lf 1130534363923857512) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1026915279751708683))) (node (node (node (lf 11074183301) (lf 1144008871808172056) (lf 11074183301) (lf 11074183301)) (node (lf 136352328261814) (lf 1008908577555300404) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839366270349736509468) (lf 1103473178103300116) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3326223) (lf 7674755338759085572108) (lf 3326223) (lf 3326223))) (node (node (lf 46731190542357) (lf 10469670940) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161633475) (lf 8486529194683838267446) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 1103475378334548006) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 7969759143044550311974) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 112162400469046) (lf 1335331) (lf 1335331)) (node (lf 1044949476249731208) (lf 9150593976835685220424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449747505) (lf 134706147819630) (lf 7449747505) (lf 7449747505)) (lf 3408249)) (node (node (lf 95119232770189) (lf 126458870415456) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 1144042956669141082) (lf 6107586579) (lf 6107586579)) (node (lf 2056427) (lf 6493992579054663139336) (lf 2056427) (lf 2056427)) (lf 102260219002891))) (node (node (node (lf 1638537) (lf 102260353220632) (lf 1638537) (lf 1638537)) (node (lf 12953559227) (lf 128649974677556) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 1130531059751780372) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 7969786154746709934100) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279781031942) (lf 1116978477548339228) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907840344261) (lf 1144016568389894202) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258185) (lf 1130522264866586662) (lf 7047258185) (lf 7047258185)) (node (lf 3178833) (lf 101166881488944) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275589) (lf 139650460008506) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 1026932871938129996) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 1103500669115629636) (lf 2056439) (lf 2056439)) (lf 94560952975371)) (node (node (lf 1400999) (lf 94564040212524) (lf 1400999) (lf 1400999)) (node (lf 103367511432038939215151174) (lf 1130494775062216712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563509310) (lf 1044936277747367944) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 125351037141003)))) (node (node (node (node (lf 548883) (lf 774704900767711256) (lf 548883) (lf 548883)) (node (lf 12282388643) (lf 94563772039212) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 1103509461182251016) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847))) (node (node (lf 647185) (lf 123151745450008) (lf 647185) (lf 647185)) (node (lf 17114341567) (lf 864791189650931766) (lf 17114341567) (lf 17114341567)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 6494019608349008805910) (lf 3522861) (lf 3522861))) (node (node (lf 102814874558611) (lf 100067101294636) (lf 102814874558611) (lf 102814874558611)) (node (lf 40136939708425) (lf 1008911876090413120) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 1103509463463952426) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375461) (lf 972885284000301124) (lf 3375461) (lf 3375461))) (node (node (lf 1400875) (lf 13690912844) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1144037459110920276) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 1103500669920936016) (lf 8523800631) (lf 8523800631)) (lf 12885426187))) (node (node (node (lf 2483134469) (lf 15033171992) (lf 2483134469) (lf 2483134469)) (node (lf 105015777091751) (lf 1116987273641672748) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 139646433181720) (lf 12013707411) (lf 12013707411)) (node (lf 12953526449) (lf 1144014369366638646) (lf 12953526449) (lf 12953526449)) (node (lf 9003074085041039229092) (lf 1130500274499485732) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 7969786158045244817434) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 12885426228) (lf 2080595991) (lf 2080595991)) (node (lf 119311039013061) (lf 1035937872303784008) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523735147) (lf 1103509463866605616) (lf 8523735147) (lf 8523735147)) (node (lf 3408241) (lf 936856480001867844) (lf 3408241) (lf 3408241))) (node (node (lf 26941055131685) (lf 15033172054) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 1144037459110920278) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775456473) (lf 6493884492663606050824) (lf 136905775456473) (lf 136905775456473)) (lf 102258474123275))) (node (node (node (lf 188423) (lf 6040223768) (lf 188423) (lf 188423)) (node (lf 16644571321) (lf 1026926274868150324) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701911) (lf 1130500273425743892) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 828744804740546580) (lf 3277077) (lf 3277077))) (node (node (lf 83417800140907063963435012) (lf 126454307012636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 55530236715075) (lf 9371999931821271629878) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365787996386) (lf 134702523793446) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342661) (lf 101166210400294) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 9150620998433449492552) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317522141232) (lf 134702925660222) (lf 202317522141232) (lf 202317522141232)) (lf 3506553)) (node (node (lf 103915460010125) (lf 126459138850916) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933445) (lf 9372063008604333998182) (lf 5704933445) (lf 5704933445)) (node (lf 2056381) (lf 828759097586614280) (lf 2056381) (lf 2056381)) (lf 918839882200645643))) (node (node (node (lf 352267) (lf 1008911876090232856) (lf 352267) (lf 352267)) (node (lf 12953559197) (lf 123151745466420) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315920) (lf 1130493676490096662) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 101165002440724) (lf 3309861) (lf 3309861))) (node (node (lf 1491095) (lf 837755298235498524) (lf 1491095) (lf 1491095)) (node (lf 1026932878649893058) (lf 1035930175722438714) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835916005) (lf 1130531060959739942) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277139) (lf 1071957878195994672) (lf 3277139) (lf 3277139))) (node (node (lf 125905692565637) (lf 12885639232) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996997) (lf 6040502356) (lf 5167996997) (lf 5167996997)) (node (lf 2056419) (lf 1103512763743715396) (lf 2056419) (lf 2056419)) (lf 5637341195)) (node (node (lf 1958055) (lf 819749696221659180) (lf 1958055) (lf 1958055)) (node (lf 48934106603593) (lf 134702523547656) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388927) (lf 7674728314962298044424) (lf 140204310388927) (lf 140204310388927)) (lf 126450683002891)))) (node (node (node (node (lf 1335429) (lf 85767946993688) (lf 1335429) (lf 1335429)) (node (lf 837769598262853778) (lf 1035922479140995116) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103972048106303450790821912) (lf 1103463281961631756) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3285391) (lf 7969660049559096819724) (lf 3285391) (lf 3285391))) (node (node (lf 3288473613) (lf 136347495596056) (lf 3288473613) (lf 3288473613)) (node (lf 17114325175) (lf 900819986669961270) (lf 17114325175) (lf 17114325175)) (node (lf 15772442787) (lf 1130507970409906202) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 936849887629803542) (lf 3309873) (lf 3309873))) (node (node (lf 12483518610) (lf 112161729380396) (lf 12483518610) (lf 12483518610)) (node (lf 57730333745223) (lf 1053947873035239488) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 1130507971886301232) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539301) (lf 122058139484230) (lf 3539301) (lf 3539301))) (node (node (lf 10994520700901422022666) (lf 126457528238156) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302214727) (lf 1053968763756265556) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 1130534362313244752) (lf 17114800375) (lf 17114800375)) (lf 15704342539))) (node (node (node (lf 4630814725) (lf 17046683672) (lf 4630814725) (lf 4630814725)) (node (lf 7010591510958326464662) (lf 8634112148975479734316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 745549) (lf 1103496267310956556) (lf 745549) (lf 745549)) (node (lf 3195149) (lf 792710504929165324) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 1117018059967332376) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1144014369366655030) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 134701180829732) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 8560054952304818077732) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 737332) (lf 6375596055) (lf 6375596055)) (node (lf 119310502109321) (lf 109957203279944) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538450182222) (lf 16443179078) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3539313) (lf 8560226106682844512324) (lf 3539313) (lf 3539313))) (node (node (lf 1351106279510458404) (lf 17046683734) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15034097868) (lf 1026943867054456922) (lf 15034097868) (lf 15034097868)) (node (lf 141303956054201) (lf 666607516339306504) (lf 141303956054201) (lf 141303956054201)) (lf 125351036878859))) (node (node (node (lf 79791760533807327459983364) (lf 136347495333912) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1414164371814629402) (lf 112155823800372) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105784551419033653416149022) (lf 1103489670777962516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 828752501322055700) (lf 3277079) (lf 3277079))) (node (node (lf 10470203538) (lf 774704901304713244) (lf 10470203538) (lf 10470203538)) (node (lf 55531042086981) (lf 864793389076840506) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365787996326) (lf 1130511269750145062) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3260743) (lf 999900283486847014) (lf 3260743) (lf 3260743))) (node (node (lf 12013887651) (lf 139650191573046) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1008918473160163404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 1130517868430622782) (lf 811091) (lf 811091)) (lf 3416479)) (node (node (lf 8707655931444491223180) (lf 128658296356966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 1103463281693196296) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 7969786148149640167432) (lf 2007277) (lf 2007277)) (lf 112155823800327))) (node (node (node (lf 81000833945388945089052676) (lf 109956934729752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356244511) (lf 126450683035700) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821471) (lf 134702523662358) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 1044936278552674324) (lf 3260711) (lf 3260711))) (node (node (lf 48929945346057) (lf 900805693018800156) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026932878448541828) (lf 9371981919621785370682) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117020816129425608) (lf 1130500274902138922) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408215) (lf 972874282441424944) (lf 3408215) (lf 3408215))) (node (node (lf 1026915284114751620) (lf 128655746220096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 128649974693972) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 138002668585030) (lf 1859763) (lf 1859763)) (lf 837755296490422283)) (node (node (lf 4362477613) (lf 837764094731173932) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769431) (lf 1103489669972656136) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445881521099197104318) (lf 972852292208869384) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 128649974726667))))) (node (node (node (node (node (lf 286725) (lf 1053965465221333003) (lf 286725) (lf 286725)) (node (lf 1466419) (lf 900814489111822380) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 1130514566271811592) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 5682263784414951669772) (lf 17249018081) (lf 17249018081))) (node (node (lf 112711552835717) (lf 112155823800344) (lf 112711552835717) (lf 112711552835717)) (node (lf 11732417495893935570974) (lf 1144039658134208564) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1859683) (lf 1130514567211335702) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7969903248337021779988) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 1035913683047972892) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 918839883140268096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 134701583482922) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 882809992917844030) (lf 3391835) (lf 3391835))) (node (node (lf 1324114368157466630) (lf 13422477384) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323533) (lf 126450683035732) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 138004682096710) (lf 2023543) (lf 2023543)) (lf 1053928081825431563))) (node (node (node (lf 106663500726404) (lf 426008) (lf 106663500726404) (lf 106663500726404)) (node (lf 1499191) (lf 1008900880974135340) (lf 1499191) (lf 1499191)) (node (lf 16644776136) (lf 1130493675819008012) (lf 16644776136) (lf 16644776136)) (node (lf 3449251) (lf 6272568601973985820684) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 126450683002904) (lf 1204243) (lf 1204243)) (node (lf 21475369008) (lf 100061330178102) (lf 21475369008) (lf 21475369008)) (node (lf 1603338648727339044) (lf 1130525562596212762) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522869) (lf 7969849206241004863510) (lf 3522869) (lf 3522869))) (node (node (lf 10537361557) (lf 125355869110316) (lf 10537361557) (lf 10537361557)) (node (lf 44535120437257) (lf 9372062987713613070400) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 1103492971191943216) (lf 15906726061) (lf 15906726061)) (node (lf 3391851) (lf 999917876880851032) (lf 3391851) (lf 3391851))) (node (node (lf 102815948431523) (lf 15033172052) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 123151745499222) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1103509466953613406) (lf 16577781943) (lf 16577781943)) (lf 918828887084204043))) (node (node (node (lf 10000375941) (lf 1008900880973791256) (lf 10000375941) (lf 10000375941)) (node (lf 9076653868811560468630) (lf 1008906378532012084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696397) (lf 1103464382010146836) (lf 696397) (lf 696397)) (node (lf 3244303) (lf 1044936278015803404) (lf 3244303) (lf 3244303))) (node (node (lf 29138736029715) (lf 102265050841116) (lf 29138736029715) (lf 29138736029715)) (node (lf 13624713411) (lf 1116992771199811638) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 1103509463061299236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440961) (lf 101166076182564) (lf 3440961) (lf 3440961))) (node (node (lf 15033958556) (lf 17046683700) (lf 15033958556) (lf 15033958556)) (node (lf 128107668906121) (lf 1008916274136957000) (lf 128107668906121) (lf 128107668906121)) (node (lf 139654017663206) (lf 134705074077790) (lf 139654017663206) (lf 139654017663206)) (node (lf 3506547) (lf 1044953867785797702) (lf 3506547) (lf 3506547))) (node (node (lf 97318390292621) (lf 16643981402) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 1053968763756265562) (lf 5839151171) (lf 5839151171)) (node (lf 9187586568371679461560) (lf 7010438362724686807048) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 100061598367755))) (node (node (node (lf 13422895236) (lf 1026920777309929496) (lf 13422895236) (lf 13422895236)) (node (lf 9224227824150619963546) (lf 123151745450036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17047486687) (lf 1103500665894404116) (lf 17047486687) (lf 17047486687)) (node (lf 3162395) (lf 6494019607249497178132) (lf 3162395) (lf 3162395))) (node (node (lf 47832447000599) (lf 85767947190300) (lf 47832447000599) (lf 47832447000599)) (node (lf 112713432342723) (lf 102260353433658) (lf 112713432342723) (lf 112713432342723)) (node (lf 8121032807) (lf 1103496269055787046) (lf 8121032807) (lf 8121032807)) (node (lf 3244363) (lf 8560081977201117233194) (lf 3244363) (lf 3244363))) (node (node (lf 55528894275619) (lf 125356808634426) (lf 55528894275619) (lf 55528894275619)) (node (lf 15705145547) (lf 1144026463994544204) (lf 15705145547) (lf 15705145547)) (node (lf 2056437) (lf 134703328313412) (lf 2056437) (lf 2056437)) (lf 3473791)) (node (node (lf 1450151) (lf 139654620758136) (lf 1450151) (lf 1450151)) (node (lf 65426915254343) (lf 1103472077786349576) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826438225983) (lf 936849886690279432) (lf 69826438225983) (lf 69826438225983)) (lf 1053954470104891403)))) (node (node (node (node (lf 286731) (lf 1144040757645852683) (lf 286731) (lf 286731)) (node (lf 3557187603) (lf 918828887621337132) (lf 3557187603) (lf 3557187603)) (node (lf 48933972287513) (lf 1130522262853320712) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 6493920523659648335884) (lf 3162371) (lf 3162371))) (node (node (lf 112161729912964) (lf 1144026463994478616) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115691405495) (lf 837769592289312822) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181459523) (lf 1103509462121775126) (lf 7181459523) (lf 7181459523)) (node (lf 3391789) (lf 6272631657866327261206) (lf 3391789) (lf 3391789))) (node (node (lf 85232590831888008332066826) (lf 1026906483659063324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453701) (lf 1116998268757901376) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545428901930) (lf 1103500667370799146) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342687) (lf 1071961177267748926) (lf 3342687) (lf 3342687))) (node (node (lf 127005875298467) (lf 128656283091016) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027697804) (lf 1026943867054456916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147447) (lf 1103509465611436106) (lf 8121147447) (lf 8121147447)) (lf 425995))) (node (node (node (lf 2483101701) (lf 688152) (lf 2483101701) (lf 2483101701)) (node (lf 11437512780695877238806) (lf 1026915279752085548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586635) (lf 1103478675124649996) (lf 6107586635) (lf 6107586635)) (node (lf 3178761) (lf 8560027917512914272268) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 123151745499160) (lf 1812127763) (lf 1812127763)) (node (lf 17248559295) (lf 1035927976699134006) (lf 17248559295) (lf 17248559295)) (node (lf 130307766132933) (lf 1103475378200330276) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 828753601236353050) (lf 3359035) (lf 3359035))) (node (node (lf 12684861589) (lf 139649520484396) (lf 12684861589) (lf 12684861589)) (node (lf 57730333810761) (lf 109956934828104) (lf 57730333810761) (lf 57730333810761)) (node (lf 1067481769849749676) (lf 1103500667773452336) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3285391) (lf 972881979022819390) (lf 3285391) (lf 3285391))) (node (node (lf 15772115115) (lf 16643981396) (lf 15772115115) (lf 15772115115)) (node (lf 6510223433) (lf 139646433181782) (lf 6510223433) (lf 6510223433)) (node (lf 206716307161192) (lf 5460866824533992112136) (lf 206716307161192) (lf 206716307161192)) (lf 1053936877918584843))) (node (node (node (lf 13221666949) (lf 109955995041816) (lf 13221666949) (lf 13221666949)) (node (lf 136352328261814) (lf 105558753935412) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 7969903243938975268876) (lf 3178773) (lf 3178773))) (node (node (lf 46732801155093) (lf 10469687324) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235375299) (lf 9371972910223507357750) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 1130496976098770982) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178821) (lf 828759099599880230) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 12214501430) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874296242312) (lf 8486529204579442917448) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7047094321) (lf 138004682702958) (lf 7047094321) (lf 7047094321)) (lf 3424633)) (node (node (lf 130303739125901) (lf 128657893703776) (lf 130303739125901) (lf 130303739125901)) (node (lf 102157552558725185994768402) (lf 1144050653250650202) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056379) (lf 828753600028393480) (lf 2056379) (lf 2056379)) (lf 102260621656075))) (node (node (node (lf 13422895236) (lf 102260621656088) (lf 13422895236) (lf 13422895236)) (node (lf 12685107373) (lf 136347495596084) (lf 12685107373) (lf 12685107373)) (node (lf 6510338137) (lf 1130534358286712852) (lf 6510338137) (lf 6510338137)) (node (lf 3326235) (lf 8560081965106489327636) (lf 3326235) (lf 3326235))) (node (node (lf 12215050386) (lf 1144000075715215388) (lf 12215050386) (lf 12215050386)) (node (lf 112713432342661) (lf 102260621885498) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738633) (lf 1103503965637296166) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 936849889374634032) (lf 3211601) (lf 3211601))) (node (node (lf 10773132750418740527108) (lf 112163071557696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921925) (lf 1053954470105006156) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 1103503967650562116) (lf 2023651) (lf 2023651)) (lf 102258473893899)) (node (node (lf 1564843) (lf 1008900880973856812) (lf 1564843) (lf 1564843)) (node (lf 103367511405016791359471638) (lf 1130496974085505032) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884026638398) (lf 1071957875511640072) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 128649974677515)))) (node (node (node (node (lf 548899) (lf 900805692213133336) (lf 548899) (lf 548899)) (node (lf 12282388627) (lf 94564040474668) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1130531058946473992) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 666609715362562060) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 125351037141016) (lf 647199) (lf 647199)) (node (lf 12819325111) (lf 864791190053584950) (lf 12819325111) (lf 12819325111)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 828759098526138390) (lf 3178801) (lf 3178801))) (node (node (lf 10470252690) (lf 102266124582956) (lf 10470252690) (lf 10470252690)) (node (lf 48933703852103) (lf 1116998268757917760) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207851638955) (lf 1130534359763107882) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391845) (lf 1071964475802632260) (lf 3391845) (lf 3391845))) (node (node (lf 58826892337187) (lf 13690945612) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465223) (lf 1035953265466703956) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 1130525566220091472) (lf 7986798679) (lf 7986798679)) (lf 688139))) (node (node (node (lf 4630618117) (lf 15301640216) (lf 4630618117) (lf 4630618117)) (node (lf 105015777091735) (lf 1144008871808548908) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 134699570216972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293449) (lf 7969759128750899150860) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 1117015860944044056) (lf 14161191059) (lf 14161191059)) (node (lf 17248559289) (lf 100061598629942) (lf 17248559289) (lf 17248559289)) (node (lf 9003056068993060733092) (lf 134702523777060) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 828753601907441700) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 13690830900) (lf 4228112411) (lf 4228112411)) (node (lf 128107132035269) (lf 1053952271081701448) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960527) (lf 1103512762401538096) (lf 7449960527) (lf 7449960527)) (node (lf 3441009) (lf 972885277557702724) (lf 3441009) (lf 3441009))) (node (node (lf 26941055131661) (lf 15301640278) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329734856) (lf 1035953265466703958) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905775456441) (lf 6493920521460625080328) (lf 136905775456441) (lf 136905775456441)) (lf 5637570567))) (node (node (node (lf 319495) (lf 123151745187864) (lf 319495) (lf 319495)) (node (lf 1531963) (lf 109956800512052) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 134702523645972) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 7010438369321756573716) (lf 3162391) (lf 3162391))) (node (node (lf 83418980732527781374738436) (lf 128653330300956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412161093) (lf 9372062982216054931510) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 138001058676774) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 909828290939273254) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 125356540198966) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 9371981927318366765128) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317119488048) (lf 138001460543550) (lf 202317119488048) (lf 202317119488048)) (lf 3539321)) (node (node (lf 130303739076749) (lf 128658162139236) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933397) (lf 9372063010803357253738) (lf 5704933397) (lf 5704933397)) (node (lf 2105589) (lf 7231916385199915925512) (lf 2105589) (lf 2105589)) (lf 1026926274868150283))) (node (node (node (lf 614411) (lf 1026926274868150296) (lf 614411) (lf 614411)) (node (lf 12684992669) (lf 139646433148980) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 1130494776001740822) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162407) (lf 936849887495585812) (lf 3162407) (lf 3162407))) (node (node (lf 12215050386) (lf 837755298638151708) (lf 12215050386) (lf 12215050386)) (node (lf 918844288368394372) (lf 1053944574500356154) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659657) (lf 1103512761730449446) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473749) (lf 882802288686039088) (lf 3473749) (lf 3473749))) (node (node (lf 94569074278532) (lf 123158187999296) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 123151745466452) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1130534361507938372) (lf 2056403) (lf 2056403)) (lf 125351036649483)) (node (node (lf 1958079) (lf 8264961094718503436332) (lf 1958079) (lf 1958079)) (node (lf 66526426882133) (lf 138001058430984) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445881521099734106334) (lf 7969876220142187741192) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 128649974693899)))) (node (node (node (node (lf 1597573) (lf 1026906483658555416) (lf 1597573) (lf 1597573)) (node (lf 169328347856932) (lf 1053936877918912556) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930377) (lf 1130484879725854732) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293443) (lf 8191020978444014092300) (lf 3293443) (lf 3293443))) (node (node (lf 5435957261) (lf 139646433132568) (lf 5435957261) (lf 5435957261)) (node (lf 1144019871287689398) (lf 900819987072614454) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 8634112179769926238370) (lf 1130511268944838682) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375413) (lf 972878684648833046) (lf 3375413) (lf 3375413))) (node (node (lf 1286173) (lf 11543412780) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 1116998268757950528) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224435015574619766954) (lf 1103489672657010736) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3359079) (lf 127555697705030) (lf 3359079) (lf 3359079))) (node (node (lf 10994736873683535806474) (lf 128656551526476) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6375989323) (lf 1117019159478976596) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 1103503968992739416) (lf 16712130791) (lf 16712130791)) (lf 16643981323))) (node (node (node (lf 9463472261) (lf 94561490010136) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651925158) (lf 9150638997438796218412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745501) (lf 1130517865075179532) (lf 745501) (lf 745501)) (node (lf 3244301) (lf 7453277316283856453644) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 1144039658134208536) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 1008906378532306998) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 1103492970386636836) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 828759099465662500) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 15301640244) (lf 6375858207) (lf 6375858207)) (node (lf 128106595131529) (lf 1008916274136924232) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485287) (lf 134703731900490) (lf 140203773485287) (lf 140203773485287)) (node (lf 3359091) (lf 8191327254005001420868) (lf 3359091) (lf 3359091))) (node (node (lf 1351106279510458380) (lf 15033172058) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15034097864) (lf 1053965465221333082) (lf 15034097864) (lf 15034097864)) (node (lf 136904835801273) (lf 7674512142180183867400) (lf 136904835801273) (lf 136904835801273)) (lf 139646432870411))) (node (node (node (lf 9740205138888510980100) (lf 100061195714584) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1414162721943142426) (lf 112156226453556) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424664121374) (lf 134700107087892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 7674584206371291693076) (lf 3293463) (lf 3293463))) (node (node (lf 10000416900) (lf 6862963500321660567580) (lf 10000416900) (lf 10000416900)) (node (lf 97926090784102505085681668) (lf 8633941019886220738618) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 134701315047462) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293511) (lf 1044936279760633894) (lf 3293511) (lf 3293511))) (node (node (lf 15235113123) (lf 105565599039546) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1026932871938080844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 1130525565012131902) (lf 811059) (lf 811059)) (lf 3359103)) (node (node (lf 8707709976289488486540) (lf 136354877866086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704818709) (lf 1130484879457419272) (lf 5704818709) (lf 5704818709)) (node (lf 2007229) (lf 8560081958509419560968) (lf 2007229) (lf 2007229)) (lf 112155823800331))) (node (node (node (lf 81000834017446539126980612) (lf 1008916274136809496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956091) (lf 128649974726708) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272273) (lf 138001058545686) (lf 15101272273) (lf 15101272273)) (node (lf 3309863) (lf 7969849205141493235732) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 918820091930968092) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026932878649892996) (lf 9372062984415078187066) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136355080093924) (lf 134702523826218) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424599) (lf 1044931877553094704) (lf 3424599) (lf 3424599))) (node (node (lf 125355869642884) (lf 136352327729216) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082829) (lf 136347495612500) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 134704670638150) (lf 1728691) (lf 1728691)) (lf 918820090991050763)) (node (node (lf 4362477585) (lf 8633913990591875072044) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348761) (lf 1130511267736879112) (lf 53332287348761) (lf 53332287348761)) (node (lf 9408965512754617893054) (lf 1044909887320539144) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 136347495645195))))) (node (node (node (node (node (lf 548869) (lf 1144037459110920203) (lf 548869) (lf 548869)) (node (lf 3691421747) (lf 900814489246040108) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 1103496267042521096) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 6051198665889813790732) (lf 17249018049) (lf 17249018049))) (node (node (lf 112711552966797) (lf 112156226453528) (lf 112711552966797) (lf 112711552966797)) (node (lf 11732696719620923932702) (lf 1117021358502264884) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 6913040483) (lf 1103496267982045206) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 7969930269934786052116) (lf 3260715) (lf 3260715))) (node (node (lf 50031738724379) (lf 1053928081825890332) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768226848774) (lf 105558888316992) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 138000118366250) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178845) (lf 104465953243198) (lf 3178845) (lf 3178845))) (node (node (lf 1324114369164140550) (lf 13422510152) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 130305886822541) (lf 128649974726740) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523817079) (lf 1103496271471706186) (lf 8523817079) (lf 8523817079)) (lf 1144000075715018763))) (node (node (node (lf 1089541) (lf 12482723864) (lf 1089541) (lf 1089541)) (node (lf 34638307581975) (lf 1116987273641639980) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007624) (lf 1130494775330652172) (lf 136354476007624) (lf 136354476007624)) (node (lf 3482023) (lf 6493929530858903093260) (lf 3482023) (lf 3482023))) (node (node (lf 1543675923) (lf 128649974693912) (lf 1543675923) (lf 1543675923)) (node (lf 12953575613) (lf 100061598613558) (lf 12953575613) (lf 12953575613)) (node (lf 1603336999258325028) (lf 1130534358689366042) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359031) (lf 8191210135125922136086) (lf 3359031) (lf 3359031))) (node (node (lf 10537361549) (lf 126455380754476) (lf 10537361549) (lf 10537361549)) (node (lf 57730333745221) (lf 918844280784126024) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676941) (lf 1130514568956166192) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 1044953873154637912) (lf 3441003) (lf 3441003))) (node (node (lf 129204227498147) (lf 15301640276) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 125351037190230) (lf 1712209) (lf 1712209)) (node (lf 1144050661371723958) (lf 1130534363252768862) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 94563637493771))) (node (node (node (lf 11074117765) (lf 1053936877918584856) (lf 11074117765) (lf 11074117765)) (node (lf 136902151184567) (lf 1026920777309929524) (lf 136902151184567) (lf 136902151184567)) (node (lf 696349) (lf 1130485979774369812) (lf 696349) (lf 696349)) (node (lf 3260687) (lf 7453340366678639755276) (lf 3260687) (lf 3260687))) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (node (lf 14161584323) (lf 1144014369366687798) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 1103512761596231716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 972878685588357156) (lf 3473729) (lf 3473729))) (node (node (lf 1835200) (lf 102266795671606) (lf 1835200) (lf 1835200)) (node (lf 1044953874766045380) (lf 1053952271081750600) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7449944145) (lf 138003608961118) (lf 7449944145) (lf 7449944145)) (node (lf 3252619) (lf 8560262142076933308496) (lf 3252619) (lf 3252619))) (node (node (lf 130304007577771) (lf 17046683738) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839151123) (lf 1144040757645852762) (lf 5839151123) (lf 5839151123)) (node (lf 9445854496202495295672) (lf 7969687068957837836296) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1026920777309929483))) (node (node (node (lf 13422895236) (lf 1116992771199516696) (lf 13422895236) (lf 13422895236)) (node (lf 9224218816401005428890) (lf 125351037141044) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17047486687) (lf 1130525562193559572) (lf 17047486687) (lf 17047486687)) (node (lf 3195163) (lf 828759098391920660) (lf 3195163) (lf 3195163))) (node (node (lf 84022336846697872777953286) (lf 1026906483658752028) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907571876035) (lf 102260621869114) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274569) (lf 1130517866820010022) (lf 7047274569) (lf 7047274569)) (node (lf 3260747) (lf 1044936280029069354) (lf 3260747) (lf 3260747))) (node (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 128656552321218) (lf 112156226535500) (lf 128656552321218) (lf 128656552321218)) (node (lf 2007267) (lf 1103496271069052996) (lf 2007267) (lf 2007267)) (lf 3539327)) (node (node (lf 1564849) (lf 837764092583641132) (lf 1564849) (lf 1564849)) (node (lf 48934106488855) (lf 1130493675550572552) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640414) (lf 972878683709308936) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1144026463994478603)))) (node (node (node (node (lf 548875) (lf 1144042956669141003) (lf 548875) (lf 548875)) (node (lf 3959873587) (lf 918828888023990316) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 1103503963624030216) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 828743704692031500) (lf 3187075) (lf 3187075))) (node (node (lf 918828892453707908) (lf 5772050456) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 140200686117051) (lf 8486340043499488362550) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504023779) (lf 1130534358420930582) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 6493992586751244533782) (lf 3440941) (lf 3440941))) (node (node (lf 85232590957989897477251082) (lf 8634112140179386712092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964805) (lf 1144019866924777536) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630361895557480490) (lf 1130522265135022122) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3440993) (lf 107764488126532) (lf 3440993) (lf 3440993))) (node (node (lf 15503646887) (lf 136352864600136) (lf 15503646887) (lf 15503646887)) (node (lf 1062962225558880396) (lf 1053965465221333076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800679) (lf 1103512764146368586) (lf 8523800679) (lf 8523800679)) (lf 12214255627))) (node (node (node (lf 4630585349) (lf 704536) (lf 4630585349) (lf 4630585349)) (node (lf 101717107957927) (lf 1035922479141044268) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586587) (lf 1130500272888872972) (lf 6107586587) (lf 6107586587)) (node (lf 3211529) (lf 828753600296828940) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 125351037190168) (lf 10134659219) (lf 10134659219)) (node (lf 12953559225) (lf 1053942375477051446) (lf 12953559225) (lf 12953559225)) (node (lf 128108474179749) (lf 1130496975964553252) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 7969741122048971030554) (lf 3391803) (lf 3391803))) (node (node (lf 12684861581) (lf 12214255668) (lf 12684861581) (lf 12684861581)) (node (lf 48933703852041) (lf 109957203263560) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 1130522265537675312) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 999903577189695550) (lf 3309935) (lf 3309935))) (node (node (lf 1053944578930204834) (lf 17046683732) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436416017) (lf 1035951066443415638) (lf 5436416017) (lf 5436416017)) (node (lf 206716307161176) (lf 6051162634893771505672) (lf 206716307161176) (lf 206716307161176)) (lf 1144008871808172043))) (node (node (node (lf 13221798021) (lf 5637570584) (lf 13221798021) (lf 13221798021)) (node (lf 16644513974) (lf 105559156588596) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 1130496974890811412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 8191264172823892541452) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 10469720092) (lf 46732801187861) (lf 46732801187861)) (node (lf 1017928978064244931) (lf 9371981917422762115126) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407277777063) (lf 1103478676869480486) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 855785095410728998) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 12214517814) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874766045320) (lf 9150611991234194735176) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 202317522337872) (lf 1103489673596534846) (lf 202317522337872) (lf 202317522337872)) (lf 3449251)) (node (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161559698) (lf 9150621013826612281444) (lf 14161559698) (lf 14161559698)) (node (lf 2105595) (lf 6494019600652427411464) (lf 2105595) (lf 2105595)) (lf 1026922976333217803))) (node (node (node (lf 106507) (lf 105558753935384) (lf 106507) (lf 106507)) (node (lf 12685107357) (lf 139646433132596) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 1130488178931875862) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 855785094202769428) (lf 3195173) (lf 3195173))) (node (node (lf 1237138) (lf 7527091322972686172188) (lf 1237138) (lf 1237138)) (node (lf 125907571875973) (lf 1008908577555529786) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032777) (lf 1130525563401519142) (lf 8121032777) (lf 8121032777)) (node (lf 3244369) (lf 972878686393663536) (lf 3244369) (lf 3244369))) (node (node (lf 10773348923200854310916) (lf 12885590080) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436448843) (lf 1117004865827717196) (lf 5436448843) (lf 5436448843)) (node (lf 2023635) (lf 1130525565414785092) (lf 2023635) (lf 2023635)) (lf 105557411430411)) (node (node (lf 1958059) (lf 1144008871808237612) (lf 1958059) (lf 1958059)) (node (lf 1777753) (lf 1103478674856214536) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 7969849198544423469064) (lf 141304358953151) (lf 141304358953151)) (lf 136347495596043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767544340504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550824099) (lf 1008900880974118956) (lf 12550824099) (lf 12550824099)) (node (lf 66526426767385) (lf 1103512759717183496) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619))) (node (node (lf 9961593097067841011718) (lf 126450682986520) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 140200551866551) (lf 8265006136212335362102) (lf 140200551866551) (lf 140200551866551)) (node (lf 15772475619) (lf 1130500273828397082) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 8560081966206000955414) (lf 3211569) (lf 3211569))) (node (node (lf 12483526811) (lf 105564659515436) (lf 12483526811) (lf 12483526811)) (node (lf 57729796874311) (lf 1008911876090445888) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234498250) (lf 134702523875376) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3424613) (lf 114361557975110) (lf 3424613) (lf 3424613))) (node (node (lf 58827831877675) (lf 123158993305676) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 1117018059967332436) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 1103509466014089296) (lf 7986798647) (lf 7986798647)) (lf 704523))) (node (node (node (lf 2483200005) (lf 15435874328) (lf 2483200005) (lf 2483200005)) (node (lf 101717107859607) (lf 9150593961442522431532) (lf 101717107859607) (lf 101717107859607)) (node (lf 794715) (lf 137998105100300) (lf 794715) (lf 794715)) (node (lf 3326217) (lf 8560054939110678544396) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 1144037459110920216) (lf 10403111059) (lf 10403111059)) (node (lf 17248559281) (lf 1008906378532274230) (lf 17248559281) (lf 17248559281)) (node (lf 9003074083391570215076) (lf 1130507971080994852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211583) (lf 765702101304426532) (lf 3211583) (lf 3211583))) (node (node (lf 6375596059) (lf 688180) (lf 6375596059) (lf 6375596059)) (node (lf 114912455598217) (lf 1117002666804412488) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735143) (lf 1130534360165761072) (lf 8523735143) (lf 8523735143)) (node (lf 3457393) (lf 1044942872669372484) (lf 3457393) (lf 3457393))) (node (node (lf 24741897609229) (lf 15435874390) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329734856) (lf 1117018059967332438) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303956185305) (lf 828743704423596040) (lf 141303956185305) (lf 141303956185305)) (lf 5637570571))) (node (node (node (lf 581639) (lf 125351036878872) (lf 581639) (lf 581639)) (node (lf 34638576050203) (lf 109956934729780) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 138001058529300) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 6272631656766815633428) (lf 3211543) (lf 3211543))) (node (node (lf 83418980840614172431630340) (lf 136349911810076) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 55530505183301) (lf 7527136375461634375738) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071984270166999206) (lf 1130507971215212582) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211591) (lf 936849888703545382) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 126456051843126) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 9371999941716876279880) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947)) (lf 3187075)) (node (node (lf 6936768500368374268044) (lf 136354743648356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385285) (lf 1103458883646619656) (lf 5973385285) (lf 5973385285)) (node (lf 2105581) (lf 792708305905909768) (lf 2105581) (lf 2105581)) (lf 918844280247222283))) (node (node (node (lf 1155085) (lf 1116998268757737496) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 123151745499188) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 1130496975025029142) (lf 15101321433) (lf 15101321433)) (node (lf 3211559) (lf 972878684514615316) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 864776895999770652) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412634141899923931268) (lf 1144016568389943354) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 1130534359494672422) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539285) (lf 7969876242132420296752) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642914) (lf 125357211287616) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436448837) (lf 125351037157460) (lf 5436448837) (lf 5436448837)) (node (lf 2056371) (lf 138002265882694) (lf 2056371) (lf 2056371)) (lf 128649974185995)) (node (node (lf 1450033) (lf 7527109346167288709164) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 1103486371437723656) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445881521099734106302) (lf 8560172030501967134728) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 139646433148939)))) (node (node (node (node (lf 1335443) (lf 1035913683047514136) (lf 1335443) (lf 1335443)) (node (lf 169328347856916) (lf 1116987273641623596) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354476007624) (lf 1130485979237498892) (lf 136354476007624) (lf 136354476007624)) (node (lf 3318163) (lf 8559955859918876213260) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 6040502296) (lf 3288473609) (lf 3288473609)) (node (lf 1581121) (lf 918834385179476022) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 137999044624410) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 999900282413105174) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 11543429164) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 1144019866924826688) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444022773874507946) (lf 1130511270421233712) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457383) (lf 130854232637510) (lf 3457383) (lf 3457383))) (node (node (lf 10994736881380117200906) (lf 136353133035596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449731147) (lf 1117021358502264916) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 1103509466550960216) (lf 16712130743) (lf 16712130743)) (lf 17046683659))) (node (node (node (lf 10000343173) (lf 900814488306286616) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925142) (lf 100061195714612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 1130525561656688652) (lf 794709) (lf 794709)) (node (lf 3326221) (lf 7969786150348663422988) (lf 3326221) (lf 3326221))) (node (node (lf 14161240211) (lf 94568469331996) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 1026920777310224438) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 1130514568150859812) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 792723699068698660) (lf 3350935) (lf 3350935))) (node (node (lf 15101075613) (lf 15435874356) (lf 15101075613) (lf 15101075613)) (node (lf 128107668971721) (lf 1053952271081717832) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943847) (lf 134704134553680) (lf 16040943847) (lf 16040943847)) (node (lf 3391859) (lf 8560262135479863541828) (lf 3391859) (lf 3391859))) (node (node (lf 1351104630041640972) (lf 15301640282) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839167571) (lf 1117015860944044122) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360920) (lf 7969660047360073564168) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 837769590141796363))) (node (node (node (lf 9740205143286557491204) (lf 100061329932312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11584834533905444192282) (lf 1144026463994478644) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105785658223678075989245982) (lf 137998641971220) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 7969732111551181389844) (lf 3326231) (lf 3326231))) (node (node (lf 85771907383428) (lf 7527046286976412385308) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681079912863791333380) (lf 9150449853951027707962) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 137999849930790) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 1071957877524906022) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 112162668904506) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 1035940071327039564) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 1103509464806129726) (lf 679987) (lf 679987)) (lf 3383707)) (node (node (lf 8707709974640019669132) (lf 139653412798566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544182333624451366932) (lf 1103464381204840456) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941693) (lf 855785093397463048) (lf 1941693) (lf 1941693)) (lf 112156226453511))) (node (node (node (lf 81000834017453136196747268) (lf 1053952271081603096) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35738356211743) (lf 136347495645236) (lf 35738356211743) (lf 35738356211743)) (node (lf 17248821465) (lf 1130507970141470742) (lf 17248821465) (lf 17248821465)) (node (lf 3326247) (lf 7674728321559367811092) (lf 3326247) (lf 3326247))) (node (node (lf 1261056275853262868) (lf 85767679016988) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 56630687899719) (lf 900825484228100160) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541542600) (lf 138001058709546) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490135) (lf 8560226095687728234544) (lf 3490135) (lf 3490135))) (node (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 139646433149012) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 138003608223814) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 85767544340491)) (node (node (lf 1369129474381414416) (lf 9371783753541599313964) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 66526426882121) (lf 134699301781512) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249067257) (lf 7969930263337716285448) (lf 17249067257) (lf 17249067257)) (lf 139646433181703))))))
set_option maxRecDepth 524288 in
private def p28376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40f2826c209043d40f62e585cd207a25a27d1c2a11f461ab2825c19f0d0a1d1c33c90499fe6411e25d8544a08b082410e50438b9617340d7801f1f6541062718f5a8233173408c41298b9a00a40158c3318b204660588129023140fe107828304b540f612d82091281193e32787590c5d40c62e485cb03ea40c4034503b992a141c6504f699ed22f8a81cc3a119bd3ef60a981748d031d5c3404caf8eaa16b2612ccaf184a30aa39bc54b1b11185e02a80970c8a185c33c85cb0b9205447f98737097635347de50378e8e19e281ac0f701cd40ce04f809b17b140c64968533125132be0dc81b5195d18c63a38630a033015480c502f8a0e338a816c053012e3fac075502b8b920fa42348ceea053028c04b50278ebe1ab2812c47d028d408e04f809b1fb21e245ec4c378b960d9461b837d1af5408610e901f9f5a16b280ec3b3028d30960d98c24a03700fc03250198056016280bc69f0439405667184c31aed404e3ac863aa023324c2618c9ea01f3d4c389478b8ac21e2c389500d8a622f2a805c04701114026039805502a23fcc0ce90078cee40163ac86829fd33fa433c500380aa3fca800c6410eae18e27f1c03d01112bee2e685cb0b922bec2998af88c97174c01e803f0261188e1cf83a31aed187e36f80970c46192a307c6750cfa183c30f862d0dba3f8a7ffc6171ffb191404b4ffb812e1904322860f0c2e18b436c8fe39fc601727fcc097060619147fbc7470db13fd633e870b0db93f1602a805719bd351e7e28d469fe705440c247898b961e227f8c5c908d13fbe02c800301cd3dee0208f7a8d2f1d6434b4fed8e8e19627f5c6591fd31d1c3224fe78a96302234dc61f0d353f96099813719153f8e00383029fc3141c4e14fdd80e201cc64a4fd98146027c6044da38256368a32ac7570ca93ec602c80971f6218b27dec53713c535362e685c9032e25ac29c8966846b08cc14e406980d2079c69b4069846a01a42e985d103ee07b40ec473780aa17342e480971f72191414f8617053a19e411281828acb3ef433a42358e6e08947ec8069039e34dc7ee8c19013e01440e58d150aca05040f8812b19ee31b47e0802b0cea183c31680591a9a03dc11a8c8e9fbf049c7e84fdd9fb2011c0314fdb8eae19d27ecc0691faf079c3734fd58eb2199a373c5d30ba207b40ee46d58eae1b52334c39500ae04dc04b86410c8a183c30b86eb0db20ec422783008c37199c309c7590c85002608686670cd2184c30d86430dce025c004835880d301a46a64fd18b9a045a034c5cd0b923f0c0f68d1500d2079c69b81b3199206d46218047011207c467b8225046a323c0238175003e3ecc0958fd09fa7196c396867a9fa3329c056813300aa31b40318c1901ee00ac04f8fcd81ce016432a8fbd8eae18b27cec7590c9d1e2e3af873c8f130df41b241998c3e19f2034c5cb1252173448a81ed1a2a06640348f9d09121e243c589210b9224b47de82770aca0a7411281f103ce33dc69b81830cf2185c3228fcd012e026c04f8c4318323f3e01e80629f9b282c1aa85ed0a123f2e3b087258eb61c927e4c67d012e187c3244fc78b9a3eea0becf651b4d05de0bb801b02f93f162e685c9046a3f0e154829c9f8305440c14fbd8b923ef47dfc4691b4d3ef62e6813b026e323c6538fbb816e046a7dcc1ff012e1a547d8c7570c81368e022808894170e846c2406980d21cde2e685c9053a15961548d4c80d317442b985651b461cdc60c8fb900d20d1419d84b08e6f282c2e885cf0ae615ac2b28737096612c42e0804f046a323c0ba801f104603dc06e8c6c8e6f282c6d185bd1a99189e31387369417282c7d8892a9f7317442b985650082010c25b4fb189be368c1f78277147617244964a3b8b0e17a4508cf550b55282e4958fb91b5615942e88573096215ac27284d30b96282c51d8a2f05d60b9c7d88a109f7313bc6d54fb7803a008c0ba4fb580863d8a7d8c36706a636426d1cfb11b453ece2e6811a9b47368c647891f07ce36127abc5871ead3ec611a8d4c9f3b28b421c8a188ebb3e74356462b8c561d727cccf990d593ebe10f8fad8e963eae3ad869e8c4b1d343128fa98d8a0a82315c62b0e9216ba7d3c1f705413e962cf85810c0e091c2e14fa38c561b022f5c5930bd53e8636086a78ebe1a9a350c6a1054618943624f9f8eba3e763af869c9f37039411547418e821582331c5c90b3617da314c6290cc53e663af87488df31d7c37c4f978e9e1a827cac01f00421272306c3c107960b7400b86cd0eae18327c9c5e70a9e1d743af87309f23006401082f49f1f055c0aa82669f1b098c0f682668b8f18142e342678b9a099a7c5c5c90c063e2613885e08003001c0018001072a0c541f3830101d21b6c7c3c72d0cb505660ab81590afd3e162e583689f070d040324f818c0e171a06fc02101bd3dfe19d80649efb02bc06c4f7b8686019a7bcc41d0b8d3dde2c085c69eeb16042cd85c29ee711e41de4f71867a019a7b7c3b10daa1d5c3754f6d8b36168427d4f6b890217827b4cc05086630427b3c141028618242f04f61858a3d827b2c47908c93d8e19b80649ec30dec1b04f5f84ea17827aec2730bc13d6e2d684a51eb31d2c38ac75b0e293d5e2d685e91eab1d247a9c75f0eb93d462c685ae9e9f156410e4f4d83f615527a5c20f04f209627a4c1fb0375) (ReplayFast.packedGroup 6 0x7d46b14feb812e3fac07450d78b923d946ad50cf8a96346a6bdcf651af542ee2e48f651a5542ce2e48f65215f078c6854fe5864a0ec26b7c051219d10ae7f8842a9a8f172468383951eca342a334c1e31a2910ae334842b216635fc6b790bb1ff635748578d471fc942be6d390af074601c4028815109863f227fdd0bb00e204d47fd50bb8132028485d4ffb9b4e172c6bf83a300a2025c32087570c723fec698854b1b2a1e248548c3e9ff7369c6bf83a300a2025c32287470cf207946d38d7f00a233bc0a884c30312089411380f3191535be334842b1b4e42cc6bf83a300e234440f58cef09863fec0f68d5d026a35ba7fdc42b1a22027c0f18d309adf35bc7fd8d7e9adf35fc18983191ade3d846ca50d599de369c2b9856b0b9617346bf84dd21a7130c57c50b3885610c46c550af83e233ba854c1b52166412a6b1c0691ac535d60288d851aea00bc857504b805201f266dc22501e519a603880510b9619a466d904b03de0da46bf8d11058a35bc0178313215236543c48c3f013207a40f98d3119de06d40a8819b00ba42e63188684a15301c402880a1072a07d46ae8135213d412e66d866900e201442e485cb1b1607a40f981f503de34c46778d5d1a22027c0a8813521460d5482550a380a217242e590cc9fff027c1cd90a89ad30e4c02882c306320c0a66dc0710b92172c09b843303d207cc0fa81ef1ad23ffc6808d551aae346c1b2837b06d2027c15d904719b53ffe6b483a703de07cc0f48433026e19a403885cb21a60d943c4837b06d20aec85c90c300a217242e585450976336c66f90a31a45336e02883a11ffe336a861c09f013230ba66dc0510db219e418183131fe6336a85cc13700e2014485c8d071a06026401483a12185434e0f781f303d201446848d2719c6027c85150c5813e0e8426090a8a14705442e485cb0a8a12ec0c28fc90cf2115c3a386850d72066c0fd82869ad307cc0f48433026e01c42e485cb2146434c1b2836906d60aec16290471ad1430e189909fa186025a6b4c13700e2427c6958d7b1ad2027c1d083131ff5427e09b807100a202841cb90c5213e337a869c0510b92172c6c48ce301420e5c0a890cda08e3f22851c1ef2145432e05280eea147432c68346698cd207d48698d5c8cd3041c084807100a2433433483a703d207d40f790a31a02426c68d8099005206d480080788cd3433403885d10b9643541b2836906d60aec162839100ee07d485186691aa94356866843303ea355a869c25703de3442866c257219a43460f78d06a19f12ec7e450cd84ae10cc083810900e201442e583a121960e9c0f78d0921720d9404c802906d6400403d50cb8866172c863836506d20dac15d90c5219307bc68550c783de3422862c0710cd3028418c8668a1871914318805ca18311f41de50bf9b4e0fa464750bd8b92340463b8d111a2a0fa42f28baca17730fc3c48d94a14735746ad8c330866428a85ccd111856342c21987891a1142de6478d63015a095c08850b5991610cc64250539fba17242e690b515ee04440569052a16b422412b8c771a2217941f4845ea1670dac1b250b181ee03a2857c31300b942b66458c67187e02b408f810aa0771a7c81d8ca686bb141c1ae50ab8c621bba1abc257002600540888357033d42a618f8ffb80a23fea853c1b313fd188e3118d8507363642852c641012d428e3c48d56a1433f7464a909f82a23f2284ec3a1193d426e1d08d54a13317246808d090bca10cc5e34fc99f92061284bc5bd04991cfe3ad873f0ac1425613e8946a11b17242e6908d04f20a0457b50938b92173454a8b1f05062b6a848c2570509423e31886989fdf01440304119805200ac613811918993f360288fef0e1619f40c18011000a3f327f7c0510c6a19747f74a0b874a282a7f4cfe9030d42362e485cd158e09f4546508b9a36089c63c4613802e025c30986108c9319240cd86898e161a22844cca704ae3452843c0af01dd1b463a386d0a10b05540ee508383c6333236fc6bf0dbd420605780dc9efb04ac7be507f8d7a1c2c335507d939a41ee7d69044a003400404b5079808e072c83bc15502e941d632180968c37095c04b861b021541ce1598252a0e333ec12b8d1a846b17242e68234a0df014404c807900b641b6318863ca0d701cc0cd50178eb6405a834c27d0541419e2e985d103c241960f181dea0c71b242d886cb0ea91abe3ad86aea0c300fc031505f939a08247d7505d8de21afc31f505b8096037282cc1cf2015415e0f38c96a0ab1d34362505399161794647503d815e03c24e6c5870b591c163ad87048d3f17342e589690d3e25ec2e489e304fa0a8c81e86c28d3f1a7c4e68c9b055232624e6c5cb138617344e646ad81f603e45ee469f8d5a038c2e585cd12d2270c2e489e30aee15ac13b828312b208fc12382b313c2250434f89cd822e04fc21b89cc8e9b1d3c3a6469f8b9617344b482090b92278c2c385d30ba2325c82985af0e961d6c34f86af043a09740af81b30326076449450538b9641468298838a09f192404b46ad8b961ab44a0503f99363f1c63f46ad8b9617344b482090d5a414410f46ada09e172c2e489e30b9a25a4104869d0ebe1ab412d827d12f640fc4ac86a50d961d5412389e11072161c2d79053881e26aa828c839019a26aa827cc7d1f8e326281ec75b0d5e)) (q (ReplayFast.packedGroup 6 0x1b8c6198d630f123f846ab4af799ae358c2b9856b0b9613746aa84c317892bce39d86cb0d920a92371c5cd085643f4334c42b0006027c05080610b9219a485d8d1b1a6e43ac69846698856000c05080610b9219a485990df0dc607ac8758d108dc7000c84180a121660184334842b00c215cc2b584dd21da130c2e485cb21c104862b9856b0b92172c2e68d2b1ab6366c857825715ea2bdc29c8af303ca1372030c1e90006027c2e6842b220643f468d40038856000c09081f5000701842e4800321361a562348d5c8007000c12b85cd0856258a22fc1b513f5043e846909280070184001810f1416117c0be83a321f505f62e4817c88bf018450580031b3636541d18cf2821f01840f78d070742351c688406188560184087812180d217242e589c70a66270a087c1f500c30184001842b00e2014465580970c861d64333868308be1a540908d55195601c42e585cd04ae2bd4088810f002202a408e819b036206d40d98c37184e141c6bb41218d2a117c0018cab00e2014403080970c861d6437186410eae18e421585cb0242356c6b190f51aae1e248548c3282431a5422f8003195601c40288061024207ac04b86430eb21b8c34186670856172412b8111021e0044054811d033606c40da81b3184e43e47fd4c2798da310c664804b01111a5609081eb19fe341c09081eb0006342c680845f195601c402880970c8e1cb438486430eb2199c21581050b921a547b280f320a51a560f585c9046e11a485e445f83e604860018cab00c201c40288121012e190c32287590e8e199c341867908be1a546aa842b000632ac03885cb0b9a095c57a81110022066c0da8c37184e40bc67b4c27800632ac038842b04ae044405285cd0b922bdc0288fc11fe6089429b80ed216d1a5622f8d5508be337c22f8003195601c4028812100c210ac2e48c270d2a361429b89c6984f117c6834695812e19043ab86950b9617346bd8fc9044a052c84681af036207fa22fc56b024215cc26e842b0b92172c874842b00060484613856b0ae61374655807100a2025c323872d0e12172463f8cf71fe2117c6774c7f80060484655856b0ae6137421585c90b96438c2158003184e01c402880970c861d6437186410eae18b40308ff11aea369c7b090c51b2236ac16183351add309e2b5857309ba17242e58ce721c6366a090c003195601c42e485cb0242309c63f8cd6984f01c402880970c861d64341866700c210ac12b8111021e004408e819b036206d40d990a3184d04860018cab02424342655c13521ae3fa2090c12100c210ac0388051012e190c3ac86670d06411c66b82570222043c008811d033606c40da81b3184f309c8058caaa08f19143a3867900a217242e59048824310ac0388051024207bc6808135012e411c321830b06261d6468186670dc63d8486d90c71adf0d641b583b88243000c8644061824210ac0308d6f19d7348c0f88cd119d634da6b7c06104ee14bc86c40618242348c0908d1b026a41c4215806103d635ba030cff100c141c60908d1b026a07bc6b7d07119f5000e00183951fe243c2001d0cf1ade000c2a58d84a19f04840018d229adf07d40f985c921ee01c42e485cb1ade335c0f78c7f1a0135be03880510006025c32187590cce10ac2e485cb0a8a433c12b8111002235bc66f50cf8006434263fc151178f35bc2a24003824210ac2b9856b0b92172c0018bc703e201a426e854b21c633425e3c5c921ee000c5e381eb085604848724bc78242000c215807100a22f1c04b8135219e358a5e3c3190b92190432287570e8e18b436c867921ce11a4030854b00a233dc85f805d000a336c0c140618ad615cc26e85c91a36334469b8d310bca130c5e3400383ea07cc2e490f7063201c40289105012e190432186450eae1d643a3862d0cce1b6433c800304ae335c7e0805d00c20894003830101ca03cc63f507180e2014409080970c861d643338193085641c408880a5015a43fa882c31903de411e03885c90b96333482390eea20707bc67d50e5a1ca0c640388051012e190432187570eb218b433391030006095c2a58d62800710ac03880510222000c02e50e58b92172c2e6907121ca34da881ccfb0a963452880cd3107d231e287fc0ef18f143f612b89628243079409050fb99e635fa87cc5c90b9a095c2f28af6a1ef11a47f44ffb88d210ac0388da71a223fec6c590f585860d72872caf50a662bda806c04d01b13fa609a81371ab904860f381209af73fa404b4121824210ac0f48d551ac6335c675c5730ad617242e590e4824310ac2e4812108d233aa679c5c91af533ae0f48a0b1b4e0e8c80641219fe210ac2e485cd03d204846778cf70bca2bdc12b9082824304d4038805103d2025c21585730ad617242e584dd201a438c32187590d06199c09a842b00e219a412b8151021e04440cd80a9036231b40908da31885117e2f2845f178e0f8417f84bd19d62d2419f8cf2a1e71d6437150e780a20c6487350f1872e35fa806c5730ad617242e58d7f1b0a13742f2900d178d43be02880970c821d5c316805d000a3f2222fc5e508bd43b621585c91afe3614875c5e5138d43a666b90e31ac5439e180830705760b0c7c290151b21439626e90e3898643865e385331789437e0f18d00a1bb11ac0a150db826a10ac03880130586044412b90c6a1b3) (ReplayFast.packedGroup 6 0x249c7f986e70c1e1e2418c8ca2823302c40f685cd0232046c00c801f01ce02c4001869f0c2e2b3c7ef86e7206205d4612417d8e5a194a094c0b102fa07c4094417d8c4602c2094c1290b96173433a812901ce02c400180511926327c0be80690746130c0f690a0825302c40f880b10252188e31181e71ae9188e04f80b10006415a094c1290162000c34f86170a6a01a230bc1f5016104a605881ed025201cc03a8d088253000c34f80e7016204640f681f5159e01a402880970c821d5c31686690a0e185c6714119816207b40fa8cfe81cf079c058c0030b96173408c8c9b0236008433d800302321a7c0588cd703d6340428381f31ac502c603a8003023240fc64d85cd023602c462c80f71fa204740738d750252406431787590c76188c09d8d5d21ae3f7c619837100f5188e0738119000640fc64d85cd023602c462c80f71aea406431687570c8201d402885c9012e0e7434a411981ce000c2e481190c4607ac0f98d850b96000c2e6865b0b9617343718675000601442e48c9718de3f74653809f0746025c32287470db23e1415d82c5193a0c4c18083e908d23292371cf85004203ba311c0030b92361407380030b9a188c6918c9f19be027c7e38c5e8c47039c08c85cb0b9a188c33ac11b0cb300841b4462382fa000c0288ca7192e324c80883a3013e3e141628c9d062643bc307800d030905f62e5800300a217240f78f8500420b147d98c9d192e327c6498c95005e0c4c04f805d0c5a1d5c33a90488233000c34f8bc7023207ac67f8fc718fe188c6bb8bc7023207ac67f85cd023602c40738d751f8e188c02885c900ea05f404b839d073e3efa0bec0030d3e07ac61e817d0a0e341a0bec6410eae18b40288c6d0056307a08cc62319163f1c08c81391905046607386231916173408d80b11aea3f1c7f08bc701ce188c6458fc70aee15ac12286e302320e741cf839302fa366a08cd04300ea173408d80b1014a35d47e38051012e190432287570e8e18b432c8ce70fe6203408c8c75189a307e07b8058901b01d402880970c8a1d1c33c86410eae18e40d880030d3e3ee4298908d1f92061c1a98005029a089c03e8c730396307a3f9c05118f2314c61b8cd08dc733ac7f8880c8c472f1c07380030d3e1fcc0f58cff1f8e35d463f8ff119fe173408d80b1014a3f1c31180030d3e01446238075012e19143a38659187a1b8c28390bf216231b2371c051189e1b8c6884c3d987a323a623c0511a1232146308d8b00e603dc1f48fea959f349c67d85071a6d1fce6d585c908d22f1c0738fb11f8e35d42e6811b014a02c431180510fe6025c32287470cb235bc5e380e71f623f1c3f985cd023602942bb856b048a35d43118acf188e410c0d88d5a8fe715ac2b984dd00ea36446428d8b202a0fa43f94d5b8ad615cc26e80511ab63ee42618afb04f235ea623cd27211631e4880807520592b3e7d88fc71aea188c0288c47159e20340398151202a3f227d8c56b0ae613740018ca71926130c00185c91fe232942f289de978f07cc6d585c908d22f1a6a3c917122a09f44964bc781ce2f1c7e38d750b9a046c05881ef00a2351c666811918ea3134677807301ee40e47d84d4781ce351c5e38fc71aea173462fc11b0162320c7e68c5e978f000c2e48ca1192611a400181ef192a054403a8c97013e17242e58061194a42745e34d4783e6351c7e38dab01ce35d42e6811b016207bc6238fe199c632146308fcd844e03dc7e64dab800617246c2c46900c135d67ef90c2988f0b0c1cd80750b9a046c05880a51f8e014404b86410c8619143ab87590e8e18b430886590cf219a46238d6f98ea313481590b0988f173408d80b1014a3f1c0288151002e00ac62382271f8119a62e6811b01623f1c6278c770cd233326a3c003194207cc0738003192e17242348003192607bc64a8151073601d404f80510b92172c03090cc8cd303dc80c40e780061a7c2e585cd03d2039c64d8d630236008433485070cf70da46ab4669a1be039e0f280030b96173433480e70cb70da464f80210235039e33481e90b92322c23481e30b9a046c05880a51f8e000c34f805100c220346758d0719c632146308151044e03dc073865b0e5a19ec298818899d7173408d80b1014a3f1c001869f00a201d41cf8507199a313c63b80f7044e039c32d872d0c8e025c04c8c279fbe30aa406c00300c2173408d80b1014a3f1c0288d151b4e339c0398a0b0cb61cb43238c27012d19a62e484690ad607a42b984dd000601442e485cb00c233ac1b4802105760b147d98c9d194e3294808831307461794181880d0db21d1c3228097013219a43c48c2099d715ac0f4857309ba000c34f85770b92188c6a38fc7048a078c56780731ab6141c80a8d8b190a17946754d5b8b9a046c0528fc70006018464790bf19ee089c8168c278132309a6a3c1e319ff000c81d4cf380e640b2675c3e917712b3e2b5857309ba34445e28ace99cf01446478c6d186e33da645c003193d31fe09c8c8f190a30f62838c76986f089c81a4c279fbe310a5e2cd1509863332567c5c91a2a333463b85e5044e2b3a371c3e9216119a60018099014230f47ef8ca288571b543164061827204f46458fc71949000e2158003013e018433481f519d519a60f38060824317344b140618cd210ac001809f0132028403081210b96))) (q (q (ReplayFast.packedGroup 6 0x42da076c23701d911760f9806088af07e403081eb03e6000c5f885c91832115c329445b80c207ac0fc800317da342467d85d30ba21b6403181d9007e00f43258043189e30ac6128d0306ab0e3c08f837511bd07e60f280608337008c17d40e782a605e2058c393073e366a030cff10162328403a80e71936324c0308c9700062f8c2e985c90ba2173436c845f192232540ec81b31a8d018664d8061192e0154652909d00062f8c14f86d9192219047e78c208163039c0588d571fe23574219800317f21b6422f8d1b196e174c2e88d0103b206cc49041218082019a058c0e70b9207e40588f650242349c39b8d908243039c0fc85c901623d940cd83550241115e7b28288833704d40388d3719ee366c02a83930146025c32187590cce1a0c0cd800308be30620cdc003183204d40388d15211205440cd81b1036a310c7f18da3023a2034636435586aa0a247e786d90ba617442e585cd0c890a260018fe6816307e40738003016230146c88d8b0bca117c0018c050db2115a058c28903f2039c001864908b602c422e8c1108bf172c2e686d908be018a22ec39f026a10cc2f2866900e2000c3238141028e0474095846b17ba1174054870d021a1afc33646478b921ffc8198097028e191c235872d0e121172329c00317da3da487c8c1088b70d5422d4649826a01c400185770ad6306467b8da700aa10cc08786d9044a09146648141029a04740c1867d0e1619ac865810c851307e4073813500e2000c14f8289180a338c6938d8b0db201545058cbf0c823f3c61c4457997e349c2e985c90ba2173468481d904ae429a144c0e7053e07e400185c90162115c3248beb19de10cc2f287ff1f9e0a22324c457053e01541448fcf00063da460885e50b92271a144c39f06aa04d403885d30ba2172c2e682890db219160f0865b035d19060dc809b1f710a260018c112066179404b86470e5a1aec144822501e619ea22bc355053e04d403880031832369c36c8a0b08ae3f3c62146179582138455f44579992026c0dc845686ab000c2e585cd17e21b641aa845f803600f483381ae86ab000c0318bf08163039c0fc845b08be0d540fc80e70b96173430b864504ae141c3f980b115e90d56073845b03f20d5430b445f8006174c2e885cd183234548448da70db210cc0ec8cc9036627ea22dc00317e233ec32087f288af33dc02a8fb883f307bc073813500e2000c0908c0519c6342402a815104ae3f3c6848d270ba617242e885cd03ba30e40da809b13f6066c4ff86830eb2190c04b84571b163d946c483951aed048607385c90d2a3d9422d864106aa3f3c09040b1807a190412b85c91eca04d403885d30ba217342198cef00aa02c43ac86430cee1adc22f80970c92194c0fc8fc10db20a040ec89fe8ca7095c2e585cd15ba0d4c56b901d00c919262e48f65026a0a7c848822501e6194a22fc5c91eca0e6c6bf40b180e2199c341886d016104862e48f6500063da412b812086ab095c073813500e2174c2e885cb0b9a077422f86e3036a026c4fd87a113fa10cc1aa8cef012e0544324445f800617347b4845f17b1190612b85c91eca000c2e985d10b9a2fc469884330db2076465989fb036e30bc01e8da31ec63e0c6298d1f1a5e0f6c573445b8b923d9409a800317da33ec6668d1100aa0e742198fcf00062fb42e48f651a2201c4615809b012e191c39687090c82050c235847d08b6343c1f08d068d2b039c34a8ff10fe5243e1c990288fe73f3c3f9486d83623f8c6d1811d18ce2036054810a8fe7174c2e885cd03ba0e343f982570dc620346958d95036a10cc4fd46e38ba617440ee85cd185e30fc21986e313f520362e6837113ee2b8c0da84331a611fce2e985d103ba33ec6158d111a1610cc1b88a0f0dc7309436cc04100c51a5609a807100062fac6048bed17e20154051839304ae054404b86430eb2199c341819b036206d40d98bd917ce011c6d18bdd011202a408e810a8cf7000c2e48beb17c230647b48c11044e1b62073c1e301cd196e00d80628213400403e40e78ae615ac2e585cd01ce07a481d81351aae335c6808d630a0e13746aa8af70986042457c4653886642d41138cee81cf1a540f4903b0ad6000c2b985cb0b9a13740738bf91aae335c6aa8d630986141c32d8af681cf15ac0f4857309ba1a5481d857701ce09142e682570ca6338c6428d91202a089c54746538d2a07a481d80e71fe2095c2bb856b048a19ec21986531b4d1a560f4903b0aee15ac07382451a0234246668c77044e1a5236cc5e5158d1a562b9856b1a0e13745e28431158119ee2e6810f151a2bb4159886d01ca31f2073c0e703d240ec31186448cd319040a0465b95f2041c320890e8ca7141c86a4645800615cc2b585cb0b9a2fac5fc8c051832095c28384dd21a63002094c12901d9190632580628c4703bc094c01900c5039e7ee8c9503d2000c5f68d091a2a0e7c66680550b9204a404b86171eca039c68546179a2234542b9856b1a0e13745e290988253000c5f68d15073e333402a86450e8e1b6468382c3178a0c0c185806502330064077406d808601b2073c09d1f9e30aa058c19b002205440888ce3086633ba001c0b103e2172c2e681190cea02c400180e703da3252073c0e70006324c08c8c9f0252025404880b10d3e01442b9856b0c2e01a426e90111a9a) (ReplayFast.packedGroup 6 0x320e13b819304c131fe7cb86c498fb0a34108826098f3250c274893c98ef121c2524c758c0e178206dc0e10032036a639c5330bd131be2518c6d8e121c9a17ec2210aba129a179c2f3003a0bf2395c72b0d263d22633c45508693186103828104551a2e379868a8d631ac47cb904c8a1b14cc2864c5f8922145a62cc5870b5d1bb635c86ec98a71d2c2d74c4f8b061902626c07500e61432623c26d0bc1310e82a82a2837b07ec0de4c3f878610d261ec1a90a3130de0d482609867082412e4c2f80ea01cc6124c2b8e9a1c9a612c4890a1d3086107828304bd307e02a86dd1fee06647fe800d0309306600c81748d6f1c0c35b4c158092022a145c257051530461b28369058a0e42606c04b02f1302680986d6980b0b0c18f8c0186062ff6215805c97f3160c0bc4bf5805e027c195805c97e300bc18983030856016a5f6c03d01152fae05b80f097cf14ac1c74be380863dc25f0c09d006a0de403e4bdd8556051a5ecc34100d5090e19f8242978f00b402e463b893618ea5e2c5e308d1186e039861a876b11f41da42b7978a0ac615b82b10bc12f160978f6b0406021c1dd4af986820ef20edc1d103b52bde23c814695eb00a4192837900b62bb6836807a95bb148c28e4ad79f420a82567c4790289025e12b80970d02042c008819e8217095c09a810a8e5f053c0ce872f02dd2b1e15e8300951f0b1c17c4a0b803e03724ffc20904b127de1bc807a921f0efc3ad48df804605e246ec21d1f5621b636182a0901b03a47c3861883ab07540e985e08d7f1ae41b582de89e3061433b867f0d721b7c35f82e1060a0fd427847ff87d203aa3f9c3db01a905f60be86188f4301742b286968ebf18c402e475b8c421a723acc1f50be91d5e15e830283b70e1404641d783b6177c0eb474f808e074c3a3c12f01111d1629185e08e87007c0bd47418c62016239ec52503b91ce685c805c85931b2415142c785920b1c2bf47378bfe3dd2397c6710d09090e2de8500847708ec2b882428e5b3fd4181400980ea0022084c06f02111ca602a8fc88e4701546bd460d87921832390c0751ffd183e02b860e83f301540fc471f81423f9238ec06f20dd1c662e68f8c8e2f01bc825400380063da2388c04b02e91c362c08f7880bb014402e405980a2016202fc05100bd016e028805a821701c4085418380aa060a03ec06f00f901fe037807e833b01cc0ce410d80e20432088c07102210c1602b83048607015c181407980de01e21adc07506b50c0602b83008613015c184430780ae0c1a0c4c0550311061602a8184830f01540c340eb80a603aa074c05301d10d6603a835880f701bc03d419f80e6067a385c74f0e811bf63a786fc8d571d3c35546618e9e1982384c74f0e2d1a363ad868c8c2b1d1c30a46718e8e19c2328c7470ca11b863ab90a48d971d5c37046c98d961b2235ac6cb0d691a9636586a48d271b2c34946ff8e221bfa383c7390e511c0e39c871e8e031ce438c46218ebe1882379c75f0e451bc63af871c8d7f1afc39046e38d7e1c0a369c6bf0de11b3e35f86d28d7b1c2c39746738e1619ca1e6c72d07991aee39687008c231d6430846b98eb21b3a337c7590cdd15863a285608d6f1d0c2b046218e7a1582225c70708950f3637983cc802f188400b461d8c3a005a30cc619002d185630a80168c23184400b428584ae04d4142469780aa3f022e3c5810b8d1a562c08f808967160c25945198b9614622fec5c90bf917ee2e485fa8bef17242fb42638b9a098a2fac5c90be917e62e485f88b7f16042df451d8b961472258c583096112e62c184b8896b160c25a44b78b0612da28dc5cb0a35147e2e5851e8a2f172c28b45c18b0217022e2c5810b89170e2c085c284d3173413442658b9a0992130c5cd04c11a461a880ec8d0f010c7bf46838006306233ec003182119ee0018c0c8cf3000c604466d80063012335c003180119a60018bfc8ccf000c5f8466580062fb232dc00317d5194e0018be08c97000c5ec464980062f8a323c00317f119160018c148c8718042f046418a4e178231dc4990049173e39c869088bf14ac0ec445d8d2e1a0a22dc47908c1115e7b3827102810d76095804501c10d5e23b8142829311dc0a4435588ee119a15cc70b0d7907e609a82571f820a2c33c87470d7103b60f3803e812f1d5c332406180de026c0dc803300f100fe030803f0006173408d801900c630145fc80751fa2049408e8fdf1f8e000c2e48bf117c240cc5ec8bdd00a604e401880ed00f218ec3ac8643121e025c604839d1eca3042076c003036206d48218bec80c3078c01f85cd0236006408280610d3d02c60018bf480c3018c0018c0517da141c0f48c18807f018401f8ca1193e015c1cd81f9192e326c64c800317c607ac64a8fdd0db2018c6488019004e00f402181b301da308464e8c6f01360dd409c8108807f02c403081e51a36000c5fc81eb1a02355c2e985d10db2018c65b81d9007e00f432580430366316461983551aa102c622b866908ae116c12b806103d607e409a8fdd0ba6173c2e885cd053e0ae436c806b00c6076400d8019007e00f4325845d01da190411290910d7a1aec385872d0cd61ba434380b11a4e318461c8c25023e2372058c1350b92117c1ab8f65016210c41ae90b68c8315cc2b5824f032213dc269445f84ae04d4856843321f2)) (q (ReplayFast.packedGroup 6 0x114c5b950df8812437a831d0630549446626d874a9ecf11547ee4c6d891231b47b35117803a05e288ac5630bc1444e2748f5a98eb160463a4c6d98da143a888c53309d22842887c3b3083a120a886cf5321f9442e17584b6a21314cc51d5107809e0e42882c6a5043d40be8178f50a207310c7a8510185e205cc25b50ff8e9a273287ec53719fd43ee1788390985730ac2864d1b9a36088a87cc4eb1ecd43de26e84fca1df166c2fc4405880a101c1f88b40a1bf10141f8887aa1770fec4474fe789c23f9a3afc0a10ebd186e09a861aa11b00e486f4f7589c63dd2824c58f2091340602a8d00996702846594b55874e2d52844c525217541be0549088a05300cc8374d9b80aa4232653c31f2051044609b811093ef02744fb4c678786319a57ac09d15e91c76014871c993f14946cd4c95816e03ba63bc4e118ed17ae14085ea8e2f026438b470d8c0a1c32649c071193e01cc64a81eb192607bc65385730ad643ba870c60321c1317e2908c5ea06b17fc81a46638bfe198a87ac4c30c1d43c60388073186543be26184dd0f3143b62b88260a1d7059c0df50e9a1d21eac29087aca1d314a42928808a1cf084411e50e58b22179a871c28f0bed43861488f88a1bf0f6c06b50db803e00640bc50d982a6064286bcc2b0b5d43562bd84d8a1a7124429084b2997f32fc28c50d18aaa33442d850cf813e183a7f8c2bd0609183e7f8860ea19b05440c450cb8c0217e247ec439088e111447e50c9902e20542058820979f16542c5859117a5221e21c8445110d2d4e2758b5296af13ac27384ef179d2d5618c909896a32d445aa853116ad2d4629b853316a1431e2d2848f09a5262e272898aa18726245a9c4ef13ad260616d82d913012d3e27084eb09d22d4a5a6cb4f09ca2d3285fc029217d28462c38a110bcd42fe04c8ca100b142f645f88d102ce230285dc1a903b11bbe02480888ddb0c841bc8035013a0e5415e86ed1f621b5c7fb86b90dde0b7420483b08ddb0c841bc8035013a0fdc1fe82dd0dda0ec2309c071015a04cc30950b987ee0ff42018b909eeb16242438f750b5942de81585aca16b130c0c246718c7a19c40b750b3824e022a315c62b0bcd42c60a68728a15f11d423050ad82ea12da854d06b0d12340a853c3cf0afd42962b7857d0489428e1bd83b8a14304ec1f480e8a13b0dec17a509b83f60a9284cd099064a0cac7a150999e660cc479b5093825e1782848c32b1ac9423603981510c21422e09f8252a11300c408f80d4a1070abc1295029862e40a2838ccd10a9d41be0dc807ca0af1d442d85053829a060a825c1971e95412629b84c4a08f09bc08a503f8b1616ba7d7cfaf0b5940ee0a88728a073059c1118d31095140d62cd85bea06700d40da81088d231a443364d079a0e13126aacd55209940be3a58fab1a5540ae3108748a0530c446f9501d891e12ca80cc4870945136e7d5822289af136c2b684d6a02b0c4c78847418e8218f22afc55f0ab20faa808c5870bcd402e29580870721400616183589fff405c3a54ffb82ce12a27facfeb1bc53fce350904c9fe300540028c009fd70c641928f0e9813302403d48dd840e23725f8c2bd17e13f9e63b8fe59a62087274fc1891fa603aa73cc14704e6050a6f4cde91d3e03dc73c4c478b9a311a7f0c5370bcd3f7614085eb1f9b0a847e4c6c90ecd3f1e7d5821e9f83123c26c4fbf868a01aa307c60f03093ec615e830f06013eb60a681848ebf0ec43af86ee9f4300f40334f9b86fe3e3616283609f13168c2fb4f8184de1782088c43302213dfe09980ad01d53de6166857e98fb310c2d846f38de61a72481c0ef0489239e1358c7c90af215c473881d019a240a473c0c9019e225242bc85711ce032c5334f758e961c542514f718b9a09ac2f04f698b4217d237ac5890b55129e3048f8885fb0b6417e83df0ab6157c2538d31043d0bf637a86f70e021a9417e4f6785b23d8e24484a29a2b168c1488d149c8b0b5c27684a29b5713a46d58701094a155c2ae85ad1f5a08826d5c6a30ea208842ac85ac9b4f161c2d54d75891e35d26cdc491034614626cac53318df122463785089b2314c424585089b1709d4295808703b9362617382ef0049361614082a29aff373476883131da535ee7648ed50a0e3b7a6bbc7090e6935d627a84b09adf09dc2fb4d639ea617a22fdc4610bf5357629785e89ab73eac8264d57843e355635287550b5d35462c185290bc13536274858d1eb534de2528d318e021a8a697c2070192087a695c207043d349e1418f569a4712242524d1f8b323e6a68dc6a50ded345630185f88e0f1c1c3594c0587363012688c02900b641b438b4d0f8e161d8a685c049011934264d3899105ae260a683c5570ab60faa0adc15b02ba15fa681c073209d0e7e1cf82c309860c22680c13d1ff933fe2c785e899f70acc1014cf79c8a00c473d4cef89d212a4675cf590b59339e24484a699c7013c5474cdf9856142a66bc55119a3189c3a84ccd9c3603ec7014cbf8a3e148c1b04cb78492170a659c39506322ff41834ca580520dc403d4ca388660d62650d06d00f11fce01c87f2993b148c28c464f86520f6c02d864f01a9326e0298fea9933013c2578178992f013c0124c918b4a15fa22ec1ff08ba41aa047c4b70a4e14a40474c8f829e06cc0ce4c8b874612f41814c858a16) (ReplayFast.packedGroup 6 0xbac5a285b7081a22b2780ca2b162e07ec27985b90406151477945b78e1e40ac5158b1703f647242db85270226463c25882e9079d16de27985b7040615147804c858e661cc43928f530bce17b42ab8c84a2d31ccc39887251ea6143464191bca1f714cc2c985e680cb01945ac50ed8ea21c0c2634b69891e12d25accb6916b12d6e299854e96b32d6c220843716b132462c1848f192142b65938441166140ae24a849323bd3e3e137916b0a4e12c425982e91f1e477a66fccdf0b591bd62c4848b20561bd25dfc4b1097212540ba4b4b8a4e020c87d470f8a4e007404182f123ad182e83b8175042e09822f7c2070b1a08a2239c43f08e510464d184371349019603291c90c06051a032c5ef08220192239c439177d1046178826f08221c6408980dc8823086406e40658c1617bc17882e92392149c137806502ba0ab4876847282bb05748ef40658c16472415a85ef09be09bc30582eb05e20ba48e483ad055a104423985710b0a098c089812700c911ce8ef801f079e473a208c1eb080b476413043ad875a1014208889b21722df21d6d0ad22d22d2a032c5ef05e20bac20f916d00ca03c429391db075a0e341d384730e1e1d342d5843f23d710dc5c4447388e610fc21b911b17150eb621f83aca2db149c30585ef05d60bc4174915511ce044c0f5916d0b4a477c280815ca15b2dd45c883ff1661182e30591c88bdf149c8f690ad0bdd2d2e5a583f31761476e74e8ed91bce39dc784822701ee218a2f7d1c90a4e09bc8eb91db010615c42f791eb04c1476e29391d723b6020c8e791dea3db149c85691eca3df03bc11d51eda392149c13791d7010647ac8ef860b042e0ab413051eb8356477a8edc26f0afa476c1e750ad8046007424990aca3d3166c8e8c46123a1479e24585310a1547968f28a81089e29d28f2c45308a229c28f1d1e310aa100c53951e3882a0fec42851e1a3b2098a208c41507f6104443d51df84de47648eec02523b7044c38c519b84de46ec089826f01de466a8ecc217043200928ebc369071d47562ff8cb6a3a707bc2fb519b84220a5c2d1919b04894746301828f0bf1473e2c185cd042e12542bf51cd8a66404267fc48b0a72321467f51cb89e61712588c1fb1621470e8db8277236b3f342f4516d851a084448150e588aa43928a2c5330e961d243928f530a1a10a48084fcb99ae2732236c53709ca153a1d6d18b236a26941d6846d086e14cc7e5912b1612181c8e4844116b144ae55381fb228a45b27e5c3510b3e470c5c2911b1f950eb64d283ad08db10dc5c543ada36a26941a88437171214cc236848f075a2cbc27a907106ce008c00e82c502ea12d2838c52722550eb61d684ef20e227328e4c5830a4e3e028e3d13305023f328e1c48f09e6470a5adcb8108762d6a8e2c4550bcd470e88f81f309b146de2cf821104de46da8e0c5330b2217a28dfc6c50549447688e868ea37b14cc28485570bd146ee108829704c536ae108829704c133be0b38cef07ba36aa8dcc52f0aa146de1318261022607ac48151b5a36246ce21f8437170d46c65de8b8ea1cf239c14690e6a34f161c8d351af858a0d9a8aec5ff22b92b4e2c3858d15a546b658d8a3117862b0c8d5c1fb2353059c46e51a7939a405e7ad874b0aba405a677c16709d233bc7fd91a58ab23f928d1c1671245468606486a0a33f28cc8ad8ac4a33b059c495519b83d60982196c16712410c9e196832706363cca8cccf590b55465e8b78ce6a32b34dc111519384220a541305191971610ec5b2518f8b021734108859f0afd463655384371551462e50a8437142d455e1e18a12a1af059c4d346258c4a16b2236c58717022e147e5915708da435a8c4c16705022372675cceb1ec545f61e18b7c9f97455c7e5917ca30f0efc5d5518582ce245a8c1c439088a2daa8c0c439088a29725dec439087e2ef27c0c5cd1f012dc621c844516e145fe02782f8a2fb14e42c785e6a2f7081c39f8c52a2f310e421f8a7696d310e4222843f16d145de21c843f178145d62b1856709a51bce379821c848f0844473828d0b3e091c0f5823c921f081c48751738de21d22820c4870b1241027d3c2771f4d45c68ac8aaea2df34c4111516d9f9a44ca8b5c57b0e3145a61fa840b1679459e24482070b264564351869d0e0218841e98ce6902b033440a516582ce3ffe7ff8f50a2c716bc3a587151f56339c1ee8222a1cf07ac8735161990617a28afc27704c145762cd85f4a29b16248a6515b82ce4566103821c9ef30b2c7bc5157891614e4284515584d608441468262a2a734c411046a185021a828a8c3a70905453e13b82a0a29b138c2d6514b852e168c2fc5149868e010c1a7514785921d9a8a2caa705022e2a8a1d0db03b13ffe1038ffe98db13ac6365119a23216ba8a0c27118e944fe39387091ec544f62ff90eea2070a048814c33820a30ca89dc021003a037289cc0cd043d44de2c086050bc144d60fb82a4a267164c14085e8a263030c0828130859b0b341b450b78916162485b475d8eba27fa897c27d139a3e644ff512d8b4213720aec15d02aa12ca7f0c4e51fc243fe87f87628deb139437a4f9f9f3e17a2895c2eb1ae944a605b8114a24f3ffc2d846a18d4234aa892c4e90aa1447e279848f223d448e39291218e66153a7f0c58f1fc1447e2ce84d2a23b3e5c111511b88a2)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c4d68439089709bc58e8a33175607ec2c8853314fe059c2a985e904ee09840c9872b23f90b4e5d1843917990886032813f05a610e44d5843900ca26bc244843904de14cc22584eb08b215442a782211722284c2c884550bce1d843b187150e7e1bf47b1830d0abd088611081fb160d11662998c85085245a2110c4eb0a66164422a83c30bce32143b082210aa21c94515444b8a6610e41378f5915fe2cb4502845503f632148f8855085a7270c7b3806505a601941378f590a66112c16c90f909d62744389871503263d4c39982610aa209dc2f485911622288a225cb01167628242c881fb238e470c54e43599f9217a2169c26f06d611ac08e844b16e62c24365860b0a663d6459784eb0aa21ccc64291690e2a11647b182d306b13d9e0328bcb146a2e2c58f81fb1eb22d2487c8709237d3d663028d6388d2443a69bc59d1a6d243e2448167040e243a69bc605083a339e27b85be96df2e4c5b1cb6f087210ec5b14b6f971211145b74bbb9782339c21c8b8f177629b2673cb8917560efc5e4848923362ecc53f4bc184de0194300859b05312ef624483ea97772df450f8b9f233612241f58ab097672b14903919e974b107443e4b9384de01942e6852d226d2e461e09156971f0f048be42998532474c1304b2199060a8258bcac322ca28c2589c16722a6339a564d1a5094908863b087630e2a1bf4691822119cd2af629981fb0aa6179a532c9a5087226f23b2c1930e4a47f23adca6509491aa67f28ce687d7059c103875a84430c441f5406584420194354876517191aa603282210d512ade82e83b0952f028c22e4a658e02415a515c1b323f9274689f91fc8b6f27442d8447388722af221bc58d22f5088621b82210b6e11cc51591a3177a10e4532858b174929968b18a4587ae0f648cb4a2b886e08848bc85b688e7088423945b7971e2e4450b8a6514562dd221bc43f044247ac21b85b72366462c5b98a2b82ce12242748a258b163d6a4f6c5ab13a33d6469149b3881e0fd445049759a6e40d2491c20709120efc3ad4221844248040328b8d04424804032876588722eea379cd630e6108869008221236117b638d87150d921ccc123c2a122da1542110d201136648042f68247091247a437982210b220f0c22a84110a66179c3b1870b12a5088653b8a2b174a2af40b38591040e2e0424483bf0c421c4c34e8ce707ba0882379cbc1159228e2303d177172517b65ac92010c0e1d948db827712ea28944e889ed1246059c0fd85330aa617b42f484290ab21bcc8de49ed93da29140fd8fcc948b2a0c8e08a72944b29dc5158bc1241e059c0fd85330aa51d962448a970eca27b451c8a2b144a27d429983c322661c2c3b1476583f62c4c58b8533148a059c2a9913321ca2ada2a9c4890ec21d9438a868d0e4a189c67381c10a1247b42a94a45948a3d9c5394b1789122b265648bb3240a2a0a589ca77157a48348d44a9796422c5c5898a51152e43ee2c883c308aa43ea907cba523822f02906cabd05022f02905c30d07d948160b3820707861d6e2cc875b22b1243e31087131a45181e90084890c0e48144879209887228aa487d2010912181c90291790872059c5d28abd22b216644875205970229945ba8aa9240a0f0c903c599040e1d6a902ca1722b62aa289cc2072271480e0b3892ca40310dc21f89a28e17081c2cc870aa1f7081c68790fa8e87012c3a151ed80ee0b441a891ec948316442c98a40a3ff1144229889ea3fb1224285511d8a66142a0dfc167223a06fa8fdc43f12391aa621f8437170508ae3548733045645b42a751f9a2b234c469151f7840e47d60b38fe51a452bce5798554a3e707ec7a691db054146e68dc8662a3e313ac4c151ed874e0e2a8eacc7f043d34de10e84df1a6d45c60b391709fcf456c5064b3d840e3f9a43ec59b23a90ff6258804f02e90fe61fc8b2d07fa21e2209c413167a0fdc43e51df89f240d28edc6270d8d473e17f8f448bf707bc30185faa31f16842fb516d8a5e09dc331516b83f625ba895c1fb12e540ae2998fca94170d4416883888e1f3e7436b406580ca104620885b7887e10dc531441387e6103445043f987f2104c447441194ca10e453b415d8036282a032c0650b6e057403284110bfe4724220843f1321182e0fd8a1488231044387860b16b13c0e50a8b090a6644aa387c70f16b13bce6c484b0977f14cc899470f8e1e149c779841102ba3c0c1758bbe9e073c0c7c7c437087e2e2a781c545086e10fc8c58533165e2e1458484e703f6080c7814ef3a3660572305c0650b3a123c13785270e1e12cc25882e923be182c0a981f509a92d160f5823304c110465ac8065239216e420884f302ba151421f8b44973707ec2a84b45840610dc8c58b09171607ec2998ef2882305742088441087e2d82208c15d00ca13cc8e485b9087e10424cbc01f00460f3a208c54504062c2c50e8ba1173607ec29b8ef285df0bbc25a415d82ba01942ff84108c0f0a5c8db415d80ca05743038411a3922694222899682bb2d64032815d23622d142084f01924607ec4ba4b458872472438791771f1e14cc780415d80ca05742dbc60723922d620aecb5900ca09bc293870f2392269421c8bbd22ee28ac58b853303f640ac78084b109660ba40af815d0b6e47641308abd04ee23722dbc70f2056149c8e48f010962) (ReplayFast.packedGroup 6 0xb4c44043eb87d615840b38a4487d7122413789a307d6059c252871b059225ba2a9c2470f6a154a3b2c43912e518363b2860d081a0fdc5a04843962a0fdc43b47b584de01943008dab052e07bc7c445b798220e32123c2470b6e058a3c5ca3b14391cae27482811ead1c4e2c384e907ae33aa37fc40b082e223a2dbc5b70d531aa41fa840f10851aa65098403108116de35485b709122dec20188988b6f16dc5308aa502ce3532354c3f5081e229c428885f09d247da2dbc58b0806213c0b3911287870f0c20583f5140d0f0e50983ff14090ea61d4840b07ea2cea1d4cb7307fe2cba123c247078628241d443c38786058c12385b70dfe28722dbc4890aa620fc4f48a21142627c487d8a148787091c0b183c30dfe0f0c2a9856108721e2c1f9840d113d158621c8a5907e629c21e1c0650c0a0fbc46e83c3040a15c42df84df23ea1c4a1e1c55311ba09bc39583c307d729bc52a89d114990f0e24485610f6a0f0c20083eb10b9154e7ac8064848f058c12385b7048e01940b18ba5107e2472123c163048e1aa421c85528d53248c536424780ca058c5d282470d520b4e45888a707e621fa123c16307de019481a84df174a091c5e0820523ea0b4a123c48902c60fbc81a84df178208148fa824714c520fe519884307e620fa519c40d07ee281a458c40d07ee2cfa440cb7b1132100459a47b5960e27445bf476596fa226c2008b368c1b22041f988a88b6f287c51383f71091154e5c48bab07ee22c2225c34f2292018a214c4891c890ebe0c983ae879706e485f43c99dde3c842a58f2887532b445918bd505020ea21d7c3510a1d08ee129823a875328f45438ad123562c8a115c4890a1108862258bcc82c71bf4110822b0422058c2db83a90872154a1d4c43914d509fe21c84451541058e0b1822b0422081411083a9087209fa1d4c3a9087212244f984e90b1a10dc1e98cea875313a48fa427f8912290c274858d1ea233ac3a583d30e7d058e110822b02c608443b2856900ca09bc2e6852d0bc218042144163840a08441b587650912058c50a89e913e22e4421b41639466058c0b381699ffe25320b1c4890f6e1ed451f84e903f616347a889ed19d643443a5875502d2058c39f86c907920f2c30682a10c220ea41d7827f20e9290621c844516d928ce5319165154d1d965268a0122ca2a4a2dbcb1714f9154e50e9165155d08ae2db822104de08ac3b28553146528ee21c8a308aa713a413785530b6210e43a58a350e4a14cc8848c8323f9154e24484e9147613a40fd8553144710e4540476589d210a45358a1d17421d6e0b391a688531d6c2148a208eb712242748429147629ba115c76508722c2c1158a008b6f08842db875b144628ce21c8a7d19de28c2511c4e9091210e451189eb0b621d2c38a8f6307a610dc8cd89f29447122427481fb147610e427480650c0229c42c585ab0ea21d5431386c90aa214bc2988a2314f51d6e2748a3314d628740b391270aba1d6a519c489146628544f48b91086e466c4f84a33891213a40fd8a331477059c3ad4a3380ca1804530858b0b561d443aa86270d921544297853114d2288e2d0914f0bed16de11084e9144610e45278b1b0b6e280a511c4e9149a2c2c50085b782ce16da487c5a509a910a62748da70ea2189c3a587250912444429985510a1210a43054765963e2c6c29984e91476369c13b874b0eca09822a9c53319ae369a115cb09161e116427485870a66369c4f6855103664512110c2210456084448789230aa628264878923091210e45d583bf1765248e5be8a1f173e2ac45c483c31779243e53f843914d908ae1158b928ec3059c48e4713949a28fc537876113d108ae032813f04561c4c10888dd0dff1bfc21c8b1b17962b0c14091ac91bb2c2c5d08a1d14d62abc430c1fb23111c4e03282110ae204fc38586a90dfe10e458d8a31168e059c0fd82d909d617b425446ff887229f2354cb0b166a28745358aaf03f613ac0b3917111ba1a8c13b8627237108ae032813f04550b4e21c86fe84570194108820504560b4c21c86a88e17181420e8cb68d5312243898f590d52288c4f9890f146a0efc38546a982ce1aa43c5c1671692459c54e47139eb21bfa169c065042208145d2843909121c4c51189f305a62822389c6ff02ce1c4c54e886105b203345894713924647e42758b3a8dff12245388a4314b20b4e1df85990f1643e2115c48900ca08442b8820504561cac16986ff172228045098a2113e21c2e38585330ec644ca37fc4890e560b4c30286ff09be16fc20e84eb0ac11bfe0b38489146647e46918aa50e2616441e1862085a729845268a3f14de290429983c31a1e44ca115c91d09121814580822b0b7e137c57f824794c2293451f81fb0786166431086c10e62091a115c41d04560b4c2b0816703f613ac2f68d228ac312245969205153508ae2448a61149a28fc52a884f03f60f0c2cc84eb01ca158439f85ed04561bfc9058f62960312245538a6302ce25d48fc841d09d62cba57fc16712e90b4e5838aff15260f0c27582d2946729bc8fb8ab294571c5489049d189d607ec29984590aa1243e21c8a028ec307ec1408fdd23e611348a8472b9e062e2a354c2d90d5108861108b6e85a7166448742219776088416986fd827e0192365c3b308490b4e169855f973e154e21c8bc885a7)) (q (ReplayFast.packedGroup 6 0x36521acc4eb1775083613e83591409031e10680c7043d41766098d9720af0c646c050318142027c694502983ca135280fc58d203e456246fc04f11be0be280bc3d91341403e2ae821c9fcb24742c190d69fbb160c2c085029f9b34fc3768d3a9f9310ac3274fc786fa0ee27dcc62d00b13e8e215805e9f3f1b543664f6f872a3dbc3274f9186fe0bea604c38318292e7604e864f06e230225cbc13914752c360508b0c972b16041268d3891d7242406688ea97172e5c2708b9c916f13942748b949147103c451488180722e2a227c881089e22da7c7c5a504893d9e0cb825c9eb3149424b85189d433b7475082271e15337e245853109ca337a165c2cb06d13ca612088dd01dd35be150852f1add3c0e0b3819a9d3b14f42694e7d8a7a438273bc529096539162d0853d09a9390e2c19093070e14a46854c0d82a6303271fc03d011938d6141820f04b138ae29384b89bdf0e8c87a4dab813201726d3cf4b04f23e8a6bbc2d70945358e7e48d849a9b384c7048e150746053415e830f0e59343e1b1802101e933be65b89d709c22772668c9d7233a250a59acb350aa932de27484e513a519c601981b90ce22c4a642c02900f1318605680e8821b02b40864c539d120c647414c43a11e07fa61ecfd10c9130de161839b06053066014805a84b7083c12d421b8046008410d4be780e606cc7dc4bcf84ea149489b4bcd891e13cc2594bcb8032019a007c00f002a1ca25c0c52117012f06029805504592b260668fc68337066c2ab8ac88337405c2d6417b809e066c0bd4a17831a05d2422ca17108a101c4204a1f943e28dc2048848942f10542078a16977b14dc2728d2697770eac16b86b78a9e35dc25144c58d6e13125dcc0a3072e3ee25d9d1230a112eb60278a3c974b0df41dd4ba38c0a10742df4ba1835a06840324b9f8a56080a5c9c051213d2af60868abd00b52e461d08fb0971f0e541f38fb081af195c7ce80d68c9f0e6c1618300855b00ac32742a7855a0a9c2f047ff82761ffa5c5c2bd061e0f6c16e4b81892214625a0cb410d852dee04f805c96e31b4416f4b6f892e2c7a5b6cf0d09863c1a5a4c26f04c52d1e289836296831abc59d4b3f819e34aa59dc20904b52cde1898f3a966b33442d64b2b84121882592c20f04f208a2591c26d186d2c7e2928c3c963b021c5f34b178a56440258ac26d21112c4e04d9028961717fc58541718a5205c2588c03706360af425083db05c11cb6261872d21692c36192802f00b503660268f9101b12c2e2cd85f503ea43ba583cf9110fd150e2d085430bed2c062c58c5295ff310c2d64afda3aa281256fce771bce03dc74e4ad98a3207ac26e4ad584fa46d2568c56f0ae20302540ca81160a11145844abd9faa18ba54ed0ad087e11145954a9b8b4a136254cc367007d05c624a817109652a4e10a811a940f281c5924a91804a044c8f047b5979e1ed2543c27d1f3e4112540c43908762c0a4fbc66713ee192a53ec1b3054129c65388ee31c7e06dc7604a7194e206cc0dc8e3494e338ac0da8eb892bf257c222896094d7078c0f4851894b3065c12c4a4d9d8e390c0dc8eee948b013c25849f783da40c40da866487fb00d44fb41578af6055c1fe4a43803e306251ec2c5004928ee05380e89467141c0ce4a259f0a00fa266c49109990a2e054810b20fe0a2a504c59318c1281e57e827915a9281613e82a293a32e3c8c38b889107220c73e48a78b4a084c2bf486f90de229a4a9c02b00b5248e4ad896b04f225fa456c8ad212a2522303cf8f0c0d237612088b3817615fa458c9af0872271a109c2131161133626685189163085401248ad85020a0c4ae462b8b0e18aa453cadf05062a6244cd11b1131157e2a9855e88a3254422889529143021c1c6488391063a9244fc27d04b122665ba84551701220e07b8dee910347fc456845511410fe686f83f8889f22cc22788aa8437086c163487f809a037243bc93707ea24e2438cad905062a4a437c28104fa2a42428c6ab0ec502d62cf883e816702cc05a857e908709242e0483f842a08f2266c4cd03d2362c5ac471384fa443434e460b8b1626ea266c525092214742e582750c161c4c266913703e607d41b0802104a647ba3dac5891771182e13a81e903b1133630585cb0a4a09d489b84910a3a05c42668f8d09611e2e49a8445126d169e13f894c899b12442c185cb06c20084165821b0afe13342d3471383d2362a305c4910a4a06a428c81e90c151bf687f90108c1706a424885250a3209d40ee81f5024e09922f3c5250b96129a169c5e705a610341f988aa8bcf2dfc44e8401167115865b891908abf210c58645538ac211661fa8561081e21c21f5c55307ea103c44f42d396860fdc44142218dfa0882123c167232908860b182210f160b4c828855e8443058c12387b50422088435483eb08720fd43898bac87d709bc1f585e7091213a422c8a6f16fe059c51245e7891229345878b0702ce161c274853308aa129480785e687d72c245c5860b09d240aa110c163048e1ed410883eb107e088421c8a1e907f1ed40328605123a358c41f43eb848e0b4c3da821107d610e4110445983f614cc22c91248ac32c1c201886e8aa722442018b7287d708845d18a6d161a2df40b3859108aa2af2169c16307de091c3da821100ca18142cf91b70b7e09dc26f855307d6) (ReplayFast.packedGroup 6 0x385405280551c0605243ff8fed0022382409d8053033d0a162f287f6833f454c2784149802238240f28e0d1b92089402a8e03027638541f4801f001a0642008c1491c1a38540088e210986385402a8e03014a078c0f38e0b1c22089c68187fe802300440a4c1491a99003e261800e8293372402a8e03027638541f48021001e130c2608e211c3e052403980751c16388c70b414980aa380c09d8e0f1c2a0fa40528c9b205a333411282271c220aa484b400f983e003c18440c18182067c89140c19c1a37240cf8e210182382402a8e031c2a00840fa81ef1c22382c113814907420e6c70e8e1706d21504234419f8182382402a8e030266385426183a3050a38346e4819f044e40ec70842859c2a030470484c300aa380c0f181e71c1638440a89163044e3dfc1f3819f1c3a386c88890af1c31067e70a83a300aa380c0998071018238242618722818304440608285003e07ac0f88e0b1c22067c0a442859c2a0e8c8a440c183e20302088cdc903ca3832060c4bb1c22030470f84cb099e04420a4ce1500aa380c0388133014a40b41f38e1b07d23874029904f057241d47ea810b050a047414f81488223385471083a300aa380c099807100a6029401081e51c1a37240f59075209e382c7ea86bd04ae32fc1b48e170a0e044429d8bc51c390306082805509be07cc5688e6f09a615e4060503b83ce07b47068e0b1b9240ea7e9c0551c06079c70881e5044e3822681cfd32199336e816819f844a064202ace151a0638840f98e0900aa07bc7058cdb0d2d01566818e2103e6382402a80b71c0a07d470881ef1c16095c0a881e91c1a37248ab8071004219dc81b90051ffa067c1cd850522e1340e8bb86771a0638340f28e0903c6382c0a890b51c2945de05b8e051a0638340f38e1103c6382c12b81e51c1205440109005033e1414283917186d2385a681cd031c12383c11b80f29a07340c6e49157016e38140388e150986336c3915157816e38140488137026a387470881f502da079c0f88e211b5a38347048e151bde44041859157077a38628b4c02f0ebd3dfe1f484c31efd459e1cc8ffc8cdf04e470181350cdd001e33f8fdb0dbe18b4181800700bd453e8a7916583ca38228a7c4c3224707a4710511b83d638220ccc199219944460508d4c9d3f0c345634e238a260da26e4c09f1a9b05b46d64d038746385236ec33f218113c60f58e0a868f02845c941898632444a0b6c18902da387c0f981e51c42152470641899c1238540b68e1f0312386c1a38e191f6a384c15e831b0982018c36c80271c0e37240a684f0831305b470f8bd9222238620b6ce151a9a38840088fbf1c3605b41d083951c3a38641a18f7282db2f8c709914f1c12446c7d8816d0dba380c0cc8129044a1b648298e06802307a4706400d8976003470c81eb1c1607cc71080531a06454c35e8ff7002214ec2838e171c2a0c1c184830b057a388c1dc40118bc617947b28e1c801b079470681f32245002e09c8053044e002c7fe902d206e00440c4400b8016003474f516383ca079c7048e1102a2089c7bfc1891fa63dfa48cc1d703662462459c0b9116515962b2805ca2af0c6418e8e1908ea386a8a9c0731ff9061e2b28186992f0b1c64b51518272383c11b8e028cdf3254702461381ea380a0b6d14f1c12015c7df8be31c36384c15e86d900c601ac70380270686053470c839501462e3c30986d70dba401433781990306089c708816d03da382a8a7cd4d229307cc7104d4d8a5e353470c9145868601aa6a6ce2117c6448c7068fbf0db2386c6a68e06a24b0acc7074d4d83ca3532891c54b1c4144862a58e18a237446c3118e02a2370f9c1f48e1b1c3a0d1423b8420a22344442a68e0ca227028402e511183d2151c710434789be0e9c1f7910d068e01aa886c04300c540ee039903aa20b152470f510181463a3e18c8dee9c4f0dec8d74e2386f6384a6fac4c3057a0e8c184416d829e06cc0b6906b0d622cea5c6cb8d1bea0c6479c4b8d861a0c4c6ff4a1f881e10545c64a07935e09f44b0486f90de281a46dcf51159921166608cb906f2308a420c841036e06cc71348419c4606d4747483d908a287a409c813107a238406688da907b032406589e89027210440980cf107943fe15e8c8aa1f72fec7c88c0281cf160c07350f98846350a87acda91b02130c67850e58b024392688c0991a2143be2c08253186143961298d389f2301242c182c51f21437e2c0825318a9435e412882d019e20424e7d017134b160486b89a507ea273a86bc58107e20fec4d649b5934e275c1fa89b499eb33d425f84c11b0533d667a84bd19b943562c0825317e543462c090bf84963522856c2c505f12416009830091d3207c48280cd11d12c3e0ab817695d72acc5758279161d427e499918512ed426618c830d1bed42561918f40a11f006c01182f8a10301348404f999ea23e647a54d6384a608fa2f5cd630bd539660db81b51cb13d7e2958f5e9cdf15c42bd84d29b9703dc7374afd84122bf26d9c4df063e42626d8c5830a52129a6d7cdb11b9636bc0d98db29b9706d40db8dca9b9f15c486a4dc99c0e12847094db19b6237240dc8dce9d3b168424b8e9ca113149c258507f9ec633ac38d8559220936568cc8f6291e72b9c21e843911e52b9e47a844715cd190e2e4864297770e441c682d106a2))) (q (q (ReplayFast.packedGroup 6 0x3ccc1978df084f709ec79a49b39fea3c5a1c4c52707660bac1c4491984f22462114c6ab045103fe07280fe931b127c27e49898b3a260688f81f31f8124661078d1e9203335c2d648e98a56311a472c29b1f1109ee13d8f40916b14cc29b8bd091572f4c2988bd490f72dfc20788aa8dff14cc5158f628a2f14740f785168de71bcc2a741838a6e060a209c41307fe1bfa209c4130806103c596441390f20fd443d43f987f2104c598889308022dd2420c04d05f11ffe3ff88411c4912d643f84b4915345bc63b48a1895a13fa445c5231f01030629080c09113059c38a8fab201e1292442c4850aae357428c46f9a0f6316230fc0570c3d1bc61758e2a89c7138c2c490208b2b165437c86f11a0d1d660f485f685ab1d6416a899890b3013489d82f88fff01dc4208e8d03723a4a16acd090eb20b544c44759930234223abc8e90eae032c06788588eaf225c0648a688e5b18247b847298a6647f2391c7590bf10ab605482ac8e430e7465147078a161c1c12c46bd89ba136429784df14211ade28e8f9b03bd00365ab800c8c3f43fc1d1861e8d0314940d4826d03bd19ce4e18489137d0bbe24784f505dd03fe2d880ff0c521d4a337d04704c1184e2c585891751183e2c589b0882b105448080c914c5105606580cd11c9102685c8409081e10545ba400f801e390471681b31c6d102685c8409176117c61d98390881342e42048b7c8adf3a6c73a80f71bc914d629a88b511360fc4454456584222a4a29dcadf0a76394c07e8dc28a7703ec07c8db68a6b14d44d988928a6b101c85d451f910a2224203888a876f15bc2be823e873f07cc28c427b971a0c946fd418389c2121c35b416d8a5e2e02088c2d106a22c72049c52b114101561bf91ae801f003c77281b71d85003e0dc81b51d7500365a78b4c801709bc0418a90800f00bc1929112800b38540058007012a0012003c0931c12003470c800f02da36b400380551b92183c185800b01de380c09d8f731c390156005800581de0012007c4c3098201547104005801a386400380931c1205b46d68dc9000a12ec0078e2100aa04441d08e1d001a116c70c400f82da36b400380931c12380c0068e191b9237bc1d1800f06160c741f48e1b1c3a11d41de40059c06001c0498e0902da36b46e480510306388426183a3001e1e6439487230dc200140728fb88307003470c8007012638240b68dad1b920154260831f0f321c848628e171c3a11e40f78e0b20063f6c3168fef17ea3334709833306f60eda006c007012638240b68dad2202388400681ef1c1500360498e0902da36b400391011c4200340498e0902a201cc1ca816d1b5a001c6e48051001619bc7fe90370a76060a049c00703e63884890800701260c2c0f58e0b00e607c470881f31c4237240b68dad0a92387c19a8e151c260e8c0178b93027a116c70e418b80e6014401681b3029e017431686350d021a6c647906b03fe09ec29a86e0812707cc7108007220a38540c580931ec2385a049c1eb1c1607cc71085070316001c0b68dad073e381c2f88092873f054c64c418b82da36b47098313031607ac705800703ee0e7c86c89191c0d0e7e0b68dad1c260c4c01781f31c420e8c0f58e0b00e607c4708839f000d144623e8426873f37240b68dad22a22e4a0c5c1f31c420e8c0f580071b9205b46d684bb0996062c1cf8e170c26384c01782bd062630021cfce211c1607dc0b68dad06a2141c28f898d0626384c64c8e0703ae06cc49440079c1a44948b280071c3e144470a816d1b5a0e7c70b86131c260c4c70a80071c3e14441cf8e170c26384c15e80550aca3882309c33521450e7e70a80070a22015471083a3073e0b0c2f883030dae401410181e30362382c0a88a328acb0e8c39681510ac917c60b68dad06160c741de847d1c3515960f18e0a8a23144470c453b844a089c309451183ca382470a912302da36b48888e8e82df0534016911302de19cc31a44f18a62278a1cfd14f1c29001e8b28007098238520cfc02d0ac9066636f86372225001e8b281e91c4205b46d680071c2a0e8c088c31f0c1d03ae1ca830d0ead030624884b6812700b46e4805d0c5a1a046478def2236382a02ac1e91c1a387c36e8e1b1b9207bc0498e0b0c5a01540f98e08812705b46d6800b07de024c7f780ef1999024e18e8e1480ab002c7ed8697044a03c47018227001b07d470840079b5a372470691111c32024c00581e903ca078c7108e091c1612fc801867f0dbe385418f800d000e0b0c15e8e171c2603bc1bd8ccd002311f419983b6801b0c7c645400b983a306c0108e150182381405e80bf00160e8c1d0839b072a388470e8e171c320da4288857f0be23d92005c011001a382470a80551c0603ac0888e210986002c70881e703da3834705854b2006386433f86df073e37d470b8f611c2503ae008800d1c12385402a8e03014a02446e48e0d1fa607a40f180eb1c42382c32e84c303310446008800d1c12015470180a503ea07bc7088e0b0272089c67940119c2a015470183e71c3600440a48e1c801b004470e8e1500aa380c0cf811100aa380c0f28e0d1b9207c470881390019044602a8e030022387470a8111033f0f9c70d814988ee1182088c1e51c1a372402a8e0303e2384409c81eb1c1601cc052801f19b500460088e0903e2004470481111c22) (ReplayFast.packedGroup 6 0x416c25a45618de21394173c9a9088a266a120c2b51d4e0bbc120852914863edc2e882e7079e32421b3c82d088e2042173cea704220bbc593907102be1e2c4af86f90ac10ad615a89a1080620b215ac3f5081e20ba120c5a505de3a9c5938d750b060b9c26f82b50b520904129888720e2129c2e58367007e08cc7e048879aea013c2d2817514ee3f02120c2ef1d4e2c9c6ba804f048236240ba86d901623a9c6ba82e720e2123c2d282b50b06229c05980bb1d2614ec443882c9d2711fc2f084a704ea0502487c82d087220c2120cd7505ce013c109848f0b4a160c26f8a77121e090451988b296d3111c4664b2789de260a177cea7091e16942c185a909be40745b485d1164e094c79782ef05ce084c15488b3031e3e3a593cea709be2da480e85d1091e16942c18b271d2636240c788dc964f2c9c7534f3f888a264a47ec8fd132211244654f2f9d4e137c80e8b278a4e13bc59342b5856a262a75dc4e5127d20de2728836939713944d4498b89ca272c21f89a8897313bc4c542b59d4e0ad420fd07116b10ad675384df091e3cbc29484b1056a0ba454e42b58b52107c1d684df1d4e3cbc29484b90cf6123c73b817302e216942c18025114e02cc05d8ebb04a609c415a85e09e5f3cbc7538527153b13bc54e4f2f9d4e137c80e848f0962013c2d28f2f02e93cc64d7844711b13cbe53b84d89e4b0c7c18b8dbc9de73bcc01f439f83d60e7a75dc4630a76113c7924ae995ca0fec57444b9824201b425c48a596ee10e45d348a39d76228c5bb4897914a2de42018896914b103c1fa88a4943f287c41a4f2d887211144ca432d865a24ea779c6910dcd3b960ec8ccd03b921ee43d889d87ea100c44e4ea789d23a9a75dc40307ea225263fd04518fe41a22fac6010be93a9e4d38439137d3a966aa8ea388722bc274fcc9504893a4e0c68a9a88a7114c1fd862a9d1f269c746c44711a139be049900b009e42b242dc28110b535562078d5499b7064c44241af82b606ba2faccdb0be90aae30182ab0eb1396608d81309ac745640af8e5285ef084414b91bb192a358a10dc21b05ed340e14d8d029cab166c66d915c9ca744d47064e4583ee38322fec1ef03da17f2594c275165121362bc84dc902b2054067c0cf01962132110c8e911160882720c0c91fe538de444873298df14ac7c54b438542064c0fb8d8a854709e41514b2f83de07b42fb4ad9892e2b624c3c52b228121b67d581fb10d9260e4c18439130d1d1e0248746965314ac04381de86a70d4c6374b27965e2ca421c8b26965f10ec2228b2e96732d0c1fa8b389c671ccc5cd4e2d8a0212ca715c5490541295e52b83f514a9389629e8b6e9c47426c8ed8b9a82db064c0b64e218a4a178270fc527072138760928140921f063448748b3916603ba07fc40301fd386e2748f029aab03346aa4e1981923eba70bcdaf14e203ec3ff4e158a622e6a709cfdb0c5a2dea707c4e51c1d384638a8f6286df0dbc6374a7d84f229f47a54e0f8b1214c448043e387c63a9a5eac20717a9383613a80870a560782705c2750a5244da704c09100b5381e300918e9c0b10947894e03890e43b26fdc5310a9d2d5e29e912c96ab0f8c7524b3796aa380459b8f4296ab2d545ab8dfc9beb45b41504dcb85d642226e4c5310a1314242a74a77892a054c2594a73a3ca29cc53b4dc38baa120a6dccd49131f263c27490c2931f2d4c4c74dad83e200fa6d5c2f905ea149c80e4d5d862242526adcf3f1e8a0c347a3456586f200d418682bd01d63e7c16f42698aca09a408d4d4d87460c1a68fc26d04c12aee2c58aba9a1301cc03780751c6514d615e8d068813102429a43e39a120fa41f18f2c9a133cbc1f38f3089e314dc2784d0780ae0e8c7fc497d92fa1182170c3db00720b82681c6010a8533ce29585f092fb11a430085f6925724ac0fd897c99bf01040bc4cdb83ea432a285c5ad0e961c9448081b30a15335e2c48cde999b011c0bc4cbf82a206720d3c5250936069c28c4ca39b96377a64cc05d15be00ac002466f84da06a439e42698cde09a2645c4f5218d3216016875e98c30f8c5084c1f8632433a539ca8308aa29ca284c36d0a1130761478ab984d60982558cf511eaa44ca53ad2031289219e02182fa90bf29d41fa8a6e90bb2174558886707ea217a558c3f7081e2ae242ec85d154a100c55848b59cb20012455c8b51155306e0d48b809833451c87e4c0187c20f8c7514b41810e14ac8eb4105820a2d025fad0d305d614025eac58d1f5d2f4e27a901c97a309f442d4b4196820a8a5e7c2eb01812f16241844d0bd529b60c7824491d736e407d8e5490b70a8c82a89cc90a7356c3614415882a224406788529043208447580cb019229b2410c89b1042033c42d425b84f2096a5d8c4e903352ea622388d2972315ec10a8ef2971b026c0844b7d97b20e425bac1eb03e62e0255dc58d0b0e2aea5abc3172131088624f822082c7127c0b14b4f873640024fbc3951d3d1b9e37389f6969b125c7224b318b962f3a596c09918312b7e0148daa95a30f845c847b58b521ed2549c605221d2a461a0901a9467172c2e4856b0ae613642a24a2b84de2a4246ec21511b90a2e09a828a8bf70a4c2fd47b58b0e1ed2306c4130c1928460998c6093c706d4642427b84f62e3418e8315061e37ca13dc27b13c60ca41908df893c7)) (q (ReplayFast.packedGroup 6 0x27a20c0ca49087e292a063c43911f103161419108802f005c82880c4802f03142d4885d0b1a05a42d6874b1f56031400b83d91a5621da00bc82d002e03140b480c7081e100c509858d02fb16b43aa86c92135058e1778a0c818f0314207896e8157205c1fa8818802f058c062816902fa21dc2c685ad0e963eac103901f1a56057c00b88570a5223c42d490c9102e2f4c1e890b7103d005e2c685ad0e963eac695901f006e1d24353820717821c942448c2f19d6059405584470e7e031c224843d0582186400b83cd0d9e0ffc16e417d82c603140b48403081e163453088ff040e38620b1c0c510ee05a40628163030216342d6874b1f5634ac08e820722b21d243538bc1015605f42c1841104ea14a415a417d87b22252055c0370b5a1d2c3928489185e33ac0b2873f01560b040be87f288231044427840710a910462c685ad0eaa1b243a58fab0b5234ac6b1851f07b2110444942b58c863d4c2af4181818a103c20189a082c7154c062c0c512b2031441c80c5128205a42c685ab0e963eac89c89ab018b03144a6843912a103160b180c502d216342d5874b102220920b1c0c502d216342d5874b1f56238c0a640c5818a05a40b18181056a05a42c685ab0eaa1b2484d8822856b14a413a82b50b0616342d587550d921d2c7d5883b0c8620cc220882b1ac620920c0c82902c710440c08163018a05a42c685ab0eaa1b243a586af1f56107c15a8937128a209c30091c91269107e89c8c6e8823060415a8163018a160c0b4858d0b561d2c7d582750a52190c4d79139128906060b4858d0b561d2c7d5887282c710440b4858d0b561d54364874b0d5e3eac0b181811ac62d620b1c1690b1a16ac3a58fab0c5225ba07fce0d03c62ca2062c0c502c603fc20f416382d203142c685ab0e963eac3a9814d9182111c49b40c5818a20d406280ff82d216342d5874b1f56269c89c893c818b05340b4858d0b561d2c3578fab086e031407f816308c103162c685ab0e961c9461787151ec6348c3a486a70d5e3eac3c582d50c3a10bc18580c4886f20d4412861d10590606032846081ff16342d587550d921d2c3928fab1ac6060449e40c581fe03120a6c169029905ae27e8f26829b16342d5874b0e2a10dc3a886270e4a1d24414879312ee24cc2448d231ec606040b5896d1b920532408cfab11c62044478cb3f1059238e6979139119511862308827227224748258960904f2444825893088c3209c230882290e725bc4149139126520568058a3d01251d4e30e882d1a5e232a21bc977213e348a0a6c4890d4e16341038437178205344b84629887e294489c88728c3b3d443a4858d040e20da217d15b007630bc244858d040e34ac0b2843717820b04055861d0c321a241e6842d085e309412d906a819f033c40a88e2830327b42448d950203057c16883ae81ff03947a887490d4e24643a986290ea2189c381858d0916385466b85311bf6131c0c0906b0d0a03fc08086310056444a062c74b1f561d248ac80c51a5521ee04c89e2831b124c0c648438c0a210a435c4f313110ab607e82ac90d30cc482b44cd8a4a1332062c0370d4e081c5e080c4875f2ca41d78b1c90c71804246482f905e0fd4207886a905f21a42018ae48abf2aec2d4887b10ba4144417855e906f122467583d30c41207659c83ff08162dfa33bcaa7087a23c21e3c48d0b5905361e3814c891b1d5436487510c4e07ec6b78b9a88e707ec83443c584fa4422116d18d087e11ca0b4c15709ca05a44ab815702d22c9c75390710b4d0316062814c82d305a4274881c829b1a9c072822d029a061433b8611091a0f14310481d8b52269c63c84171069107e44a844710390ad62998ab082d32c9c0b4841f131605a6593883720e2123c431858d02ae137c15a813f0b5e1d54364816902be39dc6378935888a20ac20b893482d33ffc8c08168906f272c75d8417106d325e2eb85d903b132468b5891c90c7218c4e584e51751218e593886320e223f2637c91d1723426c4b7486389d23a3a1fdc863080e0fec5524b5d885630da554ce9901f6377a54ec4e9114529de8c1895f96ba10ec5c143b7876e2aaa431c863081e2aa2477c8ef153e112447848ef888e111447749039b66329c6f883231bf1229e2c385e8910f160c2938642875310e41d4482f850231ca2b0caa708762a7a0b4c169126d11860cb8f98882f163410380cd081e355a1e7c417081622521dbc439157d0bbe222843b1429090613a8d5083a747ec904918a831b0ba484441718a52160c175864303a633ca0abc24105360bbc12085a30b923a9c2c185a909be055c25c818d076e18042fb83cf0a5205c45c881f3047a3e2c12943cf94863edc0ba83cf02b10ede0ab898a847f168c481418d897209042d184df009e01041a6898b219611d41a541578482340c753848f05de09042d185c90b0616a426f8561076e20bc258846104a6055c0b8818d1922325c05d823e831b3a9c26f8b911539055e0ba8157031a08f2230c4611a2920be2d1852914863edc0ba8213031a240a1dbc48f0b4617242c184df21123f04174818d114e05d401280bb076e31bc12945619d4e123c12084df009e12c42eb854285df0bbc75384b909be15823dac5a30bee07cc12246f98c123d72120cea709be090425c8ebb139620dc20780cd0f6a44640af8560896b) (ReplayFast.packedGroup 6 0x75a408c019102120f67bc836090532bdc2fa481f8b3e207a412c5a3052220fa411ced307423b6a40cc1571ead170627985c08dff07ec49246e7827e1022365c82303f620a2354c1f103e6198a303c5370b1e11347c945958b0217242ff8f5e8a2b14bc2ca450b8b3e18142e044c58b96148437c448b8916131224dc1b71dc1126624b81eb103111fe21e88ca88cb48045324451891214cc1ac41118dfe04445d944278b1e16444db4005800a22d40dc8e64854f0a9c41143fb91663e5407740b5816a47ba1e8c21116450f26108826d05310e3e108829716450a9e0b388248457172c71041d38a6608aa0b5c00b002e148c20885cb0b52127c0e9816b04ea0a9c1d9850309d243447b542a781fe148c15390db0c76148c53580c4854f020c883416b82d6127c54e816b093e1aa20c0c4ed1e0505ae0e9800b002e148c20885a9093e05ac13a808701fe0a9c128838f0be20bb486d905b03010a9e208800b002e05ac07f8275010e074c24f847d21b62a0c805905b22fe0bb40c0c1811cb105ae2d4800b04a2080c0e98017093e0a9c1c783b3079233bc0b543c98a7e0f221c7c5a9093e140c2748f26854f074c00580170b5210441c784e9084a11dc23f825108d6148c1b585cb06160a9c6a48f231e561d148498397121204b467b875f1bd50a9e23b847f04a211ac291836b0b960ce42f882a721250e3e2d486cb03a50a9e1858d3f1a8a35241cb8339068a2e548b48bf2845b044c13341d38016051a0c0c1a90cde0d7c54b4025a0da2b7a005c4e908222134005802504e6180c295818105562cbc6c54025893e002c537822d0b52093c2118f27052613f2005c411109a002c53785a9093e074c127842704020092107c4fd1a91009624f8d8b1c1a436c5418155004a0bb45a041d3840203160d18d8a80cb0804337400b801629bc2088065053e0a9c10781d30a16279c06283d0841f16a4427883d07f6478c10791f4854f1044032894115a63c0c4238a1d1aaa27f20e9c6e7087e26cc51041818ad64452005ca6f082221342d4849f0b96148c0c0824f084e074c2b3849909360a9c51582ed0015074e2d4824f0a46172c23281d3071e07cc27e8d491e562514153845115763a821c7c53f03a506065378181092e2922005c49b093215ec2918ab9001614541c7422d8b5220f478191e283a72e8464e418194de21340e981810c0e29a41164a499492074e78181d29493181c8bc8a49045929be09f84109447288c5374a838046445a373c6e715052aee5f580f504322d22042c26d03522c54340835f010a2a5e0f384048d131a2465f48d59356111c46a49e7939a1d2c38a8d2309121d44313872513ce14cc815911d02ca2a5c2a7450b939a1d2c38a875b1282122469185870a66142a534c9cd0e961abc6938e350a5e064c64e4a4994d22ef45244ab182be066a554c48d1459295e1088a4a94a318042a088e494972c8c7d38b14947309dc0fb8624945344bc13e8cda913f064c44f4a278a822c7a43bc48d13d521560ab88548dcf3c0c51c46a98d52228c781887686bf12641af40038b923d9401f80ed0dce3f7c001461f8622187a11fc291047d28361ca8c1e8317027c0c547538ea63dd2505c53d1c0d27d622389ae8a8711142a149ed8b1a2aca284c5330a11278e2818d48939713a449249b39e0629ba4a2c92d13b23c0c4a2426384223a7c131481b84a63c9a20ac4151035213647e813f16b106be2d281eb03de21340d7483f907e47ba4c5c54121c126262488b56926324cc488893108e6251235bc26d03521ada4acca0712dd24d630e89198696260a485c2e7090e29da1c5cfcf228a0e2a484c687121117f60f781ed12fa17f2484c5df1f9e2df234bc697200e32fa481cf2d11e123fe24b84dc91f3083c7b348f792c210e44b148f19322150e21d89a28527180c149854287830f041df890a91db2fd40604411882210f422389a291c707ec48a48938a7a068c7ac451b83ce198a28cc5190a3612641b04189805a0622439c8b51cad21c616390a690bb14dc5cd422b8a9e0e9c115485589ca2b2a427cae907ea101c57748498a46190a420cc531b81135624b8c9d03d6135241dc7ff01ee36ba41cc3430721164e51e838c859f15f416742298b2617a41148762864f20ec19388391e760c5479b483b9ab6357479c83171e6920e6190830f1e85103e5c4843d1211031e063840e90672bac438827d05022a2a415caa91e11209e1d985230721207e30285c28e8b172c3a24819899e14621afc35f15b9109e281898f084d205e6518e988ea70b5c16c8a0c884f109c3a940d7814e035c51d461987861862408c02105f11d4e1d68f268e7f1cfc6e644c19db203ec74844bf8ea612fc2608f1e8ea73b4c25e8ede8e7f3b4c18c8ed68de722fc223891c8d9f3ad471781b71d9118a60158029000918764818b368c3321242008a268abf19e4334830d0cd5154e29986f288c326cc23090151bc90b3e2bd82ce8a3f14ac22b44619fd60c346f040df809a037c4204437a2e616b2217c9fb087227e220fc8ed088e29ba208c8cf0872232a207c8f7087a2c22115c7150e4a3d8c505822a87ff38346c5900b0126055432c8bac87a327c421f89f4879b411454642ef803a0da2063c447018d04062448ceb0202348a160ca2107ea28a215aca5708160ffc5304283891a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c76780531c5e050c08e81251d5a02b405a40af872e02ba05ac09d1da60e54057c61b011f078c7644061802a3b446698cd5210e39843118dcd01fa018476c808f084a03bc010801901e616cc46e84ab05f1023e0208edd03d2151c76f4061a10e398402080f3002a3b4407e8ed906723b740ab81e9097e135c4ee870d17ba02d2020c0151da244341d3873f0082047471780151da244346e680291d9a023c75a806120da444a047c041023a38bc00a8ed1221a37340148ecd013a013c56f862f202621ec03c8ec9036241da020c0151da244346e68ecd1c5e0e9c2a68edd1da61cfc0208339011e3a4407b8e6101b2037c1b584af0a35023e19c9081011e3982020d10d1b9a3b6426080fd1cc202bc80640359db2130407e90871cc1005600a830b064a01ac6e640159c5e005401a81e71d9e165c6e68051013a01bc020811d07fa18e40f186e1027204d47488ead016e09a45f5404183ce3b3c2cb8dcd00a20de404e806f00821bac3708139026a3a448948eac8083437438f4035802a37347668e2f006a0de431e87170a9606d476f81ef1d9100d62838dcc802b38bc1bc803500c6010475a85d11dba12843258ecd162619c431e801516e1192e769856503d212fa2e9c0ef1d21174603583451db21bb47694597873207a476f45779f9e38ba2bad06d17c115ae1bc8ab707f9146e7668eb5031241b458945078c622b7a266d0871d2106266e681891d69130e18a8ed289633b5c39f8ed3061a01b476844a5895e237a238cead192a3a4222fcc6b18d21782088c489010e2eec1d38110871b057c86942e989c22922144cfab0d86426a12cc597050214dc8da4197832e14cc12c87070d6a155c3b38c7283bf04c40c98c3281db066c07681de84f308242d89127147a1d520efcaf308e2418a082c2790209070e0f4851a831b16f477d4173894a057c07f40ed82be3912067c17704063b0a062c59d0b7d023e067887911f6032452a4069919624dc064882c80cf07b40f7897c80ab15cc58b80930a5201540c68e7709620bac033905907063e8433386790a9a1912033c0670b960da4779405581260dac29481b100d207ac02a81c3095e072c0f681ef07220e9c7bd866b1f8a19a461e86670c961a0c1d1803519562e3202ac0690ba615dc2b9856b0aea14a42e882e917c601540f08f850d2101562e580550706071401f86790cce152c0fa868280d315cc58b85d30b96024c294806903be023c22f805501d901a62e985730ad6024c29484af00d207741c881e91ef61a0c33581e5187a19940f3865b09ba191c261825715f501a625785c901260dac0d880c50f123dec7b2803f0cd230f4332866d0cfa07d40f882bf0e4201a432d86e90a0e1a22062c09320b215cc58b81b102e603140318fc5187a199433386790cd63f6432d8683072a05440fa864704ae04d48544173812641642b98b1700c60a2433340c583e61b64341409382e603142c18275012614a432181a30999031604382750a52160c0b9838d0046008400e88151ed61734062438d82e6021c13a85290b060e347b58fd714490e360438529071a14a460841738126051a062c0dd1cb1024e0438275018a2a2454e8173095e2c741008d8b034219d409880930042037254ec0871c1a14a42c1906705612a260c68093827e03141b48093163a0bac1de40c58b9614a42c182b1018928f60af86c91ca5041608280c3209a1a747d590270d862d0c4ff4105810e09d40828130940b09f40438a050d863eac357904d22622cea262c583098928ce2c88533238921ce1bd82f28ba3160c25b85d10afd0bf606682fc9077215c0b5882087c70f8c5aa46498a0636e2320c41d07660d3a2afc5891c06453215dc83b000b0014439424d8b52055c005824c848705dc6688cc4835b06b44734227803a019c0588227003a019c01080230576090c51981f5007e19ac51e86690abe0c3c36e867a84870aec113801d00ce15cc2b58021004619043488a3d0cd613742af86690622090a320c01d00ce0aec11385c90b9a199c32086830ae615ac00e8021004628f433584dd0abe19a42a48243861e1914121867a8577089c00e80670b96008401181eb03ca07c433286670c8e00fc0f99023147a3ecc1b286830cd6157c334864906d6015c1d18fc7026a40cc3254227803a019c2e482bb0042008c11381eb032207cc0f281f10cca12ec34186671b5a19ac039854b20463ecc33c8d070c923d947f442278b9a008432d8a9d03ea07bc32386651f66192412b80f11512089c3294a9d8ae615ac2e485cb0d0613745a846419f8600fa139c2730b0617243018640952f16748e54a6f8a5e20623aec75d209917062ce85c08d6f14a424886b7018129a62c18c4694cb0844131cb4504c529264448e32942f14a42c18f8a93fb1694247818d21120bc426c8a171b55279e0b4902a8dff1bfc4bb49b38492167c12946298c52016a4c6c05700ea0e6c7fe46d186f20b7e186863d0da23fdc15e80eb05be12ec4c649978bb2175c8328202913f002c00b48858aba227c44249458a4e442a1afc26d0922306c0d48b1706be07d420249238c12313a484c1690b5924161c9836d0e3d23ae32a86d507d20e8448290a082b3265c0ac43e398020f8a45ac5410cc522b645689229107247c0fd8970909f220c47580fd01f23712423c1eb03ca) (ReplayFast.packedGroup 6 0xe04044808708ad022603080951c5e00741bf8ed11cc2007c75680a906d60df476b808d01120e046698cd5212611ec232408d80c2398476c83db00720c84004803d008e373475a8b0d0c5e1ae47ce82e30ec2423200ec0951c5e025c046801d06c1025e0308e61017a3b4401c801f1d5a02a403880951c5e06c404b801d007a011c1b18dcd1d6a141402881a31d92053c0ce86850c2a0af47694097817a3b440308e61003e3ab405480951c5e3b64004808b023a1fcc32683650a4a141408e8ead03463b2404b8ecf03ea146205ec0951c5e334c6858049058a46bc60a827504560bec23d8c9f0a82119a05bc4790775007e04a8e2f016e047408a8117003e006401080bd011602241b48b230702068413681f503ce327c77240b781aa3b5c76c80951c5e3e6c76880611cc2002405b8e91014e1fcc32686d5171e3b4a05bc0b71f7603d414a91ee80b33734050805881ab0254717837d11fa02540938e2e812b02541a880d51db6116c095409580d63b4c76c80611cc20024185812b01b20d0c7688edd07b6025474880d71db60f8456886d70db63e7435d906f08363ab40ab8bea81af2bdc34a81691135025676982bd00c239841ed8057006201bc00480a707ce05ec7d88ff1012a12fc51d80d7101a07bc32b865f04163b2435c86e3029e0b84271841a82f70f6c01886d70db61ae435d82dd08821062095c0611cc2048c02140d59b9a026402cced91daa01847308dcd0056002402c8ed7065e016c31986bb08de018473080091da60f841ec841880b33b640308e611b9a00ac00480590c5a1b547b08ed115a23b4a021c0611cc206241348ed700c23984018800905223b6415682c50986010c6e680450e3a0dac0d880d5009e05ec17a84af069d035603b812b03c61b3a021c2ad04d20b1406a836b00860bd419e886706c61b6486940d59dae3b4c1ca826905223b64261809d00c23984018800900f618f431f8ff70ca21b4c06a83b107e20c1c4c2833d1dba153425f81e91d990ab61488ed904d23b5c04e80611cc200c40048ed506e201ec31e865101aa0ab46e682bf061601b215fc0611cc200c476b8ed91daa0dc404e807b0c7e1b4c1c983b107e22e7476942ad865e0112148ced7013a0184730803100120a446e682ad1daa1d0465242ad8522373413480611cc200c4004873f008a0dac7c642918d0e09a676b80611cc200c40048ed107fa18f432881d107ba03520e8c0611cc2062605380a908e104ae6e68eb500120f2c766410d86f60ed2074c0611cc23ab408f8dcd013200247688af5055a3b5c76c80e188fa0eea06cc2c500860cdc84e40b580c2398405480091ec23b44056cad10e1e1fca048cb0d21562412030c0db00c204ac7174061a0c20184768811d08ca049475684cd001204cc048847908fa3b6c76c8c610cae3f5408684331ec23b52048cdcd013201440378ed70122020c1ca8ed281233734004862d0e7e2cb2041c1330dc10186030809920c23732030c11d08ca11ac0308ed901062a4480d8ed71da60c2c1ca856a810704740048dcd15ea11f476b4061899a01841f38ed280c3119404186db00c23b4a041c0091f0e28440928eac80c32e3c5688ed708f23b6a022cb2d01322bb2009c6d50caa0c0400980e8806b138427288ba80530024231844f1db5005618e83e71f922cb2004c0451b9a00d400a8ed708fa050c00a8ed708fa0ef400a8ed70616047423e80091c5e01146e68adf001238bc0228dcd0052026400a8ed70c5e404c03d836b0775011600a8ed717b2005476b804508f23b6c76c8fb51da201ac1a18edd1da62b4436b86b920c21b647308b111d69011602290611cc101160618ed901f23a440a18e79001232540984009802a3b5c66a8045025604bc730806101220dac041837d070a0e0c76a8ed1057e00246e68fa11f060c2c76c8ed30736220436681470daa31d485c83008013005476b809106fa3b541c2836b00c201140938ead02563984054811d19a6335407b80fd1d223b6481280b501b20ac476d8ecd073a10cc04f80088123018400a83bb1dad0186022812b1cc2005476b847d1db203f40294045802a3b5c7e78dcd028611f476c84c101fa011473040539f9e373200ac053002a334c66a80df1b9a03840298061028202b40488609053e3354669801501be3b4c0d8845703aa07447668c43031102b6029801519a6335406f8dcd015a03866d180891cc2006407b85d2815b3354669801500a6018406f8dcd0142182414f8ed3072a015c0ea84571d6a07340e880ac81bf2fb428f8fe280c3050c029c015025639840298dcd01ee3a44030814701b23b6c079882514e6033444c89ae81b303cc4128462816b051c09b81351db63b3c079829108c502b67668be71d91018600a81271d5a04ac73080531b9a03f476c84771db604dc01583a70e7e01c476980a1072a2e4a029cfcf002901160228f7c80830c944c1401580c23a4402080151da238bc0568ed9098203e46e68e6117c6406c76e830b00a6079c76740539da60f9c029809d00de04e40f48edf097e459c057cff71a9902b600a8ed10082018474880531c5e02743438dcd01ee39840f38ecf016a05040a38e1d023a11dc7568edb015a02ba05ac0151da2018474886871b9a03dc730804d016a04fc07040b58082018474880151da21a1c6e680f71cc2)) (q (ReplayFast.packedGroup 6 0xc400e8029003e066c4884031803a0cb484f803103f600e621c891c806300c400e801f005224e4781891e8063007400f8203007200c4185801f0052162c59a89010732080c1298ef109fa0d1419c84bb1ba63ba4775802d057a066418140318052080c28180308073094c15384031ddd007610186ff003a00e427e8503097605dc1298835007a374c07d80fd1d2a421c733403d86160cf48a28ebd1dd23bb4775803b0aca03ac15e8e390dae1afc71f40398dfe00a4101803184a63bc200ec6ff003e00a42d887550d920074152909e803b1bfc0bb801c8053007c63c815709d2255441a8417134d007e495817719a20076101801584a63af2009c4230812367a008c5370a66276a004c1e9205100060308e610012004400080131f6a3b445ec8ed907b6223a009c0011da6373400980611cc200ac008801d1daa3b4c0048fa30c9d0006000830b09610006000811d008638bc76b80150142014a00ac01d1daa0044769864f0dbe18dc000811d008638bc0308e610012254c02940018286000476b80111da6007476a8cd319aa11ac00a80df1c5e02741b88f6f061601aa00ac0011dae007476a8ed30736373439f80288003050c23e8000802300540088001803e0002014c01d1daa0184730800900560284048805b1da218dc36983b106d60dc460a8e2e803f018476c8e61001205040798c9522aa3e94756882101560fac083882e802b0044000801d1daa01847308009192a0d5c7568edb08661052008c001003a3b540308e61001204740088dcd005600540e88c9501e63ab400f847708fa3b6c76b873f026e10cc0508abc803f00a40a340158002046476c8001002a007c079881f0c19007e1fc8ed8802b3b4c76c83e11db600440008015003e03cc014c8250051007e0088ed31db20f8476d8147002b04740008cd319aa11e423d80ef00860d240108e2f1c86424c1c382fa8023188c000ced31d22004400083e907ce3b6c76c8357023a3f3c7178bd900850006008800100c2398474880a7003a3b5476982c30736015c03a801f0c9e005432b90f320262d3c1ad80391db610cc756803d023a049c717803100f6026c03f86111d9a0654047403d86162f2c08a40399da6007476a82c307363a44000801f0612005432b90f306b6141432e82b920263f54327803903de3b2401e804503ea3b3c0288ead022a045c00c802104d61012028c29f097604cc12b82870bc6151201ec11d00a200f47564051823a0184730812703d238bc7668031013601ea01ec1ef1d92018473080a7021607d476740399da6007476a82c307363a44000801f0612005432b90f306b62d3c32e82b90c9e0c2c0088edf1af614e40908eb5007210c4756403980ae007476a807500c2398405382c3006e184418581ed1d9e04e401c803d008b051456784771dae0c5476c403d80c2398401b8f9d2026002408e812701a638bc0b0807e80730a7c14382551796046a00ac01d1daa3b4c7488001003e193c18582c3073600440308e61014e015c03a8009172e3b3c0908eb5006e00541ad86e50c2a053c0f68ec8802b07d400e8014803f0184730801d1daa0b0c1cd80090dae1b6c8798f8706b62e5c76781f5002b07b46bd40119d223b4c00e8ed500c239840048dcd0056004400f80150c9d007e6e68ed30e7e004e18e831f1db21b7476e40119d223b4c1f483e71db6052476c400180c2398474880a7003a3b54769839b00120dac0008ed700223b441ba8e2f002635fc04480b71db5005636d86df1f0e18dc7048a3a8027018473080a7003a3b541cd8009007a2fb48598f83023a3ab476c8133061e0f9c3f980130c99004674880011dae0dac769801f1c5e00446e683370771004600e8ed50012004400a8ed8803f3a440008ed706d6007476a8ed307360184730800919a6335460481271d5a04cc00f8ecd1f6a3734015809f0072004476c4039863a0f9c02d80130c59007e604804903b60ada000c36b00c23984053801d1daa3b4c161805700ea00241b8836d1c5e3b440248d0b21663ab4099801f0142028c6e68ecd0d0e07140e78ed91d923ad41f38001029e203200fc1331da6007476a801f1fda263200fc133074e0184730801d1daa3b4c1cd805700ea002451d83e71db21a1c6e6873f0056016c041862c803b007401c8e2f003e0df4070401f9dae3b4c004801f1da201146e68b0d0c620284028801d00b23a4464a80f31d5a01c40458137026a3b6c767829b06a9022e1ca8ffc80b300740e88009003e3b440228dcd161a18b432a90a100b101162bb8039803e00740308e6101163ab408f804317b235fc030801d003e39840458ead023e010c5ec8dcd1da200e4004804506d603a2045c06f003e3b4400e80611cc2002464a8e91014e052476d813b1da6208c85083e90cbe326c36f8099158e37341888fbf1db9022685083e90cbe1b7c563401f803a018473080091f3638bc769801f1dae010c04e811f1d5a1a1c6e6873f0c5218b464a8e9111d601660a48eda803f0074199810c803b02547178059007a007476d8ed900c2398476983e1003e022c1b5837d06fe3b5c76889f71f3e220200fc01d1db63b6476980611cc2007c75680a9012a38bc004811d015a3e6c7684059803a3b6c00f8ead012a38bc76c835100b23b5c1be8ed311fa047405a401d812a38bc6698cd5003a) (ReplayFast.packedGroup 6 0xa9e2e582a6835b1d2c15c878d0e961abc8788791035a1e6a15cc725056e313429790e10fe210e440042b781be01d40398c2b02190abe06f8169055b01142d842ab8f7210e43db4285889a30fa06fc0df050a10f422387e885131fec63387f4850b1e0421c877e84b31dec22387ca81bf0a2406f8464839b07ec12c41c78b3e2992093c0730d1a06f2089c08102262c5431d8a6a81bf01c403a807301be2cc413a82a7226e071c0e682ad024e3ac20e3c5810c0a2cc41538f5f038e0d9468441c796620a9c30282ab055a01d40378e4d038e393c72a81ef1ca239241f081ed050a391a0e3c06f00ea0ab413a8b31054e44dc0e38e3d08f207bc725854b1ca10ab659882a70b0218147af83648557107415742a780ea01bc64982a7056e30e2153cfdf1925037e037807301be324c8218c2681bf0aac06f4287888a0ae20dfc09d0dfd037e06f826f0f2a06fc21c87b8837f06fc0668439050e1f320dfc06f00e61dbc3b5876d21e21acc2e781bc81bf18142c0878d01be1e5422281bf0ed61dc46278745054d06fe06682870f461f2462781be854f0ab40dfc06f00e603340df82870f9d037e302858100de01cc1538445057e313c11087d501be1eaa15fc06f00e61f4c3d280df81be06f2153d1370f1a18143d382a70fba0ae621d87e88557119409f82aa856f19647d942af966216047058f5f055e1f643f687eb0fba30bc16b84eb227d0abe03a8073088a1f5c3f18c6d0fc90aae232879d055e0ae415582bb130e111415b42bb888e1de215ccfd119250ade223877c855f11943ce82ab0f6e1dcc3d3877f01920a1c3e585cd0892261c3ee42ab85561e52153c523189e1fb415387ea85571e3422382ab027e1da2156c777054e1dd2155c44700de01cc06681bf019a0a1c222813f0ef61e0c3be85cd04d6248a153c06f00e630bc34590ea8523179c2b48b2285131ff421c87ee850f1ac48784269893e095e2d4801484ab3d2c8048b24846342140f0422786c21472105c2cf0425077e065806083b7315462b85e083a31b445f041cf82a63332002c00514e203e43ff4141828201aa02ac0db20b6290c86d80551ebd0716097841083833cfc4d041999a6240620adc6f908c9051e7e786d903c104c686d905a825f04fc232412b83ce1d6204ac5a511fd0116481804508ca0fbc2d488a30c1a149c1758094808b41440b4804507ae10e43078cea808b23c4244812b02d204bc09881470b1616b40228f5b0e960b440af8725075d051e02c8b7e8263268409781690b1616b43a48f5302623c0c5318a3310bd04c61608a33142904be0b4812f0262100c487413194c23c0c509412f913e168c232812b02d204bc1688ceb0b16298480b907e825f402c23c85f4825704ac20183668257233422389a0817f13a4272885501ca2ed205cc8b7171500d601a88b909d22772056c0ad0b3613f4056859b0b46158c30085c919de051c09f8f5f002902b63008723076611dc22580b9069202b41d9806708ee112c05c84fd02560b94176812f0a560e1c0bb85c90ad215ec4598213017e0922097c5690c860abc109824881733f3c5f180b900c6209c17740ad876602b4098812b055e092420885df025e0a6c45a85b6826302b42ef8cef09fa04c40ad82d10332420c73d419990421d5c7ba885682b70ecc2f88fcf126904c62ee85df0b9209d437c8014815b02b409884770be9051e127883b1cf504c61d984fd089502b61d986010b9216040958ba3083a44dc424852b07f602b42bf82cd01720d24163838705da06640ad8131028a0922098c177017f04fc0a340ad8b9244dc29581770b020ecc300841d10920fec5d1830b08d615e416580b906920e1c43880bf02622cbc056814785560702056c0b90a5605dc1b58b9f121e0aec4098147123e0fdc0564147828e397c7428dbf072632120e0c90f015a385c22388be8357246c0fd896c833b25040b48d228333160427c91370afe0bec291849c832b16746734189883a181427c85bf13663dda0bdc275045505b62ac816182ae16b20a7c58d02931d3448440cb80d2032c06688c0828f37fc75480f701a9051614d87b4828710748ef414189f21bc436c8640826f4364423413589d2153a05ccbe30715023605c808c82670c2c30c412b883a1cda048c4f30121047e0668afc82370a742e582271531046613e8884822316341408110822f09bc8ee4115805a384c829411182d21892086c1571399042e2ff859b0791041e27280f58b5a1d2c3a8868d0c4e03a67a4816d1735038606f816703f6070414481230445037e2e786c7213503660fd897e81af3a5c6ee80f71cd9035673a85bd1d0d034e6e985bd1bb9031629b84e51f9502f66098d81062635c205bc0991942326205acd1b07bd02b648e82bb105902ae09381408153168c13682f6814f094c41f409d89e6031204bc29b0cc502561d983911f9e0d22048c59b1301023e2cd8424811b08c4078408b948a12ca044c493096d020e0d5919280ff24bc489816712a901ee53a89d880c30a9c41a405b8bc215a413040598a6614ac08840438a7a168402140538b5223b44814051979e240a022c16919d5010e2908ad8807b09d404381df165100c62c48437098d00a604f8c8f005a1ce200fc27d1031007614091b4802b080c0bb801f00520074018803d1e0600540fd8932807b))) (q (q (ReplayFast.packedGroup 6 0x24607a89bf138e024441889c1036e01bc4e381c5050a139c4b989b108020bfc0858203035a0632085c93b0bfe1724120810b119e258c0648e41209a09dc34e913d0cc6113428a418d831a3bf20dbc9c7038a0a140db8277052e20c449d89c712e6268c4b18209159206f436181ad05410a164e3859b10fa210c2798831136201bc1f7893b12a2081c2cc80e513460efc56486fb07da0bfc4e040f581ea268a0decf2d0b2a104207ac27901ea06f44e340f580de271c27580f5053e06b403782d909d6271c2f6832d095103d653180f5142909e60e2897284e3103417e40f583f6222452486c31be9029e0e2887c80df271c07a828500de029c2324143a2b20f32053c93b0b9218040538983048204140b8815f0c1e050a12cc5ad0e963eac8228ae6828705a42d6874b1f56411447a844915c5041602880731206124c1b48388814f18042948a6880df271c0a180f5050a01bc49d8465014e180420880a9002e05ec2b38a26814f271c307810509d216b43a586af1f562ec40af80a712c64134061803d0821029e4e3810511fa13a412c89c70b46180414d88e503e6029a12cc601002e0964128820f02f50416138810516d611145c1410595e22c645c18ba7088e0fd4082890c84e318041368a770a56190c2b4856305310416082827902ae2afa037c06f127609c450b898b0c1e002c4d18ea5115d09c64e18a1712c6183c1048169137e16b43a48837134501be143806f027e002c74782710b92248c47e4287a3a215c42fd8c1c850b271c0a189c481eb271c0a180f51389096e137864281eb271c12d80f5124109ce56b85ee81eb050c4c1801502d206b4481907101ea057c028827281eb41c4309897301ea09ce4e18e0f1381096e4e3893b0286271c12d841104e6213212ed045203e2a3212dc9c5137e0cb45d842599126005a0a1c93b1306243c4d180cd087e26f469b8143138226fc454832d037b111422389950b2a233a0dbc59b0d5220fa0d6d12b1241034e0698dda82b709bc89b4127836a06e475b410d821a06dc0dc8cf8821b32b40da8cb081db1d0c82d40df8a62278203ac15f00a501ce4a2890280e3228c5db406fa1c207bc4734065818600f200ec0df003a1d2c03281610b161e5a032c01d0e96037c3c7858d1211016e2a489cc803b01bc093807501be019400e838f0359007603a807102be01bc0328b150d6e06f409380df0b5201cc12c85ad003a389405c401d80b607dc076852f0f8200743f84073810a01d2038c12701be01c412e8fab00e61edc8ac87c080e701bc0938fab00ea037c1c7810d02c23d3c3de407180e61abc7d5805b00e2056c12d90f10f61097612e843900de3eac03a806505560e3c8ac87c480e701cc0b0425d8872049c7d580df055620048ac810d0f8906f60378075037a021403241bd887211143f0415b8f6645643df40738d5e3eac03880730ab2097410e87b2824f1abc03a828700de049c3ee815b0f9606f41af87ea837b037c09382870fba05ac0ab806f0eaa1b243db80df156206f2093c28700de01d406f8439024e0a143fc8065035209b48c9816a850b10e43f041bd80ea037c02d806514ae05aa093c43900de1f8403a835f00c901be3ca82bf00de049c02d40ed80ea14940d4851880eb01d407687e5088a1fb2076c1bd01be05a40764075837a037c0b4807501db0a3c617407581be016c14f801700e201d4144880f01da201430082af0ff61d2c357870505721fd4142914a81db037c0b481bd12823c0c3d680ed08861e12076c0df02d206f4076805a8513037c02d829f002e01c4086874b0e0a01d414441bd837a1e6a147c7270e9a0ab20dec1bd01be016c14f8017056e1e7a0dec28f0f320abc3a586af01be01cc0de8cd7057106f61488583051e1e64157874b0d1a037c02d806f00e606f466b87ad21d209b43218805088611043c280930fc90a46147879901be01cc66b8808851f0abc3a5828f01be016c14f8017052e0192147c2af0e960b143928c4d0a5e381c232425f845e2d1202dc0df00b6242406f85890f32161c2c5805b0f2609640ab85b1008a39f43fb425981be16342c587c2835b04343cf415ba1e21eda032c6af0556056c878806482b71abc3e590f10555019621c87cc80b71d2c357879301be06b4005815b04b2019450b8603036243a4153827110121eec87887cf051e06a402d40658e96056c12c80df00161d247a986af04be1f1c404880b0b1a0b2c3e781a9058e0aec13b80650522021c40184410fc50aee2f490fd05750b2e038807318410b1e3c184470fd50aee2978f590f31097e0ad82a71b62119212cc27101be002c392807500e6143428791e7189a156c2ae87990a5e0964405825f0c12201c22087e70126110c3c3425f854e354212cc7050d5e01c403a80730c0616847b485f7089a09dc147843504be1f320adc0df00161d2c39286af00e201d4039815b0a1a479c62687990a5e09643e387ab101623e430185a121c61f3a12cc725189a14bc03991e70f3201d4287855d0a1a240c15d879f0d5e180c13985a10bee09dc1478a5904b10aee3d787a704e60aea0adc15b058b1fb421c87fa82b701c434f815a857f10e43d4415b8f1a037c005874b0d5e43c40ad87f90f9a240c135892308c9056e21c843d1206148c3f5858302b61dfa0d6c1ad0f250ae64a090f10fa1) (ReplayFast.packedGroup 6 0x1c940ab90b7085a36420ddc601001a12343b2896e82e31804006842f091a25bc21c8ada82c701c40ab81c515522c620a1c07102ae18040e2800d028610e40a4c877149d050e006828312dd041e0e2825681bf1e2c53b888902c501d6006896f091a2852029c42510350036006878b001a01d4029859b02e1014e00680750b46014c0b5843914f1014e2c2859b0b420714232860100ea037c00685c911da014c120814c80a70a9c0af843914f6041c4f5400d81be01d423286010b4616842cd85850ada158c006890310920724029888b0292050c0af88ec828706ec27289b702862c020ddc5ab0e96050e7d58439028505260dd83a880a700340e280530b0a052436286f32136031a029c4650392037c481800d00ea18042d085850ada1724120835f00a608fc0af843904b10726481800d0b4605ac452800d0b46240c0b583b7001a01d41fa85630b46119406f89030c0205ac0e4903f0eaa1b243a586af0a0a3ffc11c826b11163a8c146cf9914fa1cba135c075001a240c2d1816b1d1907260e284391631023e53b84450872059c507400d8b362d8c00680df08ca15b4443808f03770bac4a2874f104d023e232800d01be166c30085a30b4215b42b1890f011e03cc29088ed00da093c02a853a801b09ac2cd85a113ba06ec4c1800d1eda01d421281c8837701d42f181ba84d7166c4dc41bb861606ea0e4c3f3239d037e2d1818101bd06ee21c806e8303071400b40df8b3601d406f8171887229fa06fc59b00ea168c06f84391589037e2cd807501be10e45d540df8b3616844ee80df040e166c2d089dd13a201d42c285e3087201bc5e484e705fe122a03ac59b135a01d4481408b8b5a1d2c3a8868d1f56189c045407582e2071423281810b4625bc00b86010b4216142b68563050a16b43a587510d1a3eac31381c9111601d4045c1bb208a022a0bec5ad0e963eac0be89e9078627e46958f99006e1cba0e4c181038a16142b685a1050a05c44b785ad0eaa1b2484d86f2837703a44f4417188ca060430085a30b42166c2c285c90362090414681c5002e14141358b7500a6092c000815f037616b43a58fab11fa221c0b881c90a023b9c34b9159126d06ee00b80531d7613940dd428d88ca172430081810482166c20741818b3626b4146895f0b4607142c281810b5e1d2c146801708ca18042d0856308220a8c0bd898309da0aac444878a85571d4c50d41818b46071400b84650c02158c155841102f60a8c1e1898303020ad2151c28d08ca18042d181c5002e10442b1817b0b0a178c18582a300de16b43a58fab08761e2c7f385a685570a3453b42a38b42166c05c428d8b4605ac4d3428589be13942778dcb166509ae2b68571164617cc58f40f581ea187211fc4df1b9612e211cc0d1205d06f67408dbb06623a0a0ddc95712f2259c0af91591f561b0c15141b785020b220c7c4f9174505b667584890a1100c629b85e309c2121c112816d00623f84062904110321d4482987030c4e40dc824846d072a028c1424161842207ac14a8f8e808f169402381610b52094c0c781bc82c306ec8734047836e104c11c85a500e21d54364815711ee119409f8161008e426c4b9404788ca1d543648439008e25bc83488631161058611c8903012600e411c890301260584038874b11ee3eac232813f041241343aa86c90e9208fc13585870c420a341ea8a00851b41a444183bf123908fe11c8465027e240c293816100e223dc11c80930e923d4c0ab826b047e280a135c9030472024c2328d03146908fe1e28a29125108e60b0823912c2232c21e80710e963eac82680c9112108e62238439119d089e22388c483770844146826b04c501b6090806d096d0586232878b20e20ad42938d03091e169403887491ea6055c0a6809313fa288c0b089410376126435e41bb9276115421c8a6082c340ac8e6813f035a11544414071847e055c2d881bb02c2162c2d482270c1a41c40384227847e05b40ab85b1008a089c50581610376162c2c288a50a7a172c2c18c5f131208e441e423f82c2055c2d88589112d089e0b081570b6216242c58227175e101c5bc42278376055c2d88a1f02ae16c4022816d0a7a16a464583ac837706ec0ab85b1008a05b452891e28377055c2d881610b1615642ab81bb202e087a0ddc6a30e02128c1eb89a082db055c4e6860b02c1022e8ac814308722a2a023c1b1035a10e48b5404382be05b434785a90362148424881bb008e480483b82ab0116010c28041bb82ae057c0b6868f0e6a03a40af85210b96160c0b6876308ca06ec5c0852f08221be44bf8227114e0844137915e837706c40af84650a42172c2c1816d0d1e064c83b90790376013c20886f9044e09bc2f081ad090210e421d83911605089e0ab897f20fa2572023c15702be05b439a8b810a5e153c1d38551092214842e585830362168c5219201008e12bc5878870808f1244290839f1f6e290c1138391008e084c11f8a511e010aae0af81b1032641dc83c804f055607bc870416d9f2e1d340b6821c855706c40dd8f491e02209c54042a78872293a00ec01d0a690a6600e861e852300741a3428f803a2e4a144c01d17710a1e00e90b0850b007468041b789ea123c0db41bd8b4a123c0de40d981b224b20dec2110b9a160c79441b7831e2a6a085c5452146145a07ac5bd08c1)) (q (ReplayFast.packedGroup 6 0xe8c6d084cf1f5a33a2019c0130b0616044c181490066140c6cf40339306004c004858302662fbc5fb8bff00ae0c3c5fd82f306f60e0c1b58c0317ae0e6c019809b0372042409e8f73181d04ce4c180090b0617742c085db06520c746b28d2105e60e0c0f08c35037204ca0a4cbe519760c746614025804a11f422d801301ee36946af813d1826331401680091a66027c6cf80e31b0102f605e8d1281c70c741d0828e817b141401440258776004c00485830bba16042ed802503c20e0c5d280e3017a17542b1845b0bf2151400985830b020c2c27e8009182634cc6628d5f1b4a36a404f802d027a0e9414740258b06159c2c085db0292145c1bd8025017b260c27d80bc804b159c2ed81490a2e2e941b5801300120c2c07b8c131a663314620802516250266004809f013230b20a4c5d50ac6116c2fc80130b0616042a284fd0baa158c2fc8583198a357c6d481491b4903de2c1858109f900ee11f8bfb00762f92009c1db002503c667a90f481c7159c2ed8516814b26b422381f88027004c10084df069a160423e842280f30934451401384020c2c00485dd0baa176c11880e3069a34cc6b88d81005e0af403c845f0026323407880a50c5e2dea078c0090b0617742ed815303d603b67728176814b0024699809f1b0233c46f78da903de344c3d08d9b044a02940784079801234cc04f8583181a03b406d8cf120b606c408e8b7b014a18bc6cd90131a2601e40e58c4080270024699809f1b0203dc4a9862d11d6369423a801281c706ec2c1858109fa08f4071824f04a6158c2b482a914d908f62c181310b02160c0dd84fd09760804185823d18b63114017824f001231441128237030e312a11ec58321b6080419f80ef191232041ed80fd105908c6100858317fe304c19f90db181608c40778bde8463160c1f3901702622f6a100c9831fba08f20ddc1bb1a72076e02780090b0617742ed817715062fe417d8383046106ee00485830ace158c2c08a831a2e2fcc01781bb1a92140c27e833f061612ec69d8d4303b6000426e8b7b219e18b41cd8fdb1a7a400c67e840907662d1a0edc0091a2e027c2ee85d50bb607cc1008d4b03b60e8c07e8bf0830f061c5bd41bb8b02160c4c78465076605a44eb89ad05b6267a004c1bb0011090e2818d96847f00bc0168cb8847b02f411e909117fd08f6188831f17f506ee0dd8fdc8403012c07341c98b0210220ddc411001206ec0e4830b0b02094c86a81e91a9608046a1833f1a7634fc0508def03ca0002100c90f0bba17542ed80fb01fa31ec84381da8377160415981ba839316045f18fbf06863f3c48781c905661b9c6a141c98b02094c87290ef1f9a350a009c581002500262c09073001205a46a441bb827e1b9c87c40098392159c2b1858103ca08040048253037508ee2c08cc5196a08e60ab824e841f136467741f98b02235a0e4c5830ace158c2c0817d001233ba0dec581133d06ee2b385630ad217742ea85810bb6079c0f18a6b03d208f413085f710de22ac6b0417d8b061604121417199a231220b1d05d1305056e2c1893c8293179403d4143834629ac39e41078b9a056a082c1fb15a9039629b8a4881bf03945df88511411034629980bf8e4e1d8c8b08728815309d45024075813606e40ff403990823c940de403583da07ac852400d88ca0714208803900ea00d40ab8a51008a02a42ed8569017e09d42e48601048200342fb87b503de07a48a180ee815300e42e484110c0200d46818a51048200341fd80a8817f09dc21c8c7d12dd02a601a8601038a16a4472829b03e608ea045c08b1cc63b2c1458eae8117022c0fc8ee31ba2045475c408b9d66371c08a8eaa806b104401c80350c0206040bd81c51126172412085a904a2083a01ac601030205ec0e288930b9209042d48251006a03cc05f8c7a80eb05a42f1806f00ea104401c830b0b92180412080a901a2022a054c1c50b5202a2068c27510220bcc43f80b9810e3962045cd03061617242088601007209042d484fb038a003421285f515ee0c9a03ac5e300de0c2c0e285c90822180401c82410b520604449817b09f642fa01cc411038a003401c808b0c1e02e42d6874b1f56037c03a810501a2041c516915902d6023a083c1c50c1e16b43008e1b091a2c62082c601029101d60e2808b0172183c2d6860100e9037e3008a95091a27ca068c5e300de102c0c08107038a183c2d6874b1f56097424f87550d921abc2828bd501a2037c4fd828d1405037e300848d12e502e62f184ef00dd022e06f80390302050c21c80b90922022c26f84e51d3a0a14173408b893e00e40e2896f03021414300800d0b5a022c246815f13e204140be41438072162c2c684391549037e01c81810822041c21c80b98072060430081c5001a25bc0a1858b01be2aac50c8a6703f60f1c2d484df01722d34505817f04ee09ca06fc03902d613a42d680df0e95050e5098a611c362dda083c5830a42096a01cc00d020e180414b85f70a5e01c43a8862702ae07142a88143007206b20a1c1430822041c137807102ae18040e2800d0b923c0c246896f150210e46278162820f041c528814300e21d2c7d58157038a178c0b8904d041206ec0e4806f1462285420583d50dea011c51741c9838a055c0388107028629440b881bb041210e450e81c9008e286a0e4c0710e96) (ReplayFast.packedGroup 6 0x1b7c18581e100bf2ffc61b80eb21f500b60178581003a015c25d80130012160c2ee85db206200b4672854d19e2140c022830b03c233745e3862d0daa35a40758ce11f223362016c02f0b02015c01684bb0b063eb47ed862d16f62d4c03b4057897600740098be5195201f46604045805e12ec2c185810a060c2c02b801d0026002402f8bef19620114667405f89be12ec2a5805f17ca32a403eca0d1975017e05185830b023344006807b1eae1bf41cb813d050e2fa4016829080af00740098009180e33946608045a06200ee0cf8fac805f007400980090b06160427e8cef182634cc6cb8cf10a9636a40b1830b03de16042c18cef09fa365c0048d330a9636a481885dd0baa176c689802f02a200ec0af804513ba275c63b871b0d4a015c11287a1005604c422f40578b02250c0048d3321a20a7c822845c808b16042c184fd19de344c017800d0a8a141480486972082407c0ad403b805e002469985830bba16042ed8cc503b205bc6688115002a0894005401d802600242c185dd0b02176c0bf801d09fa33bc0f58d331b2e00bc01d8cc503b2334449389250a96157a01dc0090b0617742ed815301d900be2c181b102ee00246998cc50366344a00ec057008a004c02f804500ee00bc02b80130076007203bc0130b061604185850320b900ee2c08583002a05dc25d803b0a5e133c6cb8d8102fa33141ca800d109a00b403d836b1966114c3af403b930616042c18015053e05dc25d85670ac6134c19c803b0a96331c6d0802d19a201dc6c183f5196501de7f2893680eb08dc127403b9af233040168b7b0c5a18d436a869b186e01d46c38f91187500762c08583005e05dc02b80450976004c03b84cf0a0600ec185801d1af101de82e8918807700ec25d85830ace158c2c084d30a060c2c2a58d83013635ca017c057008a004c017805f9826301c267854b182d00be02b8045002600bc6bc8d81099e152c6c1402f80ae011425d8013001217742ed802f099e365c82e89830696017c0f08cc51f2200b45bd80771b1900be02b84bb0026160c2b385630b02134c281830b00fa007404c8d73005e026e07586df0c6e2dea04cc54b00ad007600490310b0236646b3801d1a7e093c11982371ab204e4643407d801217742ed805f03c23e4403e8cc11b0e00b45ae8b7a80fb152c6638d8f005a2dec03bc42b1ad1015e0048013097601145f78d331a42133c69a8d2900ee30b402b8cb100122fbc01680131a52348418c8983014212ec03e83391a3a2ff4075407d802600246948bef1a420c644c183491a5a3e4469282c3013101de0048d331a52028402b8cb1005a0c644c185830bba16042ed807703c20054668884d06d60e4419c8d2d00fa07ac086407d80fa344431e8403015d015e00485830b02017c07381cf02ee34740138c2d03620742022c009008a2fbc0098d290662260c26f834f00ae160412782530846055c09f80a480af002468b804589be12ec00980450a9a35e418f89830696015c02fc04f01cd015e00490310b0617742c085db198200b46028d871f2230ec0f081b913963342022c0130a9a301a019c4a10b0616044da4029801204346168c23036630a2012c5830ace158c2c080288027004c26f85830ace158c2c080250053134c677402583e6004c26f85830ace158c2c0820e802700cc1858029067e304c0098333007600246998b7b0c5a1b540128581008a11d42114045867e36041998d71057a0c2c6d283a101e20c0a014c0330026160c2c080291b3e330c02b84fc8053026c019830b004a004c071809f066a00ec05e81ed005218b41858b7b00bd00a600485dd0bb6076436a8fdb026603dc2c08fad021233646658ad1005206cc676850523f611e40228a36826732a48018cac81ef3eb466740bd83e2009204fc30b001234cc662834d1b02027c016805d0c5a1b5461b8d8d1c4e07b405e40e381c60094078c1f103ea03c2071c4bb01ed026e60980250b06159c2b18581013607d487b409b806600942c0809b07662fcc119884d0495026e0e48c0a8067004c2c185810136140c6098cc50266367a012c033004a159c2b18149067e038a0a4c09b006504267d68cdc813716042884033804a12ec00980090b0200cc185809b19622f946628cbb19860cd401d8cb9057a042431686d51fb630dc7f88303197a0f9c1d18c71198e133c6548187200610241128cad0766144c687410980122dec658409b813600cc609833517f600945ff8057061612ec0a48be91f5a19fc36f8ad11fe20424607414997fe2fdc2b185d5099e17dc60b8149181e17941f089ba829311e40e4409b80660c2c01284bb001200b404d8d211b02354c04f805d0c5a3f6c7d68cdd099e360c0c581eb1a09026e01280330ace158c04d833501c713640f99174813700b4012803300ae0c2c25d8009069a026c6a78d1d013e017431686d51fb6038c6b68fad19b2133c6b98d4d021311e44d240e3827a038a04dc2bd01360266016830b0976002402f862d0daa3f6c1818fad0746333c2678d3480bf0c2c004805d00be026407e835d18a1026e15e802d061612ec1d385630baa160404f805d0c5a1b547ed8ad106060c141d183e5134a3e4c7d6809b099e17dc44e89e4813711e46764057861612ec0048d9f181634b46be8335005a027c6b5805d057a18b436a8fdb0606)))) (q (q (q (ReplayFast.packedGroup 6 0xf4017894080df271402e89c70b0e071401e8075005e005c038874b0e4a1c540b484110202250202ec03d00ea27140e2802f002e01c43a587250e2a05a420885e300de250402e8a7902be12247b1842905a20ebc52e403d938a003401789c3038a00bc4e2801700e21d34208807504ea271c2c3803d00f605a481581fd137e01d420889c5005e05a44e3902b03ee161c0e2801700e21d247a98c730ea2189c5ad83a7239a0ffc09e839703621d2c392819b02ca05b439487df215101ee58c8b1b15b614cc10880be807b27144e38587038a104403a802f002e01c43a886270e961c943578fab02d241148268bd102be030c58c8b1b007a05b45824075805e07140d689c5001a271c4f389c280bb067453c4027962a28e4013401384fa004c897402f838a271402e895112e616340a78763005e044489981b70a9232ba02ec05d137e01d403cc41100ef024c48140759242240c4e281c504f200ae00a80710ea2189c3a5868d02ae03a40af802a80bb071424f801500ba057c20880ff00bf265422289a280bb24ec5d889c480af002c0ab80591099012e5208b86808b07dc1d383fe80770eac4c1403785b2260a019c4f90b3e2e8a017c00d138d00b600388e88057011c47640298a66348c38480be804f005c0d4852504da09940428681022623f2012c69d1f563d4c3618e2b0bd1004e2c3905f20fa189401b81b30e5d00262728009201217bc11486ab0a923ea2004c9ff1b4e1ad42a48767114d001e0038029002616042c180090bb60d0c36c80270bba3f3c1c881e1109a0052009c0250026001c00485830bba17542c085db20c21b640a39175002a33bc22f8cc503be04fc4e740278052004c00380090b06160419e833722ea33bc01940258b0616040128503004a009c00980070b06159c2b18581068a13f426e80751a8500960098009005600940168da0804b001c1a080130076004c012402b8b0210942c185810089009e2c185810056009c0178045931e367a017cfdd004f004c0158da1001234b4003802f0686009a017c02b00263684004802d9a5a15246cf402b8056004c00385830b0200b48ba802f19de004c01dc009006736a4699854b1b2d00be23a8af8805b001c1a28fdc8057001c0158bd9005a32246ce8d9f002636846be9175007500b6003802b068600a2015c0070b061604017802b005a004c2c185811b0245d4677402f802600cc8ba802f1b4232246ce8d9f00770fa425e89b6805f1604211800700760cec009803322ea00242ea85db0b0617742c080450db24184677802f028e117c0ef8cc4808b004c0048d4b18f6351469f8d491a72345c09d80a3053100ee2c084248067001c2c18581005600b61a285028057004c0048da11a5a009e2a58d928027001c36c80290026001c00485830bba16042ed802706820cec7e781e10722334442281bc804f00ac0168013004e16044108409005f1604845402d8026001c00485830bba16042ed8cc319a23f3c0f0402b800e41842ed80090bba00ac0f080130b0616040b8402b9f9e001a009c00700d6001c01386d90026003400380090b0617742c085db028e3f3c886825300f6213441c823a8027009c00385810bb6004c014802b1f9e4434129884d07220d0c1a08d9e805301ac00340138026009c2978029139a1d4431381c907de160c6e183a7026a228a014c58300f1004e297844d002605a437e4013801217742ed80070db207bc0ec8013005a3f3c014402d801a0b02009c013000e00b48308c64805b00341aa4013800e1b640f7844d001a004c1aa802c8027009c29785830c561bf40099017049a100c44a402d801217742ed81d9001a00b46968cc31a1a06cc4258a21019a27ba016c00d113a405a015c0270b0208e2013c0271a7e00ac4c1802d062e34ea016c02b0b0616044f1402b804e34fc003802b1a920d1419e8d3b1a8634e448786ed1f9e30c2015c0091a2e009c2a68d3e804f001c01383431a920cdc69c83411a861b640198cb4804f160c2c08648803b0c844c1401387ea405a003c01d002600242c18581005e12ec003802d17de33e4667903120063f6c316802706162d4c2818d32804f00242c18bc700ba32c4013802b21b60374628402d8b02001c01784bb003a004c00485830bba176c016817721b606c4772801b029600ec818804b19ca061481b8fdb0d3218b40ff829f008a0c2c5a982428097002481885db0bba160c0bb8ee5003606c486d84bb0096015c14f8c4300ba00ac06e8c4b141a317202bc04b0b02176c00485dd0b0605dc772814b0036436c25d80450c5a3f6c0c282530001012e2c185810616140c434404580ba00ac06e90de8077001c2ed80090bba160c01681771dca052c0ee8581005e12ec00e8013180e2fa42a68185182619fc28186df0616017a003c03b20f2004c0aa8bf9009e012c013858302ee06c4017801d0b0201140038c0717ae2fec2a68be106f2304c16f8bfe800f176c1c88583000e30ec6b38c6305aa0c2c09180b6800f12ec0038cd9141a3592003c4bb000e18b431786d5202603ac5f08c34808b00246948bef185a34742ba8006807700bc00e85670ac61364004802d196200746678bef002640c42c0802f0976160c281830b007500b62c0801d005e12ec00980090b0617742ed8057005a301c5f4854d1f5a304c33f8503008a) (ReplayFast.packedGroup 6 0x19c295846500be23cc03d80b3018d01ee033852b02d601c43a58fab00d2087c0ab820509b6057c82687550d921d4431388f3149600bc21e843903a6241a034c14d00d205ac038874b0e2a055c033852b04ea021c0b984850285013e2e5804f00cd01a60b5815700e21d2c38a89411ec60b440ce815f0e4a019c24483af0ea2189c295800d03a6107a033c1c504d1018e21c89ac809f119429580988043132c2688078800b001423b8b0a800f2444066891c800b029c39b9035000a166c2e4829b0cc6001c84380ef017a023400c80210956132405080ad05f5001e4878007053644f43319035000a2f8c027802f0b361724302847903d2018c256807b0e8e150403385b71c2e0242031c29b0cc640d40318d0309fd018e81a81e9121e00145f1804f09be001c302806305da0b94109814480c714bc168802f03de15046858e17125224941a9891a800b00140e2859b1052022a030d09f129225dc4998b3d12f1001639b9035009e0714003802f0b3618147e7806b20c2018c12484f9032a02b400c820301de17f40a2820500d2018400280918876246a034c90b14ee25d43c5404fa06a001c0bb84af009e1b640454007800e013e23c8b0a8073032c86b4007807201a40458007009e00e481a84af02f2166c2e480e4811709ec1a4898280d31b640034039800e1074090847d000e17242cd80e5083a260c01786050122022c13a80db01ea02042578039087201a2045c5c9000e1814048859b01ca10744c18d5101ea0206179804f102214ac2c940078386166c00381d700ce17d2003c007082210747d085c90c0a09042ca82f308fa10744c180811a060a4c12484608103260c27f861c800f071439b80071a060922003c6051caa10442cd80671652172400380e706ca02041208737038a172406f80e90491001e20882750b3639540338737038a001c8c98248800f181488682d10822020407385c9048204742cd8e5500ce2ca481a84df038a00bc2f1800709fe0c2c055835d01be029c4878225012e0a6c427852f03e6022c0e083f7134e26ac1a98990800f166c2e48d371a06001a074c20b02890196822904d02be0192003c00704350156003805481cf001c0bd40e5800e0562071c00719c5037e00383fa81bb001c11540bf800e06ba05ec007116502de00382208167001c39640af800e190a052c0071ebd028e00390928143001c547409f800e02ca04dc007188d026600384a68123001c0ea407d800e0ac203dc0070bc101e6003857e80eb08bc6e7406f8ec2269a013c181005e10e44a6806f004e00bc21c841108ca161c0b484c512de0a0457f406f804e05a4017843900de1d5436489030822024c0068a2108ca13145c8406f801a27344f685ac80bf0034798402780be260c0e285a902d60bcc013840b05b201ba013c98300be13b403d89cd0e923d4c3a586af0e2a161c0b581c500ea005c03e8079147e2a7c2928d77033604640af8027151501f64c1805f09da01ec42d807480f7017c0b5800d130613b440e85b10e9646447d584451546223489c8a5e80f3003451f8ab30eb627c203ac98300be07144b782d9081616a40b582f300df0944702405f801a07144c183cf00be2a140e28983079e017c52381c513060f3c02f8a5313060f3c881405f801a01bc02f80751556440c4b7405f80be1d5443281b710e901d6006805f0e963eac89c83b680df003456688bd082e2e6202fcc5911b5017621c802f838a25cc017893a8097139c4c1402f805e01d402e804b10d601ba025c05d121e01d4025805f050201e4436913880f300bc4358b8280bb01d402e804b00be01e45c281cd154d01e603a805d12a2243c06686a100bd01d602581b100be243c14f802f093e059c232807900f60334138822313061a8c20e870110c201d42cf8ba302ee06b410184df1d820f5c7fd407b8096017c5c2853705d101e6017804b02ce243c69b898304e2268a03ac49f0096017c30b80e5158101be02e8abe80971194490806f00ea260c003804b00ba00bc302841102f6017c20889c30ce613ac299805906b2265203ac02f00de012c20e881f082209d402f807504ee09f40e3896280eb00bc69b805f18322702025c04b082209d4017829f0e1615c4079841d00be243c124870d00ea0d0c29d80c31c3a2bf438c896280eb00bc3028483089a17ac4a8404b800e00bc302841100be178c14f807500963d7c110810f053a01ac323404b800e01d40178605082205ec4c1805f00960a0455084511585012e4c1805f00962a845618ab509d60eac2c885528097017c487807901be012a03ccb73088a2d9a03ac007005e1814208817b00be243c5e18abf01be2e9a037c00700be178c14f802f0822127c02e84650c0a01bc12080930a520624623811a80df243c24f805d00be27cc50a80cd0d41017e03789c680bb01d4490841100ba024c02f405d88ca01d4516805d14ee104413a802f0c0a28140168af080eb11940178605082201bc4e389bf00ea137c27989c10b1e14dc42e81050e661cc44b187251ea609bc1088107239233fc290804a80eb00bc302859f031e06c420889b11346164479691c913fa258c4e08537020901be23285e300bb0244017403d84ee29ba017c07500f226fc4e2805d138e161c0e2803d005e005c03887510c4e1d2c392816900de01ec0b68a5c80f7)) (q (ReplayFast.packedGroup 6 0x114740405189be3a04053805700a23a1c3438e7e81f300240e281be813b0714004810908ca01e40788249134e00cc07c8203192202742de8eff00d6376402f8ef8813b0714004810908ca269c03c89b30c0a02742df84831352137c30340f98012181407c824082130024232803d00f203dc2cf81018012181407e84df1746005a07ec0f101fa1ccc444891d01ce26ac2998059015e264207ec1c501e215545ad8c9101ce26aa07dc1c5001218144b780f501f627c471b8f4c81f719dc07380fb155d03d6004801709c203d207dc5330cee01640578a9e81f301ac33c40f7838a092207acd37155903c606488ca817707144b8409f838a24ca04cc0090c0a2f1203cc079121d025e1c380a280f721fc04f885880f3350407a8de501e201e42b78099012e21fc42c807b013f00242d984ab013d01e607a8de5210e03bc0798e75017603f479080090b3e350410a807901e203d4210850b012e12ac40840f181e2002207ac00900d603c6232841d00123c8440f80f11cea40f474d80fb20c23792078c0fd01f237940948e9a8047008c8ec81a51a3d03262328009000a26bc49b81c512de03248d0890e819303244a640e18012001423440c9926e03c448788fd00120714064896f08ca001430289a7135e038457e891d005a2582078c00908ca00cc06d890f08ca268401888fd038a0024064896f000a18140a089af15fa258401682031922399c7358db5218216f473480631cd903b623e846481d700ac73940e98012001423240df9b6e019c7394077813e12d2026c04d1b55013e02780511bf1014e03b806300a601cc6f8407781be37dc03b8dfc81cb3d0c0348e0080fb01f432240df8082019c79b40b980d602c203dc07b01723c72068c09f10fd032e1f389b6818f10e423f40c5802213c44ef40c39bbe3c240328f068173018c78b40b39bce3c4c0348f18804f14cc01340af891202bc2a78bb30e660dcc70840af86ee0dba01fc5bd0cf615cc27984f70b3a19ac038867910e600fc11a81f509b902b67728153192d01ee03d805f00e6379203dc07b1bd502ae0558de100ce3c3a055c0770082378a041c0831ce1029e6de8e8900be3a0204cce9b1e4203ec80d8de48087010c6f140979e2237940348f16812307ec364869316423d22004c009005d02366f68f1500d23c7a044c487048d020e6db80691ce501f633580730cf1004e6d7805f002501ee0338f2280ef0c344c14073862e260a038c315130501a6189898280cf0c644c14065863a260a031c3311305017e18f898280b70ca44c140578636260a029c323130501461888982809f0cac4c14047881a260a022c30f1305010e1978982806310044c1402b85fe260a006c26f0019009e082827d0ab2065a00fd11d190631ca009c013003e38c40d98e3a803f049c24d401789d6260a00ac281129d004e75b8e29036a3afa006c2190459002603192010011002e03e88c080131044004800b0b521194006893d025e25dc00a8a7704ea01c43aa86c90ea2189c3a586af1f56055c0058065010e14ac4b280af13b2004c4ea8b5b008a279a009c66f1f4e0f42006c465027e01dc481846500120034009826f0422005c17583b31696007c29384b70112125408b401f810605d200bc009008e16a4280800902ae104c0294013801201c43aa86c912620024038874b1f56004c00b815f008641144b4895d12d6238c4f34017801201c400987550d92005c84d897e802f149c00480710e92055c2d48587002e257482f896f07aa2cac242804700e638b200bc00902ae16a45e881fb13ce00ac4b4401382ae245c4968bd1122900260e28009004e00c400480770026230c0a78763001a236408881b722661d5402d40138062002400b800d13ea1414005801f125e013c4a381690025013e1af88ee806300240188027926625244b78027002e01440af84591ffd00c60048031122607ec006894d12b603144ab802720e209fa01ec05d126d00c600688b1003f053c3628d848013005c00585a9127a27244aa8015040e002c4bb84110b1a14140d8827501ce18044ec885b050232dc0128009092e08744b2815f0352149453581d8801701742a1801f00ce227c282800b001a013c0d8896f153e2d942c684e9139a1cac29b874b0e9214bc5af86af0d4e2dbc12a8ae0803f0174006804f00ce150c5b2803d15c200c45b08533003e23f402b896e806300c4297805e8063150c027800d16ca00c45af8067007a2b84038874b0d5e3d640c9806913fe296a034c543009e00f4570800d16ca09f4426896e80bf019c2a1804f007a2b840068b650fb601c43a48f530ea2189c0ab81b1003e206480881351f9604f4144403d801a2d940188b5f0b0e01c43a6806704da08440688b6107a200f45b7404f811a01a40b581570336057c02f85cd009e01c43aa86c900ce14ac03d80671c1a2352046c06902d6055c0cd815f00ce01c43a587250e2a3d8c1688489075e1042027c16b009e019c042c26d0352464a027c49f00ce01a4042816b00e21d2c0af90db09b6030c02782750171021603380ff00ce0214027c04f001a05ac0ab808d088e23644638bd1118902364b78961001a05ac0ab8bd1135d01f682688c480f701740fb807d054a25ba02fc16b00e21d2c033805f00d21abc7d5806511ed017e01c816b00e21d2c7d58069209a) (ReplayFast.packedGroup 6 0x10c09a8033008e045c025841101460e14006404b812e1bba023c001022e04641798033022a137c02f8173088a05d2019c001022e04d408c80330086029420840438cf61ab4329403181d20b4c023803116ee03f4530404181d226ba019c2f307720032015c0f70001008e00080db02da03dc01c8023121e11940788447118200ac0a181410066137c469808911a100ae00081b1022a07ec0788447008e39ac0878e6d009600ac469848f11fa42242938fc105e23ef40a4402b808e06c422388d1118242f401b83c10169008e093801d888e048a00ac0c30271004670b814e801b0004045810f00a6013a000c0e9001a11940ad84df000204ec48788b1002a01ac27f80b1002200e40a9801d019a26a4093801b1239007649f809f1222006e29b8e22802300342328001027622c400a806b0162056c27f801b003a01ec0ae871101821514008808c803b0454000813b1cce016c075817a803702c42328001027604cc12080db01be430403c40158002243c09d813302ae005400d89a7127a033400e80b9014a460a00ec00d02b6000409d811502d63464733901b00f6374c77480691dd5006e0998157002a00340ad84df000204ec02e893701fa0e9c01d8991003203fc08a81750ec23af200ac0f116d20004006803901b604ec0ad80151cb603c409983ef077e3a3c01b8445088e0f7c46490bd0dee00b4352800a801b03cc00640199cde05da006c00d08c9005609084a5010500362088001027601ac00d8079001a000448780b10276001400a81651bbe205c03180411e1601ec7824015801a00540ae913b145600640114015801a000448780051162205c23b8de9003a005405d400d800a22c4000890f08ee047400d8079005e07b400680231bd2115421c89a08047000409d887f0155006e23e8001828a006c0118465026604f40ac83b302120d0c2b888fd01e6243c000853b023a04b40928718800305e4232813d09be008c00d80e502220ecc0e0800102b201841d3847915e60f8c0fd82811225008e232801b08f2000408a81790046010c02a802b00b7249c0fd811280ab00040bd404380ca3bba011c001022a008c0bd8eea80473c6c072801d88aa00ba00dc1790002006c068807901ca010c7d0812108ca045400e8a4d1226026406a401d80f2006c011803b0086119409e8fa1003a2f8c00081151c3e05cc774402380f2006c02184650002048401180d101ca01fc04c814c80473b1c0388ec48037039400080d108ca04f426f811102ee018404c807f129a24bc489895712aa3b1c1ec8088800303440798023028a000408e826d121e07b420884650a76049409982670ae20422000c465000205140bc8545004604cc08485711646051448781651055000600d81790002119409981090ae2068468f4023804605e400d805503d2079c0f18fcf0252000468f8571042e0424086816f0222337a000c001028a059474c8b6d1e0e032c78440558db23f3c0eb81ef03da05e40d181a10165008e0bc802308ca04cc09e810909fe15b4294806c804705e4069804300f2016c0a2846509fe228409984ab0216008c1dc8a6b03ce00b4059402382f2010c03c805b08ca02c409980d309fe090460484af114205140f0826d023a015200dc0ad03d6079400d812f02c604240e78c96803703440c881f103e6006c0d38023016703940a28011016502b606881eb026e04bc0b181090bae17640f280ac81670594786405b80b602ca0bcc12f01860422072c14511610196038804500ca01e47748fb51ba5034e09e84648087034c0218f1881a701c40338de680b7034c6f1805b1e1d034e02280651bc103460ac8464818704cc232405f80be030c069806902f1030e022805b1bad017e6ea8ef500ca3bda02ac165018500861178020809f015402780e480ab37cc79d805f1e65013689d8b0700aa013201fc85909560342004c1c5007e0022002c005001100ce019800880c307140304107820e0022069c0d3001105ee0e2888282f306340044175838a32420b9c1c5035503660e280d882e30714365416f838a265a0b6c1c5136505ae0e286fe82d3447c00440cf838a033a0b2c1c51159058e54b800882b7142c0044159903e00220abc5c1001105560e2895882a7382c0044151838a210c004414f838a351a0a6c1c5213d052e0e2883282932f340044147966200220a2c7370011050e5d18008828334dc004413fa26e002209ec5c7001104ee20e8008827316fc00441358b720022099c605001104c62cf8008825f1674004412b838a25da093c1c512dd048e0e288c6823b071414e411b838a25ea08cc4f30011045e27b8008822b07141014113838a25e2088c4f90011043e2de8008821b171400441098b86002206ac1c5122d029e2dd800880af00240538e6900a2015c27b84f9021222c40f480d51d1614dc4e941098012015c73480790b7216d409540a781d222c40fb8009038a00f4053805100ae13dc27c80d512ee274c29b8e8b0a8a2c544b2871320990356004805100ae027405384f701aa111408483d7030504264cd80ff1751029e0e2800900a2015c27b84f909be080c73486ff02ee397484f8c9103f61114493891123f6246c8d180051526181c458405780120714028807908ca26cc5d140518012014474480d51d0201946de8be3001239fc0288e8901aa))) (q (q (ReplayFast.packedGroup 5 0x10c02e80150002002448e896110a611ca004c4650022005401081310286007c294852b0011007e0008465002200540108131028603a407889a112c2055403582750b22413409f80250c8900062328011002a00840988001003e041c078401f826600b40a18529001326444d3803b020100061088131028605d400b8009020e09bc290800104ee0a8436186c11f561c947a9821f0aba156400f89aa8013008c004401782ea269c3b08017019d00860748aa50cee16440108107006227c40198aaf0a42148c5558a9f01ea03ec1bb9038806700c433b81070266141401985270ac100ce33b8aab016e14b2018c6770b9a04cc0168153028e2a7c5558aaf01ea009e29980ae8043052c545875d209a064c34e8fab1ea61b0c2f48c7321fa11cc2978aaf155a3d644f8401581d222c2009c3d507a6066410f4011844a00aa007c12b041a2592000c2630001001e09a800080070004003810f08ca04d400180e10905002606488e08007001c08b83b90002001c08b806b00123dcc1d3812f01d210440018cfb001e00fc008400f8002001c08b8411000633ec0748f73074e01ac0078011802200ba007c001000e045c07b806b0232043c40880ef001d00460008117023204d408784df00be03640b880f902ea05ec018803708aa3cf2004c001022e043c33d80090cd2011433540038002001c08b806b023204d405280ff005e000c5418f84801f00444874007802a03b4003400d801a0352003c00708c90036458890f00662442003c12f028601ac010800d05e6009c0008015014e0084097814300d600342088013102203bc03e8151000e058405f4007800204bc00a814300d60084053800d0822004c08a804d00fa054403a80e3006a0284024800f000e243a01ac057006a01cc0318dba806b37040338e82804f14fc26a4013a11e0bcc05280870102419a007c013001d008623280010822123c00a812f02a2050c23e806b0042009c137825f1535009e00080a7025e050c01a83ef007a04bc0a18005091e22c4013804380ba049a01ac07d0481009e4878115006607ec333890f0066045405e8077004d00ce48a811f1239009e84d81fb0d8a035c3308033019a26ac0138960806701440318102804314fc0b44015825e0052008c0330022008c37940118042012c08c803302ee045407481310afa010c4278245008e00d40084047800209bc12f4043809600cc08c8177022a0a5402740218002012c02181350066011c08c8177022a03a4098802100a6213c1228211029e385c05f81ef0129014e0bb8115009e058405b8e171249013e07488b103da385c48e80d51222047c48a404b8002) (ReplayFast.packedGroup 4 0x24c208400b80120004001c00309fd002607488b10002001c26f811702220024062800b001e004c00a80110236016400e40158b1e111c4ed805911a5004e07488b101e201644d540118002001c08b80e9018a00b407488b1000a057c07f820d044d003e4e9858f005a003a005c4df00ba26444d380af135500260048001000e039c47e4009800a057c01580850002044408b80e91162137c07f80f10072002422388d3118a002c2c7848704121a740098620801304ac57e8964800b0044074805d1162001400084df024e03c44a68175123a24dc63f896104de0844048873b10ba000c4d4400588ca00144588001000e137c00a803d002e23dc136802d01ba00242328005116211144d38027135500264a58999133a264c1088008802f119400288b1005e031c21c843b024e02a44c8401588ca00144588001000e04642948015013603c422388c10246231446984270a6e2a1a00ac0010232044400380e702a61514062868302423322000c001121d00262c8802880030004074803d019a00ac098801508ca050c00c800902ea005c099891d003e4724478401f824e25845038209032e31fc1c689aa8033000401e80cd11e200ac0988465026604e40a18001007a0334078809301fe11f400c4015800200f406680408013008c4094001807a)) (q (ReplayFast.packedGroup 2 0x49c078891d135247242c78537020a2582001c001000a03a4004800b000622c400384df022e044400781670ec2003422380b72179003e0a689250036274a005c009000a0004005811100de023c002400b8012017400084df024e05d44c8803b15e5002607488b10012002c02e899100760ee404e400b8016) (ReplayFast.packedGroup 0 0x3d0002001c07488b10012002c001811900ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28376 : (runProg 6 (evenMask 217) (s28376,get4 s28376 0) p28376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h76 h80 h84 h87 h90 h99 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u16 := (R u80 Z758 80)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s28376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4647 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1210 87),(R Z5237 u106 106),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2251,(R Z6004 u99 99),Z2251,Z2251⟩,⟨(R u126 Z3293 126),Z6876,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z290,(R Z4847 u76 76),Z290,Z290⟩,⟨Z1560,(R (R Z5396 u90 90) u109 109),Z1560,Z1560⟩,⟨(R u80 Z2500 80),Z6202,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3517,(R Z7153 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5013 u106 106) u109 109),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1787,(R Z5590 u109 109),Z1787,Z1787⟩,⟨(R (R Z2717 u84 84) u120 120),Z6460,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3729,Z7729,Z3729,Z3729⟩⟩,⟨⟨Z932,(R (R Z5127 u20 20) u84 84),Z932,Z932⟩,⟨Z1960,(R (R Z5761 u106 106) u109 109),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6646 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4749 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5276 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6040,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3327,Z6900,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4869 u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5456 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6272,Z2576,Z2576⟩,⟨Z3566,(R Z7255 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1829,Z5637,Z1829,Z1829⟩,⟨(R u126 Z2803 126),(R Z6506 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3800,(R Z7759 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u87 Z1051 87),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1995 7),(R Z5785 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z6698,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4197⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4774 u76 76) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1391,(R (R Z5318 u90 90) u107 107),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6094,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3382,Z6990,Z3382,Z3382⟩⟩,⟨⟨Z436,(R (R (R Z4905 u20 20) u84 84) u90 90),Z436,Z436⟩,⟨(R u1 Z1668 1),(R Z5483 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2623,Z6382,Z2623,Z2623⟩,⟨Z3614,Z7518,Z3614,Z3614⟩⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨Z1862,(R Z5678 u107 107),Z1862,Z1862⟩,⟨(R u87 Z2866 87),(R Z6552 u28 28),(R u87 Z2866 87),(R u87 Z2866 87)⟩,⟨Z3837,(R Z7823 u99 99),Z3837,Z3837⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z5822 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3119,Z6746,Z3119,Z3119⟩,(R Z4331 u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4805 u76 76) u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1495,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1495,Z1495⟩,⟨(R (R (R (R Z2449 u79 79) u103 103) u107 107) u109 109),Z6148,(R (R (R (R Z2449 u79 79) u103 103) u107 107) u109 109),(R (R (R (R Z2449 u79 79) u103 103) u107 107) u109 109)⟩,⟨Z3434,(R Z7097 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4927 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1736,(R Z5532 u106 106),Z1736,Z1736⟩,⟨(R u56 Z2667 56),Z6426,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3661,(R Z7636 u99 99),Z3661,Z3661⟩⟩,⟨⟨Z869,(R (R (R Z5105 u20 20) u84 84) u106 106),Z869,Z869⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5713 u106 106),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6598,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z3882⟩,⟨⟨Z1128,(R (R Z5188 u20 20) u84 84),Z1128,Z1128⟩,⟨Z2194,Z5964,Z2194,Z2194⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6840 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4523 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4679,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 Z1242 57),(R Z5250 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,Z6012,Z2255,Z2255⟩,⟨(R u126 Z3306 126),Z6888,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4852 u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1578 u23 23),Z5419,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u57 Z2512 57),Z6218,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z7165,Z3524,Z3524⟩⟩,⟨⟨Z615,(R Z5019 u106 106),Z615,Z615⟩,⟨Z1791,(R (R Z5609 u106 106) u109 109),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z6472,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3754,(R Z7737 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5132 u20 20) u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1971 u110 110),(R (R Z5766 u106 106) u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3020 57),Z6656,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1363 u28 28),(R Z5284 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2297 46),Z6054,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3337,(R Z6952 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4874 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u80 Z1638 80),(R Z5466 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6350,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3574,Z7283,Z3574,Z3574⟩⟩,⟨⟨Z683,(R (R Z5069 u20 20) u84 84),Z683,Z683⟩,⟨Z1833,(R Z5655 u109 109),Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z6514,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,(R Z7765 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z1058,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1058,Z1058⟩,⟨(R u56 Z2036 56),(R (R Z5791 u107 107) u109 109),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3071,Z6710,Z3071,Z3071⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4782 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5330 u90 90) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6114,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3388,(R Z7016 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z452,(R (R Z4910 u20 20) u84 84),Z452,Z452⟩,⟨(R u65 Z1695 65),Z5493,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,Z6400,Z2640,Z2640⟩,⟨Z3619,(R Z7568 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R Z5089 u20 20) u84 84),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R Z1866 u99 99),(R Z5686 u109 109),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u56 Z2885 56),(R Z6562 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3858⟩,⟨⟨Z1107,(R (R Z5172 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u57 Z2100 57),(R Z5833 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6794,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4379⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4816 u76 76) u106 106),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1499,(R (R Z5377 u90 90) u106 106),Z1499,Z1499⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109),Z6162,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109)⟩,⟨Z3446,Z7123,Z3446,Z3446⟩⟩,⟨⟨Z515,(R Z4947 u90 90),Z515,Z515⟩,⟨Z1744,(R Z5544 u106 106),Z1744,Z1744⟩,⟨(R u56 Z2677 56),Z6434,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3668,(R Z7689 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z883,(R (R Z5111 u20 20) u84 84),Z883,Z883⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z5725 u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u121 Z2953 121),Z6612,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5198 u90 90) u106 106),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2207,Z5978,Z2207,Z2207⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4559 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1274 121),Z5263,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2259,Z6020,Z2259,Z2259⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4860 u76 76) u106 106) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1586,Z5429,Z1586,Z1586⟩,⟨(R u121 Z2538 121),Z6240,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R Z7217 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z625,(R (R (R Z5057 u20 20) u84 84) u90 90),Z625,Z625⟩,⟨Z1821,(R (R Z5617 u107 107) u109 109),Z1821,Z1821⟩,⟨Z2757,Z6484,Z2757,Z2757⟩,⟨Z3763,(R Z7743 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1976 u110 110),(R Z5772 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3030 57),Z6672,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1370,(R Z5288 u109 109),Z1370,Z1370⟩,⟨(R u46 Z2304 46),(R Z6062 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3353,(R Z6975 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4881 u76 76) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1646 80),(R Z5471 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2607,Z6358,Z2607,Z2607⟩,⟨Z3593,Z7337,Z3593,Z3593⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1837,(R Z5665 u106 106),Z1837,Z1837⟩,⟨(R u56 Z2826 56),Z6524,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3826,Z7791,Z3826,Z3826⟩⟩,⟨⟨Z1076,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1076,Z1076⟩,⟨Z2052,(R Z5800 u107 107),Z2052,Z2052⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6719,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5345 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2404,Z6126,Z2404,Z2404⟩,⟨Z3415,Z7026,Z3415,Z3415⟩⟩,⟨⟨Z460,(R (R Z4915 u20 20) u84 84),Z460,Z460⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨Z2648,Z6408,Z2648,Z2648⟩,⟨Z3635,(R Z7589 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6572,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,Z3862⟩,⟨⟨Z1118,(R (R Z5177 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2140,Z5864,Z2140,Z2140⟩,⟨(R u126 Z3197 126),Z6825,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4407⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4829 u76 76) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2465 46),Z6178,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3491,(R Z7129 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4956 u106 106),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1757,(R Z5560 u109 109),Z1757,Z1757⟩,⟨(R Z2690 u20 20),Z6442,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3696,(R Z7695 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z897,(R (R (R Z5118 u20 20) u84 84) u107 107),Z897,Z897⟩,⟨Z1928,(R Z5731 u109 109),Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z6622,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4007 u76 76)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5212 u106 106),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2243,Z5988,Z2243,Z2243⟩,⟨Z3254,(R Z6856 u99 99),Z3254,Z3254⟩,(R Z4587 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4742 u76 76) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1280 121),(R Z5271 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,Z6028,Z2264,Z2264⟩,⟨Z3323,Z6896,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4864 u76 76) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 Z1594 87),Z5441,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 Z2550 121),(R Z6256 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,(R Z7248 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5061 u20 20) u84 84),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1825,(R Z5626 u109 109),Z1825,Z1825⟩,⟨Z2767,(R Z6496 u28 28),Z2767,Z2767⟩,⟨Z3780,(R (R Z7750 u28 28) u99 99),Z3780,Z3780⟩⟩,⟨⟨Z1041,(R (R Z5142 u20 20) u84 84),Z1041,Z1041⟩,⟨(R u7 Z1987 7),(R Z5778 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6686,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1378,Z5297,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6080,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3372,(R Z6982 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R Z4889 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1654,(R Z5479 u107 107),Z1654,Z1654⟩,⟨Z2612,Z6370,Z2612,Z2612⟩,⟨Z3609,Z7508,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1858,(R Z5671 u106 106),Z1858,Z1858⟩,⟨Z2836,(R Z6538 u28 28),Z2836,Z2836⟩,⟨Z3830,Z7808,Z3830,Z3830⟩⟩,⟨⟨Z1088,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1088,Z1088⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5810 u107 107),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3115,Z6739,Z3115,Z3115⟩,(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4794 u76 76) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5355 u90 90) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2418,Z6136,Z2418,Z2418⟩,⟨Z3425,Z7084,Z3425,Z3425⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4920 u20 20) u84 84),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1726,(R Z5511 u106 106),Z1726,Z1726⟩,⟨(R Z2663 u99 99),Z6418,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3645,(R Z7593 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5098 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R (R Z5709 u106 106) u109 109),Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z6582,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3868⟩,⟨⟨Z1124,(R (R Z5182 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u46 Z2149 46),Z5956,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3203 126),Z6834,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4475 u106 106)⟩⟩,⟨⟨⟨Z268,(R (R Z4839 u76 76) u106 106),Z268,Z268⟩,⟨Z1554,(R (R Z5391 u90 90) u109 109),Z1554,Z1554⟩,⟨(R u80 Z2489 80),Z6192,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3501,(R Z7134 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z550,(R Z4983 u109 109),Z550,Z550⟩,⟨(R Z1762 u106 106),Z5577,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2706,Z6450,Z2706,Z2706⟩,⟨Z3716,(R Z7713 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5122 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,(R (R Z5756 u106 106) u107 107),Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z6634 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4055⟩,⟨⟨Z1196,(R Z5225 u106 106),Z1196,Z1196⟩,⟨Z2247,Z5996,Z2247,Z2247⟩,⟨Z3260,(R Z6864 u99 99),Z3260,Z3260⟩,(R Z4627 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5239 u109 109),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2252,Z6006,Z2252,Z2252⟩,⟨(R u126 Z3294 126),Z6884,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z291,(R Z4848 u76 76),Z291,Z291⟩,⟨Z1566,(R Z5402 u90 90),Z1566,Z1566⟩,⟨(R Z2501 u110 110),(R Z6208 u99 99),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3519,(R Z7156 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5015 u106 106),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1788,(R Z5598 u106 106),Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),Z6464,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3732,Z7732,Z3732,Z3732⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1963,(R (R Z5762 u106 106) u109 109),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6650 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5277 u107 107) u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6046,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3328,Z6903,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4870 u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5463,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6276,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3568,(R Z7258 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z5066 u20 20) u84 84),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1830,Z5648,Z1830,Z1830⟩,⟨(R u126 Z2806 126),(R Z6508 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3801,(R Z7761 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u87 Z1053 87),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u7 Z1996 7),(R Z5788 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3057 121),Z6700,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4775 u76 76) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1392,(R (R Z5319 u90 90) u109 109),Z1392,Z1392⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6100,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3384,(R Z6997 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z440,(R (R Z4906 u20 20) u84 84),Z440,Z440⟩,⟨(R u1 Z1672 1),(R Z5484 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6386,Z2632,Z2632⟩,⟨Z3615,Z7520,Z3615,Z3615⟩⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨Z1863,(R Z5679 u107 107),Z1863,Z1863⟩,⟨(R u87 Z2869 87),(R Z6554 u28 28),(R u87 Z2869 87),(R u87 Z2869 87)⟩,⟨Z3839,(R Z7825 u99 99),Z3839,Z3839⟩⟩,⟨⟨Z1103,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z5824 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3120,(R Z6754 u28 28),Z3120,Z3120⟩,(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4806 u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1496,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1496,Z1496⟩,⟨(R (R (R Z2450 u79 79) u107 107) u109 109),Z6150,(R (R (R Z2450 u79 79) u107 107) u109 109),(R (R (R Z2450 u79 79) u107 107) u109 109)⟩,⟨Z3437,Z7103,Z3437,Z3437⟩⟩,⟨⟨Z493,(R Z4940 u90 90),Z493,Z493⟩,⟨Z1738,(R Z5534 u109 109),Z1738,Z1738⟩,⟨Z2668,Z6428,Z2668,Z2668⟩,⟨Z3663,Z7639,Z3663,Z3663⟩⟩,⟨⟨Z871,(R (R (R Z5107 u20 20) u84 84) u109 109),Z871,Z871⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5715 u106 106),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z2949 121),Z6600,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3883⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5189 u20 20) u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2196,Z5968,Z2196,Z2196⟩,⟨Z3211,(R (R Z6841 u28 28) u99 99),Z3211,Z3211⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1244 57),Z5253,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2256,Z6014,Z2256,Z2256⟩,⟨(R Z3315 u120 120),Z6889,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4857 u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1579 u23 23),(R Z5421 u106 106),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u57 Z2518 57),Z6224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,Z7166,Z3527,Z3527⟩⟩,⟨⟨Z620,(R (R Z5021 u107 107) u109 109),Z620,Z620⟩,⟨Z1818,(R Z5613 u106 106),Z1818,Z1818⟩,⟨(R (R Z2741 u54 54) u61 61),Z6476,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3756,(R Z7739 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z5133 u20 20) u84 84),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1972 u110 110),(R (R Z5767 u106 106) u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3021 57),Z6664,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1364 u28 28),(R Z5285 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2299 46),Z6056,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3341,Z6955,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4875 u76 76) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u80 Z1640 80),(R Z5467 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2589,Z6352,Z2589,Z2589⟩,⟨Z3575,Z7316,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5071 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1834,Z5656,Z1834,Z1834⟩,⟨(R u126 Z2818 126),Z6516,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3809,(R Z7766 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u87 Z1060 87),(R (R (R Z5153 u20 20) u84 84) u106 106),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u56 Z2042 56),(R (R Z5794 u107 107) u109 109),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6712,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4783 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5333 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2370 46),Z6118,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3390,Z7022,Z3390,Z3390⟩⟩,⟨⟨Z453,(R (R (R Z4911 u20 20) u84 84) u106 106),Z453,Z453⟩,⟨(R u65 Z1703 65),Z5494,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z6402,Z2643,Z2643⟩,⟨Z3620,Z7574,Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z5091 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1867 u99 99),Z5691,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u56 Z2888 56),(R Z6566 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3859⟩,⟨⟨Z1108,(R (R Z5173 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u57 Z2102 57),(R Z5834 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6795,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4817 u76 76) u107 107),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1530 126),(R (R Z5378 u90 90) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,Z6164,Z2454,Z2454⟩,⟨Z3447,Z7124,Z3447,Z3447⟩⟩,⟨⟨Z519,(R Z4950 u90 90),Z519,Z519⟩,⟨Z1750,(R Z5550 u106 106),Z1750,Z1750⟩,⟨(R u56 Z2678 56),Z6436,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3689,(R (R Z7690 u28 28) u99 99),Z3689,Z3689⟩⟩,⟨⟨Z884,(R (R Z5114 u20 20) u84 84),Z884,Z884⟩,⟨Z1924,(R Z5726 u109 109),Z1924,Z1924⟩,⟨(R u121 Z2954 121),Z6614,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5200 u90 90) u109 109),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2210,Z5980,Z2210,Z2210⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6846 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4567 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4734 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1276 121),(R (R Z5268 u106 106) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,Z6022,Z2260,Z2260⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4861 u76 76) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u87 Z1588 87),(R Z5433 u106 106),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z7227,Z3534,Z3534⟩⟩,⟨⟨Z631,(R (R Z5058 u20 20) u84 84),Z631,Z631⟩,⟨Z1822,(R Z5618 u107 107),Z1822,Z1822⟩,⟨Z2761,Z6486,Z2761,Z2761⟩,⟨Z3775,(R Z7744 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z1023,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5773 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z6674,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1372,(R Z5290 u109 109),Z1372,Z1372⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4882 u76 76) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1649 80),(R Z5472 u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2608,Z6360,Z2608,Z2608⟩,⟨Z3594,Z7349,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1855,(R Z5667 u106 106),Z1855,Z1855⟩,⟨(R u56 Z2827 56),Z6526,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3827,(R Z7798 u99 99),Z3827,Z3827⟩⟩,⟨⟨Z1077,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨Z2067,(R Z5801 u107 107),Z2067,Z2067⟩,⟨Z3105,Z6720,Z3105,Z3105⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5346 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2407,Z6128,Z2407,Z2407⟩,⟨Z3417,(R Z7043 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z461,(R (R Z4916 u20 20) u84 84),Z461,Z461⟩,⟨Z1715,Z5505,Z1715,Z1715⟩,⟨(R Z2660 u99 99),(R Z6410 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3641,(R (R Z7590 u28 28) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5095 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5700,Z1879,Z1879⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6574 u99 99),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z3863⟩,⟨⟨Z1119,(R (R Z5178 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u46 Z2141 46),Z5868,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3199 126),(R Z6829 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4831 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1542 126),(R (R Z5383 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6180,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3495,(R (R Z7130 u28 28) u99 99),Z3495,Z3495⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z4969 u106 106),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R Z1759 u106 106),(R Z5561 u109 109),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2694,Z6444,Z2694,Z2694⟩,⟨Z3703,(R Z7696 u28 28),Z3703,Z3703⟩⟩,⟨⟨Z909,(R (R (R Z5119 u20 20) u84 84) u109 109),Z909,Z909⟩,⟨(R u46 Z1929 46),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2958 121),Z6626,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5214 u109 109),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2244,(R Z5990 u28 28),Z2244,Z2244⟩,⟨Z3255,Z6858,Z3255,Z3255⟩,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4743 u76 76) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u90 90),(R Z5272 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2266,Z6030,Z2266,Z2266⟩,⟨Z3324,Z6897,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4866 u76 76) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 Z1597 87),(R Z5444 u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 Z2551 121),Z6260,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,(R Z7252 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5062 u20 20) u84 84),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1826,(R Z5628 u109 109),Z1826,Z1826⟩,⟨Z2769,Z6500,Z2769,Z2769⟩,⟨Z3783,(R (R Z7751 u28 28) u99 99),Z3783,Z3783⟩⟩,⟨⟨(R Z1044 u23 23),(R (R Z5143 u20 20) u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1990 7),(R Z5779 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),Z6688,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4175 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6082,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3373,(R Z6985 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z4892 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z5480 u107 107),Z1659,Z1659⟩,⟨Z2613,(R Z6374 u99 99),Z2613,Z2613⟩,⟨Z3610,Z7510,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1859,(R (R Z5672 u107 107) u109 109),Z1859,Z1859⟩,⟨(R Z2851 u23 23),(R (R Z6542 u28 28) u99 99),(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3832,Z7810,Z3832,Z3832⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5817 u109 109),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3116,(R Z6741 u99 99),Z3116,Z3116⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z4797 u76 76) u90 90),Z163,Z163⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5363 u90 90) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2423,Z6138,Z2423,Z2423⟩,⟨Z3427,(R Z7085 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4921 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1729,(R Z5513 u109 109),Z1729,Z1729⟩,⟨(R Z2664 u99 99),Z6420,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3647,(R Z7594 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5101 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,(R Z5710 u106 106),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6584,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3875⟩,⟨⟨Z1125,(R (R Z5183 u20 20) u84 84),Z1125,Z1125⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R u126 Z3204 126),Z6835,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4513 u106 106)⟩⟩,⟨⟨⟨Z269,(R (R Z4840 u76 76) u107 107),Z269,Z269⟩,⟨Z1556,(R (R Z5392 u90 90) u109 109),Z1556,Z1556⟩,⟨(R u80 Z2490 80),(R Z6194 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3503,(R Z7135 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z555,(R Z4992 u106 106),Z555,Z555⟩,⟨(R Z1763 u106 106),Z5580,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2713 u120 120),Z6452,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3718,(R Z7714 u99 99),Z3718,Z3718⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5123 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1951,(R (R Z5757 u106 106) u107 107),Z1951,Z1951⟩,⟨(R u121 Z2962 121),(R Z6636 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4067⟩,⟨⟨(R u56 Z1197 56),(R Z5227 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2248,Z5998,Z2248,Z2248⟩,⟨Z3261,(R Z6865 u99 99),Z3261,Z3261⟩,(R Z4635 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4659,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1235,(R Z5248 u106 106),Z1235,Z1235⟩,⟨Z2253,Z6008,Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z6885,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z292,(R (R Z4849 u76 76) u106 106),Z292,Z292⟩,⟨(R Z1574 u23 23),(R Z5407 u90 90),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2507,Z6212,Z2507,Z2507⟩,⟨Z3521,Z7159,Z3521,Z3521⟩⟩,⟨⟨Z599,(R Z5016 u106 106),Z599,Z599⟩,⟨Z1789,(R Z5600 u109 109),Z1789,Z1789⟩,⟨Z2719,(R Z6466 u99 99),Z2719,Z2719⟩,⟨Z3735,(R Z7733 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1966,(R (R Z5763 u106 106) u109 109),Z1966,Z1966⟩,⟨Z3018,(R Z6652 u99 99),Z3018,Z3018⟩,Z4107⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1341,(R Z5278 u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6048,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3333,Z6905,Z3333,Z3333⟩⟩,⟨⟨Z387,(R (R Z4871 u76 76) u107 107),Z387,Z387⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5464 u106 106) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6284,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3570,Z7261,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5067 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1831,Z5652,Z1831,Z1831⟩,⟨(R u126 Z2807 126),Z6510,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3803,(R Z7763 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z1054,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R (R Z5789 u107 107) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6702,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4777 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1393,(R Z5320 u90 90),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6102,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3385,(R Z6999 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z443,(R (R Z4907 u20 20) u84 84),Z443,Z443⟩,⟨(R u65 Z1692 65),(R Z5486 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6394,Z2634,Z2634⟩,⟨Z3616,(R (R Z7524 u28 28) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z1864,(R Z5680 u109 109),Z1864,Z1864⟩,⟨(R (R Z2872 u103 103) u120 120),(R Z6558 u28 28),(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩,⟨Z3840,(R Z7828 u99 99),Z3840,Z3840⟩⟩,⟨⟨Z1105,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1105,Z1105⟩,⟨(R u57 Z2097 57),(R Z5828 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3121,Z6755,Z3121,Z3121⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4807 u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1497,(R (R Z5375 u90 90) u106 106),Z1497,Z1497⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),Z6154,(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨Z3441,Z7107,Z3441,Z3441⟩⟩,⟨⟨Z503,(R (R Z4944 u90 90) u109 109),Z503,Z503⟩,⟨Z1739,(R (R Z5542 u106 106) u107 107),Z1739,Z1739⟩,⟨(R u56 Z2671 56),Z6430,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3665,Z7641,Z3665,Z3665⟩⟩,⟨⟨Z873,(R (R Z5109 u20 20) u84 84),Z873,Z873⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z5716 u106 106),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u121 Z2950 121),(R Z6602 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3884⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5192 u20 20) u84 84),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2197,Z5974,Z2197,Z2197⟩,⟨Z3231,(R Z6843 u28 28),Z3231,Z3231⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 Z1245 57),(R Z5258 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2257,Z6016,Z2257,Z2257⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4858 u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1580,(R Z5423 u109 109),Z1580,Z1580⟩,⟨(R u57 Z2524 57),Z6226,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3528,Z7203,Z3528,Z3528⟩⟩,⟨⟨Z621,(R Z5030 u109 109),Z621,Z621⟩,⟨Z1819,(R Z5615 u106 106),Z1819,Z1819⟩,⟨(R (R Z2743 u54 54) u61 61),Z6478,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3757,(R Z7740 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z958,(R (R Z5134 u20 20) u84 84),Z958,Z958⟩,⟨(R Z1974 u110 110),(R Z5768 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3022 57),Z6666,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1365 u28 28),(R Z5286 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2300 46),Z6058,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3351,Z6957,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4876 u76 76) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u80 Z1642 80),(R Z5468 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2598,Z6354,Z2598,Z2598⟩,⟨Z3589,(R Z7322 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z5072 u20 20) u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1835,(R (R Z5663 u106 106) u107 107),Z1835,Z1835⟩,⟨(R Z2821 u120 120),Z6518,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3823,(R Z7778 u99 99),Z3823,Z3823⟩⟩,⟨⟨(R u87 Z1064 87),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u56 Z2047 56),(R (R Z5795 u107 107) u109 109),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6713,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4787 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5342 u90 90) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3412,Z7023,Z3412,Z3412⟩⟩,⟨⟨Z456,(R (R (R Z4912 u20 20) u84 84) u107 107),Z456,Z456⟩,⟨(R u65 Z1704 65),Z5498,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,Z6404,Z2644,Z2644⟩,⟨Z3632,(R Z7578 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u99 99),Z5693,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u56 Z2897 56),(R Z6568 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3860⟩,⟨⟨Z1112,(R (R Z5174 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2105,(R Z5837 u109 109),Z2105,Z2105⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4391 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4818 u76 76) u109 109),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1535 126),(R (R Z5380 u90 90) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2455 46),Z6168,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3449,Z7126,Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4951 u90 90),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1751,(R (R Z5551 u107 107) u109 109),Z1751,Z1751⟩,⟨Z2680,Z6438,Z2680,Z2680⟩,⟨Z3690,(R Z7692 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5116 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1925,(R Z5728 u109 109),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z6618,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3995 u76 76)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5201 u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2213,Z5984,Z2213,Z2213⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6847 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4575 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4739 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1277 121),(R (R Z5269 u106 106) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z6024,Z2261,Z2261⟩,⟨Z3321,(R Z6894 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4862 u76 76) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 Z1590 87),(R Z5435 u109 109),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7238 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z5059 u20 20) u84 84),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1823,(R Z5623 u107 107),Z1823,Z1823⟩,⟨Z2764,Z6492,Z2764,Z2764⟩,⟨Z3776,(R Z7747 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z1030,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1030,Z1030⟩,⟨(R u7 Z1984 7),(R Z5774 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6680,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1373,(R Z5291 u109 109),Z1373,Z1373⟩,⟨(R Z2321 u61 61),(R Z6074 u99 99),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3357,Z6978,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R Z4887 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u80 Z1651 80),(R (R Z5473 u107 107) u109 109),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2610,(R Z6362 u28 28),Z2610,Z2610⟩,⟨Z3596,(R Z7491 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1856,(R Z5668 u106 106),Z1856,Z1856⟩,⟨(R u56 Z2828 56),Z6530,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3828,(R Z7799 u99 99),Z3828,Z3828⟩⟩,⟨⟨Z1079,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5802 u107 107),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3106,Z6737,Z3106,Z3106⟩,(R (R Z4273 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4792 u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1447,(R (R Z5353 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2413,(R Z6130 u28 28),Z2413,Z2413⟩,⟨Z3422,Z7044,Z3422,Z3422⟩⟩,⟨⟨Z462,(R (R Z4917 u20 20) u84 84),Z462,Z462⟩,⟨Z1723,Z5508,Z1723,Z1723⟩,⟨Z2661,(R Z6412 u28 28),Z2661,Z2661⟩,⟨Z3642,(R Z7591 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5096 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z5701,Z1885,Z1885⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6576 u99 99),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,Z3864⟩,⟨⟨Z1121,(R (R Z5179 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u46 Z2143 46),Z5871,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3200 126),Z6831,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4447⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1546 126),(R (R Z5389 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2485,Z6184,Z2485,Z2485⟩,⟨Z3498,(R Z7132 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z4971 u109 109),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R Z1760 u106 106),(R Z5562 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2695,Z6446,Z2695,Z2695⟩,⟨Z3712,(R Z7705 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5120 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5754 u106 106) u107 107),Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6628,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4027 u76 76)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5215,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2245,(R Z5992 u28 28),Z2245,Z2245⟩,⟨Z3258,Z6859,Z3258,Z3258⟩,(R Z4607 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4745 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5273 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2285,Z6032,Z2285,Z2285⟩,⟨Z3325,Z6898,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4867 u76 76) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1602 u79 79),(R Z5446 u109 109),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2556,Z6264,Z2556,Z2556⟩,⟨Z3563,(R Z7253 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z652,(R (R (R Z5063 u20 20) u84 84) u106 106),Z652,Z652⟩,⟨Z1827,(R Z5630 u109 109),Z1827,Z1827⟩,⟨Z2770,Z6502,Z2770,Z2770⟩,⟨Z3784,(R (R Z7752 u28 28) u99 99),Z3784,Z3784⟩⟩,⟨⟨(R Z1046 u23 23),(R (R Z5144 u20 20) u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1992 7),(R Z5781 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6690,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4768 u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1389,Z5308,Z1389,Z1389⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6084,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3375,Z6986,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z4893 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R Z5481 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z6378,Z2619,Z2619⟩,⟨Z3611,(R Z7512 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1860,(R Z5673 u107 107),Z1860,Z1860⟩,⟨Z2862,(R Z6546 u28 28),Z2862,Z2862⟩,⟨Z3833,Z7812,Z3833,Z3833⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5819 u109 109),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3117,Z6743,Z3117,Z3117⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4803 u76 76) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5365 u90 90) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2425,(R Z6142 u99 99),Z2425,Z2425⟩,⟨Z3428,Z7090,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4923,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1734,Z5517,Z1734,Z1734⟩,⟨(R Z2665 u99 99),(R Z6422 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3649,(R Z7595 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5102 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5711 u106 106),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6592,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3880⟩,⟨⟨Z1126,(R (R Z5185 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u46 Z2154 46),Z5960,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3206 126),Z6837,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4515 u106 106)⟩⟩,⟨⟨⟨Z270,(R Z4842 u76 76),Z270,Z270⟩,⟨Z1557,(R (R Z5393 u90 90) u109 109),Z1557,Z1557⟩,⟨(R u80 Z2498 80),(R Z6196 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3505,Z7141,Z3505,Z3505⟩⟩,⟨⟨Z561,(R Z5004 u109 109),Z561,Z561⟩,⟨(R Z1764 u106 106),Z5586,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6454 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3719,(R Z7716 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5125 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1954,(R (R Z5759 u106 106) u107 107),Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z6638 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4079⟩,⟨⟨(R u56 Z1202 56),Z5231,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2249,Z6000,Z2249,Z2249⟩,⟨Z3263,(R Z6867 u99 99),Z3263,Z3263⟩,(R Z4643 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4671,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1239 57),(R Z5249 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z6887,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z293,(R (R Z4851 u76 76) u109 109),Z293,Z293⟩,⟨(R Z1577 u23 23),(R Z5413 u90 90),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u57 Z2509 57),Z6214,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z7163,Z3522,Z3522⟩⟩,⟨⟨Z609,(R Z5017 u106 106),Z609,Z609⟩,⟨Z1790,(R (R Z5608 u106 106) u107 107),Z1790,Z1790⟩,⟨Z2735,(R Z6468 u99 99),Z2735,Z2735⟩,⟨Z3742,(R (R Z7734 u28 28) u99 99),Z3742,Z3742⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1969,(R (R Z5764 u106 106) u109 109),Z1969,Z1969⟩,⟨(R u57 Z3019 57),Z6654,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4119⟩⟩,⟨⟨⟨Z35,(R (R (R Z4754 u20 20) u76 76) u84 84),Z35,Z35⟩,⟨Z1358,(R Z5283 u107 107),Z1358,Z1358⟩,⟨(R (R Z2294 u76 76) u106 106),Z6052,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3335,Z6906,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4872 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u80 Z1635 80),(R (R Z5465 u106 106) u109 109),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6292,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3572,Z7262,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5068 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1832,(R Z5653 u106 106),Z1832,Z1832⟩,⟨(R u126 Z2815 126),Z6512,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3805,(R Z7764 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z1056,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1056,Z1056⟩,⟨Z2030,(R (R Z5790 u107 107) u109 109),Z2030,Z2030⟩,⟨(R Z3069 u107 107),Z6708,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4780 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1427,(R Z5321 u90 90),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6104,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3386,Z7003,Z3386,Z3386⟩⟩,⟨⟨Z446,(R (R Z4908 u20 20) u84 84),Z446,Z446⟩,⟨(R u65 Z1694 65),(R Z5487 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z6398,Z2635,Z2635⟩,⟨Z3617,(R Z7527 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R (R Z5088 u20 20) u84 84),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1865 u99 99),(R Z5683 u109 109),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u56 Z2884 56),(R Z6560 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3854,Z7844,Z3854,Z3854⟩⟩,⟨⟨Z1106,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1106,Z1106⟩,⟨(R u57 Z2099 57),(R Z5831 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3123,Z6775,Z3123,Z3123⟩,Z4347⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4811 u76 76),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1498,(R (R Z5376 u90 90) u106 106),Z1498,Z1498⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),Z6160,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3443,(R Z7118 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z514,(R Z4946 u90 90),Z514,Z514⟩,⟨Z1741,(R (R Z5543 u106 106) u109 109),Z1741,Z1741⟩,⟨(R u56 Z2672 56),Z6432,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3666,(R Z7650 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z882,(R (R Z5110 u20 20) u84 84),Z882,Z882⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z5717 u107 107) u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u121 Z2951 121),Z6610,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3886⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5194 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2198,Z5976,Z2198,Z2198⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6844 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4719,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1248 57),(R Z5260 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,Z6018,Z2258,Z2258⟩,⟨Z3318,(R Z6891 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4859 u76 76) u106 106) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1583,Z5426,Z1583,Z1583⟩,⟨(R u121 Z2535 121),Z6232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7204,Z3530,Z3530⟩⟩,⟨⟨Z623,Z5047,Z623,Z623⟩,⟨Z1820,(R Z5616 u106 106),Z1820,Z1820⟩,⟨(R (R Z2744 u54 54) u61 61),Z6480,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3760,(R (R Z7741 u28 28) u99 99),Z3760,Z3760⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5136 u20 20) u84 84),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1975 u110 110),(R Z5770 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3029 57),Z6670,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1369,(R Z5287 u109 109),Z1369,Z1369⟩,⟨(R u46 Z2302 46),Z6060,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3352,(R Z6961 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4877 u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1644 80),(R Z5469 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2602,Z6356,Z2602,Z2602⟩,⟨Z3591,Z7328,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1836,(R (R Z5664 u106 106) u109 109),Z1836,Z1836⟩,⟨Z2825,Z6520,Z2825,Z2825⟩,⟨Z3824,(R Z7779 u99 99),Z3824,Z3824⟩⟩,⟨⟨(R Z1074 u69 69),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u56 Z2049 56),(R Z5797 u107 107),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6717,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5344 u90 90) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z6124,Z2402,Z2402⟩,⟨Z3413,Z7024,Z3413,Z3413⟩⟩,⟨⟨Z459,(R (R (R Z4913 u20 20) u84 84) u109 109),Z459,Z459⟩,⟨(R Z1706 u99 99),Z5502,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2646,Z6406,Z2646,Z2646⟩,⟨Z3633,(R Z7588 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u99 99),Z5696,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6570,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,Z3861⟩,⟨⟨Z1114,(R (R Z5176 u20 20) u84 84),Z1114,Z1114⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z5855,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R u126 Z3195 126),Z6818,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4828 u76 76) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 Z1536 126),(R (R Z5381 u90 90) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,Z6172,Z2459,Z2459⟩,⟨Z3489,(R Z7128 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z4955,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1754,(R Z5552 u107 107),Z1754,Z1754⟩,⟨(R u56 Z2683 56),Z6440,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3691,(R Z7693 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u46 Z1926 46),(R Z5730 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2956 121),Z6620,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5207 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨Z3244,Z6852,Z3244,Z3244⟩,(R Z4583 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4741 u76 76) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1279 121),(R Z5270 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2262,Z6026,Z2262,Z2262⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4863 u76 76) u106 106),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1592,Z5436,Z1592,Z1592⟩,⟨(R u121 Z2544 121),Z6252,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,Z7246,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5060 u20 20) u84 84),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1824,(R Z5625 u109 109),Z1824,Z1824⟩,⟨Z2766,(R Z6494 u28 28),Z2766,Z2766⟩,⟨Z3778,(R (R Z7749 u28 28) u99 99),Z3778,Z3778⟩⟩,⟨⟨Z1032,(R (R Z5141 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z5777 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6682,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1375,Z5296,Z1375,Z1375⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6076 u99 99),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3359,Z6980,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R Z4888 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1652 80),(R Z5474 u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2611,Z6368,Z2611,Z2611⟩,⟨Z3608,(R Z7505 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1857,(R Z5670 u106 106),Z1857,Z1857⟩,⟨(R u56 Z2830 56),Z6532,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3829,(R Z7801 u99 99),Z3829,Z3829⟩⟩,⟨⟨Z1082,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1082,Z1082⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5805 u107 107),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3114,(R Z6738 u28 28),Z3114,Z3114⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4793 u76 76) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1461,(R (R Z5354 u90 90) u107 107),Z1461,Z1461⟩,⟨Z2415,(R Z6132 u28 28),Z2415,Z2415⟩,⟨Z3424,Z7083,Z3424,Z3424⟩⟩,⟨⟨Z464,(R (R Z4919 u20 20) u84 84),Z464,Z464⟩,⟨Z1724,Z5510,Z1724,Z1724⟩,⟨(R Z2662 u99 99),Z6416,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3644,(R Z7592 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5097 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5704,Z1888,Z1888⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3866⟩,⟨⟨Z1123,(R (R Z5181 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u46 Z2147 46),Z5954,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3201 126),(R Z6832 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4471⟩⟩,⟨⟨⟨Z247,(R Z4836 u76 76),Z247,Z247⟩,⟨Z1553,(R (R Z5390 u90 90) u109 109),Z1553,Z1553⟩,⟨(R u80 Z2487 80),Z6188,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3500,(R Z7133 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z548,(R Z4981 u106 106),Z548,Z548⟩,⟨Z1761,(R Z5565 u109 109),Z1761,Z1761⟩,⟨Z2700,Z6448,Z2700,Z2700⟩,⟨Z3715,Z7708,Z3715,Z3715⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5121 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u46 Z1935 46),(R (R Z5755 u106 106) u107 107),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2960 121),(R Z6632 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4035 u76 76)⟩,⟨⟨Z1182,Z5224,Z1182,Z1182⟩,⟨Z2246,Z5994,Z2246,Z2246⟩,⟨Z3259,Z6861,Z3259,Z3259⟩,(R Z4619 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4746 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5275 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6036,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3326,Z6899,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1606,(R Z5454 u106 106),Z1606,Z1606⟩,⟨Z2560,(R Z6268 u99 99),Z2560,Z2560⟩,⟨Z3564,(R Z7254 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z657,(R (R (R Z5064 u20 20) u84 84) u107 107),Z657,Z657⟩,⟨Z1828,(R Z5631 u109 109),Z1828,Z1828⟩,⟨Z2771,Z6504,Z2771,Z2771⟩,⟨Z3789,(R (R Z7753 u28 28) u99 99),Z3789,Z3789⟩⟩,⟨⟨(R Z1049 u23 23),(R (R Z5146 u20 20) u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1993 7),(R Z5784 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6694,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4772 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1390,(R (R Z5317 u90 90) u106 106),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6092,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3380,Z6988,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4904 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R Z5482 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6380,Z2620,Z2620⟩,⟨Z3613,(R Z7515 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1861,(R Z5676 u107 107),Z1861,Z1861⟩,⟨(R u87 Z2864 87),(R Z6550 u28 28),(R u87 Z2864 87),(R u87 Z2864 87)⟩,⟨Z3835,Z7813,Z3835,Z3835⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5166 u20 20) u84 84) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z5821 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3118,Z6744,Z3118,Z3118⟩,Z4315⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4804 u76 76) u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1473 u61 61),(R Z5372 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2427,(R Z6144 u99 99),Z2427,Z2427⟩,⟨Z3430,Z7091,Z3430,Z3430⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4926,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1735,Z5519,Z1735,Z1735⟩,⟨Z2666,(R Z6424 u99 99),Z2666,Z2666⟩,⟨Z3651,(R Z7596 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z864,(R (R Z5104 u20 20) u84 84),Z864,Z864⟩,⟨Z1903,(R Z5712 u106 106),Z1903,Z1903⟩,⟨(R u57 Z2947 57),Z6594,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3881⟩,⟨⟨Z1127,(R (R Z5186 u20 20) u84 84),Z1127,Z1127⟩,⟨(R Z2160 u58 58),Z5962,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3208 126),(R Z6839 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4521 u109 109)⟩⟩,⟨⟨⟨Z272,(R Z4845 u76 76),Z272,Z272⟩,⟨Z1559,(R (R Z5395 u90 90) u109 109),Z1559,Z1559⟩,⟨(R u80 Z2499 80),Z6200,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3506,Z7147,Z3506,Z3506⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5012 u106 106) u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1773,(R Z5588 u106 106),Z1773,Z1773⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6456 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3722,Z7725,Z3722,Z3722⟩⟩,⟨⟨Z917,(R (R Z5126 u20 20) u84 84),Z917,Z917⟩,⟨Z1957,(R (R Z5760 u106 106) u107 107),Z1957,Z1957⟩,⟨(R u121 Z2964 121),(R Z6644 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4083 u106 106)⟩,⟨⟨(R (R Z1203 u20 20) u23 23),Z5234,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2250,(R Z6002 u99 99),Z2250,Z2250⟩,⟨(R u126 Z3291 126),Z6874,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4645 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28376 ok28376)
