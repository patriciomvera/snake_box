import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s32263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 119852807553052) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385855918090) (lf 9150611981338590085174) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 1130496975025029142) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918813498284261508) (lf 9328361496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416622125) (lf 1008918473160097820) (lf 35737416622125) (lf 35737416622125)) (node (lf 8265082710607389065360) (lf 8265042170506912530496) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403))) (node (node (lf 14228299922) (lf 1008911878976176192) (lf 14228299922) (lf 14228299922)) (node (lf 32439015923739) (lf 1026926274868150312) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 8265123241897275113548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529086) (lf 828743704692031500) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53330676293663) (lf 1026920777309929496) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734143692867) (lf 8265123224305089069100) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 136354475212896) (lf 15504007331) (lf 15504007331)) (node (lf 3227941) (lf 828750302701420570) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 95668988559498) (lf 11543085084) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388872717) (lf 105560230330426) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261609002) (lf 1130500273828397082) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695883) (lf 112155286536203) (lf 1695883) (lf 1695883)) (node (lf 483379) (lf 1035947767908483100) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 9371927879724791709760) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 1130514568956166192) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738724379) (lf 1008926172627337306) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 1008926169741606952) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305051) (lf 1144026463994724428) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453079184) (lf 981890277923356696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377247941) (lf 954863182198292534) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 1144050653250650218) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211569) (lf 8560081973902582349860) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 105557411708956) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 1144026463994478650) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 1130512368859136032) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1319057) (lf 109955994943499) (lf 1319057) (lf 1319057)) (node (lf 65425170161687) (lf 15435874332) (lf 65425170161687) (lf 65425170161687)) (node (lf 1826967) (lf 139650862661696) (lf 1826967) (lf 1826967)) (node (lf 16712016057) (lf 1130517868430622782) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129237069845) (lf 100059182235672) (lf 51129237069845) (lf 51129237069845)) (node (lf 1144019871287591070) (lf 8043600165833586163756) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862875) (lf 9371972926716181774420) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195149) (lf 6493974571253223391252) (lf 3195149) (lf 3195149))) (node (node (lf 15235113123) (lf 116555346771992) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 9371810780636921724982) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726957799) (lf 1130512367516958732) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391803) (lf 8560226092389193351210) (lf 3391803) (lf 3391803)))) (node (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 1008911876090232860) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 15033172026) (lf 16040714439) (lf 16040714439)) (node (lf 1007699) (lf 1103496268921569316) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 112159514787898) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 94565113888808) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711852233) (lf 8486529204579442917448) (lf 16711852233) (lf 16711852233)) (node (lf 2105589) (lf 1130534361910591562) (lf 2105589) (lf 2105589))) (node (node (lf 6375596055) (lf 116553870016536) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 126458467762266) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408153) (lf 6494019607249497178132) (lf 3408153) (lf 3408153))) (node (node (lf 125355869642884) (lf 15301640216) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646791) (lf 954863183674900534) (lf 1646791) (lf 1646791)) (node (lf 9076870068535266164902) (lf 134702523645972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 1044957171689521246) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 327708) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 9371981917422762115126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108541542600) (lf 1130507970141470742) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 253969) (lf 116553869885451) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 1117004865827602460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 8265060184905422045248) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1130511270018580522) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1144019866924613639) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 954875276826345512) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956382669815962) (lf 9371927886321861476428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140203773386943) (lf 7453151215494289850380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293661) (lf 105557411708952) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 8412724198492798189612) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971941) (lf 15301689444) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260711) (lf 8560226083593100328986) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 864791188308672540) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 918844280247222330) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 1130512368456482842) (lf 7315742821) (lf 7315742821))) (node (node (lf 927837191354318986) (lf 123151744991243) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388643) (lf 1144034160575987740) (lf 12282388643) (lf 12282388643)) (node (lf 1531274456545771540) (lf 123158187999296) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 17114783975) (lf 1130534360165761072) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590831888008332066826) (lf 1144034160575987723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608588390430) (lf 1026943867054456872) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305037) (lf 8265123246295321624660) (lf 15101305037) (lf 15101305037)) (node (lf 3252619) (lf 855785093665898508) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 12885426200) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 1035927976698921014) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 666609718919331852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326257) (lf 855785095410728998) (lf 3326257) (lf 3326257)))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 119852807700508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 14227767354) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452495) (lf 1130525562998865952) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071633) (lf 981879286095626284) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 136347495776284) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005383) (lf 8412634141893413404744) (lf 14967005383) (lf 14967005383)) (node (lf 1007723) (lf 1130534361105285182) (lf 1007723) (lf 1007723))) (node (node (lf 10478164982626875817996) (lf 116553869918232) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356162593) (lf 100067101294636) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 1144030862041235540) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 7453205263087864905748) (lf 3211535) (lf 3211535))) (node (node (lf 3020234789) (lf 1026940568519524376) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 1103509461450686476) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 1044936280431722544) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 12885426204) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 15301640250) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 1130534359360454692) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 123151745236999) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 100059450884136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 126457259802696) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007261) (lf 1103509466953613406) (lf 2007261) (lf 2007261))) (node (node (lf 12819112095) (lf 327704) (lf 12819112095) (lf 12819112095)) (node (lf 5570650179) (lf 109962706092076) (lf 5570650179) (lf 5570650179)) (node (lf 15101321425) (lf 136354072559706) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 891813891221798932) (lf 3195163) (lf 3195163))) (node (node (lf 88858040197222780681601030) (lf 1144040757645852696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646789) (lf 8486484158687564480566) (lf 1646789) (lf 1646789)) (node (lf 57731273498697) (lf 1103490770289606676) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211591) (lf 8781695128555888640080) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 864785690750451740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 136351656640566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030211084331) (lf 1130525562327777302) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647215) (lf 7113736203) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 1026937269984591900) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 8043735284817523802176) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 1130525563669954602) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 1008918476045942860) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 13690830888) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869901) (lf 9150593979034708475980) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 8781316788803793485836) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 53330676293649) (lf 123151745237016) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907571876035) (lf 9371972904725949218860) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568226422340206628) (lf 139653278580836) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3195179) (lf 936849888300892192) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 981884780365135900) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 13422362682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 1130531060154433562) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 229387) (lf 5435957261) (lf 5435957261)) (node (lf 20669939732) (lf 15033171996) (lf 20669939732) (lf 20669939732)) (node (lf 14832804037) (lf 9150611986836148224064) (lf 14832804037) (lf 14832804037)) (node (lf 16577781943) (lf 138002266783818) (lf 16577781943) (lf 16577781943))) (node (node (lf 86871821664394) (lf 868363) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200686117047) (lf 1117018059967332392) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701855) (lf 9150566961834990714964) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326211) (lf 1044936278015803404) (lf 3326211) (lf 3326211))) (node (node (lf 11208532131) (lf 109958276907032) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 1144014369366425654) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616103) (lf 1130491476795719692) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473717) (lf 936849888703545382) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13422952580) (lf 3252619) (lf 13422952580) (lf 13422952580)) (node (lf 8707709976289488437388) (lf 7114014748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 1026940568519524410) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 1130496975964553252) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 100059450884103) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1144050653250650140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568218308758) (lf 116561655005256) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2056411) (lf 1130517868967493702) (lf 2056411) (lf 2056411))) (node (node (lf 2214846491) (lf 126450682527768) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 918828887084318764) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587343) (lf 8412724223781565628506) (lf 17114587343) (lf 17114587343)) (node (lf 3326223) (lf 6272631656766815633428) (lf 3326223) (lf 3326223))) (node (node (lf 6778298373) (lf 1117012562409111576) (lf 6778298373) (lf 6778298373)) (node (lf 57729796874309) (lf 8486421108292781178934) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941383) (lf 1103469879568367636) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277119) (lf 909834889216999492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 954873077803057180) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 15435874362) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007267) (lf 138001058676774) (lf 2007267) (lf 2007267))) (node (node (lf 5704425491) (lf 475143) (lf 5704425491) (lf 5704425491)) (node (lf 12886417590) (lf 12214255656) (lf 12886417590) (lf 12886417590)) (node (lf 50033349713947) (lf 139651399532616) (lf 50033349713947) (lf 50033349713947)) (node (lf 1810621) (lf 1130534363923857512) (lf 1810621) (lf 1810621))) (node (node (lf 14966579355) (lf 981879282806915096) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 112161729380396) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 125359358771296) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 1071957876316946452) (lf 3375389) (lf 3375389))) (node (node (lf 127005875298467) (lf 16643981336) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638077641) (lf 8412724203990356328502) (lf 15638077641) (lf 15638077641)) (node (lf 57731273269289) (lf 1130525562193559572) (lf 57731273269289) (lf 57731273269289)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 1008900880973791260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551710789) (lf 954868679756480570) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076801067) (lf 1130491477735243802) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433745) (lf 3892543495) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 1117009263874179100) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794259) (lf 9371900858127027437632) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 134702523875376) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527685140) (lf 14227767307) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956079) (lf 1026937269984591912) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321693) (lf 126457528238156) (lf 6510321693) (lf 6510321693)) (node (lf 17249067201) (lf 7674566187574735667212) (lf 17249067201) (lf 17249067201))) (node (node (lf 123708011454609) (lf 475160) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 136350985551916) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425509) (lf 136354877866086) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326251) (lf 8560226086891635212320) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 100062672109596) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 1035940071326974010) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 1130496975696117792) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187981) (lf 94560953106439) (lf 1187981) (lf 1187981)) (node (lf 34638307680295) (lf 15301640220) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 12885770304) (lf 1728711) (lf 1728711)) (node (lf 206716307161192) (lf 138004682702958) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236565) (lf 16644137080) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833759) (lf 1144040757645852712) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658228184424664121374) (lf 123159530176596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 7674539170375017906196) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 981901273039798296) (lf 11476983971) (lf 11476983971)) (node (lf 12027736542807803314182) (lf 8412580088802280210486) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798886) (lf 1130496974353940492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 8781587019075087368230) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13422952580) (lf 3449251) (lf 13422952580) (lf 13422952580)) (node (lf 4228259887) (lf 900825483422728220) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1117012562409111610) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 1103489671851704356) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 1026920779927552054) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 954857684640038952) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843401) (lf 8412724213885960978504) (lf 1843401) (lf 1843401)) (node (lf 2105595) (lf 1130534361642156102) (lf 2105595) (lf 2105595))) (node (node (lf 2080595991) (lf 139646432673816) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 11543199788) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690051105) (lf 9371954915616207143002) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227927) (lf 7674584206371291693076) (lf 3227927) (lf 3227927))) (node (node (lf 94569074278532) (lf 15033171992) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 9371864823832450269238) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 1130493676355878932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408193) (lf 1071965575314260038) (lf 3408193) (lf 3408193)))) (node (node (node (lf 81000834017453136398098442) (lf 3441023) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 1117002666804314140) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 139646433312826) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 1130514568285077542) (lf 2023651) (lf 2023651))) (node (node (lf 5704491029) (lf 954868679756480523) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261814) (lf 7114014760) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584816600607743361050) (lf 954875278302806092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 69826975227967) (lf 6051198665889813790732) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8191210140627843104918) (lf 100059450884120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 8412670155297269645356) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 126458870415456) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 7674755343157132083220) (lf 3522845) (lf 3522845))) (node (node (lf 126456052375714) (lf 100059182333980) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979639883) (lf 9371954895824997842998) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500509225) (lf 1130488178931875862) (lf 66527500509225) (lf 66527500509225)) (lf 3342667))))) (node (node (node (node (node (lf 286727) (lf 3293521) (lf 286727) (lf 286727)) (node (lf 57727649128487) (lf 123151745089564) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 9371972910223507357750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608659657) (lf 1130500273559961622) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046280383705464964) (lf 3892510731) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 1026932871938015260) (lf 35737416605737) (lf 35737416605737)) (node (lf 941365585509941392) (lf 8412616123096857378880) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056371) (lf 1130500274902138922) (lf 2056371) (lf 2056371))) (node (node (lf 116558232961156) (lf 12885426187) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 12885426216) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675162) (lf 8412697194487219961932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902398014) (lf 7010429357724455305228) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888220177) (lf 100062672109592) (lf 18143888220177) (lf 18143888220177)) (node (lf 46734412161093) (lf 981879283881033772) (lf 46734412161093) (lf 46734412161093)) (node (lf 1035953273856082082) (lf 139653010145376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162407) (lf 7674566195271317061658) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1116987273641295900) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 12885426234) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288167125515646877738) (lf 138001058578458) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433759) (lf 116553869918215) (lf 1433759) (lf 1433759)) (node (lf 417827) (lf 119853881704476) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 8412724209487914467392) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 1130517867491098672) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 119856096428122) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672815) (lf 119853881704488) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853205) (lf 136353133035596) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 8560054939110678544396) (lf 3195139) (lf 3195139))) (node (node (lf 123158188531856) (lf 1008911876090232856) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111747289221) (lf 981884780365168694) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 139654620758136) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244337) (lf 1044936279626416164) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 109955995090972) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 981901273039798330) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 1130514567882424352) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1450129) (lf 327687) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578662) (lf 1117019159478976540) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023623) (lf 9372062987713613070400) (lf 2023623) (lf 2023623)) (node (lf 9445854497302812360888) (lf 1130525565012131902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143888187405) (lf 3892543512) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588483047582) (lf 8264961094718503436332) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114603743) (lf 126458065109076) (lf 17114603743) (lf 17114603743)) (node (lf 3244301) (lf 828750302298767380) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 14227767320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794375) (lf 8043681236124437119030) (lf 15503794375) (lf 15503794375)) (node (lf 131407277777095) (lf 1130514566540247052) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 882806693846089776) (lf 3440955) (lf 3440955)))) (node (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 1026926274868150300) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1117015860944044090) (lf 16040845519) (lf 16040845519)) (node (lf 1007667) (lf 1130517866685792292) (lf 1007667) (lf 1007667))) (node (node (lf 12013723795) (lf 116553870163979) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 11543085096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950537) (lf 125357748158536) (lf 16711950537) (lf 16711950537)) (node (lf 2105581) (lf 1130525566220091472) (lf 2105581) (lf 2105581))) (node (node (lf 6375858207) (lf 119852807553048) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 8412580083304722071596) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 9371981937213971415130) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490073) (lf 828759098391920660) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 1117018059967332376) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 116560447045686) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 101165002874900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 1071984267011932264) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 136347495235612) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 12214681654) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355080093896) (lf 1130512368188047382) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647185) (lf 119852807421963) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1144026463994478620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 8412634137495366893632) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1130512369530224682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84022336846697872777953286) (lf 1144019866924613643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 981896874993221672) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 8412724216084984234060) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 7674512144379207122956) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 35736342700049) (lf 109955995090968) (lf 35736342700049) (lf 35736342700049)) (node (lf 97926090784102505085681668) (lf 123156845821996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 1117018059967381604) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 900819985864507420) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 981894675969933370) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 1130514567479771162) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187857) (lf 125351036682251) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1026943867054456860) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 9150593972437638709312) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089207) (lf 134702926594110) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897477251082) (lf 15033171979) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251522628260181950494) (lf 15033172008) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832804045) (lf 8412697198885266473044) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 882806691430170636) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 1116998268757737496) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 100062672142390) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 1130484879725854732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375413) (lf 882806693175001126) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 123151745237020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 1117009263874179130) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 1103509462792863776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202705) (lf 94567328989228) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 139646433312796) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005335) (lf 112163608428616) (lf 14967005335) (lf 14967005335)) (node (lf 1007707) (lf 1130514570298343492) (lf 1007707) (lf 1007707))) (node (node (lf 10478164980977407000588) (lf 119852807454744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 9150404810258172526636) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587355) (lf 136353669906516) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 7674566191972782178324) (lf 3244303) (lf 3244303))) (node (node (lf 55528357437477) (lf 1035947767908483096) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 8043699250522946633782) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 1044912087619141644) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162431) (lf 1071957878195994672) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1663115) (lf 3441021) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1116998268757737500) (lf 11879702695) (lf 11879702695)) (node (lf 53331750363153) (lf 1117018059967332410) (lf 53331750363153) (lf 53331750363153)) (node (lf 13651140118577370775602) (lf 1130496976098770982) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7748434236364146507923) (lf 125351036928007) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 918834384642424872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 9371981927318366765128) (lf 51133398212635) (lf 51133398212635)) (node (lf 2007229) (lf 1130534363252768862) (lf 2007229) (lf 2007229))) (node (node (lf 14966595743) (lf 94561892663320) (lf 14966595743) (lf 14966595743)) (node (lf 6644392003) (lf 7822338316140471222316) (lf 6644392003) (lf 6644392003)) (node (lf 15101321377) (lf 139652607492186) (lf 15101321377) (lf 15101321377)) (node (lf 3244315) (lf 936849887495585812) (lf 3244315) (lf 3244315))) (node (node (lf 88859811084653856798556166) (lf 868376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 981884781439172662) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 1130514567077117972) (lf 57731273498665) (lf 57731273498665)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 918828887084204060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 139650191573046) (lf 1679437) (lf 1679437)) (node (lf 59930565173291) (lf 1103509462121775126) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 81605370723245044590002182) (lf 9329000472) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 1035944469373550620) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 8265096213702441074752) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1103509463463952426) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 13690830859) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 1117004865827602472) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869853) (lf 9371954907919625748556) (lf 6241869853) (lf 6241869853)) (node (lf 9408965512754617893054) (lf 828747003226963980) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87046200935750735069642768) (lf 125351036928024) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 126455380754476) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134550210374361710628) (lf 9372063007504822370404) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244331) (lf 1044936279357980704) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 1008906378532012060) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 981896874993221690) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 1130534358689366042) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 1138716) (lf 3288604689) (lf 3288604689)) (node (lf 169328146415636) (lf 1117015860944044060) (lf 169328146415636) (lf 169328146415636)) (node (lf 14295802005) (lf 9371972915721065496640) (lf 14295802005) (lf 14295802005)) (node (lf 2023607) (lf 138003608961118) (lf 2023607) (lf 2023607))) (node (node (lf 119857371897994) (lf 1138794) (lf 119857371897994) (lf 119857371897994)) (node (lf 140200686117039) (lf 1144039658134208552) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364451407) (lf 9371927890719907987540) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 7674737324360576057356) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 13422362648) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1103472078054785036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506485) (lf 999900283486847014) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13422952580) (lf 3375481) (lf 13422952580) (lf 13422952580)) (node (lf 1433647) (lf 475164) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1035947767908483130) (lf 14027448519) (lf 14027448519)) (node (lf 139654017433774) (lf 1130500274499485732) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1812127763) (lf 100064886734902) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 819749693805658152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843413) (lf 8265123239698251857992) (lf 1843413) (lf 1843413)) (node (lf 1007725) (lf 1130525565549002822) (lf 1007725) (lf 1007725))) (node (node (lf 2214846487) (lf 7113768984) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 981879282807029804) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587295) (lf 1008926170412744794) (lf 17114587295) (lf 17114587295)) (node (lf 3227925) (lf 6493992585651732906004) (lf 3227925) (lf 3227925))) (node (node (lf 88255274378863047984037892) (lf 1144034160575987736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477237857751474244) (lf 918834386655871030) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 135805726941351) (lf 720657312494387220) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309887) (lf 936856486981271620) (lf 3309887) (lf 3309887)))) (node (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 981894675969933340) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 1144040757645852730) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007251) (lf 1130507971215212582) (lf 2007251) (lf 2007251))) (node (node (lf 1946361877) (lf 475147) (lf 1946361877) (lf 1946361877)) (node (lf 136352328261814) (lf 1144014369366392872) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 8043735291414593568844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445858999802391134396) (lf 5534689831825006821388) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12819095703) (lf 1008900880973791256) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 9150503889449974857772) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 9150612004428334268512) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 7453367392674450538516) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 17046683672) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908937) (lf 1008906379203444790) (lf 1908937) (lf 1908937)) (node (lf 66527500738633) (lf 1103509461987557396) (lf 66527500738633) (lf 66527500738633)) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 1026915279751708700) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 981890277923356730) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 1130493676758532122) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 3892543499) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 1144030862041055260) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728707) (lf 8265123235300205346880) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 138001058758704) (lf 8523800679) (lf 8523800679))) (node (node (lf 153933775577108) (lf 14228217940) (lf 153933775577108) (lf 153933775577108)) (node (lf 69823350956063) (lf 116555346772008) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 9371981929517390020684) (lf 6241820749) (lf 6241820749)) (node (lf 17249018049) (lf 8781370831999322030092) (lf 17249018049) (lf 17249018049))) (node (node (lf 105563922088080) (lf 136347495383064) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 139649520484396) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 139653412798566) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440941) (lf 828753601907441700) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1613957) (lf 3342697) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 12214255644) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 112157300195386) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1130500274231050272) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 94560953106443) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680279) (lf 1117018059967332380) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728663) (lf 1116998268758081600) (lf 1728663) (lf 1728663)) (node (lf 25233924214) (lf 1130511271360757822) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236557) (lf 17046683659) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 868392) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913288357932668928030) (lf 9150593983432754987092) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3547567) (lf 8781343814799604269076) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1008922871206674456) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 864791191127326774) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777123) (lf 1130500272888872972) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424567) (lf 828759099868315690) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 918839882200645660) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1144034160575987770) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 1130511269615927332) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 100064887128118) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 981879282806915112) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040033) (lf 1008916274808094792) (lf 2040033) (lf 2040033)) (node (lf 2056429) (lf 1130517869235929162) (lf 2056429) (lf 2056429))) (node (node (lf 4228112411) (lf 94560953106456) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 1116987273641410604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332689952801) (lf 1026940568922259546) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 8560027921910960783380) (lf 3277079) (lf 3277079))) (node (node (lf 125355869642914) (lf 1117015860944044056) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399367) (lf 8043735279319965663286) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 1130494775867523092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440961) (lf 936859785516154954) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1144024264971190300) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 16643981370) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 1130517866820010022) (lf 2023635) (lf 2023635))) (node (node (lf 5704425477) (lf 981890277923356683) (lf 5704425477) (lf 5704425477)) (node (lf 16644571321) (lf 475176) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825607806998102042) (lf 116561923440716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 69826975096895) (lf 6124985642184786214924) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1318945) (lf 864791188308672536) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 954857686116761644) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 9371981940512506298464) (lf 15369789635) (lf 15369789635)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785))) (node (node (lf 126456052433063) (lf 105557411561500) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979607107) (lf 8486529194683838267446) (lf 58829979607107) (lf 58829979607107)) (node (lf 13282196222757368004680) (lf 1130491477466808342) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178833))))) (node (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 125351036780572) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 1035927976967716918) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915977) (lf 134702523662358) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891648401546) (lf 105557411430407) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055115281) (lf 112157300195356) (lf 26941055115281) (lf 26941055115281)) (node (lf 1008921229322158224) (lf 109964048269376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859795) (lf 138001058709546) (lf 1859795) (lf 1859795))) (node (node (lf 116558232961156) (lf 12886040640) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909018) (lf 1116998268757737512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029609626) (lf 981896876067078220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544365527102) (lf 7231790286609372577804) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 35736342732825) (lf 12214255640) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505183301) (lf 119858310889516) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 9372063005305799114848) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 828753601236353050) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 1144008871808172060) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 1116998268757737530) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176132714901618730) (lf 1130507970409906202) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695903) (lf 116553869918219) (lf 1695903) (lf 1695903)) (node (lf 417811) (lf 14630469660) (lf 417811) (lf 417811)) (node (lf 51132995624981) (lf 8486511185782886891584) (lf 51132995624981) (lf 51132995624981)) (node (lf 2040055) (lf 1130525564072607792) (lf 2040055) (lf 2040055))) (node (node (lf 50031738707987) (lf 14630469643) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216672799) (lf 14630469672) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832853197) (lf 139651667968076) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 828759097855049740) (lf 3219847) (lf 3219847))) (node (node (lf 1335331) (lf 1026926274868150296) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1008906378532044854) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 134705744666728) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260721) (lf 828755801064947750) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 112155286781980) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1008922871206674490) (lf 5302214727) (lf 5302214727)) (node (lf 13503516619794991923246) (lf 936836691678330912) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1712273) (lf 327691) (lf 1712273) (lf 1712273)) (node (lf 11437512784544503578646) (lf 1144040757645852700) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630359) (lf 7822338331533634011208) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 1103509464806129726) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521685) (lf 105557411463192) (lf 51129505521685) (lf 51129505521685)) (node (lf 1144019320927797406) (lf 8412535047308448284716) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862863) (lf 9371981933915436531796) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326221) (lf 7010483405318030360596) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 1117009263874179096) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 8265042165009354391606) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777063) (lf 1130517865075179532) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473723) (lf 891813893100847152) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155211) (lf 3375485) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1035933474257109020) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1144037459110920250) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1103509463061299236) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 119852807700491) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1116987273641295912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354475966664) (lf 9150611991234194735176) (lf 136354475966664) (lf 136354475966664)) (node (lf 2105533) (lf 1103509466014089296) (lf 2105533) (lf 2105533))) (node (node (lf 10805829787) (lf 123151745089560) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 105564659515436) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401323032608) (lf 14630600794) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522841) (lf 855785094202769428) (lf 3522841) (lf 3522841))) (node (node (lf 56628540153895) (lf 1144039658134208536) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 9371900852629469298742) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 138001058529300) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 8781587036667273412678) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 819749693805658140) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982156300426) (lf 1116992771199942710) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355080077512) (lf 1130514567211335702) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 385035) (lf 123151744958475) (lf 385035) (lf 385035)) (node (lf 11215908654132681310224) (lf 981901273039798300) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5704933443) (lf 112163071557696) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 1130514568553513002) (lf 2040053) (lf 2040053))) (node (node (lf 10256524826167014998022) (lf 13422911560) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12886450348) (lf 1008918473160097832) (lf 12886450348) (lf 12886450348)) (node (lf 6510321755) (lf 1008918473831350348) (lf 6510321755) (lf 6510321755)) (node (lf 9445881521099734106302) (lf 8191020978444014092300) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53328528744465) (lf 116553870163992) (lf 53328528744465) (lf 53328528744465)) (node (lf 97926681079912863791333380) (lf 125355869110316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 1144039658134257764) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326247) (lf 855785095008075808) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 918834384642424860) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1008916274136809530) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742765) (lf 1130517866014703642) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731789) (lf 7113768967) (lf 2214731789) (lf 2214731789)) (node (lf 100067571941522) (lf 1035951066443415580) (lf 100067571941522) (lf 100067571941522)) (node (lf 12544200348022960848916) (lf 9371954901322555981888) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783927) (lf 104465953677374) (lf 17114783927) (lf 17114783927))) (node (node (lf 85232590957989897410068490) (lf 1144037459110920203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372719) (lf 1035953265466703912) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 981901274113589332) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 909828289194442764) (lf 3285391) (lf 3285391))) (node (node (lf 3422904355) (lf 1144019866924613656) (lf 3422904355) (lf 3422904355)) (node (lf 8412634141899923931268) (lf 12214288438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1130485979237498892) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 891813892429758502) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 125351036928028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 1144030862041055290) (lf 7449731143) (lf 7449731143)) (node (lf 139654017630414) (lf 1130534359092019232) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1204243) (lf 11543085067) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 16643981340) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 9371864833728054919240) (lf 14161600663) (lf 14161600663)) (node (lf 1007675) (lf 1103509465208782916) (lf 1007675) (lf 1007675))) (node (node (lf 10478164982626875768844) (lf 123151744991256) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926223028256) (lf 864785690750566444) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070879) (lf 139652204838996) (lf 14967070879) (lf 14967070879)) (node (lf 3260687) (lf 8560009907512451268628) (lf 3260687) (lf 3260687))) (node (node (lf 6778331173) (lf 119853881704472) (lf 6778331173) (lf 6778331173)) (node (lf 57729259987013) (lf 8265060179407863906358) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 1130534357749841932) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211583) (lf 999903583229689918) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1144019866924613660) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 1144039658134208570) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 1130500274633703462) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 7114014727) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 954863182198259752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 13422641224) (lf 52232909905947) (lf 52232909905947)) (node (lf 1941725) (lf 1103512766159634536) (lf 1941725) (lf 1941725))) (node (node (lf 10671579287) (lf 864785690750451736) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 8043699245025388494892) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 9372063002007264231514) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277083) (lf 999900282278887444) (lf 3277083) (lf 3277083))) (node (node (lf 88859811120685952419553286) (lf 136347495776280) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 119858981978166) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 1103496267847827476) (lf 66527500755017) (lf 66527500755017)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 954857684640038940) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 9372062982216054931510) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564976683) (lf 1130531059885998102) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1187979) (lf 196619) (lf 1187979) (lf 1187979)) (node (lf 105564995961004) (lf 116555346771996) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916739) (lf 116561118134336) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1130531061228175402) (lf 8523817079) (lf 8523817079))) (node (node (lf 100066162565266) (lf 13691347020) (lf 100066162565266) (lf 100066162565266)) (node (lf 69823350956091) (lf 981901273039798312) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 125358016593996) (lf 6510321749) (lf 6510321749)) (node (lf 17249067257) (lf 7674539165976971395084) (lf 17249067257) (lf 17249067257))) (node (node (lf 87046201075363972919820304) (lf 126450682773528) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311491) (lf 11543593004) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134568224772871192612) (lf 15435907174) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260715) (lf 8560172043696106668064) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1155205) (lf 3539301) (lf 1155205) (lf 1155205)) (node (lf 11068262641749675245580) (lf 1026920777309929500) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 1008918473160097850) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1130493677161185312) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 139646432673799) (lf 5436088337) (lf 5436088337)) (node (lf 20669825044) (lf 1144037459110920220) (lf 20669825044) (lf 20669825044)) (node (lf 9003002017000365523092) (lf 126456722931776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 134705745166440) (lf 2039929) (lf 2039929))) (node (node (lf 119857170497674) (lf 139647305891946) (lf 119857170497674) (lf 119857170497674)) (node (lf 140200686117023) (lf 126450951569448) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451359) (lf 8412724220483030745172) (lf 69825364451359) (lf 69825364451359)) (node (lf 3416479) (lf 8560226075896518934540) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 1026932871938015256) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 8043645207327418089526) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808136231) (lf 1130493675819008012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522869) (lf 1044936279760633894) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1638532) (lf 3408249) (lf 1638532) (lf 1638532)) (node (lf 3288719403) (lf 136347495383068) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 119853881704506) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712428351662) (lf 134702523777060) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3422773267) (lf 918834388870463542) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669479) (lf 94561892663336) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745097) (lf 119860189937736) (lf 1745097) (lf 1745097)) (node (lf 893021) (lf 1103509465343000646) (lf 893021) (lf 893021))) (node (node (lf 4228128799) (lf 229400) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 1008900880973905964) (lf 141300197744825) (lf 141300197744825)) (node (lf 9371954918371161129118) (lf 123159932829786) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162391) (lf 828752501322055700) (lf 3162391) (lf 3162391))) (node (node (lf 125905692565667) (lf 1026943867054456856) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 112162400469046) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 1130491477332590612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 1044942878038360132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 1008916274136809500) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 868410) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007219) (lf 1130511269750145062) (lf 2007219) (lf 2007219))) (node (node (lf 46731190542357) (lf 1138746) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261814) (lf 119852807700520) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 8265096220299510841420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 5682263784414951669772) (lf 2089087) (lf 2089087))) (node (node (lf 14966579351) (lf 1026915279751708696) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 9371864818334892130348) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 9371972933313251541088) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 7674728321559367811092) (lf 3440925) (lf 3440925))) (node (node (lf 100067236438178) (lf 1144050653250650136) (lf 100067236438178) (lf 100067236438178)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 1130531059751780372) (lf 66527500738601) (lf 66527500738601)) (lf 3195211)))) (node (node (node (node (lf 1335435) (lf 3244383) (lf 1335435) (lf 1335435)) (node (lf 95669055742090) (lf 1035922479140667420) (lf 95669055742090) (lf 95669055742090)) (node (lf 59928551710733) (lf 1008911876090232890) (lf 59928551710733) (lf 59928551710733)) (node (lf 58830516477995) (lf 1130494776270176282) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302667) (lf 105557411463175) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1008926169741606940) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 119859653066816) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 1130507971886301232) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 1144030862041055243) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 14227767336) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820701) (lf 13691076684) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 8560027917512914272268) (lf 17248821441) (lf 17248821441))) (node (node (lf 123156108132496) (lf 139646432919576) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111478853765) (lf 864791188308705334) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307766132933) (lf 16643981418) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 8560054952304818077732) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1116992771199516700) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 13690830906) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 138001058627616) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 94567328481320) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1144039658134208540) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827015) (lf 1144019866924957760) (lf 1827015) (lf 1827015)) (node (lf 25233924200) (lf 1130512370872401982) (lf 25233924200) (lf 25233924200))) (node (node (lf 51129505521691) (lf 2684583960) (lf 51129505521691) (lf 51129505521691)) (node (lf 1144019871287656622) (lf 16643981352) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12913288357382577569822) (lf 9371954912317672259668) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3383707) (lf 6051252713483388846100) (lf 3383707) (lf 3383707))) (node (node (lf 15235080355) (lf 1026937269984591896) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 105565330604086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608643271) (lf 138001058463756) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522871) (lf 8560081977201117233194) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 954868679756480540) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1026943867054456890) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 1130512369127571492) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 12214951990) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 1008900880973791272) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040009) (lf 123158724870216) (lf 2040009) (lf 2040009)) (node (lf 2056413) (lf 1130525565817438282) (lf 2056413) (lf 2056413))) (node (node (lf 6375596059) (lf 3892641816) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 1144008871808286764) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457348688) (lf 9150612001129799385178) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293463) (lf 828753600833699860) (lf 3293463) (lf 3293463))) (node (node (lf 125355399856260) (lf 1144037459110920216) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 8265096208204882935862) (lf 14027399367) (lf 14027399367)) (node (lf 8781695141208057757862) (lf 1130496974890811412) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506497) (lf 1044946176573243466) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552835717) (lf 1879244807) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 954875276826345500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 17046683706) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 1130525563401519142) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 1008911876090232839) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115739) (lf 136347495383080) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 9150539935839179931724) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826438225983) (lf 6272559594774731063308) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18144022470681) (lf 954863182198259736) (lf 18144022470681) (lf 18144022470681)) (node (lf 8338874188302428700867) (lf 116559775957036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 15033253984) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 855785094336987158) (lf 3211553) (lf 3211553))) (node (node (lf 1035927981531652258) (lf 112155286634524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 1026920777712959542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282128667113555558440) (lf 1130493676490096662) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211601))))) (node (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 1333122667527872550) (lf 7113867292) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 120410282221763) (lf 126456051843126) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093924) (lf 138001058545686) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 918828891447050372) (lf 105557411430411) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91880723694654925561987088) (lf 13690830876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229187940496) (lf 7822338327135587500096) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859763) (lf 1130507971483648042) (lf 1859763) (lf 1859763))) (node (node (lf 14228299908) (lf 1116998268757737479) (lf 14228299908) (lf 14228299908)) (node (lf 11585104751532957843482) (lf 13422362664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224362949183415074970) (lf 119860458373196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204310388927) (lf 7305577262904345001996) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 53328528777241) (lf 1144014369366392856) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 9150566939844758159404) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930430971973) (lf 126459138850916) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227943) (lf 1044936278955327514) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950750852) (lf 3440993) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055131661) (lf 100059450884124) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1144019866924613690) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1130511268944838682) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 119852807454731) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 1117012562409111580) (lf 3959873587) (lf 3959873587)) (node (lf 1531274456545771588) (lf 1008911876761583680) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16712130743) (lf 1103509463866605616) (lf 16712130743) (lf 16712130743))) (node (node (lf 85231410240267290920763402) (lf 14630871130) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 1144034160575987752) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 9372062994310682837068) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 8560081960708442816524) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 105560230330392) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1026920777309962294) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 1103463281961631756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 116553870163996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 116555346772026) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538181550126) (lf 1130517866417356832) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 94561892663303) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 868380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023575) (lf 8265060189303468556360) (lf 2023575) (lf 2023575)) (node (lf 1040507) (lf 1130531062570352702) (lf 1040507) (lf 1040507))) (node (node (lf 10478164982626875818004) (lf 109955994845208) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581121) (lf 819749697295401004) (lf 1581121) (lf 1581121)) (node (lf 140202833862815) (lf 14227947604) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162383) (lf 7305631310497920057364) (lf 3162383) (lf 3162383))) (node (node (lf 2751766563) (lf 1144030862041055256) (lf 2751766563) (lf 2751766563)) (node (lf 1035941177416278210) (lf 109963377180726) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 135805324288199) (lf 1130525561656688652) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506491) (lf 936849889374634032) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1269899) (lf 3391869) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 105560230330396) (lf 7449600047) (lf 7449600047)) (node (lf 44535523156041) (lf 125351439925306) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 1044925281758674980) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 119856096297018) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1144008871808172072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 9371972920119112007752) (lf 1794139) (lf 1794139)) (node (lf 2007277) (lf 1130534362313244752) (lf 2007277) (lf 2007277))) (node (node (lf 10805829783) (lf 125351036780568) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 9150449846254446313516) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 1144034160576118874) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162395) (lf 882806691967041556) (lf 3162395) (lf 3162395))) (node (node (lf 56628540203047) (lf 15435874328) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 8265123229802647207990) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 1130507970007253012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 8560226109981379395658) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 94561892663324) (lf 58827831861283) (lf 58827831861283)) (node (lf 981896882577490058) (lf 1144014369366818870) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030211084363) (lf 1130517865746268182) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647199) (lf 7113736199) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 1008922871206674460) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 9150503900445091135552) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 1130517867088445482) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856606773254) (lf 981896878281670732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1026932871938015272) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 123158993305676) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 8559955859918876213260) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293657) (lf 119852807700504) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853827) (lf 9150611975841031946284) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134568226422340206660) (lf 136354743648356) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3457321) (lf 882806692772347936) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 954863182198259740) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 1026930672914726970) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 1130525562596212762) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 229383) (lf 3288473613) (lf 3288473613)) (node (lf 20669939748) (lf 123152416636956) (lf 20669939748) (lf 20669939748)) (node (lf 1531274456545656852) (lf 125357211287616) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2023655) (lf 138001461477438) (lf 2023655) (lf 2023655))) (node (node (lf 120407194820755) (lf 15301959780) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372703) (lf 15301640232) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701915) (lf 119860995244116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 936849886958714892) (lf 3318163) (lf 3318163))) (node (node (lf 6644129827) (lf 981894675969933336) (lf 6644129827) (lf 6644129827)) (node (lf 8412670170696942895236) (lf 1116992771199549494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616135) (lf 1130488178260787212) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424565) (lf 909828290939273254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1179780) (lf 3391859) (lf 1179780) (lf 1179780)) (node (lf 8707709974640019669132) (lf 126450682773532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 1008926169741606970) (lf 7449862223) (lf 7449862223)) (node (lf 139654017630382) (lf 1130494776941264932) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1543675923) (lf 11543863340) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 17046683676) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966907031) (lf 8265096218100487585864) (lf 14966907031) (lf 14966907031)) (node (lf 2089211) (lf 1130514570432561222) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 125351036682264) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 900814488306401324) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612367) (lf 9372062998708729348180) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 8781370836397368541204) (lf 3293455) (lf 3293455))) (node (node (lf 6778363941) (lf 14630469656) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874311) (lf 8412634131997808754742) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 1130488178797658132) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244351) (lf 1044939579503476798) (lf 3244351) (lf 3244351)))) (node (node (node (lf 24740152582149) (lf 3506557) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040468655) (lf 918844280247222300) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 126450951569466) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056437) (lf 134702523793446) (lf 2056437) (lf 2056437))) (node (node (lf 1946329107) (lf 9329000506) (lf 1946329107) (lf 1946329107)) (node (lf 136902151184567) (lf 1026920777309929512) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 136352864600136) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941693) (lf 1071984262918291560) (lf 1941693) (lf 1941693))) (node (node (lf 12819095707) (lf 954857684640038936) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 8265060173910305767468) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397716005126304) (lf 1026943867457142880) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293467) (lf 1044936278552674324) (lf 3293467) (lf 3293467))) (node (node (lf 88859811120685952352403462) (lf 139646433312792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712329) (lf 9371927874227233570870) (lf 1712329) (lf 1712329)) (node (lf 66527500754985) (lf 1103503964429336596) (lf 66527500754985) (lf 66527500754985)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 981879282806915100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 918839882200645690) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076801099) (lf 1130534358420930582) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302673) (lf 2684583947) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 14227767324) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130534359763107882) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768341) (lf 981901273039798283) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 1008922871206674472) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 9371972922318135263308) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 828750301761896460) (lf 17249067233) (lf 17249067233))) (node (node (lf 123708011454623) (lf 7114014744) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 1144008871808679980) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425541) (lf 1144040757645885542) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309867) (lf 8781532972581023940640) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1220741) (lf 3457383) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292772) (lf 1035927976698888220) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 1026932871938015290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1130494776672829472) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 139646432673803) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 125351439925276) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 9371981922920320254016) (lf 1827027) (lf 1827027)) (node (lf 206716307161192) (lf 138004280049768) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981871590588432522) (lf 16643981323) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833775) (lf 15435874344) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913153249393756454942) (lf 8486511196778003169364) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3449251) (lf 828744804740546580) (lf 3449251) (lf 3449251))) (node (node (lf 15235063971) (lf 13690830872) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8265006136212335362102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 1130494775330652172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1638544) (lf 3424633) (lf 1638544) (lf 1638544)) (node (lf 3288719399) (lf 139646432919580) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 14630469690) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 1130507971080994852) (lf 1007735) (lf 1007735))) (node (node (lf 5570256915) (lf 981884783653765174) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841255) (lf 864785690750451752) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040021) (lf 9371927884122838220872) (lf 2040021) (lf 2040021)) (node (lf 208915397443676) (lf 1130531063107223622) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 6375612447) (lf 136347495137304) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 94565114003500) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 9150593986731289870426) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 7231862348601457147924) (lf 3211543) (lf 3211543))) (node (node (lf 125905692565637) (lf 123152416636952) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 9150503894947532996662) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805189808295) (lf 1103472078591655956) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375425) (lf 1044943977549987910) (lf 3375425) (lf 3375425)))) (node (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 13422362652) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 136347495776314) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 1130512369261789222) (lf 2056439) (lf 2056439))) (node (node (lf 5704458261) (lf 136347495383047) (lf 5704458261) (lf 5704458261)) (node (lf 16644513974) (lf 125351036928040) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357895706) (lf 8412670172889455689804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69826975227999) (lf 5903624713299868942348) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14966841503) (lf 11543085080) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8043735273822407524396) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1035951066711900256) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 8560181044298291658772) (lf 3490077) (lf 3490077))) (node (node (lf 126455515504802) (lf 94560953106460) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979623499) (lf 9150593966940080570422) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731139051561) (lf 1130534358286712852) (lf 57731139051561) (lf 57731139051561)) (lf 3293515)))) (node (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 94565113888796) (lf 94569476931722) (lf 94569476931722)) (node (lf 59928820162629) (lf 1026926274868150330) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261609034) (lf 1130496975293464602) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433739) (lf 105557411463179) (lf 1433739) (lf 1433739)) (node (lf 450611) (lf 1026940568519524380) (lf 450611) (lf 450611)) (node (lf 14698569923) (lf 9150566950839874437184) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1130512369932877872) (lf 7986798647) (lf 7986798647))) (node (node (lf 50029859676187) (lf 1008926169741606923) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216705591) (lf 1144030862041055272) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241755165) (lf 1117004865827848268) (lf 6241755165) (lf 6241755165)) (node (lf 1157564758855778496) (lf 828753600296828940) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 123158188531870) (lf 954868679756480536) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907571875973) (lf 918834384642457654) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474179749) (lf 17046683754) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178801) (lf 828759099465662500) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1144014369366392860) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1117004865827602490) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 1130507970812559392) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14026940557) (lf 3892641799) (lf 14026940557) (lf 14026940557)) (node (lf 65425170161703) (lf 126450951569436) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023647) (lf 136352327729216) (lf 2023647) (lf 2023647)) (node (lf 17249018041) (lf 1130514569895690302) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944730714125) (lf 94560953008152) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287656606) (lf 17046683688) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101321435) (lf 125358553464916) (lf 15101321435) (lf 15101321435)) (node (lf 3178765) (lf 6125039689778361270292) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 1035944469373550616) (lf 12013887651) (lf 12013887651)) (node (lf 13490512067) (lf 9150449851752004452406) (lf 13490512067) (lf 13490512067)) (node (lf 128108608643239) (lf 1130507969470382092) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359035) (lf 1044936280029069354) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 981890277923356700) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 123152416636986) (lf 14966972615) (lf 14966972615)) (node (lf 1007715) (lf 1130514568150859812) (lf 1007715) (lf 1007715))) (node (node (lf 14161191059) (lf 105557411708939) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 1035922479140667432) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950549) (lf 9371954905720602493000) (lf 16711950549) (lf 16711950549)) (node (lf 2056381) (lf 1130531063375659082) (lf 2056381) (lf 2056381))) (node (node (lf 4228112407) (lf 105557411561496) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 7822284272944942678060) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457348640) (lf 1035947768177016922) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326231) (lf 8560036929110215540756) (lf 3326231) (lf 3326231))) (node (node (lf 1026915284114751620) (lf 125351439925272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012103) (lf 8412670160794827784246) (lf 15638012103) (lf 15638012103)) (node (lf 9076843046387410583718) (lf 1103478675661520916) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522881) (lf 1044949475108126800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 774698310208405636) (lf 1879244811) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 981896874993221660) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 1144050653250650170) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056419) (lf 1130531060959739942) (lf 2056419) (lf 2056419))) (node (node (lf 10000416900) (lf 1008911876090232843) (lf 10000416900) (lf 10000416900)) (node (lf 34638576050203) (lf 1008911876090232872) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 9371900864724097204300) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529118) (lf 6493920523659648335884) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 35736342749213) (lf 1008906378532012056) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 9150539918246993887276) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1144037459111002208) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 1044936278686892054) (lf 3277089) (lf 3277089))) (node (node (lf 26940786663461) (lf 116553870016540) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 125356540198966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757367775272) (lf 1130494776001740822) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p32263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c962d683bc83c3078486590c08e0b095c02586cf01260a1c3a583470e520cf43c382b703d107860f0809d117507866e681e1219a429472680ad04da017436f86db0ece3a5c12790bd117605dc0b9816f1dd6385c719813b0e0a045c868470581a6012485190ad0d9e1c14049825d1d0207d415b810b0eaa1d5c39087250ef61da40c98129024e14bc1068aca91770784866826d0d9e22ea868cdf70086411a85ec1e1219a09b436790bd117722ec1a050bd9b9a078486690a51c9a008445e8e3302761d9c74b86df0db6093c0d88e8104ba012c01280ad215a017436880a502ee05cc2088eeb1c2e3b8485180d309de42f2867c8630ed11d9e6e681e1219a429472680ad215a09b402e82230da21b3c11c82211cd20084012802d117a38cc09d80730e7e1c843b390cf068202940bb817308223bac70b8ee101a613bc09450cf83c222ec866c6df0db60934128806904e6431a865c1e10dbe1b6c3678095012e02641a0829101720934864c251218f06cc11050c590c21f9a861c0930e961ca43f583b4a17b04a40498769214f218c3a450a582d21b3c1368357068107860f08eb88e0b034c02490a68527024c852877a83c31b3c38281e11d520d441a0809705254266367816906a60d020f0c8b91d2e07841128e69044e42646e650b58126429e3a587290eb2043284cc03f119302e402748bd82de3fe2382c09911723a5c0f0826d1d52089473482271b9a00fc027420f8eb621143c441e18e0a3ae41a88ea9041e078484c86cf03b639a40ff8e81117a0b3c1a24705841e1b3c45e8340841f1c1410748bd83c2426413b826d1d023aa40ff81db1cd1083e36888c90d0219dc04b817702e605bc0b48eeb214e083a45dc3511d7122e603490b48e5b1cbc3c547058da21a0433b817702e61c120f0c6d10d0219dc56d90bd03c205dc382c16f1dd638cc277820f9dc2410c26841e195c22b5445e90b51d2e08341079099171a18a42ba88b911761b4456d86cf15ce0784187872d067a0d0415b809904ee09b47408ea903d21e1c394874b0e0a024c0578dcd218300d402747058d8a428c1fc87050c3e42fe43b883f90d220fa396ceb9068e2b8456a88bd216a3a5c10688b911761b4456d81e10d9e0d4c1a88e4d1d521e940598ee7050e10ec85183f90e5a3bac770855508fa103285ecad5117a1b4456d8173026e38cc09089f6a1770b4408a50b98f16024c397874e826f1b4409b50b584e608720f0d0ad1c9a42d471981591c2e42dc75c41db83b6005c0f050b78d9e0b441a9833ca16b053c859c6d12163019c09950af87d20152856c14f0da205440a98e331c2e019c09b50ab835607a209bc0e1026d0a1e14390a981261e7c852c8610e8d1e9636880b7050e1e7c3908747012610f421f90a08e5b1b4436780b3050e1e7c3d287210e5a1d1c3bf809321463bac2aa8557032a42940998e32a14f38cc72690a50da213bc50b50a5827204ec6fb8dcd007a01fa851c6d10896111c850ced920863b8284fd09d212a013a84ec6cf012e02641a2509b836207d284cc6db0cfe19bc84a805507e60fa42d1509786be0d0284ac6db0cfe19bc01c803b0b51424e3678b9aa1233fdc35b508f803200940ec508d8076403239ec8730e7a219643286d69ff31b443dec067026d0cfe34a8ff8867b0cfc051833c8e771cec3de4735860a1efc3e0873d0e6a1eac42987b9055e1ae410082c2a0d741ac3df508b837606f434550898952203435d87398e722172843c519030e157a842c37f0871420e34b85ed0d6d42060908146a0ff1a54836505da0ba1efa83ec8550f5b21a43d6473790ae1cdc3ed834aa0e31b5c2b0907110cd41ee81680268faf1cf43eb50798d3a1c0a83bc18f069941d639e87d706991ede43a87b6a0e72024838c869104941be0c4834ca0db1b1c38147af8f5e0d3439b87daa0d721d43d55069856240be36b902f0f5d419e3ba880b90b2202a408c81110ea1dc2832c6cf0d421c32831c11b0ec71ce43b15061900e417e43a8810a0bb21d4429505b8e6e1eec16250598eea415e42c87aea0ab00840118582843309cc10c505384e2086a828c55d090f215c42c882688ff11fc04d8486a09f1c54361504d8d3a0c5c161504b802a008c1d55049899e132407550478186013a822c3f300a9404e1ba9012a08701ac22c83750821410606c80fea07f0a243c1c78310c21e7a3e5c8610f9540f6367871920770c2c3795039813602940ce50378d5e0f1a81ac0c100a140ce3f69031908a1d6a2e3c3c70b7a171c345502f90b221aa816c1b5036e1a2a815c0c920530fbc02850278182059c0cd50258a5210d2811c0c1009d408606083e900a1206e430881a834714a421c419f8346025c0cf501f87e2014a80ec6cf18f1406e0618052a0330fac0295017818e0d6414c501590c21fea809c06b08b210222b3c16b0336067438e85670de5402e035836f201540460b5856d08aa1552807c45307ba0f1a806c0c507ca0142805c42708a21022804c6d70696219c43487d8a00f21d4432500584ea0872801c6b90b22400642a882d90d220b27ffc6810ce618e47fec5290de513ee365853309f6112437f4ffb8d9614441fb84f89ff31ae43808ff790a63fd643a88729fe709e40fa4ff18bf21af27f7c6990d75125e24a8497004d3fb63168b3a9fd71b3415383110605) (ReplayFast.packedGroup 6 0x1c1622b80a880b709fc382805b04f62e4c6ea8971806e25c26eac27b1baa426433b86cf0d02376c167834503f605dc2ea84d09bb737fc71b8e1d1bb6045c09c893e9bab1b3c0b982d106892e4e13f805b04f622f400a897092d702e487948bb8d9e194a456c0db11791d663ac88ad1b5604e46d748ad828604ec6e747599baa386409f8db08e0b22ec456827b213222e413f86dd0cde1a044b88015006e00e401d8759117a2b8425a80b312d62e4c85e81ff0e092e4e6ec81171bf91c1645c870513ee2b6407a8ddc92d7256c0ff896a92e31b3c027809b0ca525ae4b586d112e200e470d8121127d2b860b990ba91971b3c327470584f61b3c0d587050876194a45dc8ad04f6426436886cf029e0d1416890b1119522b6456814f1cb63fe400a9023115a396c0a786d1026e2b840f081e3117219fc33b88bb0c36424c31e8e752086178c5c94e759c86054c7064e5b829e429c00a8e752176232a570c8ad0da22e0c5708b5703fe048c72d50a7a046232c74ac2d1213a013a72dcb57061e1b146dac2a1222d232e8848df902a237ea45dc14f1c7205440a98e1f026e3802456c27f0e41042e08580d3019e373a3b3c2130e53024c85387908e43078402d804b04b622ec33f8677115a02cc89290b700c6024c3a387210e7e1e7c46585e30e5200a401a80390076433445c8e510ece07fc6da8e5b083601da728ce51220e36e2394c8bb0cee19fc45681e100b6449485b804b0166096c03180930e8e1c843cf88cb0bc61d2c3948787009e015484e80b9056e433445c911304060fcc76b90ad1d29232e059805b03c2096c45d86db0d9e19fc33b866f224e013c02a8097013202e41f183d9068243342ed85a3068e22e4465828d03b639440ff8db4a24f0f8484a801911761b3c33f867700ae025c04c809b213a0d041e382ef0c1a176a85bc1e100b6012c12d86d10d9e449c821912107c2015c02a8097013202e401c83411b8642dc1a3805d21c1449e02d88bb03c21b7436d86d10cfe19dc2f19127225244ac0358411081a00641b788c9087144ae8818b3703fe080c72f8edf208b00e482251298dba1b6c368809b0142013c00c8035007200ec8668439081e42dc4655127917619dc33f85e303c21b44062804f0026006401a8039219a232c85b84510821449636886cf0876110c224844f089a44847698ed102ee448e2b48554a2431b448218edb018a0f7402b511f8da23a348218e8a915b016c45681e0a23b0d1c146511b835616d40f75113809642ac0f685b51d1544464288786a16f444c72f4e51845a089c72848ad915a05a473ac3531c7b03040cd48ad8096096c3678759009e025c04c80b9018a0d048668db11c8e0d1c45c805d21c2089c71c4759802a00d401c8037117a43346d88e351baa386409f822d03fe27da02dc1e104b622ec3678e7500b61d640b982d1216e0cf41a28347013e029c1398e6b022a04dc70e8e3702a2447436886cf004603642088ddb1cf204e430d88ad1546024c27787471cfa1c842aa877b0aae06523acc8bb00b639d46ff8759029e05648598e1c80b7016c02f80611c3a39ac0b78e3c9ceb02ac88d4759917637fc888804903c2447412d86cf01261d2c39487590fd639d471b8353067a0adc8654e758092447488f81171bb600dc02a83e107d20fcc73b8e751cfe0d8c2d783bca23f4444086c049021944763688449089a39e48218e76a1970124865511b815e43046db5111819a034c8885119816e024a88bc2af20d60c1288ac8750f7d3b5e2d885b51dad42b685688caa227088c11288b91d19444645e8e1ca21f16bc6ca510d855e442e83e86b8a213054c0ac8e188f431e443d08288a20f08946da5105806e40d2881ce790b6a3b3a3a0c8630e81401e85482888e7b19ac36b900710991c0e39e8702a2031cf483f50ff9b82133c6e350fd90c61e4287dc04b21c542b68568d94a1f3048c63850f782a204ec049807521eb1d1c430873ea1e7019401a807ea1e311242268ecea1df1fc4399c0930e661d42876c74b012543ae42887eaa1d31e2c41087eea1cf1cbc14450e58096013473b50e3835607aa86dce9f21af16d474250ad841631c2742c367077938f67fc827300420882703c6d10892113475090431d3d04de033813691971b3c5c98b950c7a2e6a45dc8bb219a22e486b8e8503c2435c13b86df0db21b3c03090db11960d7c19e8341056e0b7404b814f02ee05bc7038e3d215a045c02780371bc936f671490431c55232e86d81e11176435c86682770d9e05a41a08345056e0b744658dbca03f00e480f50e1816e110c3d348cb9c0e43740ac80d31195437e027803700723762465c049015e089c13080611196437c054843b2195437e36886cf013606642aa8eb317362e142978b8a919701ac465861b1d6143768598e228f43218c3d050dba1ae3a6a86cc037009d435e13b82cf213a435684b81f4a1a721443ac50d18d9e330465c863d196942b612d8e071c7a388c02480d30166042c856875910a21d2a865c0930e961ca43ac810e8f4f024c3a7828b0e5f1cbc3d350bd80be018470f48bba17a00d445d50bd812e4302856ce071d6601242278092a14b09dc16781f4a147025c84bc017009d2b7e422876c917709dc3678345059e013c36f86d90d9e025c05d90968ecf1b3c5708ae70c7a2b7a3aac1b90441)) (q (ReplayFast.packedGroup 6 0xae439e50b98da242e471f51478c36315285cce4305fe186c2778c5486d742e40f543698c6600341b4836b0e7a04f409451459c2e1b4433f8677042e31bc3c885e310c6410c3a48e0d0892024a896c6d1089211348965143844608728a0c0a30ca544fe30d8e86a27b05ac0bb8e3e95e71b0417a484f90d2213c335478b8f1620843ae810e95d31b3c579831515d144be36886cf225e0c4418b8c5a976b1b443678bb519420c7c60d513b85fe0c9a45dc0a5014622ea85bc0a3013a06940d590b6a2733a5c11c8e68a26f097c12a8e9ca26b175432a513386920a32898c55b08e544be36886cf17de0c545d1512d9c86410c720512b812e028c14c5129888e024a893ce9d057a380a892d0d30ed5445e8568c208e9f1d3c108879790421e5a863c069218d441e8838e32847306cc11c510785fe3a5a3f8c7d50fe143d61a882988477019411d821ca1bb09bc32950a5a1ea024a84fc1b303b14276431901d8e92024a80ac35905f53a560498473202a1d1a6fbce8305fe3a7249ac0691269373e399834e847301a411c821e9b1706c48524d7785fe08426b7c06104212fce7fc809297d70a0c65c4be1862a0d2a5a3c6df0db6094412789c184d208824b8c8770f8321a43e04721908a1e5202dcb471c322704710805b1b9e1b7c36c8037009e02644b889eb158e06140be8cb906be1c841ae4b4780b6373c01b90229383016c6e78983806e411a456c0c70531223e40287d50e891cce42b87da89c31ccc402405b80b6388c17d80ed0dba19bc3408133096a13840e3c03b00a9042e061889080b7388c02d8b3b0dbe1b6408580f3038e386c0e6888f1c4207fc1028e1d1c620b3c1ae8893818222461f98056911f030c0279095156d071e71180ed1d2a22b2085c6c5132e042c70e81c71c3636d418788ac838f2cec0e681ff13be388484a9046821722444cb8893111e1b3c4f78e2300b603b415b8b3b05a60b3c6fc8e2502be042c190875b108a1e544568e1b038e07241098e1f126b06e41388220915b1b7c36c8d7701da1b743378681008e12d4099c13301e603dc54a4133938203e44a9405b8d9e016c63a8d8b0266373c456831f159603cc5a348ad8db21b7c02d90ad21760c3c49a817b06ba04cc6c58a390eb202f463a8be1167504ce3688067115a05c409948ad80b631d46c58935203a35bc4568df1022e260a456c6d117d61b3c607817b215a42ec18786fd0a5e2fcc4568df7022e2d1a80ec6cf1ade303c3688beb026e05ec85690bb061e42cc0b88e110dfa14bc80e8e168d731ae46ecc6d710aa21a44334d6f863e1b3c6cf478f90961e3a49ac05b18ea42b485d830f0dbe1b4436786d91bb20c7c49a8d6f06ba386409b8dfb057a38dc13581f5004204d26b7cd8b1ade373c0b290b29adf1b3c63a805b063e24d43688d6f18ea016c18f86cf1c46427c84e8d48a13f016c63a80f7168d427626b82f69bb342746c58c7500b62cec0608be18dba19bc3408b47009e00e401d9095096a2ff45f081cd01ee376284ec8db00b642b485d830f0dbe1b4436c835d1c32030c0279089802a04d280ec8ad17e50a4e14981949ff321143a64d8b80b642b485d830f0dbe1b6401b8d77809e030c606c0c106b92d1e3678983063e27ba45ec09721b122b636f86dd0d9e1b641ae856f04de376a3ebc3c309a11efe245850f21111ce639c880c8e6b09ac84d405b8e6a016c8838e251d5e1f5c6f3899705e2045c3df83591c7d1f5e3688c55203a036c7fc81711d8614bc62f84db05ed1efe6bb8e9c8eab07fc72b405b8e6a2cec477805b117a373c52880f3132d016e36f86db115a388c3df8e210fae386c0e481ff00b6387412482770ea91f5e84e8043009d1efe367835106791cd63628735038a36d239ac7bf0d9e1f5c39a8c0d1b1605bc1a2827317760d4459d86df0d8a1b6c1248b470542072488b4d8b97760d4484f827b1b15427e84e86d117d61b3c607834502ee38bc2978bf31d37136402b4c0d8f7e388c0b790dc8f7f3abc39a86cf181e2cec337867f0d8a1b6c15083050f7e21d43d58853055e07140e68bfd0b4a179472d86c11819396e34a86b88e6b1b141538735038a445a6c5ce211cb61c826bbc0670dbe1b4436c827f06ba35be0b28132902721a440947359d361a741538b3b0d8a1cd418287bf0f861f2443a88590fc21eac3dd887b055e0b0c0e681e51ade362c17b909f1d5d35be36290790cde19fc36d8d6f224a1b446af852f09b635da6b7c6d11ab614bc26d8d6ea24b18042d247358d3a2cec36282a70e693a6e1538b3b0d8a1b3c74d8da10d321cd245ec8bd213a444e00a804e9d2b373c1a98e19022e37e401c8e949d370a9c3678b3b0d8a0c143df88750f5644947578e2302de0d1413b826d1ce2444c74d51258cde19fc36786db055e07140e68d8d0d8216923ebc6cf1816367c36282a7060a1f0c42c87bb0f7e21d43d58b3b0fae4134889c1ff055d41d683a87be90af216442b51098e9e024a883ce25026e3822404c8691011433615082b0a16f088474350ad868e42dc856901ca177308485bc6cf216e0c4418f8cbca16f1b3c607831517751f5e73a834b0fae1efa856c3171755429e15082aea1333afc2248ec8a12705bc1a2413782da04da73ac2a7063e0c126edc4570ca521ce43a887320fd375670f861b1c552e4e36784630ca5) (ReplayFast.packedGroup 6 0x19fc2f180c30dba1b6476c8eeb09de1bec30491618ade45847734dd59baa016a8dac61b18e945ce05a909da13a06b28b0c6d105fe46fc627855b1c991bee36882ff237e314c74085b31de118261f88609212a014a06ac0d50c3b1a0c33b902706b20b940c6c115002a408a06ace11235a03547168e19016a45cc86e40d5a1ba384488f91ad217a10ec231846122e6035c0c680d51c9202d48dd418d9db602d472140d585fe439436c86dd0ade1b4427780d5189e218c3f4898f031a3904723836708d60ed206bcec1016a38fa06ac7f50f221da427786d10d8a1b3c17f914d18b6476c1088217025a04ac1fe86fb0c5a187406b80d50a3e1cf288fd1ad217a1b443678e8d1cd6012c8ec8e970892447c1b4809322c2030c70f8e91057e44be1f0805686d33a3474b84491cd6012c3a5874d10a221143f5881f06d244bc74843699d1a3a5c22483691c3d458680891df1d1d0afe74b867f0cee3a2c2f191c9057d447e74691d91d2e1124735804b0186387c8d690bd1c7246d488f8093015a43046dc511f9d2e1124735804b0e9621443f5911f225f133c745836723920ef288fc74d108a207c3a488630ed238e474b8449018639ac7438e910dfa13bc29c91610ab604a4897800d223d46d671c8e8d1d2e1124735804b235a19fc33b91b5012602d474791bd08aa114c8e48e910bc60afa8dace97089239ac02580c30e9621443f591e11d2246d422a836723923a3c1db83c907963a2402cc03b00b147863a68845103e11241b4c3691d0d476686e8e8d1c223a3c21e8e6b009646b485e846308c2476404991df816236e48eec035119147667468e8b06ce387c74884ef087a42f43a488630fea0ff420a84171d1236e401d88c8a35b46b412f825d1ce546b68d68e86a2e7118487284630876384485e80930e961d3442888450f0e1f448ec917323b93ace75884ef1d65477604d826f0531476e00581ab025a39e42778e7ca2e7026c8b982b7222604528b9c34708c243948ed913b22e638728edc46121ca39cc8b9c26f0d9e06ac8b981eea3b31d34422881f08763a3470f8e8f1d2238e48ebc4ef23ab156c29b51d38876111489a8ebca397472c70b51d19d423a0c30d8ea895ab2b5c56a831515cd44de2b585549b7b44dc6de8e82a39f0d9c86151cd80c2432a8e5c61b1c01472674b85b51cd5471e36e86d10db6019c032806b1b5e10d48dc8e2aa35b098c7354e1188ae437209bc15f02c6384409b8e2e9abf39cc0f086d10cfe19dc2f18ebd0b6a357a897c6d10cfe19dc36783b30b6a178c6b186fd23592ed68978bb4a38b0d245da4e079c0e3aa28e1c63d0779358636886cf1ad6359431e8d60a3833b042298ebca37f1b4436782ff0dfa316a8dece8f08a63a2a8ddc46308ae3b8a8a3c6d11da63a44775904305fe451c76e51b9882e243a8d8c52d2362453a8dbc36722a946d6748845f1d1546ce0ad815d1d8546c623286dd0db205ec2ad856f0da21b3c6278d591aa608341908e86a35f156c6aa513f84ba42aa491c6d100d244fc49151a983c239cc368867f0cee0ecc2f191a8a35b3b8c74880cb234546ae09d9152a35316d46b051a78fd2469643187f4a34701a413480a8881b01ac20651a19cd608ec6db519f9b7e08ec743519d8b6a31c28cdc6d10d9e3b048088e3ea3330b741a2441180d610423f3c7e710c21fec2395197966e2cec31e8b3e98731b7436d806d082e10d43678c3b188218f461c51958c362eaa8c9c26b015145f676d8ee70c3645f28c5ce97047637320d6c7690f221fd40d6517d876619fc33b917d1cf544d613c9134a1bb1b3c86e51858d9e462a10ac15b00be46120d7c09b014e0a5a0d6c2ff04be056c02f86c50d9e13c4275914d0c360ffc10b821518f218cc0d781ad23231be439e518f88c6462a8c6c45508c63b9a8c5c2790ca5462612c82631cd9461e367846321b946160699183857a432a8c0c5af18dd45fe73e8eeb0cfe19dc769917d8bc645ee2da8c6e847709a411d51798c2e1cf2764c8510fd6435a0f0c1e11d9145de2ab853a98e73b8433f86770d9e178c8818c72a2eb3b6c36e86cf0db215bc721855b18c945ce2d6864ea2e31fec237516f9b8609348b6c227169945ae13d8652a2d3115c367916784ea194a8b1ce1722c63b228b2ce0b1d163af48b1c0d305fe04b288fc74d108a207c3a488630fea3a1c745911f1c723a4474b83fd0dfa104c29c85570ab63a3c1ed8480a2c31b443678e871c723a4474b86fd0a72061c4e947518ea2024a8afce1109de3832850ceeb09de42828aec8510e4d428636890a0a2b71b4475e8ec3208613bc75f5159a23e13bc74851578dfa14f26f8ce111be2371c069813f024d37566ea8e32a2ab186c20151538da21b3c37e84ef1551454633b868109a1453e2ad8e94a26b1b3c89a514d84be0bfc006800f025a0fec10b50efa1de0eea8a5c22516b90aee16082bb0e7943c68788ed9088a3b828a4cec302ea382285cc74701252d361a482ff169936f689b82591d0d1bde3688447089636f2200c40104ca099c73944019d02098c76443698dfa13bc29e42bf8da21b3c7438e8d0dfa13bc6b142b980be113c0a786d10d8a1b3c85c82b91ce642dc75f84ef0c3631541098d670802100c18086f706d10ae636886c50d9e1bf417f8c5b065631e427784ed09d218643088e79057e))) (q (q (ReplayFast.packedGroup 6 0x2eac5d1861b214128de74b8db91c7246ac748472380de05d40b3878b08020afc1d9814f0146027408988d300be1c8c17f88d51dd6451c7248ee30892186c0d680b510c61d24476809291ab13bc8df91608f1722ec037461d82d63a3c71c8e6b1c0210f405a82148c131b7436d84350f160bfc30488d5057a39ec71b861d1b6d23566fd8e0f0c3a36b23c5ce8f1c7239ac6dc8e01082e04ec15e8a2c8e471b6436e856f0da21b3c7478e3922b23a442ad8be71ab20c7c62746fb9b8e3924771861d8276105c52246098da22eac5d183f7173d0afe02f806f014a439486e90f1057e3afc73981e11d7a42dc1b385b50c12382406986fb0c363a1c8cf82391cae00b430e46fb8cee39cc05290dd03c23af42da867f0bc62afa304ce73014a43740f08ebd0b6a19dc33f85e30da204240b391491c7e13bc6af861b233e04ec55042bf8cee01bc05290dd0cfe178c34182bf1cf23b848818c05014a437477091030cee19fc2f186d10d9e05d476e86fd18e6358c0908ac4857f1c8c03780a521ba100433b867f0bc643c4872805f029e025c051809d0d060afc17686fb02d62ea446a8209047208ec10e82210446069451b86091cee37fc71b91a11c9e0d9c069813b005a02b4008878b00e5182615e8e0b1bf637f46d686090b6a02b470a820106d528de51b8bd11cee16bc3048e7e97a328dc3048ed6946f1b4451b48d58cee19fc2f188d50c122f6473b8e6b1cfe0bfc30d9180975319dc33f85e30da23a0470b8ed90c120af477885b3146f2ea45f48121146d1c8e33b806f014a437433f85e30d061c8c73c8ee122062f44602c2ed1c1a0af46034bd19db61b7436786d902ce05d4721856f1dba156c37e8d7a8e4701bc05290dd080219dc33f85e321e2439402f814f0da21a0c15f82ed0df605ac391806d04762f4446a8bd9234239ec71b82ff0c3602d484e8c5497b30af470882ff1c01235646a8bd385fe46525e8d0f100be3a0470b8ee71c9a0af406980b521951c8e33b867f0bc643c487286dd0d9e1b6c21a872317a239ec6db8e37082e30e409d8a2d063e2a2a5e8c6db0dba10d45ec8bd317a11c8e7408e171dce373439182bd082e0bfc5cf46fba2a20afe03780a521ba028c04e816702ea1bec46982bf1d211c8e02f8ee7231644e47268417016200b487b461d80221c8c43187e91d090fee36d86dd086a18746028dc107f635826e0c6cf17a2302c31e8c12980b3a0415e8c049aa7030c00b8d0987c6014a602c6d11dce462c850841717952f6636d86dd086a1b3c15e8e0f1b5a382c20b8c390b6a0c7c68d4bd18da22f445f44bd38d9e16d47688dc1082e2f4c31e8bd897a330141fb8bd098df0bf48c84bef8d9e28fc51383151451239e06588e188aa02a2037c06f00d209a4469c2210186425a3c5d15d0e85187636d86dd086a1b44367915f1c1e36b420b8c331a120c7c5e540d5a14a01da037c67f0cee01bc06a8dd502b605648d98ebf1ce63a1c0f08e09099e186c2f18ebd1abe16d40918c6e81ab03547129187026d03568c391b280df42f406a861d1baa2384473806f1d7e0784061861b1d5e1e2c25e88d187661b448ad8d5307ba014c01b80350eb22a8a3c5c0c306b2066a037c6830cee0bb48d686cf05fe01bc73c8e0d1dc2012c0d580d3057a2ec45d5863d0f1607ba037c2ff0d0619dc17691ad0da2030c03788d118aa472c30d82bd1d012346061806f097a0fea3adc3fb228e2ed48df83591d710fee277915f057a39f2037c2ff0da223444698ba317560fe48e5861b07f6034c74081ab042a043c3ad88450e561e540088211005201bc111807f1b99239e470861d1baa19dc33f85e311ce467255fcabf1abd239e33b861d0cfe178c4708dd50d06035417682ff11ce39e47068ee122060af45d448e791c218746ea86830cee035417691ad217a45445f7845511cd2fbe06186d10d9e3a6c2aa48e785fe1b445f7911f11ce2e8a88fc6770cfe178c7088e810c3642b473883591841384615e8e0b1c2e472c8bd4bef85fe1b447088c551746186c5f78e809c230bfc87890e511ce2fbc7408e7b22e638da5f7d0e503560af47058dfb1c1e385c8e585b5016a4512473c09b0cee19fc2f186dd0db62eac5d4861b07ee3a0476c8b9f0b6610d42178ef1006a4062470c61d1baa1a0c33b80d505da3a1c7468e6b1c023a5c15e88d5076612f446b48db806a014a46bc6d10d9e3a448ac86fd17dd235674b86d10cfe19dc36286cf1d16178c8e48ba917d23024602873d85fa13c427586f90c2e183c39e461d8d0619dc06a82ed0dba1b6c1378e1111ae016c7128e2b1c3a37e471680c3057a187423080a900ca23548e348d781aa235c30e83b308c212f4708826f0d0619dc17686dd0da21b6c06180a900ca10d446d8ebf22b63b048dc8dbe91b71b4417f88d311ce23bc470915f07ee0af473c48d79c2209bc341867705da1b7436886db1d0e3a347358e0101860af430e84610152019446d88d711ab10d41fb88d48c3b19dc340918709a1035688f80d51baa131430e4d539d8638fc36e86d10db215bc760855b1aa545fe09d8dcca2c33bac36e86d922c1187630e86770cfe178c8bf919d9d7e39cc75e81e1235216d430d8abf98de048455f517f8cee19fc2f182ff22fe39e4767919d1dc145fe26086fb85fe1b3c37d861b18f21bf48bf46fb8cee) (ReplayFast.packedGroup 6 0x3a5c71c834921a1020e03780510db21b7c1ae878b0db6093417e83fb15421b6436f806f06ba462436886cf010611542aa85570e511be68be8ed084230bfc02f8791035a08441138dcc85fb1b7c36d824d23121b4436286cf1d2e39ac71c8db900960d2409d8ba914be28445208a6d14ce1434278862d05fa1be48bc478ba3121b4434186770d9e47447368e831bee381c75488ed18f2315461086fd062e06b48568ea510c60bb43c284cf22363a7a028c6db0dbe01bc028806904ea087411081b304a2005c46447238dba1b4436786d91c763a9405c84ef0152115c2b78ea30ab6326c62783151ab101463678051014a4502304c06f0c121d3c5f3878a8c131b7c36d824d0d0619dc17686d11d0639ac7488e0109de0af43918b4087f738dc8b68db680a301bc8c4815b00be0fec73c8e8d009606ac17f80511176119e7468ea10dbe1b7436886cf0db609346e18227015e2d4c1088b5d0f22218c3a480930a663b748088edb086a10fc5a88ecf08ce10845a783d91d95014674682ff1d421b7c36886cf0db20d747218349169a02e401a86090da2306c3678c271dba14bc0288c1c969b3a3475086df0db645ba1fdc06f0da21b3c1fd8b4d20222f445f388d197b21d3e17f806f2312056c02f86df0da21b6c12688d1044e02bc5a988c716ae13bc1fc8e7d012606ac3a74be785fe1b4436790110dbe1b6c75284ef0df609247298b53045236ec5ecc03520552f4636886cf202246240ad8e831cd63a44025844709de22ec36886cf20223a44064805f1b7202bc049874d108a207c0ce85570a6d2d361fd84570da21b3c8918aa0957f133c17647298096056c02f86df0db609345d482ff03562f4455f8b4d1b62089c0578b5704220fe43944b4d85fe2afc36e86db06922d346108e5107ee00e460b900d086d2f4617f804b00be1b4471d8dbb018a02b409d8a0f14a2292411483f707f243dc01590de9753056c02f86d11d0636e471c813b015e0d245d1c19514ce297c3bf83f917e52e7e3a6809295431b6436f806f06ba477451cc6df0db6093451c82ff15422afc2778e4922da371a55fc6d118362d4c1a482271b612a863688e3b1b763a9409d84ef149128e63688e831b7238e4748813b069213bc52f43fb80de0fec73582ff147222ec7368e6b1cf61b7c36e86db049a10d46db8417044e2d4251cc3fb1cd60bfc0378e6d0dbe1b4436786d906ba020c71b80b9006a0d2460d84ef0c1239f21fdc06f0da21b3c1fd88d3146f118c89b48d7887a4462469c78b117700d4811478b8dbe1b7436886db049a10d43c582ff11a222ec7518ee3044e13bc5a948d18dbe1b6c12686d11b76371c277872316a522ee368841716a230cc11384ef1d491e2e36f86db049a1b447418db91d223a3c277841716da1c8e72886fb8072408a1fdc06f23121b7c36886cf0db20d7404180b9006a0fec304c46308031554028c4d900a10fee025815b00be035c17f81ab057e1d2443187910422088c4b542bf82f23a8c7238ee3016644a20bcc43d012602dc05a8e3a81af1b6436e856f0da23a0c71c8e911d1e0d24277855b1935020e36c86df00de0d7436e86830cee1b6c21a808309820bb430440838dbe1b6c12686dd0da21b642b7808305fe1bec2778a491866313c60d8b5300e206246d840838db21b742b78e831b7238e47488e8f082e0d242ad8c8880df01bc04e80a3029e020c7128e2b1c3a018c02582631176375471982390476087411084491c3636bc1118017005a035c06a80b1015a38b48158e1881af106c20b8e27201a38b2041c06f029e028c04e867f0cee017c15f83fb1ce6012c85b878b0802078484c80831d0e467c11c82211cae00946a985db1d8e403c2d882011d8202c41b5408387f61e2c84c81e1080201bc73990b71d7e0afc0a780970d0619dc30d872305da05e489e808307ba236c025805f1b7e02b4049874910c61e440298213007208a472b408380de0fec15f8e731d7e1e2c0f0861b0e461a0c33b82ed02f244f40b59099080242dc025805f029e029404b809d0dba19fc36d80d701261d2443187910426088c3ad80350106342421785db06da0f641e3475b9d823afc36e86db1b7e10d420b813b150905e60bc8eaf06b20bc2391c09702ce05d446843fb857e01bc051809d0d0619fc33b878b07f639e4770872305da383415e875b1d1a08846a985db1dbe16c4603475b85fe2eb2391c78b07f63b8415f806f014602740b381751dba1bf439182ff11a63a32391cedd22ea119489043fb80de028c04e83fb0442009433b878b057e029433f8d530bb618761f083c687f701bc1fd816b0d0619dc39182ed0f16100415f80970c3a0f7446d875a917b186c88b475b8d0619dc176875b05fe235c30d8a51117a1d6246bce811c9a373470b82bd0276289a3adc6d10d8a1b3c74b8e6b1b72380471c82bd027628c45138a390e7a28fa30ec61d05fe46d47408e17057a2eb21fdc6830cee1c8c176878b057e0ecc03780a3013a19fc0bc875b041208ec110802507f6354c2ed900e87f70ecc33f86771aa6176c1fd475b91ae0bfc3ad8aa091af3a5c7358e01057a235a391c78b057e0ecc03780a3013a059c0ba872307ba2afc00b8035044228da55fc09700a528de3688a3705fe2afc8a391bf149245fc7264abf89de42847248dc70c3604ec5284aa18da2)) (q (ReplayFast.packedGroup 6 0x38b42b7855b19360fdc64491dd08690146037805f00a23afc7398e9d010605ec1b49099042e466c05b846503c239cc33f867702b2382426785e31d7a35842da90f888cb1bec72b81ff04ae012c803822505763a1a1b4c6d10d9e085c15cc16b146d085e7398ec309de3a7437d8e5703fe0aec74e8e570dbe1b4436d8e870492089456d408380a201bc75f805f1c7e0544041909905723abc74e8e3f016639cc025825703c21b6436f835d06d201a410b821d0442088c0d98755200d085e05180a7042d0da6059804b04ae024c3a488630f223a1c0d5861b04262fac59d42b983c23afc76184ef12460da415c846503c219fc33b85db1ac1119606286df0db60fc480f8053002e00d4128821e85733afc76184ef06d2031423281e1124638fc0a8805f1d3a02cc739804b04ae4264049874d108a1f443a488630fea1e443b48e8704fa46dc15c91c101510da67618e3f0dba1b4436c8ec10ade46ba041ceaf1ce60da404144f184ea1952275c03900a50da623186d90dbe0d743679141042f1b4434186770d9e155426d84c105da0be2041ce3f02a2017c761844709de020c8b48e9d0166012c12b80930e9621443c38e87018a115c74e825700961b7c36886cf0db6193462b8d650b5a082c8718b850492080c80f8ec6810738fc0a8805f1d3a02cc02582571d86111c049874d108a207c27791d51d81014602f806f0da21b3c0ad918900a2020c10b816b20220da473c8ea11dc23b6c0258443016e024c3a388610f3e38f47508347051a1bec0ff8e5e87f71b3c6118cc1063e2ef21b4c06f00a2020c10b836907f5100617f88bc87f705ac71e43698576017c0ad91890dbe0da436d83fb0df609242008e6b1c9e0bfc1128b5888031b4436790110df611241a3815b00be47740258e5121c2371473181ff050d0fee8e88df718e90da61a386d10d9e40447548ee701821bec21e80b706d21e946e6822321e5085e041805100de085c7708edd0dfa0aec37d8e5f1d421b7c36786db1d1a092417f914a842f020c15d8216850f08b4057828686d339a4057822d0f490aee03480c10df6013c00b8035168e087a10bc06f0106085c15d8e6b11a2234a15dc06f00a2020c10b82bb08920da40378bd911a50da6025806f0106085c028918902b6017c304874f1b7202bc1b4809285771b7c36886db1d2e441c77586fb09de0924734822516a5085e7418be711a5020e028806f2312056c02f86df0d0619dc36786d906ba020c04e80a3042e39e47508ee11c86012c1a480b30f163b740ba82ed1c1a42ec15e8b9d17820bfc3208e8d22861e9a10bc0830146027436c86df00de0d7402886830cee085c0ba82ed07f6087417e823d057638dc71d8e4d1bf638d415e81ff15d2100215dc2230d0619dc1768bb509d613c48c4815b00be1b143948349016642ec1fc87a50c2e183c44e8dff0576100244ec04b0f4d1e967408e69009607fc14347298d0619dc1768e6d224e2eb45da812117dd10065da84eb09e21b14367889d21750fee341867705da1b6436f835d23120fec2008e371c7239346fd82bd17a510065da815b00be0d2405990bb07f2472c02480930e9a21143e884010c360854735440182b63a0474b82bd22750fee8e88df7222d085e36c86df00de0d740288aa107f639b471d8e071d523a94025821685271b4460d8c2109de186c77540838db21b7c037835d00a246240ad805f0da21b3c0418e791d423b84721804b069202cc394878b1dba0a4c01a80b9080210ec3d242939d42390c059805f0da21b3c6e182fd0276029c5368a670aaa19042ab82928f173b8436886cf0dfa3284613812114d91ca67508e4306921b6436f835d1d1a05e617f8c2281071b6436f806f06ba01448c4815b00be1b44367808302f20fec394878b1c6e393401a80b90802012c8968069014e115410e8e47044608f405b8e3503fe401a44ec6170c1e2e746378bc08f17462436886cf06921e2c01a80b908023a0433f867708be178c868478b81660d240ad805f0da21b3c3c58449006a02e420087a5809601a40538455043a088c11e90e1050e07fc731478b8692056c02f86d10d9e00d405c8401009601a4053918d043a088c11e87a503fe39a2394c52d2312056c02f86d10d9e0bf405385550aae1ca471b8e4d225a36c402580af012608543a58dfb10a2133c3f590d71c811ca60ad805f069202cc3c58db702762274394478b82b6017c0258729027637342248215012636b43a58ec921fd1ca63688ba287f701bc02891dd0db21b7c1ae86cf05fa02643c583490e520fec02589090dfa39f23c5ce4d1c92454c86c87588e531b4436286cf06920fec22482171b8e1be609d8a5f148229b439e8a6687f71b447758dcd09de04ec52f41798db21b7c1ae918902b6017c36886cf1cda38ec7038ea90096085c75283fb006a02e4200804b08aa117c7518e9f02f20d9c2da874b10a21fac02983c9076d0fee025815b00be36ec05680930e9621443f582151c06133c86d42fd80d21b7c36d90c90439085e8c4815b00be1b4436784ef0dfa32844e9818f031614e40498ff9103d020e36c86df00de0d74028918902b6017c33f867704fa1e2c550808300ca02e4054843b08aa117c87285e305fa0bfc37c88d70e92218c3b48791042e002c0d5812d035a3a0210bc2170c3639341a48c2285fb) (q (ReplayFast.packedGroup 6 0x212c41b474d90961fca3a5c84b106119ae43a866a8e9321d441e47478faa212239ec7d510751cc63ea88228e571f5440247299042211a393c82110711c96422881e8e4721143bf472190c61f9236bc8710dad1c4e43786d68e23219c36b470f90da1b5a386c86b0dad19ae426866a80231cc4008470b8e56004237cc72700210c9e17f815b04be0c9a37bc04b227d049e0a881268db301a4829421980d20862362c68d209d10260358408810f019404345a58d1e1692205c06b0815103e035840e844301a4110421b80d2086a10ec0690439087e034821e8d871b3c38946558d9e1c4230bc6cf0e191826367870a8b571b3c38745038da2140a282c6d10a09141e36885068a031b44280408180ca020203fc06500fd021603280848b471a3c2d145a98d1e16aa2d3c68f0b4d142634785a8896b1a4425a44e38d1a1b0a098c067026104d6033813488cf1b44284446580d22702200c03920350fee062901e87f300ec810432b8e2e1bca15fc27b0e09049e02f80d10272049a15dc84b0f390a4e0b38114850f18e4124418d82ce0632108c1ff05110786865810f0a661d740d6832a83971c843b641ad90421f4a09bc2630096056c89d8137215505e6131815b05fe42ac19581378f0e21443e740a18faa1fe2028c0510107020c02780972165024e05e82988107019c368908880df0734801405180a224d40508e2b1baa020c714804d088a0d9c03780931c42389471180c1126a387c12f90bd0df6013c70d8015005200d401d8225057e36bc7138df9015e106c0af80d4812724d485e8e251c3205540418e29009a387c12f8e210166024c3a588510fd60d2436c86df06ba09e409b81b10e4a07da09bce2104f224d470f86df0db6386c124822515ae232c10285c51c6102860bc8051014204dc74e80c1126a3a1c75f86df0dba1b6c37d804f1cae092401b8035007608946f38dbf05263aea0bcc2bb01420144341867702f206b481382e70396078475c41cb84f21a0c33b82e7176a2e4c75941ad8182015c0cf84e305f505e605080c105760bfc028893502f236f40ad90bd0dbe1b6436d834706b61bec02b804f0492005c00a8037006a072c15f83fb056e44ec3e987d10f9a208442288630ede1fdc3ca81ad1d4237ac6e18e51027e283a0d6c15b0da21b3c1fc914d20220a1c0d6915522c506b60d68ea91cd206a410843fb8cfe19dc17b81f90c0a0f842ec43f985fe056c6f884ef237e458a15fc16705a604520e5c0510142030436c81790dbe0d6c0279095006a00dc00b805707921b6c49a86fb04920d1c15d82ff1b7a056c85e8279010607dc0fa81cb0b5a0adc1698b9322761f3c3e987d110a2208442287eb0ede1e546f882bf1cbe06a423342bf82b6453422384ef076e459215dc0a100a224d40bc80c11d1a3a0c36f86dd0db61bec0278249006e00d401d8ddd1b7239447448293886e04fc20d8a1283c31004758417980a2028409bc9350dbe1bec36d8137049e00d4063804e826f031c06bc26b052d02860288935217a1b7c36d806f01423afc74e8e8701ae078430d8137018a05e40298037007200d41248e510eb2287a0bcc1e10cfe19dc1f883dd1d8e17648878ebc826f028475f8051126a3a1c85e806f01ae078430d8e3f23ba1d6a06bc6cf04f2376c8e98e3f02a23a7405989351b7a020c75e804d01261d34422881f1d82461423191d71d85028636c86df00de0d74028893501423a847218e8d069205e2050c05100de028406b829305fe04dc06290288527031436c86df06ba24d46de8e831d2e38e41a4829307ba236c71c86d10d8a1b3c37c8db8852724d40628e8b052600d48144293889242f40ad8e831c7202cc02680930e9621443f5836706921b3c6dc813b14ce470c5364287887a112477340d780a201bc36c86df06ba24d4050828705fe04dc06b804f0da21b3c04b809b0aaa136402a42878da21b143678e831d2e38e41a48cc11972327439e8c2281af035c46a82ff1d4a39241a482928143014436782791bb6028209bc6dd0da21b6c01b803500761d6421b8a4914a20fdc52240a180a2020c13c806f0db21b7c1ae815b126a36f485e86cf230a028404d80a508c628e406b81370e4600d415f87490e96218c42887690f221fac8a6864f126a020c09b815b0b5a0a1c15cc3c900a50a1e14383b71da63b4472084ef016e46c2143c445087a3b420e5c04d117e23ac46381cb1cb9085e049874d108a207c29b406f80de014209bc6d90dba15bc0268e8b1da63b4472082ff0ab623a2041c461226901be36f805b018609ac49a86db052e4304127405b8072411a028c05100b601bc04182bb1ba9020e36886cf057101be02d80511c56018c0378e251c3a46240418e210dbe1b3c36d86fb0576386c70f824903fe089456a40839c4a04dc710804b1c5e1bdc1a386fb1c3607fc14391dd1b5d016e0288e2b00de38948c48e210dbe1b641ae8e190692020c02d8e331c4a1a0c33f867721a20fec55f85e280b7389470e805b0d0619dc10b844507f238a455f91c4842f018c059815500960d243d38223042e387c1b4c0692009085e02d820b1845020e03780511c4a1b6436f835d1c3a46247108e19016638ac0318155009638bc37b80930e8e21843cf8349010644cc06281ff0406386c80f8e30810738bc70c8e2b00b61b7436886d90db6) (ReplayFast.packedGroup 6 0x157a735c75b094d39a63bf8e6382420c1272fc5211c75397642a87ad2199395e1588e538ef2217c35d4e5180ca01a412682470c6e3882727c74b0f61393614f80f30561392614f82b09c8f1ca48844e43863e0cfa720d02f214d38fe42a87ad214d38f62ba85909c7701ac03385410a092f4e28a87130e1a1d6c5e94e2d80d6019c2918e2c9c73004c04a804e9c6f122c2544e35830e046a719c4a91c630ac4717c779101d38b624985069c571c642d54e298b761a2a713c30b00ca004c034801d207a239c12743098c5a082c18486210eaa1f12712c70f0e96163a711c5790d153886009801d03b92d361058b4d0c41387e3668710925f24bc31489329c3b1a6470e4879a0b621e2162c73b058938761628e1b8d761cee39d885e9c330a848344e178a5e13d270ac06b00ce384624c85068e731ce42544e0f828604e478a409f813e025414b4be997d21c326a9cd53094d383613881b903ed08ce3d6871104660ad2705c62d0416219488a8302837f06fc0e0868a9c1306c40fb4403888a0d9c1de91a70805381e22483670b6a0ef2701c5b50775380620584110a4a2e8a6ffc169015137f61ab833a86031b34180884e9bf717cc6744df98bda179c671487390e6214a6fbc48b09e937c680086b69bd715d42ca4de7882e10547824ddd9bb23fba008c0a10021375623086089b9b12f41bb86090b960f1a3d0c61b0f41371e02181029b8b1db43894dc380d209cc0544dc18fb20d326dfc049216936f602380269b771c5c3044db985220c2c31c807b049936de28486350c6e021a6dac255035208941094db1889a16bc1db4daf814e026c0fb801700a50ec622c83b0853705bc139833a852b0a6c04c82949b5b415c3ed4d77863e3fbc7fb906c9ac315cc2c84d5f8e361bca083c0db02610406083801502010ec61ba83c687530ea400c83b09aa71d6c3894d098a5e14342af4ad58c522b52660c49309690c1e18a830699130e8425a4c738d661342637c6b305cd315614f831705890dc634285a50b46011c1b883aa98730e842844c218f86415c8664c1b8a5a140a602c80b0f852fce2be802697df14bc27b4beb80be018c51b848b102a2fa640584a897cf1a5435d4bd990aa1aea5e9c8570952196c35d4bb5976a0ac25e8c57d0af6009a550c51915412ed632e86ba9753124c2804ba38932140a51bc50f146d2e4e399834c96bb05ec2b74b5384f619425a8c0f902952d3e35585aa969b1d543874b47a22a1dc25a0c6d70cae1aea574c865054244541844adb85420c2256ac06300c2188a55fcdd90d752a8602f805d0312052251cc8570d75188e2ba8622946f122c27c49d384e6424a4e0c04b0fde43ac39690ed000e07aa491c06308921e2a484c065017602a2476c01503b123ae292850691d3010404041a3881a10441b781a28f9301243e49033021d239e34781dc91b7106c01780d491af00d4040429381c20a4a46ac54909321402469c16d01c204c2468c639086d232e04d80990ca523262d78644918f030c45fc03b203122f624c85210a7e140245dc0db02cb0594098489d826242c407485008f4308943d045d18b9617443454875818621c61f7805690df11541f7848490db12cc1d7486b87c2014a434c0cb0531219e220878a90c709b404947a58f4a008407f48618d561c5c2a185aa90b305cc136835105a20cea428c50d0e19213629586f28e1709b40bb88e68327064c391870a90970d8c1da42bf82e60afa3bec19300ea1d043be484986e60eba423c1eb001e0eda16fc2df05b21a2a3a9c7530e85211615083029083108403a43eb87d60152122c02503b9090e12282430de50d561aa82fa907b095c2d8903f03d50ee63c687f1077120ee3c59170907307a415b911d067520de0869125025120a6414833a90631c2419e482f8e120d12415c039009d20a613d8608904716cc410c363076d207e355860884970564069810c848f092c3778246902f09ec19d480d86da0eba3d0c25503521e8410948058dae1fe63c3834c86e70dcc1b8868a8fef1c5c35585430c111fd6389876d0ab9120606484808fe71e24818810e85d71b0430542e385c619f417547eba1d20eda3f2c0d3021d07860b181e081ab017406a436b80960daa381c6c70e0505e602581788fc301846bb47df888244c23eac25922651f4e03191548fa3018c8db47cf889e455a10ac26304291f36026911a8f93111c74247bb8d8e44023dac6cd1b691e9e3668e748f4b010c0ec433f8d8e0cfa3cec6c720f1189636486248c471b2431146218d92188230fc6c90c3d13de36584f689e71b2c27941e9809607a203bc05d00ed084e03082128253017c094412d80be04b21dcc04d07710ede02683b680e7017403943ff80c60ffa1dac04d07690ef602683bc877701341dd412b80be04aa0f7c04b03dd07ae02581ea83db012c0f6410f8092043a1fec06307f901d602e807480f3017403c440380c6100a37fc6c70dfd0c0e366830289f31b2c27c44f58d9613d2184c6cd06110c1e3668306860b1b3418247018d8e1c023cac8590f751e4642c882e8e2321a4388477390d21dca37cc8510df11e0642887808ea721443a9478b90c242e23c3c7e10fbd1dfe3f087c88ef31f843da47778fc21de23b2c7e10ec91db641588288ed320ac40b475b905620323acc82b0eed1d5642588408e9f))))) (q (q (q (ReplayFast.packedGroup 6 0x286a4fbc9f7039e2812327c6af0bb1193632680a70c9d41e613581f69d2b096405b8e949267010403f45738d2e15cc2c786b68f0316d44994073828601ca0e9c7430f02074a83ac52b096941b6287848b094d416e37f8ff70d751df6015877c9dc7069c7714dc59b8a1592829c6730cda1342827c153209d3c8602e80631e41413e0598dbea08f054c086c0cf021901ce1168072a077149421a502f828602b403a477d82861df207ec02b015a03f2814c6850969409e27290218a56124425a501f8d5e134280dc22d00ed40662bc85a2a02314dc398875e89c31384238500d8cf21342802c77905694006344867d09a13fee35b907d05613fe60d5836a9e2b097487d4ef190e6396a775c22d200d3b9e01680d49dc707fc6e04ee1a216392271bc50f1c6d394e72990cc9dbf19741584edd90aa1eb47244edb8d6e19ac4294ed98fda43ac81890ed000a043276bc5750c521642769c5790b493b46306860b0af21422767c4fd0f7917863d682b48bbb178433c85dc9d97054c77940fd828603f2764c5751d8f163c35e4c89892214ac6444ec38d2a1bfa760c31520fd3afe1b383fc9d7b215475dc7ad055d39760e690a68ea7397435e40fd80ea1d4c07e4eb98f5e4332759c5150abd1b1635086c49d6318dc81e4e7d8d4e0bbc73e4eaf8c6e1bca752c0f7095d3a8e72782ae8fe71fcc0f74ea18f0e21ea739c7ad056139ae1588827a0ae209a731ce2f2199391e1b58e3b801e0ef270ac6370b51382e2bc85de9b83095c1b54b5d834e24ce13281ea850b00d41424927807642ba48dc461078d245613b9198920b0dbc20448f58d5a185a46ed08b03e92356277812c8fcb05643f248b380920584884483784ba07ba3ccc525080a2352069c15901a604e408b8836850b02e40294213809a16d4031861b0356084c0f588b30f19084e14282130f3222ce3a38644850b0a1472386448f8b063c20ccb930d790c2634b86990cb61c5c43087f70a860c3c13d830908321f142698c7111ea2eb46118c490c920ce40548c7509b230c446e8c3d08fa15bc0bd8a531332147445948dd8cb6195c28d862b1ce522ce07a834d0952202c3ed47c58a1614a4290863b187a315c7508c74883338ac5d643098d2e22cc6ca88610d321fdc4598c0b06721f14184830f0cba196c32b86491aca2b1c09083050f861f1c3bf880b0ed21b5c27c88dd0a4e14a46a384191a3923761fa862710c21fdc13d89330152150c38b865b09a6351c20c8d1d08fa15bc48490248833106425348b38f8a0c2443087f704f618ec18785430e2e1a5c34c865d1166301c46e8bed0c923a845ea8905066a2ef44c28a3b0242061483a8304920b14a419d80a9119f066423e856e91671f1418487f70c7622cc2938529120922ce430833906621fdc2a187171166026c22b819b0add22ce34984d310c20ce432e8657061e0c2470587c50fee09ec31d85430e2e1b3c32d865116ba370403288cf124e246c750891511a20dfc2538807116644547314dc18d261b3c38b88610a861fdc13d87c5067219445ae84d30cba195c18783091c1618ec70a8905920a34bc7508cfa920b1fdc31d8e3b10c20c3c34c865d0cb639ac07a8dc1095230144824e3b939e3a844db4dc19c7606146e04e6b954a3a845434e3b8cb6195c4048711095218ac07a8a869c2b3a9432d86570ade242481284310c4e18e41bf87131cd62df25aec06b0822410c206857f0936134405482d908fa1a2c2b786e71212068a3e2c30910c21fdc13d863b061e150c38b86990cba196c32b86590a4238545d188bd09a604740b783f508ba0c143e187c50efe1f0440587550dae1f643138b5d1c16189431582091d460cc471d856f02f60d3464a8b65191a02a4253807b21093a8e19d8b4917aa36e40544b5d8a861a645ae8cb91c56302a5aec8610a42150c187871716b90c26430830f0a861c5c34b86990cba196c32c86d50a16134c7518ba3023a0c143e287c10eaa1f641848b5d9c762d741a64e3b8d2638ec24c854317461fdc45e845d10c205bc13d88d309a20dd4054847d08153aa622e837b08153a8e751850f0a262a5a752c47d01513a8e697851d15493a8632b865907ee18ac74fc70f0eaa187a734c7490f5524164308543061e24147348e2b17da2eb42908ba3023a0c12734c861061e150c64e8521174604741828c22920b2184187890518460c1465ac12114d12416430830f0a8638ac5d68305024228ea184c8610fee150c74f89051c5628ec7158bad061e0c247348818920b3a7c43087f704f618ec65a8905177a192419c80a91972308c30f862107ee0fd41058c8d16ca14a423e807b0c7210d274fc7f70c7621847508331193a22f474f8cb89d431fdc31d8bed117a302c74fc3f50c3d0c2613d863b1c560cd460388dd175a1924054812118160c243108ffb169208246dc8bd4937b26f44a780f7152126f607980f91379163e42a882d0b1d052640881489d3b1aa43044e9b89223a5e359868a9d231c7481d4e8f806e0152746c3871d1715d42c74e338cb619747194e2b8d5a0cc47154e89893214041d884d09ceb15e473a4e878a1a14bc279439187220e7c0134e85862e0d32741c041010d3a062bc8e7f8786177a351c6a31cfb1c6c2714e7b8e1a415c1574e798a5a158273bc519157d39d630185a29ce70e0c6a94e6d9b8a) (ReplayFast.packedGroup 6 0x3482912cd9f0c5a2e6a911c65b09f12e565ca862b0c5a2dc2870d0e109e948862348ceca43f36743168b98a43b18b45a44489891219a490e4b8b8c5a2e2a8a4c635229148768b184b4a21b0714886521ba05a07626b3c6c70d96359a90cc1c9235d472636591c8a42f1f641a75215831248140a65213845a0ad25cacd1d0c662e52908c5190a2e2a12907c36f081d46c638a91b0981f1a5434c8c0ea41b36243188b94a3df47bc32b86631cad482e72d8ebba00621543338ebaa4131974751513ba2761af2903c187028d48163ba877720ae1b5c33182b0a407145c55f50fb8a3243ea8f8c1c923e12b760e781cd15b9480607981850f5d47fe29786fea3fb1ac42c0868aa3f7073c0e68ae4a3f347e46ab8513156547e62868519154d47de14f8e56a3eb11a42ae51f394be143453051f18d2a45f28f7cabf22171c3432e910aa3db1aec0e2913a9a371a5434b8d1aa3d7063c4ab4b2983922ca28f4c29f2285479e8f38a890a2e2aca8f3c51f0a3234428f2c3171fde45b442985591fea1e728efd1df0a2e146454151e38a2e146452d51e18a3e280a8efcd0b0a3e2aaa689d1df1a26147c55a51df8a2e146454551db83123a128d5c5230926011c02184b49a5334a42868513151d34a6694851915191cde39b86b69be318a46f88e8aa17f46ac85f86fea3b318c43884ad7839e073456b51d18a3a47428ebc50f0a36340a5e9c0f917a5474e07b84a8a38f1de48e351d18a1e145454e51cb8d2e2afa37fc63d0d361bfa8e4c48b1aa52f6614f884f17b1471e32e82aea38b03dc8a351c383121eba8e0c51d235146fe33686710bb12c660e48b189d37030c74d51bd9c6212ba8ddc7270fdd2b9e0e68ae697e716a42d283a517e52b660e68ad8a37303cc4dd4dc5831e3712711c6b31c453af675e8feea36f451415951b580da05328d9c80f0eca046a746c5f31d1946c63508608a35f0a7c1575005a00a1b5a8d6c70f0eaa46ae2bb863d0c3d46a607c9146a34346748cf8a7d0a2e2a3a8cfc5190a3e33d28cec51b0a2a14745404081807e020267eca990a3e33f2643cc870a3e29728ccc189100920ce41988350ef21d6c8cc82b2a33709fc12451479c66451a3d7c3170f5d466633484ac9e9f0dec2c14f3b9e763d3c09d8f10a32b04745d14d61839a35828c8c451081546363d987790eb61b5c33084aca3174384256518986ea11642054ebd853e3af274fc6c90aea18a474f51878af24616357868aa2e71b3c8b95181a19a0ac414f8ba6965b17e42f68b2ca2ff06240c289d497570a7c5d5517da2761aea8bdc5f314ed45e6208845108714306035802701fe4302881d10314c545d60c48952a2e71aac3454a398f861a5451c51718616357a8b7c71521ed45b618b911c9da33b442d4516982de0d028b2c0230032040a8b1c0ed0561458614f82b288f711ec054515f81ee0ac23dfc6950f7d373e6e786ba8f7f03dc3df46238c52188a8aec69d062e1c028adc37b0821456638b8e9ca2af1c6430451558d5e178a76dc6c90aee1a5c76d51538d5a1b0a8a8c6cd1c31453618a8e5b20ba21128a5c75b106541f6866907d1cb507060e081b30b4945261cc8e74a28f1aec871c8550f5a202487151458cd212a2064c0c90909450e75e86bc8f5f1ebc7244edf8e221c3442a90571dbe1ada8a0c189029940663009018a27f18f46a1513d81f203dc4ac513b8bc2215289cc49d0d1543fe0e690fea26f03e45515135893a0444639513381f203dc4a25131822244b624e80eaa25336b41a751278aea01be2fa806ea24b00640ee4d5f8d1a357a243c4870d7921ce43986baa2470c5463547f98ff2203a890c3990a11447e3bc82b09dbb3b747f7511d97263fba88dc3a52233075c2844f6d9eca3dc437e8f6ca22f2b3407c8d4aa21f1f0c885d0570561253607b80f912991ed618a87b4a20f1b1c38888551cb5440e0c389a4a20303e487fc4af1c5e0ad287dc189028d43e604c80970442008409850f78d4216aa879c189197d43c62bc8e889dd3392c774855b1dc943a63148d70a1cb18a469f50e38952438633482b095d31b3457450df8d8e437634a8abe9bb3376435e50db91a61342109c255042537362618dcc9aef1a746bb4e0188ba38022b9c5e70ae501ce05980728efb02b43be50d7816e0a323e4c1610f91232622688c8907b080c41e501b805a406a74dc26b21a923560ae88d49d1b18a47464e038d223a6a6fdc44d1c052fbe2f38dfa908302c442047e18a1a2fba3efc25f0fc11f5605a87de8fa702cc3ea47d188921f4a3e7c4450fa11f360b187ce84c309843e650b7837642da1fec43d07f940be015902e9bd718a46f5491582e6245206bc0c301ad434618b879c97d7143c5f550bb8e3242ea832c71520c94326206840b092643061b784b4a17b017c0308adaa1770cc447a50b984d607ea85bc2cb03f142d60d881f8a1671a1c2ef50af88ba09d4328455588c605dc3848554906f06ac41b50ad8a962e8a855c7170b554276287909ca14342846c4862f1a39428631586291a29427628e851b14fd426635885790bb13396061829899c333946fc8ce091af02e446b50958926140a849c171020d42062899080a123160401350898d2a424437f43fd86ca10541fe50858b86246a36cc1b90db100ce01983d10b160e3250dc0e115c127de4fb81c9039a)) (q (ReplayFast.packedGroup 6 0x4d6e0989355802a4d529acc2a706094d5e0b88130a2171b1c885506ba0d60c1299ac047004e0e5c99a4f338886113479950a984b642a486b535580460eb29a9c1171e0121c60628870a6a300e40ee81d90c6e168a9a7c5790c0216929a6c1b904e207d29a5d09b007202640275041806e410239ec5b116ba1e3439e85fca69327041db93478012003c1b55345a68a32b44d6818714d94d169a28ab5030a27729a2c18f031225629a1c62d0c894d061b7924a8abb113c221855c858f012402582c6a67f14842a08502a67b09e40fd533b8a3a2afa99cd0592101482629190ac9d773aec32c92089d773aec35b5337887a11ba99ac04703bd4cce28c8e6c86f71a14281850706f6492a998c45b08114cbe2898710a65b4454182532b808e4ada994c5b50b623f5a993c62b162121e634e88790f3900ce20a803291c303140bb88e0a64b11141b383b4a64705840875313a6261f6284ac523212948f691e855ea6430c3c91e4deb839a37aa98fc515228d4c761508b96a63741640a353198eb243ea98bc311261d4c5642f878710ba1db40c88563016e0d3a0f3c1e70b714c4e3e0930ea62303e4724530f85420c12986c2a705854c2e08e87a6a613147425753078f5a1b34150866b0e22142c2444e1b853e386c16347398e721ada966c6b1259e1a1c17652cb84ea06fc11051d18baa4a7a039c02b00e5435e12d90d6a08f045c823519f8a3a467a694d1d11a51446e31c911a9d1718a47454c398c6a30e280dc0af203543de38a90f6a42f14849654ed98c6e4b3263cc6c718f1078602481e08867012476c443188661bb421852138b6a1fac3c051298462484a119d129219908c636982310466485a909c7110e1a1f6482b9213069d4c16148828f01514c0e288870ca5db1c5c29092eca603061483350f78d42182413d90f6a5ff00dc02952fd8d52192c30b52fb81f2433297cd08125ef41648664b9397261ada97ac2a125e703cc72b52f1880a1402833c513091603d4254906721014bbe19a833301514bb62a0856e9b5b36b495652eb831214642af52e98bf22cea973cd9d0c56348a972c251049e0a3c11052e38a5e1e72970c06500d610da96fc06700d6141a96ed2a125494b6e33d867d01d54b662bd83970b454b5e2d485a50af60eaa8e4c50f23914b56343867905cd4b4e2e9868aa5a30c544bc4cc5998a145428d8cc6a59f1ac42ef52cd8afa07542d241c183820882957d2af1985494e3599252846f082c11b52cb8a7e2e8a734ce690c414b2615092c0a58f08941a54c798d9a1b2463c4c5b8d961b3462d52c5872e125425a52c3a586313c2888c34a587143428b8c32a2731abc89c52b780d64ada95ec6d125794b0618a8304a57f0bec17252bda5423a5a95dc26904393a5e24c8e96908300bc42052b982da038408a48ed804223b295bc36f004d4ad6139822089db1f0442784ed06092c1658281c916cd4ace13b81f6a5631a7462a52af98fe0c4460a52ad862a0d32955d24b0a0d0b1634a82c517cd4a6e35892a10d154a3e947929a9b8b145c6e252a98392429a1a0c099012e0d02953c4b7097e40b2952c6b322714a8e6048abea5430aa495044c7898e12ec34552a18556009a94fc27903ed495634a9254a0b71a5482d529d8a2e4a6294dcc25063e2efa94cc4690ac94a5e1c892958d661274155868aa5270c54181529186222672081c04502054a3e18b8315175d044e0898c72a51b037406f868aa517126c1be528985420a7c5d252879c7e396a942c49f08154a0e35785daa50317cc5e4527f8d2a1a64609520b839e482a93ec2fb05c517a62f48d98a4f717cc2fa8b06a4f309b41a152778d2a35aa93ac6b10bb5352636386c91a912b66697851119f5138e17884e288fb073c56c4471911e11c223bc47d08ee02a2939cddd21be300a904d2090b214246357868b0aff15fc8484393872612d2751c63124e521ce34a88729bd73a8c6f55273839e1c34932c79120ae0ad415780ed0cce499425a5271911e11b2937c0b708dd193e343864ea4db02dc12d900697b31a645ec526b9c5e12b2928d2510f5549a61c4838719952c8658685111641457e14f915e95cf073c573514581ee1c34834880b2289499e28a80f720094836906862d0c522e32932c37f0b29442e8858702a4c714343885061a0c238da930c1cd15c5497e26b8c949c7b3a8c71e4d5b8d961b246ad4d658d961b246b2525da0ee36b66d682b0a4b71eb43b0447b83ca16e223ac47508f549660e78e7aa4af030402b48dd84f2237292ac6bb1fee1c02206c45b0819494e24d868aa4a3417c27a524f8d961b246824e3181ee38c471b4dc588d23712926c3910b45492e22d840aa49315e4920524781ee38da73fc6af1cfd49167f9864ea48715e42d352418786193a91fc4f5247b14b42d55051a0a21aea5b5cb6b0c6618ac5bd4b6b99f218b45b5523b802e00941d5523989961a2a711c65b1aa5333e3478e22998b331428b8cce9acf1b246b34b4196821de415786630cba2afa70bc48b1c2d48de5ca9228a46b351c3168b7c9a5b1b2c3648d2ca4672cac2fc8cdca4630a7c34c82c2a45f355c2458d3a98131a5434c8697181148b62489172a4570c3c2d54b4190be2d02914c6bd10ae450c331870ca2f345e421b522786de102a5cbc6951cad2dd65cb862b0c5a2dd25cbcb970c66) (ReplayFast.packedGroup 6 0xb3c780436586ce0d947838f0507b20162298c0611ff1084e2608ef2801f031400783c909d5003e00780b30df63bda007c3fb1e1e099422685b50e52003c42186470f46031413f9349051a053c18d8f030a622324786921308aa0d9c6e182131e111ca610181ff1e1e3be42b683fb1e1515b614590451e1d09f63f587fe801f16d422690eb22220edc00787808427114477f8efd04ba06ac2da81eb22221e8c3c68747089a18ec0f1806b018a00e41fd8f0f0c8e084c781827d0fa61bf40548ef702d63c32109c44d04263c34240902b1ded120605981570439084e109902b0e523bda10cc445087e3c24785806b11c1084e12a81ab0b66080c0f5878d0fe20184145844d042608647858f090166115477b856d1bf60f241e68481084e3c12322c7491dfa3c543c687470c8a186c78484fd20851d2622f81771b86030477b81530e9114c612b82030b6223240f5878d0e561fc4227821d0c8e055c2988ef708e60eec7858f0707ba495a464c1a503564ad477e483d889a113c783836b897a3c3210ec5b10406086403080071dfa20f413982230439086612b804b06d6401c0d281ab0446086477e483b8826102a3ddcef3099e3c323a4c4cf1de51ca60a7815302a23bcc77a80e11d9d0a2e12d80b7087e01341e78f330e52435c10182051e023bec77c86fb1b163bdc7818155051636c41b0800906ce3a5441d8f090ab6104c9258f0c85173ccc39490d7040a3be478086fb1dee080c77d8d8b1e06055405b825b0516088c21f804d21d643b403086d91df91ca63948203040a3c0477d8ef90df6362c77b83491e051ca679985af079e096c05b843f009a36a414487bb076e1fbc87587270e521ffc2fe85ff1192191c9a1926f08e6145c8ec886510ee1d2456a90ed063614c483f47bb84b602dc79982890b5e0f3c21f804d00120eec3f790eb0e4e1ca43ff90ed0bfe191c9a1926f08e60c6c29885170f753cce2d783cf087e1e8c3f5d0eb077509862608f0c831b0634787820100b63be20c6d3c10792231c78283e307e23c1c79985b506c61fac4638f0501860184132804b0b6a09842268363056e063477b8f0110b23c0c02b83c907e20edc9d58f0aa55f16d41b1844d077938a6610930e8b83170471443d787ae4212891d123196132ce6018cb3062231b260fd2af17720c7c60f52af862e0c545d344c3898612e43455291930e4a444d64987a5a2261a730d28f255d39667f78c029b67398472c84211b654f3e64b80f914d54f3689e89c6a7974a84637496f92de03cc07b8a1492df25bc07c893e9eeb379c7ba4f79a7963de420d8f0aa797108420a8f08a79300641e34105807a041299bc415266d223e447846e801b36fc219800d07692a4e4a880f715254b46968897a92bf25944af49fb862a0c5c5d2496592ca063c0c389fa92cb2bfc0c28a0292bf25944af818912794f1e0738130a5ff031497f4be597ca31341888c9896032b5c58053c5831e36b29e1c0c300b14f060618056a77f06248405185892246129dec51b157d23be36686c911dd4e1e07c9386922318d448853bb891603d4254492181e647ba488c52b07424b82487c9211222143448749218a22145c49053b9854238c2742ce8521a14ede009809500a53d4e11482271ea54ed61988860a33314648cc4dad854236b29d9d0eb26494ec6185824ca16719f485953af9df2162c78253ada1d60eda9d5c7f126e54ea688a930ea74f12642334bf38c6a2fca9abc6350b4540a629583a1205230e288fc6c90c56147c38848359d1637c441a865d223d23ae4758a4b0a2a291a475c5190a3a311224fc023093e23ac9ab8500a74b324c28c8a5ca7472a6428a8ab2a7431b549bec5f526f935666ac85130a1e291a6acca490a3a310a195c6cf0655313e6ac8c4f0a3229226acc5130a1a292a554caa90a3235628f9d1f30a32144c64d539f8a2e147c52551198c6e0e9c88c539d8afa075461c481f8a96207a077c2a501de0ac29cdc5190e214e6618a931325594e5e1c48e8a92fb25f407c8940a72b11742804b298c5e3aea122c047048a0eba56ecadd16522e229c9c667055d4dfe318937ea723095c0f5538fa18a1f8a5c9c69917252036347869110194e36347868d0bcd42a605b90a8a7171ac41765283a50645541e1860ca7130734943447b8d3e11ea8cdc3111fd60d2c104919aa70f147483450dba1b6119a9c2c0ed0ea54e0e4759381a12614029bfc1cf1d754df60e68ebaa6f718dc84753798c6e169296ed2dd004d4c3635585530b551cee18f86990bde1afc39d8e5a8d7f079498642a385460ac21aac6bf06a906562ad8194a4171a54318920aa6eb1a4436885230de5021e2978ec2806b00d40435365863e0a9c1814f13a6ea4d94789503f845a02bc81f53778c6a16a206fc0db01be140a9bac1431e254dce0aa80b50ea14dc6326865108c616aa9b7c27504414db69b68fa31f9207fc7da536da6da08141008fa6a6db3e7c1018f9a9d431c6497785aa9d0b3a84742536b8a3a1c429b3c01900a53c4e78b81391e254d9609f8f808bcf179c9b28b3c8bcf4d9c2f38b2ea6d307340e48b448bcf179c59b53678bde17d46c353659b1e17ac6cc42d58bee363a0e9c02d045a074c80d41fb83f607dc16a908aa6c714445525361a51a03fa9afc1b90b8a07da9aec6b50c19120e04b80a50905))) (q (q (ReplayFast.packedGroup 6 0x99c83f425fa06a094c0668021117e115c230846308ba3c2c7838f0d1e12097c0fe82b70fde0b74779932320664c9216ec021206a094c12f81fd1b56369c07282e105ba3c0c96588b284bf22fc32485ad08ba3c242318f0d08c23c1c81a8253019a008404682211dfa097c7818345122a0adc3e48ef2917f40d4129801b0042023405482211dfa097c78181f7117e362a84bc5cd25a540d677d825d1dfa094c807c02104413cce8d882f89b63055c79948b384be3bf243ac44304ce43b2425cf07109616bc1f98f0e90973c1c1b1843f07920edc87587ff0fa91c9e7828f0706c610fc026806b079207b4046845b10963c443938ef7018637048c991a304da3bec77e8f030b6a05549d68dbc8e4f0234063856b0e4e0682425c08d08b6208e1378dc08e0b1c1480947ed88c202341378e391b811f2e12b80b302a6069c0f587890e5a1c9425e8f0d088222cc2ad80631e12410c382c4e70a6d0bae2d685b31e1e0fcc17543e584f6030c87a42139df6069c78387810f1a444439687f1089a09942da804b00663bdc95783bd1e0a002401d83e51e1a21c478581ed042644221f2c0331dee055c87680ab00a50ca6137870484c709bc328417388660ed20b6c08d04a6096c0a7cdc11dfd027610082031df2100477f40918e5a20da046c0911e1602342208f0d013a12f4783408d82e602340488f0b03da027478383291df6053c04b83e109d64f0477c8ee31dfd02360488f0b03da0ca477d805f011a3bd40b6816f1de6001c78141ed816a13220b9c5ad013a3c1c1f0809d1e0e029404b9367078d027604e817482cf0f2c425409d81223c2c21f809d1de605b477a805f029e0ca477d804b02ce3bdc05a81731e06098c87690eb02ef0f241f983e91e1e208c782409d81223c2c04e8ef7016a10fc1948efb0096053c04b83e51e0605bc77a805f03da05dc87690eb077617fe1e4805682ef07b40488f0b013a3bdc1f28f0302ee3c342ad843f06523bec0a780a504ca097412b8f111dfa3bfc9e083c907761fb4392853b0dea459a0f6c3291df6025c0f643e581223c2c04e8ef7087e02d41948efb012e098c00381ed8b662244787409d865217fa048c09110ea3bfa048c1ed1e1e00cc77b83291df6053c1018257016602741e483dd07ca3c1c78285b306c64d241dc8090813b0ca477d81ed1e1e080c04b80530032005427581ed1e1e42349d7809d09062fcc59741ed87e205d604b8056812302441948efb0b66112c0f68f0d02ea05dc77982bd1e051d1e05984c980663bda194c097112240d47888db1012e3c3c1948f070b5e1d1a194d00f206a028c0dd81f700521ac42e78eff1e023c4412d80331dee0adc6d8814f1b56369c16782cb1e061a2c1a487d30f3e1f2c19486fd09923c3283fc6471e0540d66d880970146428c0fb91d10b5a171478387479e1e013c02b803900760f2478293af10e20d8c785843f0e8d36c66d8900f812e028c86a4db1812e224478780291dfe08144158ef891931c943f645278a4e12d23f9c4c51e0d1c860048efd077a16b470645fd856e07d2014c0c3009e00cc77b90151e1e0064014803900764ebc4388f051e1e3c2c1e880331dee030c02b83e11e0e10fc1b18db10fd21fb43908725071a104c7bc924b081e3c3427391d4806700cc3f98f0711263c3c37d8ef90bfa210e4388f0a8fe70304897473d87ba4d9c80745ff9df6224c78780c10bfe3c443f98eff00b6015c0278ef9079200ec10093af0e7917fe77d85ff1dfe1fce4498f0f040600ce4498f0f018221c402b86fb1e160f8477c80331e0d17fe1378842806700cc464400ba37617fa003c15f00920af400290ed2196444400581ee800b001400387f28f0702dc129827704e63bec77e856d0e523be478a8783042140ae2d683c907863c1c02690eea02f094c135826d1df63c0c0d582bd03de083c3f2501582a6055477982dd1e0522fe03085d51e0e01342e28f0f0156026c04b8099012a03140608dc11e163bdc77f843f04aa089410288bf200d3fe613b8dab1b4e00840738ff90d164a9435781fc9ff3008413b85cd0c8e07f2799c441229d3a561ed8f0a9b173c046c58ef89b870f8c2e48daf078d370606180a89b7b018412f90ec86e70dcc6de4db1876e36c42d685b31e223bec84b929e9b5302dc1e587ff266d23863f788e08427054c10948e1816a013421e806302163bfc45693b321da22fe0ab815304263c32456c25304aa095c12d8efd1df64d7c78847ef87960a4e782803b079201520dec1ff034e095c21f804d016e026c231845d1e1a3c2403181bd1dee055c6e090ed0b6643ac7879325079622fc78241bd80c610fc02688e1264a1fbc875872d21da07a40b0815d056e3bcc1498ef48377369c6d581bd0376130a10cc44b04323c32421c8ad0e4f0d6478045fb802a40d2019c36311c210fc1da858b06c61fa439080330bf63c222fec2051b523bfa2fdc7ef0e4e23842fd8da908ba3bfc2fe85af1e2216cc77d827921d638e421f804d016e210c06080a9029e05a487682591e051d1e3a383b69b533c042fd826f202d17ee1fc8f0506c62384788828b0b5e36c477f87ef00b61c9c9d785fb0d6a40547804ad5816e11ca470c3cb11930fe478248438b5a018c78480611dfa0a2c8578f108423089410847eb85a63c023a4c44d07751d1e8dd85fc8c8f) (ReplayFast.packedGroup 6 0x4b477f85c11e0e056478885b5042a0574779816104be03340f48005219508660968eff0b823c1c0ac8f110b6a0854296808d056e3c041a88f33068508560ae8ef3019a09a41368efd1e060af4233932282b304b477f815d1de6058412f80cd011a09bc3f581ad2196056415b82bd1dee37f478141ad804201844594159825a3bfc13787eb02ba3bcc0b0825f019a36fc8659353057a0f94781412d82ba3bcc0b085c11e0e012412f80150e8e04b4788815902ef1d443f8817700a905660108158825b1d1c0ae8ef302c21704783825f0b6a1ca4096415980c24dbc77e412d93824d1c1de400f825a003c788801b011a09bc3f58dc1001e3c440ae8ef302b2017c2e08f070092097c21d845d08ae1d447848f0b0fe206b2096c00f1e220574779815900be1704783804904be3bfc3a382190ea21fc4096845d08ae3c2478581ad86ce1fbc1da412d9dfe1d1c0ae8ef302b2097c02f804904321d44398812d1df6085415e8f03056e06b40078f11011a20bc786834502ba3bcc0ac80230dea14f427384ef123508660ae8ef3025a3bec10a82bd1e060adc77f81ad001e3c442e08f07011a112c4178f0c842b3bfc0d685c11e0e085478182191dfe1d1c1934215835a1d1c0968efb02ba3bcc10a85c11e0e006c04682e0835b1d1c0078f11025a3bec0ae8ef302b21704783825f019a008c053827b04ea3c0c77e82bd05fe06b46c58326801f04b477d815d1de6056402f85c11e0e1134149800f1dfd0a4e14985c11e0e04b477d85b502ba3bcc13490171df90a4e2e08f07025a3bec2da815d1de6023415c82930e8e07a477f82bd1e060cec78042938b823c1c226812d1df616d40ae8ef302b2017c024825f22121d4439687f108a23bfc394829288a30574779812d1df6114478082bd1e060ae4046833a88a317043b58f0685731704783844d025a3bec2da815d1de6056402f825f019a0adc86581e98b823c1c0ae8ef3019a006c04680ab03da02a4785845508a23c343e48f08825b008409681e90e8e41e477f41e9823a04b40f4802105720c9a0f4c5c11e0e0574010844d1e2209e40f481fc825b008409682dd84ee191c0fa412d917e16b478182dd1e1e171409685c11e0e3c443b5c44d064f0574779805f02b2033412f90ca825b17047838f11089a0574779815900be012412f80cd0046008415b83271dfe1d1c0fa934d203a1d440538efd219e1fc417f812d09ce1044784836707790b7608e85c11e0e057400d808d0bca1dac13c82dd05c310ec21f82e085bb05742e0811d0bca1dac13c87eb1de6056402f804904be2e7c81882dd0fc91dae96d864f0bb21a14075433b86a20cea2e0c5c10786005402a470b818a12f478584411e19194e0ae8ef30036023438580cb1e06464c15e8efa8b83008c30e8015013621aa233c20f106d0c9e13582dd804217f215fc25f019a008486582b9856e07e20f4c2ab225906b63b781ad0f2e1dac88881ab057a1f7c0f48283064d05760ae80992225003e3a385b51dc63be42b6800f1e150a4e71d878082bb1fcc0ae8f11057e006c04682b9015202ac16e8efb01c23bd402f825f0b6a11340198ef702a22704723415d82ba0ae4329415d8036023415c80a901560a4c78182dd1df6012c0708ef500be039412f80230dea1c24786815d11923c2422384ef173e1c9429e42bf80360ae416e8efb01ca038c0118dab1b4e053c78782bf1e0e0f7c2e342bf85263c0c16e8efb057e119c78842bf81c6039415c801b1b56369c16e8efb029e3c3c2e0865085730a4c78182dd1df6012c0708ef500be097c00d809b087622fc15c87d11e0e119c78882bf08c6117448a8f0a88cf1ca423347d185ba3bec45f900f1dfa10ec04d804b01c23bd402f825f08be11642308f0d1e123c440ae84ef0ea202841b2c3650fa1119e78088591dfd0ae68078efd01c23bd407282b91e0e117c22c84611e1a119c7848f1109de186c59142b991aa3c2c16e8efb117e403c77e843b0096038477a805f04be0ae4788846308ba24567868f0902ba1fbc8e742b9835610ec0708ef504be00543c085b50f1a14c43f8815d05723c341b3845b1e11235645f900f1dfa10ec04d82931e060b7477d80e11dea097c00d8453057e11547838f111e1a16d40ae8530917f07b442142b98876026c15c83b68527038477a80cd00420a4c45f8adf122a118c22e88d51e19245645f8adf05261fac0708ef505ba3bec07280e3003600846d58da7122a16b42e885c11e0e3c3c0a788b302b6097c066802305fe14c46c5c12d088a139c48dc4111e11053e0468203029d2456328829291ab3c2446a82ff11652326208840b0a4a140a45fc2930fd6038477a815b05ba3bec025805f01ca038c12f8023173e22fc78688c9087e133c78348c98526038477a815b00be097c16e8efb00961fac5cf801b011a10ec170c2e1015122fe6d58da70882112c78385d11d2a246a3f5c01b011a02ac0f680a908ae3c2a149c0e11dea0b7477d801b011a3c4414980ab03da02a4785845308aa11447838f0d1e1213bc3f548b384423bf23f5ce0711921f32149cf1101c23bd40ad82dd1df6012c02f825f0fd643b487584c51e0e4abc1498dfa8fd7038c070844f089a3c348248f0685bb1fac16e45d78b9e175c34542e1818a3c2a16ec02103e9097e81a8253004207d481a825f1e22)) (q (ReplayFast.packedGroup 6 0xa40478eff0406081477d8ef9007206c4013836d06ee4d42047c029000a3c3c71c816d00663bdc04680c3234637048c98efd04da3bec03081ab031a3c0c025809d1de605541ee82bd1e1607bc0f6911110e900a671c808d00523bec0478eff0186464a047c0291df606ec0198ef705ba3c0c0aa834910e23c2c2218f0b118a230c85440299c7205b40198ef700523c340ab808f1e06057477f8747026e1f4a0aec0291e1a023c78186fd00663bdc0ab844f1c7205b404680c323463bf478a85310f1207b43928f0b07ba45dc242408f889e00147878e3900663bdc04684811dfe09b46e040299c7205b40198ef70052023c0aa81511e06191477a4029800a3c3c71c816d00663bdc0148eff0e8e04dc3e98f03107a087209bc04b1c72003c3d1879f2222248c0f58b5d1e12069477c83750072009a014ce3902da023406191a31b823bf41368f151e061e243928137057a00a477941379e2a1e148d280c3001e023409b817302f205720b9c3471e2a1e1487e81ab062a35bc1118294826f003c046813702bb3bd43de84e709fa0d9478440e980663bdc00787d31e062b84780400784ae10fc1e785b315aa1ffc8759111108d00160028f11000e3c1c1f19085001b006402a4007800a3c440858eff115a21c478581ed00663bdc0748ef302a6012421f83f3000e4d4c0e390451e0a3be41e5800d21da43ac0bb81b905d63bea006c06111823bf40ff8efb0b8a3832003c0331dee03a477988711e1607b40858eff115a0fcc21f815302ba001c006415d82163bfc45680e91de621c4785843f00663bdc0a981ed07e600240b980078796071c782400582163bfc0028f0710e23c2c0d68efb0e520572002c8711e16110c31d810b1dfe22b40f680331dee03a4779815307c63c040fe8efb04260184031805f1dfa3c2477a83b10b5a00140038f03097a0adc10a421386d621c478581ed088603a4779804902163bfc45680331dee054c3a8873107c6156c270841304261c14784421390e23c2c0e38de683fb36ac6d385c91b8642dc0dd837724a607e2074c0e91e160fc4062805681d300cc77b800f011a03a40ab81511e1a3bd42678f0711c23b3c78440e984c2131422080e91dfe231c78281bd03da3c1c1e583630fce0ed20f4c45d104503a6007808d1b56369c0748f071e020f8c02b811500aa026c26682cd0032171a074c0e91e0a00ec1f541bd80663bdc2ad826081d310fc45681ed07960d8c026800f011a0ed487590ed00be03a20dcc43f079620820d6c3f300663bdc4708f09087e042c02b892700aa05dc77f809b1e0a006487583cb0ffe20ec937415d9e0e0a2c78783f302ba15b41098ef882bb0a2c78783f302ba1e8c8758177887e015c493805501323c1400b83cb06c607dc2d683b682bb00cc77b90d70fa60d1c7818f01059e2bca0acc0331dee10fc2318f0d0fde156c56a412d9e0e3bec0968ef9037a3c441458f0f07e6084a096c257009a07b421d856d1e2211742318f091e1a018c1b387ef2186055c264410f9dfe1d1c23084591e223c240fb81b103723be477e82050f4103a60988ef4819b170c328409186da0f5a014c00f011a045426782b71e1a1bf43e6817909ce00a2044c1bb03ed00a63de8ef48037032c194400f80461704783800f1dea006c21d844b088a3c3478484fd0821006e2648029035a04b4786815900363bec2e08f0702ba3bcc024825f002a054c0bb402980363bec2e08f0702ba3bcc12f8029011203a478885b5000e3c0c13682731dfe3bf439487831e2a3c2c3c687f11c0e4abc784900b1e090226053801b1df604b478685c11e0e057477980cd011207b43a38f0b1dfe194c1378269021e3c4477e875d0b6a0242074c01b1df60574779825f019a09ec13a8f031dfa057c15e91cc8053006c77d812d1e1a003c77a815d1de6097c06684fd1e12018c01480e91e2209ec781815f230503a6014800f1dea04b478684fd1e12139c00d8efb0b823c1c0ae8ef304be16d400384031e06186c1398efc8053029c0968f0d02ba3bcc066808903da1d1c7858eff0ca609bc134810f1e223bf43ab91a501d1006e00d802904e23bf4030825f04d63bfc3a3815d1de609dc781815f002a40ac02a40e9801e3bd42e08f0709ce13f43e78f088053006c1358eff0e8e057477982771e06057c1388efd00c20afa00dc12d1e1a003c77a80e901ce0574779825f019a00846d58da702b2006c7889097035a07f415b90cb02be3fe4781401b83d2003c77a80e90b823c1c0118015003600846d58da703ea07dc94d85bf1e1e00a41458efe83d304b4786801b011a3c2c22a80c50151056600d808d015607b405484551e1504b6010812d1df6056413b85fd03d1085614d89d30e323a720f4c12d1df6056413b815d1de6058412f80cd03d2432c03089351df907a601081e882b304b477d802102b208543a38eff04d607a60f485ad03ed085678182150b823c1c066815d1de60564991875f0fe2434c0968efb02c2003c77a80e70092097c01090cb1b7a002477e83bd04e216b463781fc842b170478380cd02ba3bcc0ac93230ebe1fc4869812d1df60584024825f042a432c6de8720842b003c77a80e91b56369c3a38eff04d607ec2d681e882b304b477d82b702ba1704296800f1dea03a4010901f03f104b60ae8ef3025a0af410c8f02825b) (q (ReplayFast.packedGroup 6 0x4b040a78db486d710fc23743658e1e1b5c3a58779272616421adc31521be2f9c439885f0ab20d6a1b0c315068e21ca1adc78725590cee43c887710f61eb43e08787067643321a3c52d0ab22e8c08e939886871a7418b829f0d8e1c4436b870320d21ee43ec877f0a5e315419dd2ad01a64b02194ce3f17cd0c9e28a8abe85ff14548a242eba4d233441c28cfa85cb301498742e18a2e47d216ec0f301ee297216bd0a7056a03cc07b8a46859b1a3c88d92bc857f1aa42a286490c110ae61cc9376853704c409a81710a010a4e010802524762fcc1d7428d952603e407989be85171474880428988721494208843084fb1aa42d54275905216aa138c5a30af645e2134c187253109869c08e1084bf036c3de4253a4b64332113d28f182908766168bc5262e3202025c04b043a08962f98b2c843b17a46c741ed839a07b415a42198072015210ac6cd157d084e1c48dea83fb0e8c83a41ef8cbe400a0f6ce4f0b2506f60de927683d73f3c7df82ff1f0d07a607990688397147407a8be8837b0c246aa41bb8aa6044a0dcc023003203fa0d6c0f701e62a5a0d5c0f701e62a320d2c3df0b920ec2047c08f1e4e3c741128f22831b03cc56641798dc61bbc1ad417798ea2b1c97a8d9c82e7124c34a84b506fe37c20b6c29f25e5057628e80f91cc612ba0acc6370a1105560599006829f072c0944137a746147428c8d3a817f02fc03f412d8d0e19e4172410f84f637fa074c98725220c5c18f8988811f023c7de82291f41023e11682271f39023605a88668113149421c404b99c22fbc6774033813207d2014c4dd05f5006e2ad853a801f4d3439a824e8013422c0fb4005803616b4004800501d23bfa002c009003616b40258f0700523c440028f0f1c7202340078f0b08ae42340548f0504f209d41e683631df63bf410183b91e29003e004801b0b5a012c78380291e2200147878e39011a10fc1e7808904f202a422e81591e121ffc1b393ac8013006c2d6804b1e0e00a478880051e1e38e40078dab1b4e026406180c51dfe3c2c21f83cf011e3bec2e98009040a3be47808039213606c41658027212e0dcc1b083791e0a0edc78490eb1b51002600d80051e1e030c77f80c51e16012c78383cf087e16b40048ef3037a00ca004c0051e1e030c77f80c51e16012c78383cf087e006c2d68009006709f456a4009803600a4788808f1df617340628f0b01863bfc05585ad00963c1c0028f0f00663bdc6d58da70aae156c786800904aa096477e8f03269a155416b8e968013054c1e7843f009a043c862878b00120eda087c153079e10fc3cf828d031e10cc1dd408f80963c1c0028f0f018a3c2c1e7843f01863bfc055809b0132006c2d68e3900663bdc0a78257021e001a00dc04b1e0e00147878e3900663bdc0478efb0b66006c04c809b0156030c062814f1dfe3c2c0038257087e0f3c087c1bd1d964d2200dc04b1e0e0014787808f1df616cc0148f111c7200cc77b808d0112006c77f40899df6012c0148f11000a3c3c71c808d040602240548457025a3c2a044c0051e1e080c0258f070b6600a478880331dee09d413d8efd1e06022478a40e980963c1c0148f11000a3c3c71c80331dee023400dc01b04de07a478580a91e1207b421f83cf08c60d9c78683b70ab643ac3ff846d1bce029e01d804e811f00a478880331dee09e499e8e0d253e382480a8efd002e3be4027806100963c1c02680051e1e02ac06180c51dfe3c2c12a8225040a10fc803404b80523c44047804b1df606ec94f404b800a3c3c0148f110fda3bfc02580e91df208140198ef7014e200c39787d31e061ffc88880990e8e023412b81a7107103a601c83e100a9029e04780051e1e00a478887ed1dfe012c0628f0b0e8e1184053861c811f001478780291e221fb477f804b018a3c2c3a38e39001e16b42ea8efb04ae080c04787a30f52444439581eb034a069c77c8039004e029e1b683751e0a3c241e89336811f023c77e80291e221fb477f80051e1e175477d820304ae16b402580c51e161d1c0198ef701d20a247798223014e1f2c77c40a78072427a047c0291e221fb477f80051e1e175477d820304ae16b4025874700663bdc78a91110f4603a477981530e1614c2025c0291e221fb477f8461000a3c3c71c80331dee0234054825304f209d413d8efb1dfa3c0c10181ab009616b40f58089a2221e8c3e9404b80663bdc0148f1104f63c0c0aa82751dfa01843f68eff000a3c3c13c8efb0406012c1298747011e3c2c3e987a30f3e44443c586f708820af43dd4029800a3c3c01485af1e0e16c477d85ad014e026404440a7800a3c3c01485ad0b5e3c1c2d88efb07c202760298daf2791023e062873c8053210c0148f07000a3c3c1458eff278200a478380051e1e0a2c77f83cf03da00cc77b83e91e0a06e442590eb1e1a1ffc39393371e1100a60028f0f0052026c22984591e163c240478eff013a0f0420080591e0a10c46f39243275e0f44664409d80520014787808f1dfe029c1f0809d1b5e3bea053cb3708b23c242298f0b0136001478783c1080201649d784311bce490c587408f80521164784806300663bdc22f8f0d02ae114c785855b03da10ec04d825b011e2cdc46183c109c201646f3408f84fe026c05380051e1e080c1028efb1df2043c1e084ea805300147878e39001e) (ReplayFast.packedGroup 6 0x61c83147bb9e861e8e3608f4c85831b5416087a28f73295c62691c118fd1e8e19e8101033e1e5c3d18bb1133a4d1472487a9a0c61eca3d1c7970f4625e44c891c312851e8e3d08f45062e2eb23d0c18f030a292a160c33d09b60bd41608ba1175e1e7e3cb91468583040414f87971e6e3d9416083171cae31fa3cbcc4901f2294a19dc311054e0cec868478d977218a45dd47858a5a465237bc5cb0ca11afe6cf86291b2116fe5ff8629181507ce873875c81fb135c07e4177995e18a465c40fd8d7e1e6437884d509321bac37280fd02ee152c904872911a637346394177861603f43c486df0dd61bc435f849f0dee1acc24c92df0b7e05dc0fe865f004e4a849e582e901d607cc8b4417781da05da1e9c5d705d105de18584d507a6134c0bb45bf861603f43c486df0dd61bc435f84d5093e1acc1e9849925be134c32f8009254207f407681778f0a16fc0bb478986160bea2fec9e10c5227aa2dfc62921d217f46578c690b7e36423c2c7850c5226c44f6899713de17cc83e478593c6279498e89928bfb17f46c940fd86160bcc18586e50f0a0cf41e984d50de203f43c484d30cbe067c747874c8f1319143148789181e1e340798acb140e16c452840fd8d7e09a407e478d9cae394c5d54789a51e368207ec6ef0de20c2c37287850f1203f4215c4d51d1d03f6250849920ea134c32f842b033e03f23c4c4d509324e0c83a8285211a40ea3c2c54b24121e0e35585ab0ed705bc13a474d9eca3e3408b8f7c81fb0cf40748f651f1a3df479480cf01f905de6ce8d9f0d2a05da37bc6b309320aa4845865f05d11afe26a86f709ae0f4c134849906161bc42c884d3033e1d3425a80ed0d7e1dac3c19345199a17cc7ca858d22751e0e0cf8be710aa1eb48668a451852305c61a82b5031217cc2c68f948ed726d46458c371a2e16fc685474d87a61bc43a6836f00760eb23a6c49904c217549aa84b48def0f4c26a84d70c191afe5448c3f191e344435f8d2687a7121c1e945978c7a416a1e9c6f109aa126474784b484d3126437886ef082609a437b83d325b2165c25a85a30cbe09848c4924b2019165e13486f7090f0e9c26a8054883f121c6538aaf030a275a1e9c6f104d21bdc26b841309aa164424c92df06161bac2f2841f09a612d4962837f074e165c0cf92bd067a0bd43b593450ede49fc35b885b0e9a1e0446b83d3190a29dc9008bc687a70f4c21184691e5227ec654478193b226a40c489548ed7104c17a88d7211a3c5c2118f90883f1bc437b84d7082613542c8849906160984269865f096606e40cf91890f020bd43b5847f083d1e0624c924b18e51dae2f2876a883f3e3c20f8f908ed70c2c07693450ede1dac83e8c608edf36048798acc8ed718ac18584868e7b251c52c818f14e91bde315873d18ea137467686f71a8d1d9e8d48a528def1bdc563475f9d5214023abc13925591cf639e862b0e8f351c8e08ac68e7b104c97347359c5e0aca398c31510e51cb626883df07aa168a394c4990a9642b435585ab22e61c9e0b793c68e4b197c7444483890604c2385d2170a7e05942b7426984d218bc36a870b0e432ae469f91a91b1d1c2e317826909ba2ae46348d3f0dee338a382d3451e851bde1c1815c8d7f06246d6465f8982194e4698ba28c8f3b046a091c11579191660f8cb28c3b2ae46348caf1b2234fc6b88315054203e492e89e088972aec6c98d731962112c600461b957231a46578d911a7e35c496480f926321f1a134c30b0de209a2302c11d183509a6317841309a613541348591157a339c9a289e501e631b48668d75104e4a722c8c4990a964824355859111a64624268426989ae1354269862f0bfa1a5430d86050a5a2e8c08e862f0daa2f9c42a885d0f821db430e92c9185e293413489928c3b18bc36a8c8314c609a44d2461b98ba2aac97a89d48bfb2aec4f180f30bf9181631786d510e62f9c42e876d0c0a47d418a8c828c0b18bc36a8c2f23ea31722fecc6b196235cc4f1912305424972125d17b1571083e9ac83030496083c78a45e98aa237522edc6870cfa1a0c34481bf126a4dbc2ed45d58536141a2e9c31f0f39170628793ba87831a6c1e045bf831e11ba003c203000d16e63489184893f101c24f42378c5a08da2d8c5f5271116be28e8b50888b111475f4167887e059a2c9c55703790e4e29583928a6314a429842bf8e2e0afa2c8c5231751163e1f792fe80a31b3c33b867f0c9a177c23086d1208645ac02844ed8d9a13b22c0c30b25c915b63148e3c8aab110c93645538da23a5a2a2c50f1c2d14f615491fc8a631c7446744eba0220432267c04320f513260578eea890f121c0c3818f14cd121e8ba89a68903121c843446fa55a1ccc5f344678d4a152c856916f14363a2222fc69f0d7d11560d9936e88a71ae435b865f0b1d114630286a288970624742443b8af2382c8c785d88867063c75941c383e2070a195c529065510c62bc8c3881eb03d439c44118d1e3aba1f8c16f2161043e430810f0fed0fae22e87f687cb03e498443dd81f214740a343d79ad6048456743cf9b3218f46ce43cd83fe40fa1e0c5770c7a16e21decc9901f229b21dcc58104410ede07182ac876b4dbc12343a380c21d9a1c2c04510d90b9e15082b280130b9c174827700110de634c86b886ef0c3c36143739de2156420c414f908a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc427585190a92295451e8a6b15a20d1c19d45498a32152434c86bb10aa1f0430d8a57262e29b230dc5190f4e47945204549944e28fc0f98a2889d7219436b870d222a1e1c42b822721be1af46ee9280844f13ac5d78227261d13ae27587a7262e330a275cc7f184a476c52a442797e615e476c932b0b450f6e28c8dd884d31264378850111a613448c486eb0dbe12649e3868b0262234c26884eb07be0f0c1ed869d20a9090e18a8311147d043637886e50a9642b4355810c829f0c2c37886e50d4a136c0a7854b215a04362d5810d0ed5053e185800d0486053c26b84270a92313437884d711d6003436387130eda1b5c3bb830b183231143cb82688a93053c61186f109ae053c21388eb0932152407c88eb270e19a45f4454981f24814363866318823194158818921f61ecc8c6814d023a1db42108e790a05109e52b8a4b148e1b1c17f8942829f1bbc0a74269a5d61e1487d414f89ae137427382a10d9a053c9c3919f084e09a20a7c6cd029e29f452e8a8f14e237144a4414f85421b348ce8e4110ca1b5c83485491fea44543c380f1051a03dc89e869b128a0c54381870117c24ab40ab863d029d152615093871c821b5c83481c50f0e03dc89e934f128a26f495681cd12bd109e36b8787084e2a6c52e8a8f12920c5483b442781e64f344cf89bb058306249564269854241a4045826915362a3c9e2894884d314644dd80291a79072e079851d039619a483442658d0e0022121c4dd09d506060c4933281fb147407c8e1881174e9428e851514c100a60c28dac801b003426e802901fa09a413240298de20034014853f0116043435980fd09320c2c37586df0dde18740c086070732090c28486870cbe0b02121c00d07321b7c37586f1093e00a42a486e50dde090c1f6828883031bac18580fd01160434014853f0a9a003430e86f109321b7c37786bf0c36384421381810b46197c34386b305830bec160461b8d660bec30d46bf861603f4045810d005214fc00681810d3b1bc437586df0dca1bbc1cc82b9048610e230ed1490301186e46993c700110576566876f197e368c63d815d1a9506060c0861c8b2f29ec52c8a790e7a11bc521415d81f236b2006c00d005214fc045810d01fa0c2c30e862919da04cc6a383870c521b5487f815c89d71bc437784e3850a071c214c87108710036014853f01fa0034272434194da299c2cb8a64859b2a2c8e08cfe8583333c004400d801a0154378865f0052022c35984990dd61b7c377801503ae17549a782c10d0e002492586c1074a4dda160c6ef02ef071c284402981161acc24c86f125be1b7c3778ba30a02234c639837502ee00a426e8e89199e0b049a7402982ee00a424c86f10a02022c5d188d318e60dd435992df04ee06941768687059a462213bc4990de214045d188d318e60dd496f86df0dde09dc6678ed30583075c950427789321bc42808ba311a631cc22c83750d660c2c37783c70e5a0bec96a41f394724b220bbc08b0de2043407e830b02ed064637586df0bae0bb20aec191163605745034177974604740f984db0c3618a40bb86bf167631d40e687b484cb1b544db81ad19f6451c69141f38daa1c840c0c6290e8e3672014c08b09321bc45d188d318e61404086830b0dd60d040b793c70262154c010801500520604029419195ee18a457c418187863d3a014c6eb0de22e8c0b793c70aa6234c359810d061645a413b82e909321404639845906ea15e401483c6821b1acc24c86f10dd61b942a5881f215a16ac39483370a02117446986f718e5022e18586f10dca022c2a587832159022e07e86d506160b04271808b06220c5451f8be501f2451c11384db0202067c9a282f11e85022e111830b04d203f416082a109c60cf4378865f09ce1b9434e817b0302155c90b88bd0a7e136c2b7811d05ea0404987874d1efa3f347b287c3279a054c275877d10ae022c7948be7021a10a45eb41818d3a0c2c9a2869d09c60c2c07e82c10932139c37887050312063c0c8818103e64c3c08e85030a5a0cec4a041f384460c2c07e82c10542138c4a0810d8f821f643bf887b0f861e5482b91af256241348ae82b10696043413281ff03e51c1615084e70e0a0cec29681571746047498b87c30efe415c3ca887b05624ac48ae8117089e13aa382ca33030a25fa34ec30b01fa0b0415084e30daa126427386f1069a1f643ee87ad0f821db4158930f023a485c281852d0abe1a7407c8ab5067628ca34ecd3d06762f72302c69d063e1bc443986bb0a5a21545d187c12615138e18580fd05821b5424c86f109c6181451491a91765138e18580fd05820a8436a8705177e28a45d9897b09b603e45db818709c614b4735855e89c71374352830b0de2197c3728e890f1a18042714705861603f416087050f96136c661928f0f791f2e37887051746047407e830b05820cf432f819f0f963264536913d268a1f3697b83dc8f970c2c18f869d0f4e1dfc43d87010c760404178874d0f963db2382c0fd02020c2c160833d0de2197c29f819f05e21c1418f874d1eca1f2e4cf87c981f22512382c19f193244f438247bd861603f49e78bbf05421bc45d1811d221e4d62302c6990d76394c42a8853077a1f047fa831f0f4e18143ce42c18de2197c1608c27173a1a7460c8a4101f20a7c4c492f31c9230943d984db183a) (ReplayFast.packedGroup 6 0x34c0958a6c81a70c2c273800d029e043401486930d66039c069812b0486295a095c0290d660c2c08684e7001a053c34980e701a6146410a8bb1053e4bcc94840d381a629b46138bc10a321b346ee40d3867a04ac52b8a3f0d9a0a846ee8e530a9244740698e1c8257466417a8eac81cf04340738ad11b0a330c63f8c150a3206240c040e781ce2acc6558bf72402276a073d28f0d8e1bc40738a6b184a1464150906901e626aa073c6c709ce46640958a55068e28f2045c0290d661abc349814f06160034073810d01161bc41138233026e29ac52a8343147908ce36382330a2a4a8a119ca4714ba0d8486f42278d8e043437885190e2221943ec911504661c0c2968ba3023a4a8c11342338d8e4a8c94740e780521acc185814f001a043434986af01161b1c94480e714964e1c62240e780521acc944830b029e003408686930d5e022c36380e7270e2acc097caad14661cec50140e780521acc185814f001a043434986af011634ec69b8bdd0e762c5a045c08b156a319469e92890d9a4e1a045c1a501161b343dc408b81160c9c54d408b8a324a8a014c14f0616043400684990de2039c281852d0052022c0d2810d0dde08cc55a8c65025e34f2119c7b90d9a08cc28c8711104a2f4c9758c988467295c5368a9b0d9a145419387111c8237648e5865b10ee07142f28ac51aa63b4c22c41e981e64f32045c0290de2126407385030a5a38440a7830b021a0034111808b09aa07a49a2823318ca277414cc0f304cf1ea486642338a3239b449086cd133907a69a283f509322ad452b88b5116e29b44ac8a7b0d9a37145458acb03d203b425a8c8906fe2af42f98ec883d30a8486682331ca649743d887b30ef2196418987550eda217c30f85631fe215520c0c6cd06222012045c52d021a112a014c6f10932039c281814f06160034045802904cd04ae52a833b147900a609586c70de21264281852d029e0c2c00686eb0dbe060424c85030a5a0c5470892df09ce197c0f491e7093e0a6455989db01e600a214cc31507ea14644ab8ac905420cec92e90bf147a03b456181fd0a7a430495080ea83d31b1c381865d05322acc0f489da85331c444128e6d25d647aa133c6c70a5a32ac53585190e22209484389aa82bb0ab4612412b8616053c086815c81171b1c185800d0dde04ac133808b0e1a415c40591070532179464a8a6901f212bc173837f038a162c2d48cae84cf04ac13382998616308a133c26702561bc424c80e71c220c2c086800d263a03b425a865f06de0f4c86f91e303fa0a621e9c695001a0d063638e7685331bc424c85030a5a4b7c375860514524a8495e834101d615fa133c30b195204ae378849901ce140c296814f0616139c14c83d30a320d8444c889b14a22f9c82d8873262a099c320831b173e2b7c0cf89430256063c201c2fb1f010f4e378849901ce140c296873118c10a6600690de81cf0f4c14c80e70a5a0034363811d2126437434a814f0616043437884030a32147c2428c1d05424bcc4d144858d2a126424288eb186a135425a8c89185a0dfc27585f31be2317a201c40314962984242cec112e24b22201c6950932145c2018a5b0116135425a8c890b2e0dfc53185f31be2299a201c5170d2a12641b088eb148a135425a8c890b2e0dfc52685f31be229421e9c2990dd61b7c24c80e70a9a4f1c345857109fa424c185810d001a1bc41e98d1308062ad428a8a9b09aa12d46448a7b06fe2af42f98ec68807344c24c84e70a32147469e84d5096a322425e819f268a277466f837f1aea03cc2b985f3106a3d1c2018f4887a70a64185810d001a12141e98a56890b1b3414c80e70a5a0c2c086800d268a39b44ee8921156911662c586468533039c296814f06160434006829908972b446c28cc318fe062428c86cd1cd90a66073852d023a053c185800d0d8e06042258cab14d61464150829888970c54363930f27321f0c3bf90570dae43340a291eb156506066318c2503022952156d3cf219906965688c7f1a9e04be36680fc81cf126446984d107c204bc24c86f10a02234c26886eb0dbe039c15681a4884f30d428c8a4487a724844ce42ad829e1e2214cc6c710ca445414c8a6b2592295214cc6c710ca445483480f313564b244cd42698d9a37620c6c18d13e1087628b851f1561039e37888d31d1204bc24c84d1029e0c2c07382fb048d039e24c88d309a21bc42809189025e1bac36f8e890a7a0dd496f93c701ce4a842ed80a3012e01f410e849909a21bc42808459090901de0568076843b0c2c37886ef0439091e37586df07a5087621c82992656091a0d2c37508b2234c0d285c70e4e0b8a097c4990de2140446984d12312126446984d107c21264134812f0de2140446984d106ea116408e814f0dd61b7c21385c7055a1564185810d18f2053c006821d0c36364c2258d728ab34e74272444b980231ac2258cb1068615649cc44278de2234c744830b021a126463c8269025e14042688375023a053c00692df0dde109c10e861b180231ac6c98d73089632c41a3c3470685186e275854924e513ae62e8ca303e635d210ec10d18f213ac30d821d18ca32b45fc931720ba3fba10ed2890de2437c5f3869510aa395c3e080ed043a17cc30e88eb02e6317a30ec1f30c0a2eda30dccab1b0a318c5599399030a276a275c10d09ce)) (q (ReplayFast.packedGroup 6 0x53455092eb0aca056c22084230992000c0e9423390aa21743b987ad0eda053415185650846074a06ac189029e09648f782230d7a44ec42a885d0ee61db40a3814d25d615940ad802d015e110421188f101a906ae3018ed2816702cc07980f9046606aa0c8c315032108ce26a89c2844f351c3158cfa816706ac26a8a97005202cc55841a98c0608ca074c8250fb2063c1139076816706ac07482a101660034250851501ee252c4408941127a06a4146824310aa1af42f285f50466253a121c4a10d6a1eb440490a720da07341bf82428353122c2f781a884871bbc73a872084671bac36f86ef1db239d42bc9296844f4c842af42158eda48f2108c5f9140507ce989834c835703b435a802909ca1bc424881c7096906a676d895281d326640798a5281670c2c05981a5001a00a462782b70dca03a452589431fde063c42e911d22da1db41878a570abe1aac98681a881d30c2c05981a5056e00a437280f3132206247f7911d10ba0c3c0d580e883d315dc23d41ab8eda4c3435592eb035314b413a41a5948203cc4c440b3861602cc0c9ca6901e626a2059c2a70d320c447f7911d1c3a2154429885f208e1f043db87870eba3fac161834b0e5e097405982111d7906461a687331cb5062e89e93cd01e62a6a0c1cc750c5630f20c0cc5914aa31fc6358c770a2618a4885417d987a18bc63441758242057607c87cc826f3b64926412b824249448664125994232641de813c8247105c21e80d481f7144c0a387750ee2415c82f90e0811744f409e40298aae003411184db09b2134c01481370dea05740ba86950d76048c42a885f129625244a1887f10fa251c09587c110121e1c09e906d01f60a8418a832908de2f8409283810166022a0bacaa7222e2a6409e8a5482471a5435d88550f5a0b5c0918d590f3e291a091c6950d76217c3c388550f821eb41508315219a07cc237873117c20c0c92a80f70356048c0c5853309d2096c0d488a309da437c30983a282bb04dc01484db09a600340ba818501e636b40ae92011ab20c6418d817d1896238c62186950d762e5c6e7885510a6217433482a50ee6204c7fa8763029a046405781e121963b0c22484f282fb03cc0c28dad228e31648d98e3682bb03cc0c2815d029e0d3462c87d9101238da0bac175222e03e43cb81f3024226e20bac175138a4c744c641758a3a451c4e8899b1c6e0a840908807222a4b0209bc02909a6136c00686e5026e05d428e80f9228e05f435585430b560c3c0c089d1133638dc09082e4830303e428e9147001a06140c0826718b106060c280f90ff238da0bec9f518fe4c046b6417582ea0c3c43081e9138e313469990cd030a4ce20bac9c302bb0614079814f18964be4698414f869a1f643ed87ad10ae2ed209bc4db09a6003409b8a9b148e2a640a781ad1291053e1848e52826f155c09b8aa7129629240de814581ee394a09bc50f026e1e7c52a4137827a04dc88b413d9cc638da09bc50f025f451c07b895481170c1418181230352064a014c4d309b6003418580290116297c52e8a6b128a143c8e2408b89a61b9404591c11922267c64c8c1901e61aac2a185ab05420484866830f20d504362968b4e8117134c26d86e5193e325c88b8cc3184a38dc35585430b560484403830f275100a6185822300521b1c0458c9f192e445c61289071356143c090848b0b82419c5f48807101e05f40c1905f222a1ddc3bc84f909ea4c3c2d782e7088e0c8420e8ee6811700a437a86c70d2a022c4d08885133e26242878121091603e42548be9100e203c7fa905f222a1ddc3bc84f909ea13ec98790810b5e0b9c29a8321083a00b405680d4811703cc0978e530daa451c60c402994be297453587bf12890036185800d029e043401484d3011604dc5368a6b1482251415082dd172d04de269810d025f04bc09b851d133e306464b80f3263904de363870d20ae437c0ae412f993206944d6851d1241039e28e80f9240a0f72045c02909a6485c08e830b021a022c073812f01e64f340f98796825f04ac3cb80f703e62a6a073c30b021a00a490b811d01160034469814f0de2134c26c80e70a7e1bac0978a9b14ae29ec1508e53219a1a643d887ab0ef228fc3a5911510be2b2c18286bd1d1a0c3c2f28277157904be5f38b9703e62154334829d053e291c52188090956289c1c386b30aa643c4526412b92b207cc4a140e789a6485c08e80e723de14744e381f31319039e0c286f109a614fc24c91ef0a3a35345f3846f0f5e2e5c42f8ba1053a1e1c3598c73069a3a24187819081a743340c2931a8117053c378802909a6136490b88d30a7e0c2c086800d0932069404586b318e63a2417d88d3048e05d49e3408b82020cf417a928f1eca022c4e280f912ad022e469874d0bf60592014c30b029e003401486930d5e1acc04580e701a61b1c095812f06820d6c5138a4f062e37741b985ed09aa290a097c12b01a60c2c006814f00521acc07386930d8e04bc5ce8a410a323772097c6051452146410a412b81a60c2c006814f00521acc07386af0d2632a4095812f149504ae94489fb02562e9490089908257085409590cd1b5a1eac09e932c825705140a0939881a70c2c006814f00521acc04580e70d5e1a4c08680d3156a31946568d7b17f24a2410a831109aa337c2f68ffb028a2e4a069c30b021a) (ReplayFast.packedGroup 6 0x34a4352819f02023d0c26e80d30d823d3407780d5016602b462940ef939617c44b140d381f2062461589af25f636b43d680e919ad01de006802909ae34a405882231aaa135c6308ab1024201dc8dc80d3137501de090848b01f205d497d817f0f561ecc82f91150eb21d6c51b84f5259216bc2568447083600bc03b853b10361cfa058c029061632a4058800d06163272058c00301620c2c65f40b18616497c185800d0052000c0588cb5034a38dc407876501dd02c68f986e501621d84077c0ef101e1de489990cd148238d44c440efa48e1f2471b40b1891612843e08809102638dc27a8545279e069429681250d4a48ac98740af830e419a056c5f10f75022e1858003015a32fc0148003001a02b48fc808b0dca02bc0a78c6301622ebc8e18e4918fe058c4cd40b1801a02b4001814f18b2022c0148c63031203bc05791f90dbe088c0d48c7f01621ecc3b68d08816331640c48c7f0a5e03ec08f86cb11ee124415a82b10cd20a746678c6b18ee06040e8862906321c4c90290710ed2053405881231d0d06a60568003029e03bc4cd84910dd61b7c29e800d18b21b2c045802918c6062405791f90d5e1b940b182b50562071414e8ccf18d631dc3148711233248143ec830f029a0d3c30b806d04fe0ed20b1c6af02b71eb4074414f800600340568d69011600340148003015a02bc08c814ba5ee4efa08cc1191aad03be05780290006003405691f901161abc63d86e5219a1eac3d9905f222a1d6407781211ad103be98792c921f60c3c6c28d57245e48fa057c08b01e6000c4f880ad815e022c0568029061603bc0a580f924bd052e654813d219a1ecc3ac9081030e135c4cf40ef815a022c0578121005203bc08c92f721f5046686687b30eb242040c289d881df022c07980f909ae270a057c08b015a00a41858c23015e135c3cb40af98c2135c62481890a262fac71b880f10121e1c3b287770ef220944cc9077069e04640a680ef1c924bac12c80af03c102b6006830b015a3272059c187053102b60458029001a02b46aa818501e61b943578519016603540e687a90569035657a90cd1b5a1eb40748b26816702cc08d825318a102b600684dd0dde258c4d780d5015a272206ac98f054217dc0e6856d1399022e006808b154902ce26e86ef015b08649a7408b80522ac4001808b09ba2b32045c003159a1bbc372830b14d21abc04584d7152d022e250808b104a2024923906d1c6e251c1bf8387203226f2045c08b1012491c4aa408b8a1a02b4297808b01d22552045c08b14ad02b6219895480070354056800301661d4c2fc830b1605043634c8ffa81ab000c15086cd016600a400686e5219a1eac82f911501aa04340a5907d1ff6196c34981bd0a260484834830515b613d427c830f0a5a18542d58d7e82971b9400680b3000602b406a810d005217e4595410da19a1eb43ec877910be1ecc3b6875917ce43ec8378e5325d60c3c349852d0b560f5a06ac0b3000643343bc885f015a00a400680d51a523fc48a389fe81ab02cc00190cd0ef2217c056802901aa084435e40d5892202cc00190cd0ef2217c3d680ad02960f2400686e51fe22f9c72986bd21061a4c06a810d158a03a44a8410d9c72179412586eb0dbe1bbc96c8ed30af2075c94d89f881ab143455240ad800602cc014800d06161b9405680d5029604340a784d5219a1eb43ec8a73145614340ad9077128d056e35990cd0f661db4187831514f616ac296873d0abd053e86687ad0fb21ecc3b687590dca14640c4906f05824efc18784d51786335c359923c821b02cc05680d5001a00a46949147021a000a0a5d0cd0ef2217c7f7410da19a1ecc3ac8a97277e34ba06ac0b30052003418591f3228e321426a8c94815b000c15080b300520034185822301aa04348f98c811936298447e84d50242324c245814f176e43340ba87ab0f66417c88a87590eb628dc27a8305029612b42238163063a02b446d414f861600a40018901016606a4652869705420c2c7fd85ef15fd043600182a101660034086814f024206f472b414f816600a40068a7509aa34a48a38a8e821b02cc00190cd0f56445482f82a1005200343728305262e4b24187814f021a29d45198ab509aa1acc2d58d29151e14b46fb414f805200346aa410d8166000c86687ab222a0a84182830f25922b6c3d9875920be035436680290dca144c834814b00da056c26a814f083a28dc27b810d1a79056e66f86ab0b5614b427b861519b5053e0598003219a1eac88a82a1060a0c3c964905f0052003437284d5029e33d4166848b0d5648fa0a7c6f10dde0e6413888d10bca0fd49118ffa81ab000c15080b30052003418586e501aa328c5558cd91aa2144c09090cd0f56417c88a8305262e4b241878bf11aea1acc2d5852d09ea122c26a8d3481ab035431480291af9035600182a10d9a02cc014800d20d234a426a8a750a26334a001c02918c20c2c611800d005202cc37280031492313c06a87a1128503560a7830f01aa395c15886930d2a1ecc10a8a5681ab197414f86bb144e2174359876d0abe342429685ab14ad000e0068029189e02cc0c48003069e373c3ec865d1ce5000e0c4814f061e1b9406a800322fa0ad434986950f661db4975852d0b5631f2001d1ef0312053c12c8589040a08cc35d865d05621ecc3ac876d028e))) (q (q (ReplayFast.packedGroup 6 0x1a5c59c4485890a17bc6a185151af111be239846e870317bc4f38d43070235e2242cb2b0a2a2c72239c5ef18e20ca46cd446f9682119e7f68ae2887710ec58385ef19d110ee2fc85ed166d0146160805101d715e43588e390bca0f0c70581f1013a0e4421d9134813b02742d3405180a20b0422c868f0bca15e49bc81d71c7218dc96c85a31db2009c08884b301d5014616085790d621a3c71c85e508ce23b4847845909220e8c2d08047266a4a6c129805087471a3c71c85e50b461b6c37683a288cf0b042bc8e390bca169492186db08b20e5c2dc82a907b9116635a84e487bb15e41d383dc8337066c2b7444b9c7217941c88bd10b450206040824c88934a8470144478432071c2d440eba542009c0de849d010603aa21ec6ad0672151c2d544338c560fdc8d6441d81f22fa220dc5210de5105628f8cf686e71b341b94403a12a116c13043e585324d6c84a42618926148c13041138932153408943e38d221b44249868a87bb1a4424b929a87af1a2416d84d087a7447c1388a8c879f1a54286852f20a10e8e26784b485831ad41d184d90429014602882c087471ad41d185f5042a2cac26a8b1d070225a21dece2b08c642ea1d1c6b5042a13641d1412b8a2604aa1dac51d0a1e2a7a1d1cd710d6a08544f0838109aa34fa1c5c64b0c9202a21c0c51523890dde36386c91b190dce3648c6686c31ad4390435b893642421a6c29f22190d2e287848b24d64332162c20f19dd0a9e18f8ff5222a1e742969359023a4252107c215041e058c6188bc719e20c7c1a58ef110aa14b43e09359023a425453b812119a9083e6778cd118620d346718bc7041e30c41a68bc7054e1a5453b80f91ff5083e6fc85f5063e0a9c34a86bb1cae0b1442a885301ee1f043db820f24610d360b18cf086971adc72d86991791022e045924a868f06fc10f43438a321ae20a4c14909f10d069b88616867b14ac81e416382c6135c10a8ce3186233bc35e88550f5a3974583433b8676147c28c8cc6867729d428b8a6e8607152c181419b813602940cd40b189de02c218ec31d064f0c9c20b84151e550c9e7e884211e590c767978fdb08363f4a18cce3925dd06a619b81a8810b02f404243118a824cfc942850486071aac39242e5830a03cc75c41638606058c17285250e2a1a3418886c50a961e6440f872921ee16ec328431182c60c0c17285250d421c5434684990a96207c394865f08ce172c26842eb861e0b52173c89d0a090b960b182cd19a2332c17284db19ba0bfc4d9416382c633ba16bc6392079058e181854b02c633441758ce306060b347158bc705ae337428a83111bb90b5e48685250a620c6416b41638606152c6188cd106060bac2928ce3059a0c7466e851502c62f1c35683270cba1264856850119da04741fa86291d3e219431d911505cd0c9e10a8cd119c60c7466e8515059a1ae4188c62919d9058e642831102c6447218ec309059a33b453b862926750b5e2a08e2b05ad0bae6688ce3059a0c746628ccb19de0bac17283219aa6196c55f431d859a332c677830905ca4ef218dc54b1c550c6635482bf1d410c4e31c9170860b143c24580f70e6a474a139c22126de09cc30b430399a230c466a93b913650bd6863824c85cf0ddc18242e58c5e338a16ec5411b750b5e3558ba325723a2216ac54b22dd056e07b815b05610b363668c3085871aa413e8609061e18ec18186670c410b060f89274855b38bc8b042a586c60e2a151c6570cc21ce214cc523198109de29f8e8884eb0c449638fea84e31b2c981410d853e0432081c4b30205099e343867d0d061a242ef88dd0c9d09761cc935684a715f40d885a48497092c09f813b1e95092e00281391e31091e10a8eb484873cc40a18f92842b0854119d27b19c608762fc8b2e842b33bc16a8b3c8423027410c41f387ca03e439a41e19f2e108478d41d385062e620e8c497096906f692992dc83531c5c97e414b982232fc1888c7a813b00e402780991c120fa40d8809d0b8a17349a8409d829602740d4414ba69600e402780991c1206c40a581dc835300e402780991c120fa40d885cf26a10696563862b150d0606221847282ff145c8f04163990a29dc0c48cdc829f087454385191a1d052e3019098824b1174205409d87c6370c2e48025013a02640fb41238d22213208fcfef1fee457208cccfd0a3a146c54440fb835a03e44aa40ef9ea60012069c3cf1b4502c622291a7264902b621a8933085d022e0dc90c880ef1ab42a090aa80530cdc97e400d800601dc56680290006003403b80b10116318c08c80f313b5022e001800d00ee35a40458121000601dc63d408b811603e405881890006003403b83dd0eea415c4058e3725f63162045c0b1031200a4001807701160c2c37586df015a034c0cf899b05f603cc7a180ef0f520ac2077c491053a0a7c5d786b320820022069c077000600346b480b101aa04840c480290006003403b830b0dca07cc9cc830f13ea4c34858819f080502b60018d4b00ef0c2c014808b0162135c03b80ad01a603bc4e1818902ea03bc07c8189033e04047a180f9031225744ca84dd131617c43d140ef81e603546249247101e1d9471a40d581e6052a069c4d7152e02c403b80ad12aa063c92380f7236502b60068aa509ae0034697807701620034014808b061603e40c486e509ae) (ReplayFast.packedGroup 6 0x19ae3168b64894718a47f788530d921a6414f84a3157d0c86319851b07060c8232ec62b17a918fe4f3829f1db5079e2bb863f03cd18163028a7e8cb729a40c78ab08c8f27ac0b68ac68bd3191c8bf91031945176e34c8e1a8a9311846e643d78cfa0f5a0c0c0b70301125633a85da83df195c0f74293803a0a4a00dc4410035065605a819488cb19f42a4443b8c0610ea230c6ab0bd110f638b843c872712541c943cd84a21194127425784ae0f32066c461019907be36981ee82db1a640b64293802e0a4a046c1570119006e0ab801a832b055c0ca464f8d9a3902323ca63129e063c5554403930203cc51a42a3828a37641518d2c84c3098420580a5020e100a2cbc5971bb115263448549267d19066b28dd887cb02941f2461f921e376230dc37f1d15128e2ba8df1094619aa07ac6610d92352456580f513dd17ce554850d0a262ad22f7c50d0a322a7a2e7c5cf0a3a143c51845cf97b6144c51745a1941a14645a14597828a1b3432b86610d92294462380f5132d14ee0a28dd8895712ac5518511150912ae289851f1a09125e90884970a3e3432254c6cd0d9212146e58a5100e230ea1c0c43b1fe649220a2c14509aa0e0208fc63d023d0e061c0853b0be612ac30f4381800605142f283812292173c8d085970c3614d455f8535028a000c2f286590d32302c5a48bad095249221c0c3810b4212ac2f746218a262fb2091c6270246428230fc9690bea278230ec6bb1b9e215413f8773236a094229dcd3f0bea2c72119c53b0a3e08ca2f7c9e70bde25a230dd1490b2e2e5230ac0ed0531184e2898cf28c0b143454045898b122a5428d8a848b13147428f8cf8899f133c2c445fb940a147c58745f9979e147c51a45a18006168457845f78a3e2ae22f9c00317fe17d457845ed8bda2a5c28c8d388bdb145428e8ab08b9f13640a245cd90c22d4c3fb45c7853e0e422ddd1c1147516862f78c068b2f0f0c76c8579248a10ea2c4ccfb0a3e2a5a2bfc6990d2e2fea133c67504cd0f561ea84d08ae71b343648af88ac7475c67b85111a5510562b18415152102b622e80ac89e713cc28c851f179915c62b88a9b0a362a2a2b8c51d0a3e33fa2b2cc870a3a146c52d417f82fe2c3428c89fc8ac7147428d8a828abf010c01344f98c5a3632279ca2d0a2e28ca24bd211155d11ce24b851d08e510ee3578e80828b051421d44a98c762d32107c521041d020604082488723147407c91bc843b12a476e420f8cf20e420a2c145043a000c35a85e509e6083a24fc0bb049907ce665851f14ed051610e81f30abe13e42f280030d6a083c0a2849f14ed157e27c821d059a13ec6ee44f9843a13e22acc4911d45155631c81228a9b15349b18a868a9b147c2898d068a9315042a4421d83e6134c10e45498e4e42aa24fc6990a3e05b44db41458af2051210ec5f903e6000c2f2821d0af205145788b3b093e48cc5888699264e480a10ec5f3043914f628f8513179514ee54f8511150508ce2898d0283e708cc2bc81f30bca14ec279c0030af24de40e284f28a7717949bc81c5000617e475e8af083e707cc66881f30bf22c72195c68f0c6a0caa29ac6cd0d9231d20f9c1f316d2000c5e38ebd03922c1a190c4c9064107ce11980030bca07ca20ec8610a8614c497741f38af207cc0e28ed30c4e14d20f9cebd083a07cc3648c0a8a6b3b4c31a84cf238a2614299c6991bba47dc36480f9158d13ee676862d16d113e60018bc689ef071400184f39d7a2f1a275cebd130910761bf838326ae3af45ea41f383e63af43348c0b169228ec316851d083907ce75e81f31475133e28e851b150d132633084a689571a6414f80f71cad12a62528bd8890b1b343648b5687231a142a0875f05b907de70681f687032c742f78d4285834c140cc830b06b907c60138bd124a50146356834103e2185a001c00309aa01420f8c27905d9014600184d900a212141c08b1d013b47144b440518006014435686cf05821a3c71c85e50af20f0c94a8e0b03e20e4404e43a39b2a18ac68c40038876014435686cf05821a3c71c8579252a000c248853d07460f761cb83dc874715e42f292430b464dec1d1414587424d5a001c051058212ac25480f7263e451c919851b276a0c240a28003187912ae58e85f919a112a64b485f91365000e34786350656000c186449f8d924ba4166446f8c6e3a42194c9eb0c5a25da075c6c70d92365a028c05109a60ca42f780eb1a86366c34a85ef13ce051463840eb86520b0423786370bf20b040758cd1136633c45b480f723e111be16085e50af20ca42fc80eb19a226cc67880f70d2a47b42d24329865210ec26c8050865311bc0e28328892f2c2428f89fe88e7146c4fe446f8582179476986350c4e2c4459f8b1d0a36437a028c0510876135424f81c500a211cc24f8039009e026425486b505f6016c8ee81c500a2121416085e516761b2424b81c1276211ba254c49f038a0144239805108760fa4028849f0422121416085e5167612ac364830f025a125c2d1449f80a210ec1f482c10bca16a43138051090a127c16085e50b52189c02884850951112e012844a826f18dc09b4329967e0ca457d44978c4e127c24b44ab967e465c92a44a998f2125a225c0230032423c31b844a8943026447441f783ee09ac124449f8bde437c6cd449d8d2e366a24bd0df157e)) (q (ReplayFast.packedGroup 6 0xd1c3058627276a25ac0a2808f0b39170635a83710ff219e424186ed06f6234c13b459d8eba170213bc52104ed120e1b887030b510dc691d83710c6e0c2c250824886e33a0c825923b0e3a0be40a283710dda1674241821f011e1d749da8d670f7d1f96290848286e30be49da904b0d6a182c2d2837125ae00643f28d671d0648ec1bf8145043e18cc0478b9a8fcb14843f246338d2a396c42a88090c651c2e359923918dd120e90b84830e1520be9108d7c84e309c428b850d16d909c65c0827116dd20a635583408e670e6c301466181f214ce71990e30d6d13ce3308dd885f313cc39c84f3099e05142998d47044e0be2299c699028a14cc35b88550f5a4c440d2453389e6133c299465d81f23b7a323cb7d26222882279c4d3028a191c27987331815191e34c86470d921974413c14f1bb1180e3019242904b030c12848238c6e0942130c1b904c1197632e862b053e2a1c97989b690432fd463082a71b05203e927879d0e21201e38891070d92348219dc2cd06763762402c1c923d10c861908b6b19f609c46974321a0da341c66a83211709129e2538b6b220e3532264c4c90e21200e5108b491c9a25da250c58109420882329c6530f211f265ca87ea8c671f243198b6b20da2db43158b828ff3182c2d347f39a261eea20dc71d08351fbe90e8c0a8fdb14842814427a73e109a0e9c1d316791e163c28b3a8853249c21447eb828a165a378d20d1bb110a637886ef23ba10a23f3c56908ee0cdc85547e586f6175409880a508151afe8ee805b04990d9e35686bf05d901c65058b1300e22b920e9c1d3197d00461b3801108891f5e3eb8b208fb31f6459741bf8d9e06fc13943338e320ccc97e44618d5612642a5881f0b5609ec328846108ba436a3efc0ed19111f6e3178bd48fb318bc58847d78a1a145c585474b8e96144c28e8b148e0b0294098463396d618cc316906d1a0910be2178b988bdf17bc38247d388ee40923e8c49922e51f3e6ce86291b1d1f3687b86508f971b343648c7686d30da445c861682e342c40b781710b5510be3198d22817f35c43178d0e80ff45e401e80bf00fe10bc04d915a8f931ae435b83d38b12427442a885707a51efe5ca8dd88f7b03bc7a847bba20e1ae434b8d1b13d232dc6758dc51af5113e8d08dd8831f063c22745c1a20e1c3435c880b0d2e358c4f48d450b822b123d7c7af0a3a144c5bb46218c4228ea3dccc690c622d62181c52309aa0c0a3dacc3d0a3631223d7ca150a1e285a227c1851431055622781548f4326ac3d08a6a8f331e645cc43e5a41e4d041f290c88f47353489f8d4686fb1a241be47a1830e0614655479f936e18bc4f0441b8da2106a3cec5130a3234023ccc6311b1d19f633e86890f211e5633e86890fad1e461ef84d0845308a45cc4345812e0d122dec5bd0985115e3fb84570b991e3626185de86b744e41ad80268f133de47ba8f728f0b18a4597419d80460eba051c099014606723c1d107163d0df6343837c8efb148418847738c021a8a234c4691a451da67ec8fb70b663f8a3b2d2b305d11d7e84e8ad888932f4422446138a2e144428f8a9c87a70f4c3098a7c8ebb1d7428f8511142d1d76509851316d91d5e3ab851f0a2229223abcc330a26291216ec43d0d5a14842a082dd05ce117420583110e9b008c098474b9402143c4ff43b5876a34ac2898a908e7b144c2888a808e774b243ab90cc8e7328ec8e08be28a7b14f4516851114611cd628e8a348e671b2432e8dd88e6318a43158bce8e5f281c07c8b1a8e5b1b341bc47278cca12b234dc0ed0d351c961c182cc83a340a41d0939d03ae0742034c06900ca093a390ce430c224d921c0c603070111ee2bb863d08f50f4e31583d28e271e449cb47059aa2144c55547038d6a182a380c285118e094235fc4c10b551a6e1bf82988c7f119434545e98a824562275c4932556425217cc6990d921ae2056c0ad181602b432341ad839a46ba056c0ad130a05140d680ad0d7a21743b18a3b030a03cc08d41ad977a02b605685e9028a1a6435b88550f5a255488f89b7035a4c444e141ad89d639240e280ed2051064e0c38b60815b051434c86b710aa1eb435f84d30d36064c2f481450d6a0be40cf86bb1f2606b42728603015906b634c86b710aa1eb436481ad0daa18fa37bc92b154222c234dc1450d35064e2f481450d321adc42a87ad0326134c35fc0fb1c91064e35a82f90d321adc42a87ad0326067c35d8f930d7e182c27285790da7446402a46bf833e0fcc7c946bb830a196a31fc6991c9a2afc55885170c7d17a62f4814513c21a6435b88550f5a393455c45e98bd20514349c6990d6e21543d6882d0d263b5a2f4c4d30d6a051417c86bb033e1afc08086d30bd226f47a146e581f63d0a35fc6b5028a0be40cf86e50bd21afa372c6b505f21aec369c62926f91afe7c984d50c191aee0cf895f1f261a761f9860c8d371a6435b88550f5a064a349c1cd0946258472689fe823f1b246ec40ad828a1a6435b88550f5a1b2434d869306f2047c28585ed099e1fdc2e686350136115c056469b828a06b434c86b710aa1eb42698e4901da32240a741ad8d321adc42a87ad0d921ae4315863e81f703ec0d689c28c7f39240768c89150e03cc4db41938326392208fc1451c92047c8af84a50c7d047e6a6811f1a851a4e91a915f0651) (q (ReplayFast.packedGroup 6 0x83c31f43a386fe134c68986130c2a41f21cdc62f26fa000c1b4833b06fe03b41cd82991ace37621cdc62f00060da41c48782872f02fc056436988a6196432b8e24868b186c14c433b9dbe195c3318ffa865b184c30243098a4613aa0f3c69f03cd0b8e286873c85831b24219408b88b6022a118c09505810526289814882e7148c0b940b5816a36c20f7c6d5046106963a69190817f051405f417d8d56455a05fc077017e1f640be817f061102fe03b80bf21424df20bec1a5276a05f205fc1a502fa01dc9da91df05c602fc715852d157212043cf417d80ee05f40f7817f0fb20c262b98dd883df05f418481cd03de4e8419687db06c90cb60be8309039a47a2184c07723be4284171c3731bb105f603b817d0fb20b8c2b984d308e60de43868c0b15d61c4c57642e38fb217ec171417d834a01dc19683090d6e21540e687ad214e05f49be432d80ee134c20a8321a1420dcc6348379054228d49c38bde86234dfc57142f983922e32171caf70e5a2bba0d2c145034909ee6f881c190aa214c1bf9306834b07040d2827b26fa2cfa13dc62f1a4907060d280771b21069603b90a1034a07049be8b1084ef1a545049127158d07069be91070a3e28220d2cd150bee1a5436390a10d7105669be8473220d053e04c834506b9033613d835c80cf019c0358504813f073459a407780b201dc2bc81590c6e06ac9bc800d0e0101de03b8145172a027c6b280cc813f053c02c8077028a1af442a87ad05f215e4358809f07c5053e02c80770e66071a066c6bd10aa1eb442b84d3029d01de02c831103821ad402c8077248605140d284e500b20be435885790d1e06a42a187f710c203343af8553093209da03bc05903820be40a282e308b20dfc03b42e3828a0dfc17141c180b20704188c3e90c05070602c81450af20be434781c10ebe0c8492191a10aa622f429f91890622455446580568643051402c82f903821a3c2bc875f08b2154c45e853f064246241eb90b2864322f429f918906de102c188845d22a90c462e483d685c72e5417141a5972a37645a081a5090907065ca81c1065901de35e88551012215c19082bf0a161af442a87c100ee0c44187811d261e1ed2171c2e305450cb635e8855101213cc25342a385463762138c1c91f3d06960e4857280130444004414f9bb24b0c13892a90fad027e14e91630531016604f814f0606134c0a281a5065a027c26a8145013e01640d284d30676067c23f8497083e37644178e44865b493c35e8dd9065a21520d2c09f09aa051435e885d0eda1b54313809f09a601645ca83a30736003434b81a51a1e32344db818901e6187219dc6c9104d053e04f84d5072e01640a2809f06761ad438f86bd10aa0da40a7880686d31af44298ff50c4e2e541d1800d26ea349468e863d1a1e021c683433b872e01640a286bd10ba1db41cd833b07a64d141b487f287a71b1c0a787ba873718ac6768d7d083e4a721cbc4d3013d0da6364929d1afd0cb6407860485c70b8c42a86b70cae388a171c80909910a8e36686c9188d0a3e33f8508813f0be40a28085013d09de16c84d0844f1acc290865f04ed021636a8084813f027c8d08596813f133c11384d905ba027a132c6bd07a6089e1518dd90d961b2489b8d2c813f441c6ec86570cc61b246a4809f07222b2a0e0cdd90cae027e35b88550d72201c3928d4880b3016417c81c1013e0cc463c82270c0606ac1cd8627234214ea113c05909aa027c17c8331038203d60a280f50d7a1a5434b8d1b10aa2b1488f8d9681eb468407a41c38d0a19fc132412f8d6e396c24e409f80b213540e091a100b2027c0d586270fd5027e0e082f9013e1c6485d83bd2342098c32880a306ba0c2c3e4409f8382051404f91a1044e4704097409f813e195c17141c189b2016207acc790d720216113808501f2069204fc4cf05c6441c07a408f874e0e5c22440858a66089a02cc08f010a15e404f829100b2056204fc0850af2023c17c81450d1e1ad495d81c303821b3c04f828f07ba3b4437686bd10aa1eb424885bd24590a3e22c82f9276a07065ca814518f2209c2698c79172a05141714085811e1ad4042863706160a441478ed10c1623a40e04085811e0be41968085028a1282042c4d3011e1ad4042863706160a3c241860b03830704127432d8e320cc435690bb04de4dc2042cb95011e02140a286b50c1612a4171c4cf1bb1023e04786370616235c128408f865a0be40478579089e1c64358836903861b3c1718b95028a1ad435e88550f5a16741ee8ed10dda12442dc85bd896a0a748b1459d9c5a23bc30f444f828a31e41968b95104d0dc61308298865b134c171c2f9011e0cb41b88331217638ac0bc8ed30b8a13041714371972a051463c844f065a1c741b886ef0b3a0d7a196c2f90d6a0cb49da84e4865b2e5419691a10fd50cb617c808f0e3a0dc436d86ed0dde071c921859d06ba0b2419682cf05f2333c38e86b10af21a3c2e08ddb0b7a178a2e0c4b70add16760cc805683870aa40e143718e3a023c2bc8c79172a0514284837f20961f9431985710fd5023e35a837105f2023c38c83310d5a0d0404c8056811f051404784a1972a31e4413408f89a6023a241c60b1da2010496b43718c6e0c2c124860b1da23b64250408f88b21ad417c8371090617046b287f90cf21a3c36d86370d0a) (ReplayFast.packedGroup 6 0x1022077c0ef0f79120e001814089033044239c14117fd11a65e8935688b7076c73283b7a3f62cc40e48b8e859b13e45c842b1968e16ba0f9c1c5228507c634781f0815f29dc1db80af19de0ac408f81c503e60b3422d845f8dae471c35c445b8562332c3158cec876f02bc67782b109ee047a158c0af19de0ac4668851d0cc202bc67782b100060edc5e342b1815e33bc0a282b119c602bc6778c8901da1d4c61844598a3a19821dbccd101f202bc76e8cee856302bc2c2816319de0edc67840af936602bc6184267833e3d0a057c4db05420b3466e80af190a135c66880f70a2a46f471890cd20d233543d987790eb20ac453b8b69030e0ebc0a68425199502be0578cf105420c5492e80f704cd0ac611182cd0a2a13ec36b40af815e30c20f4c51501ee03a40adc7ad10120ac2057c15b015e2f1a0adc16302b6180467485e5160e1a8438a89b308b21ec43d5874f0f6e117c18786170c7607a4676415b82b6099e26b8cd082b7058c38a86c502b632141778bc7160e26cc22c87b30eb61eac3db84db19ba0a84350851501ee38c48e98ea519aa19941bf881f0a9618ec2d58ced04ce0c3c5b4845f0c6e4064674415b89b6337415086a10e2a26cc26b8cd10a2a056a057c9b314ee136c66e85190e2a1a9c26b8cd1015e335497d87ad063603a46424459a19a03cc53b43b7986216c4583417390121eb49b5851d02e50e6e079818725f10ac6158866923a5099e316820b1cd2433212bc39b195d06a615f843d035202a2100c68b036b06d41db41fb84f207ec84b85c50596099a038c20100e107fe0d3825703fe4e42229cad7160207245b1444f89ae0402224c65b030e1aec654443596322de2219c04700820f32035c06500d610d2213c63522410f6e34783da883f04047a1436b87960daa20ac56b02ca1fb21f1c3cd10c609220cec01503390f768ee882500ad0f6e31a8ffc87af09b483243d387424dda02cd02900b10cfe001833e87372cbc1418b8c84971f348d841bd84963e0c1258e0f1e71020e9508027037a020c1cd43578d1e1a1433f857b00110206185835701010f1631b801703ae01f42c040098d664a840048026877318dc0eb83a71da1075631b857d03aa1422040c49f01010ebe368852506250e9668490731c6d0e8e35e88550f5a20243888b6b01f646da1cdc2ab22610b066cc8da31ad2348c1608d9c84d309a4976415581f241840aa439789261b4434891ab24350e563358cb886fb0e541d292a086d34adc21a4237984a08dc65d4361a0b205321afc1cf24c103be00280ef045a3d821a2c1cf06890d3625d82de868b07344ad434383720e4a19dc6e30dde0d7a196cd8108d233ba152c6130f3a0cb2151c3c506f909ee9c782a4848318e4120811e84ef0ee449a92ce84d310f435687e6803f004c00f83af25c109962a792f084c30bdc1af420d85ee3ad20d6c025224902fe0ed80be82ab04842a24141815a05140a08155035a1b24314820d0d2214ac13082650c7240f413b869904d109de130815504ca18e4106852b0d2240f40a081ad0aea18a43648df106fe1adc42a87ad02aa14ac244884f053e09a65fc83db147d099613081ad0c521b249bf82650d3216846ec4265835a09849bf820d0c521b241328b550686283a132c5750c5209ec35b426189a608360d6820d0d2618a4364826126fa2bb2130c51d0cb908360d6820d09462a5a106ca27054215b40e689f8835b05040d6820d0d22055431c852b207a304c8f481cd167d0836605869923d23b840e6872e835b4dfc5a4926123d105061328695035a37c41bf820d1cb6055431488550f821eb442986f50d8e441c9b58519028209a4410826084d31a4418586390e3a3ffc293841b01da3b74310414198922f8c3d38141219909960d6862904ed06b672d88550f5a302c0d68b3a841b482c72d820d10a90986130850d0a262ac2130cd550a322a92106c7ad1005064634c834d023d05560c885f502aa2c420c8c11f038a47a408f81c50fb63aea0aac145023e0714594411f82aa01dc0c88145041a134c8ef833b023e03cc13086c913bd09860c8820d09a601dc0a2815523be376208fc15500ee477c0a2811f156d083e3658dd8838303cc4f2419182aa01dc20a836082ff00341864159871212b20aac155032205641cb820d00064df40e086cd02fe37620e0c42703820da434d833a841b01dc85041c18eae37643658c328323134c0acc159234206420acc397000605640c886d50ae20b741324191872e05540018077032242849be833b01f22c220c8ca850c5206420acc155072e000c0e086d502b1070672d885510121eb4883862919f205cc542419184d229120b9c0f9056a16348c541558c5e0e5c00181550d9e1ab40b981910a22083c0e08613092e1af43a9885501da20b41a241c180060b742c984ab0d6e37c42ba81c0832305cc317839700060cec1b480ed06fe0a64320417382aa0e5c0b9851f0a22146c8d082dd151905ce1cb80030c5e0da41c482a282ab0e5c00180bf02aa0e6c28f8173074606446f8869509a6344a0c8c4d3092d05ce52b875702e629420aac62f000609849be839b26fe147c28d85890ae2291c45188a50d2a453418a8191041a3bc419f873702ae0552130c62f0aca441c6138a6d193232f49cb8e4f25f505ce1308172841f1a443ab84270926))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c05380c3018201c436c80790676074c7cf8fbb04523c9203cc5a51da6094c1ab81f880e300344114005a3ba016c15c807709ba10ec0008079009e029c70a84d5006e445c0028f5500e23dba03ccd990132026c06280c30ca24db403c8b1307b2462418e405b80b6084421d80390d1e013c04a809901362f4409b83e90b46194436d86e3011a1aac30492a703b10236048805b0072013c04a8bd107d2135409b809908d22e54108843b0136194406286fb23ba13741f084d91b8e02ac06980b1011a3fa2058c0d31a46360456681e1030e27c2055c5ed0d2e0514055814501f63ddc2da8f5e81573bbc35c409180b600e4027809517a20fa426a813708d2084421d81c509ba366426c85ed028a03ac1d1407980f20002046cfb90b663f9203cd3290ed1016e010803923ba013c02d809911da003431b82210499013606981d31f9500be0b08840805b059c017842104f5000601691dd000100ae20b80b08003000401580a71f5500ae00085ff1e3e013401c8f9b00f23ed42c5802b011a0f847d6408d884200bc1b1838d016a1f8a03cc001112101d63b0811a809b0004027402d90e23ec2015c00100ad006e84a810080030e1405e8fb301823e2c0628fb10ab6110404880ab00ba02e423687fd0ff620043a087230036065403a8001005a02347cd805b1f4e0a0403c401b80563d740608f8b0036025c09d804c817303147d8842101723eaa015c0c51f6202f47d980c11f16156c2208091015600ac0a181511f5602e493880748173006c0628fb10136104c20b89051f5d006e27380b901a23e1400d8f1f0276037a00dc0bd0036139c06890951f0a02e405d8f8b02723d7406e810481a3006c04b93c68173037c05c8f1f018a3ec405e8fb30882006c04880ab012e156c0ab81291f5204947bd81511f5614dc40e90d3208e03447ae4151884249c44204129817a3ecc0628fb1025206541a4836c825302f47d98157018a3ec42ad84410ef6206c29c86f50dfa232c7db412581c60b6408a40d187d23a3a05ec0d1124e3eac05c8f1f005e03147d8842102ce1fa48d287410179034625e8fac817b02e478f80c11f1640bc7ae80ab012e01d405e813b09ce013612f8f84803703147d880ab009a3eb405c8f1f00363eac2108216803703047c580c31f4e02e478f80c51f6201347d6801b0156026c01d83e904aa104c20b8faf06de04a41d58f85096605447ae80d1024a3eda12ac0c31f4e02e478f80c51f6201347d6843f012202ac12a8f9b111e406a12ac01b012239bc73883e9007612fc26084b705d21a2c2cd884909ae0b120b0c1610e85085e1b587ff02c343ac0b340bd8156025c8178075088a0c9a05ad0c502cd013625e801b818a3ec47d9801b0ab6037a00dcfb3017a3eb405c8f1f01be017402680c51f62024405a801b018a3ec4220809101863e9c12a8fa5042e1ffc3fe90eb0e8205849928fae82c303147d88125203611547cd412588261084092836f1f55006e7db81611f4e031c7c5804d012203147d882590faa1ffc3fd83751036190c00d4375812243ac3a442599f1601740628fb1012202d20b0c05d009a03147d8809104b602d406fc0c11f1502f61c28fb3018a3ec422080bd0e8a1cac10b836c817b3ecc0b080bd1f5e0dd404a80c301823e9c7c5825b04aa3edc7d281250826410c80d902f0a4a3e6c7ae80df0366157a05ec0c51f62110405e87fd234a1d0412c836d81863e9a12cc0c51f6239bc738825904b609547d48fb71f4a02e478f841720363e6c0d983ad1f56011c060836d07f63e2a1d6c3fd09ce13bc1f88f8486db026c04a836d07b2009c1e390370b964a3205ec091018a3ec4055846d082e3c7c05e8ad51f4d05860b0838581723c7a10bc091018a2b547d84161818a3ec47d98441012202ac02e84c51ef601240b0878b042e1fec273846d0826105c1c243279eba0eb47d74091879203147d8809b1cde39c422380911f6a0f447d580c3017203041b684bd1f4e3c7c7c583c7098a12e47d9855b02ae3dec02483b104b63edc19385d0876303147d8844100ba02ac27082170826105c2738385a0263eba193c255092a3e92048c447079203147d8809b070a02442e184c5097a0ec47bd8fb3018602e406083271e4201247d38f1f1f16102439f881b011a006c12a86f509e23e921c2c44707923edc2428fb308e23eac2628f7b009205840628fb1088602ac06180b901823e9c78f8f8b04b60174852838488e312147d980c51f62110c05580c3017203047d38f1f1f161084204855b08e1121625e8447879203147d88fad0796071c7d543858076102420984171f5e0dbc1c283ab09663d72204d01b208a3e6a1c2c38500e6167c7cd43ad82763e1406d8ece870b0eb41c2841307f740bc7ae42fd9bea37cc37942878c6e111a127c4490f0100460268063002108f633f911b0c6e08f42d18399050a1b7c02993c301320bf4126423d8dba18dc12782870b3e08f41fd42878dbe1a0c33f86770d0218dc20483990e01093e33f911b0dbe18dc242824f1b6e231c14344858dba18dc2cf83fb0cfe446c03d804e87f70fec21c43618a3203cc726818706c10ace15988330f661654226c75b0e4d102634785090db61a2a09fc9bd0282445a094c4fd2661034609f802b01a2017c026844d04b62e7c80e8adf0e8204a403a84e70826) (ReplayFast.packedGroup 6 0x17b43e58d4b243e193c6309267133500b62bc857d03ae0bec1ab402583a2009426a802d1c560c6c26e868f096e45cc14e81c5055e1de442f80bb032b000c35e40bb838a27c46a583051ad100b60eb829509ba010c01f81c50d9e1a3c17d80050bca0f7c1f681950176074c7e18f631f8a3f1c79289f101ee00b205dc6bd10aa1eb405d4195898e31ba05dc29d055d009610886cf0d1e13740ef81d1077e4a2c8478637001a065424d81bb24a60a7401281c50d5a10ec05d81e10d861354857845d22ca079411f82fb2286067c88b8f431eca3d8c1a487a083cb098c12641e189ba130493e40bba17642bc0ec83bd1c561c64367868f06164c1431b824d06ba02ec2b341df8d9e1a3c94a86ad2542009c34581b1257e0bb42658e2a83a30f9c00241cb83a61c3c80482bb046e2d9a0e1cde11bca1bca0d7c273049906b69a690b9049106964be80f301ee28ba0ccc50b0625065e28d81cd0c5e0e241594193a3ba20ac128418f885a11fa0b0c40b0ba901fe1a1807e82af09bc1eb414d829a24fc4b6818912e505360c781931421051e8538c6082732d140a08b4a80df04e42fe869513c215d4037806c827305144cc928720fa07140768077205203ea092c1cd056a07b422687b281ab073403640c9838a03b48148076813b0f4c21884d50c1501b60a1844f00d902265048139165602240c38968811301b4076815700da04043bc885f019202743bc87b3141204e45958519023e2cf404487d90ae61b5a044c0890e3601b40768a0902722cac28c8759028e0c2c31b937501a9032603680ed141204e459585190f661d640a3811d029a1de442f876d013a2c4406484230ac214b484a80d5964a048457d40c9838a282409c8b2b0a32193c57d409d8d22022450481391656146403680ed0a560b5c59f86c702c21e1434880890a560b5c59f8639061608f46af8be716790226581896901aa2822036c14309ae01b459e8139163a17b404e406d89ba04e4595896900da061c504406d92d22c7407b86a502722cac09280890e2a07a458180c9164a0b5418d835315e2378c03640c9941205d457d4089824a25a458e80f702722cac59f86c7074a2c940cb8af100db0a7c4b481391656282481c81cb06c20e44064862700da10941bf80891621065e09c8125033e224c73e412592d22c7407b8f43032e2cfc09282ef160636b457d4125963a25a407b8af11412418c09241978d4a282438a8b1d01ee04e459581e91e862c0c1778af10f523932016c3cb0059056628d815882f319e40bc40978e3a025a0cac44b0359039e48880e682f7149413241798ce2070a04bc097046105be07c848b024204ac9908e2881ab03cc06a416989ba02ba09cc1390d6a050e0a1896882cb0e0c0574161a0d20a8457d40d581aa136c0a140d596562bec5048185028636b406a82e5167e0bac592415d8a3208b411792148287282459e80f30286000c3a98afa82af433457d415181e614649034143941205b4578413989b62cf2092c7b3262104163478eb081df19f430540e78a560742063c0f7055a3a92052cda3062a32fa00dc4d301f614848568143014a150438b8105015a000c13e830f1cbe0494134817b083210f415f85e90c9624240d480c70a420b9c232801b0da2047427f813121f2333c010801501ce18e409c40e7a41a077c0778a1101ce2d7a0a1c1250036136c08285e90c96150438b827d057e029472f86d109324cfc08e816f015211dc06392ed02f6242488b8143082a0c3445c8021002a0f6c0ef8acd01de2d6c0ae8b7e828704942a084990e2e04142f4864b1cbe09f499f816f08ee0afc97689090c72029405480c721f204e60bf824c824b041415f85410e2e1df413e86a905ba02943b540cba312400200dc01b0202124c08285410e2e09f435480a50ed64cfa00dc1050bd2192c21e8e5f003611dc15f81070ef9006e2a092ed1176006a063c0c701964bb2082c10508ae4bb2082c10509b2089a087c2fb0ec904164308169014a205c3fb40a59cbe02940828199021d041697680a50a82148408280970a6204943be4105820a029605285410a420fac1734137987201da094cc4f1bb104960d2889c82332b2455383f71511041618c886081d7010c3d240df8f5e1d2c40285ce81bb1a3c8c340d1a6d22b4c0e78aee817b2b9c59981c91721016e1a2805a817306640cb8333057e02a205ac3c30d5e134482987950d021a141ad409585ee0252058c68f08dd02ae29a8dd8812b0794000409184320f72046c1210f4d01e63088071862a0cfa02dc9750392259a027c1db009e2e3417d805a809f01c4027835f06223aec35e88550f5a39743dc4071828a013a02dc29504ae09c4597404f852a074c0ed83b705f63e7a026cb8b1af900d631b8ed9001a0f32002ce3907d2001426e82fb00b616a437684d50572385401a84dd00ee180c37786e30b4e15f42bd8685000a013402790d9002a01c41ac821f222e05ec077816516fe288c5ad837b02ea2e1a038c2f70232445c0388297035e09b4137840b11ea1754160407186ba4ad4197833101de04c432680d31e76288a026c57d0af601dc04c809b018a030c10d840b006a040488b878901de2dca002c05b057201dc26e800500e2169c2d486031c2a19e42be86e3253e41e495981790c2e0132038c00523ba016c15c807709ba)) (q (ReplayFast.packedGroup 6 0x39a0adc401278616a20acc6cf243505263d68d590f5e4aa43a5413b943e11645bd41358c5a31d2058c529047a02c2096c21902ed03960ca885500061c448838c5a81c7075c88d807681c3076c08f404180824dca06cc041209d030e0208750806701045cf402b808243b2011c0410df1002e26080e10046380400583c9098a03841f98fdf1f0e3f5c7ee8fe100564774798400ba226030c1e480e301ca131408880dd0b5a03640109113006600040a2812d1ed63da47b1843f0776080c005412d89ba179407080150042408c8ee8f13141607749b641199a3e2dcc1058c3e821f009c27240ef8712073431781970cce19a42ca914b02b103a685a81ac81cf18c41b240b39aaa273c62b80b31549032e4e78c57154a136c0598d548177136c2f6408f811e05a46b4408f811e02ba055cd2f23822a92047caa52382135469740838aaa0ed2031d25700c501ce07b815a805f00bc02b80c11f26030c7e4809b01320a147988eb71d6a015410c8e8f002e00647d18f6f078e01cc2d6874303fe434c000904703ea3dfc16d84cd0bad00be02b80c1018a3f7c1428f311fae3a3c0e38f6f1faa090c017407d879602ba032d117000604fa031d1dd06164f0410c833b04a101860c38f4280bf153c9ca865480bb423c476816080a3109c03b40478bd63582020c0470082051435e404791e621543e090bc808b0404348936080830114481804700822332023c047039201b2023c047050601b2023c8b100ba018411a879b20ae0ad40798894808324dc26b807d126e011c38a86a100820114028805f122e34e4444839b11c5017e02f891f11f607a4445405f80be018c02e806480a301f4020804500be018c44f88a7114a28dc40c87770ded011e023807d1255011e4588045008224dc02f806300ba011c494890b0312052424584d71239011e02f806301062a843b8905f0fc22494020c08f1276010400d8c61126e135c49b87150d42010402288df11c607a444140418156014402088a501ee21fa020c08f008202ac45b805101da42f43e190570f82006c45489370e2a1a8443f80e9008e039c4558e5d112d02ae0478937017602ac06584df1259032e028801b01e62232055c0bb00be0174065801b015634e2065c08f00be0174055891c8177023c0208aa10ee2445485e404189ce011402f8041113e42f43e3875902a2221a047c045011e240a055c2b12179023e02f8061011e22c45508771222a0c1c479408f926e011402f805d011e227c47f88df217a1f1c3ac85af09be23e2047c937011e136c630408f80be018418387c70eb224dc02f805d116224ac2d784df1231020e4818045808a01f626d893680cb28dc40885ae808b011449b806500fa135c48c407d80c6017c51b88190efe20544059247217a220a032c88b09ae245c07b88e500a3308485e4045808a24da023c5190a2e2282022c05f00c224ac45888f312621464574862d0c5623341d78912808323ec485801b11fd00f60a0800326fd00b634884e4804f13542488e8f038e12d4376800d0121002601684d5007a18dc00680690012044404780408013003431b8027005a380c01e80090afa124406e86b3008a12c420881f706aa0bb2022c4d5007a18dc020c4d71da100f626a821880131354013802d1c0615ec2be849101ba135c34893b707720022016c4d50cfe1b4a013c4d50d0e1b4c26b84d5005a0864155802706e204d426980510922047c02084b501fe06e401e840f0c1a085423f832d1f323f9c7c48f3502760462020c2a9001a1bb414283cc805b009c15582a900fa03fc810402785560aa4020802d00ca009c1c78284805b134c15482ab00824adc028800d0922135426b84b309620a6c022802d19120e4c71092a0805b0aa41558041256e014425984b109aa135c248829b08fe020c14e802c808b0f3431c818f023e020a020c05105560aa4343800d09224464269807d008a011c1ce804108661bb426b818f07ca047c14d8083865a06f4566407d801a124431c807d03fa010c1e6405189aa0aa4811800d092200e401d9105050a0f3437684b4809b1bb40ee8068805b000c0f9811e804b38e401681d1004a180c19886ad0e320d0485d8279077a098c051835d0dde14243438366807f1b5c834877905420ad457e81c916b500b60e8802509ba0bec01686ad0d9e1a3c01f85090c4e1b8c31a85ab09aa01dc38585ed0f960a7488b9068807f0744012860309ba0bec01686ad0afa05e4096929f09821b0a016c1d1004a1374187802d0c6e075495a803e805b00142f284d50bda00b40558329009a1f141ca403f801a0f8a016c7cb243e074c0e5900916090096012802d0d1e06dc367834d005a06c401283310552137435682fb05d100b6367868f09ba074426a8025066200b494a8339026200fc02884990a961f449d382df019500fe19884dd0d5a1b3c34791490c6a097401f84c7021d00fe1988339066e11d40bf92b505b203bc2a88083003200fc14440838d7e0762028c0251aca1b3c34784dd03a213541988051005a4a5418786ad017607c4041868905b20efc945840d09a102ee2f681c503ae2e5400281cb0bca3762028c4d5004a0cc426e86cf0d1e00b494a8dc6804b135401285790d0e137401687191c561304028402d838a00b42f680bb0376077e91a91c5065106ee2f68b408177) (q (ReplayFast.packedGroup 6 0x3042005c07f01061b9c375912b0d1a0bcc00e868f0ce219b4337867304da21a4049800f2506011c4188e7f0f22002c08a400180fe020c37386eb0d1a0bcc00e86e11d56021413e92fd0126003c00082bd09823812042c68d00fe0bcc755868f1cc205043224083a2561a34179868f0d22076c72a83b708a6034400a9279017a0c5c755407f8cda19d43468ce504da09ac95f40478d1a1a3c306821501050076347868d0c0e1a3c34685e7010a3ad41a880470dc20074986807e803b0214023808f1d6a0d4471c866d0dc24c1400e807e811f1a3c346845a810b1a3c34685e701070bec75a407f8d1a19340698eec808f1a4400a868f028a193477680470472399403f8083039a465a041cd890c7a364203fc68f1b0e051411c8e6504121a4400a864d1dda1e8c37486e70282065442a882d107e027c74593970c460dfc68c83f5047610da023c691002a05143268eed0f463694023868f1b0e1a4400a87a30282065442a81731581011e0a28e930d220054347868d00fe18f43088d910282065442a882d008e050a03fc68f1b1205146d28141032a21540b98ac680f70edc6eb406ba3d20324086406989a6005202dc5ed1bb9005635a8015000a014e08082fb033e093c372402fa55201b2014c13516b1005600280150d6a00a4186832b009d00a608f81c5003600bc014877910be065402d402f802a047c0e28145246d00a68538756803f429c0c14015800a006c6b28013032a215c42a80030e2e1b3c0068015023e071400f84110a1600a200fd0a10e223aec2b1401590c20cdc0068543087a1c5c29486390656007c00a847703361732014c0850e19007e294801f08f201aa00ac2bf0e2e00a431c843d003606a423b807b03461f4a009c0ad000b004c00a83f30009005635580130e32005418586370d6a0a14017860b1db2056c0d7402f80260054142830b0c6e0ccc2bc80e300a60a4417a8250802b004c00a802f1aca01a49da80590bda05140ef8dd880d30054009802f00d2016664480eb00b101a66b2814501be051435e88550f5a01a46ec846702ee072409d4069828a05a46ec40598c6a10c409b852b00b20e8403f406796fa1164510404d8d964cba017c02f09a6013202dcebd0a7901365ca80151aca051435e8dd902922152017c0151aca0a945ca853a8043033c06c401d8b56118c30b40138026051400e8021028215fc26a804c8043065442a87ad003a0ef485d82630e321ab419883410042005400983c9011e1b2c051835d061600bc9069262809b050435a813f0d6e21543d69180805f2b740a3402189b2004a00ec01309b200741988141028a1c643678021061600bc0918036805f050400a85ef00260f24107808e804300741988141002a17bc0a280130792023c36586f0803b1c6498686a90e32185c324801d061600841c59305181900867288e21048201a200ed20d0d521c6430b8649028a38e405f801500260f2404786cb0d6a107426a85ed003a0de4240401d802a065442a80fb0f5a43340704013803a008436787190616155401790bb0282004c35a804b006f2ae422c8d3e8043005401790bb0282356c3678719003a0c2c04180130d6a012c08f81c5004100be00e80370d6a00bc715856b021d00be00986b500964d7435a82f7005d00de00986b5003a0c2c9ae8719006e19441de82610e321ad4025802f06a220a201bc26f01990076009801d02c60894239801d0282004c8f4829f0afe27dc979805a803b02fc9da86b500aa071c01b9026802702d49da80150282356c0a28013241a02d438c801d009a025c0338379174d025e0a283791815019e38787550dae1dfc10585430585013635a83790271007671c801502820afc20e8232802702d415f833300ce0c2c198843d012e02a400e8013009a39441208e2680cf0c2c00a87190d9e05040338083810608ca033c141002a356c0a2806711b224bc1bc4067861602d415f86a90d6a1c6405c8261260a0a4403340b5802a02d40a085ef028a1af442a87ad002a05046ad86b52302376409f862721424834348833c816b38ac25e8719002a4d7405a8e2b21760cc419992cd00061aa435a86cf02e2359413b84e5021e12dc348920d03f607ac070c003025102d62608e2a804300846ec40678a8e3a8202fcba71c9a293200ac54b0029008675e8066802b005402f8e2b0282041400d8021023a42542f6814506410086355801500be38ac0a0810500361c642d5830f028a047c8ef8021038a47a4033c73117f9017e38c852505ae019c339866d02f6140c2d592ef21f236e2010c3730dae1dfc0a28379261e2e9a00ac10501c21c640be80150666118200ac52509321c6402f833505ce10143288525066a1c1c28188d3278e041c0988021002a006c71c86b50d9e134405a85d1101a409a02fc27d0b56194433d805e82ef18b4323921c82d33af43f7410582d20414347801b0d6a1c64272831b0a9612640bc87290dda05da0bcc7190af211820bbc1770d561a3c36785a30d1606d41ea41778d561a3c367859904021e420b4c077020a006c35a8169073213920b4c0770a4a18d408286b526ee14243428679003613942a58652820b041403b8431060504160828169053104168d58523020a1e9202ec5230926423c476805d0e0a0c220b4c3a10b21039e2f680e682c31b2c42840e7839e) (ReplayFast.packedGroup 6 0x5404e80130d5a322402180270922000204ec6b5013a047a04bd209001d002e85381c5001601da044c299001d00f601e8088811f4624639403d804e00f2044c0fb0282065442a85e1039a022401ec03d0282065442a87ad06be429c5ac408d8a02003a043d095001d021604291292429021636a81ef22821dd43ac90570fba0ad40ae834e810703e4714407b804e34fa01dc6390a5200ea00dc01b001d0006000815880d700043c64067800207ea032c0010835017e00081be80b700041a3404b80020b5a024c0010985011e000929a808300048b9403b80023a4201cc001205900ce16590b2806311f421a402d8046051400981c524fe1adc42a87ad214e2eb40a2806b000500ae91a87108047000c03b802b08621c0c1e940118026302435b885b0e9e215441f8c7908b22b1c51d8ac1159e22bc14f91e9021a15dc0f3863d07823b6c01880f1043a16dc72181a7091a122c0118dd900221e4c3168d6f0c4900ae01585bb000601dc01586b50c6a3b441bf81450e8e1af442a8809005a17b425780130d921af442a87c100b6116456787210f2d00b603b81450d7a21543d680ad016201b490c8066805701b45f18003028a004c03b87470d921a6435b88550f821eb40568d4d24322df4058805b0e423122003c525001d000e0a08bff0006001c0a08005007221543d689bd0056392439a9146800f134c35a8481015e05040168007001e00ec002803910ba1db442987b71fea215440988570d320a7c163804102c236442978d77006501063d691af0f8235d45c48c6126ca1e9c6bb822b09d2387a019c50d0a5e4b8c04383cf1a120b8419283230aba11ac020803301422b7c09387e109ea183c24783fe800f0504002803910aa1eb400390cd1dba2e9a003c005028200e4003885480732f9c72c4007828200143d68039000e214c5f34007800e100c153803880771ad476e84808073300c55e816d13c900b601686b5021d00b60a08005028a00b46018abd053e1a640e08ffa805b00040a2830b005a00e431c841b001e00ec72d810d10aa03cc3e0808d133100ee000802d061600e431c841b001e144c0a0800506ee16fc86e4039828200141bb8145023e07148f48bfd0bf21cc422f402d828a050451a8ab7053e396c42a88531fea064400087c10d2a0c2c31c841b149a003c72185d3063e4d9430c84ec805739245ef40218c624962007c00f019635a200ec387015d003e05584d30165002e0a293852051001e02f899880070adc05640018d1e1a34000860d07e60006005868f0ce21bac37383e900024d4400381da80030fa41f7800100060f8401d4001a3ba39947668ee500023a9c37486eb0dce10e41288dc9084208b45b8400b8016000c374868f0dd61b8434686910dce0a1426291bf00963b5410c801d0b1e03ec17e400b801e000c347868d005a011c8df803900420f2400585570ad6179c00180011dda384c7538ee51daa392c024815304b6060405b843f0e56030a005c047005a000c8df800f000200e401083e9001603040b581a1271a3bb47098ea71dca3b547668eb50092096c05b843f02ce0d4c875802b1d89002e00191bf0d1e1a342f3800300023bb47098ea71dca3b547668e4b04b6110c02480b702ce054c0054021800646fc00086e70dc21ba434786eb0d1a1a44057804b1dda384c7538ee51daa096c22183cb1d9a06741fc81031c960bf408b8020807303142b4886e805b12f4007c8710d1e1a34007869d0dd21b843468691005a139492b856e805b000c347868d07c23b548df85e6801f0ecc82940038dce1bac001868f03b600e4473800783661afa001c00700060004374868f0dd61a3437383ef07d247741288439076e36cc00740078006000434786eb0d1a1a443738219050a094488b809700f5000e042800301820004374868f0dd61a3437380070326477405382fb017e0fbc21c4007a4ae000e34880150c76001c296802d000642240c54003810a1a3400182f6805b00b437486e70432138c08f402d800e14b431d869107e6416c08086e10dce1a4400a86e90d1e1bac04182fc800f00b41f78097005a023c00086e90dd61b8437383e107e6414c08480651bbe37446f78ded1bd20bf42ad80070006176c5fa40658d1e1a3434880651dd2253469c40978d220402016c02d011f1ba437088710add021604283f307c23ad40008e990d1e19c4336868d0bce01b42ef820504223952016c68d00590216347868d0c1a1a3434782468107120c6c8407f86be0be2015c15f005500ee34786710cda1a342ec85e6803b02bc374868f0d221b9c77283cb1d9a0ea40ce829300760da2007c68d1a45002e3f880c280030004007801d0ce219b4262810b0bbd0006007800b00020074336867505d20d449c5400f801e011e347868d0d39003e00581e3000209fc346800f06b20b4c0238e4b1c2601fc4f8806d032a216c3c7820680ff1ba437586e10dce045c4c182fc808f1a34005800f000627c4169801d0d1e19c434882151a960f0c92084d901ee414c23180d70d2217b400e868d00161a3c10a83c30006352c71c8001260a044c63d82a122a204f48de85871ab9003e00586e90dd61b8434686910dce3ad40018d4b13e203dc08081c280170074338800b1d360fcc73f400b8d1e1a3430682150419000603f868d0d22002c0428001002a)))) (q (q (ReplayFast.packedGroup 6 0x1ea000c04d001a08f400180070822007c052802b002a000403d871f010602a405b4003809a00ac00a80030d5600fc38c816f003d000e011823d007600a40158015007a002c001801f078a4bec0aa87ab0f66001c0528ff50eb2001403b86ff0a5a003c08e81510139001605285790072011c1be80ab0545000e11e803b000645242724003801a189c03b800900da03a404a40018002027400a801f01ee04f400d4001803e027400a80f70bda000409e8011009a00fc02940018016007c1508027002a00b400286ab00061c64022806d0426000431b809d01ee38c405280a100be38ac2d5802b0202020417b8060800b007c36680450aae009c2f680130e1a415c01780048007011400f86cd0026000c00a82ff0139000e0228557003e01e400986cd000614b426a806f0fe9000e01080450aae007c03c80130d9a0a8483480ed0112000c4329115010e023408e9227261e1174187915300b900860228557003e01e400986cd05421b5c3c38865222a00dc73d802d004e005405e802101aa0002010c021000a003400f82a100260114366855700f239ec0e28637004a466c0044021803e0a8400980450d9a155c03c8e7b004209d400080250011011600f802d0052006c013801509b201140b2834a808b03dc04e403f800e012a01cc0a501b9009e26b806509ae009c17b84d509ae10ac2698c8900de11fc0278f6a804f135c034848709a600fc03486b3004e124401c808f012e1bb431a84d5096a03fc022811101b615e4038805b011602b204bc0690922009c359803f00721354768408f8db60a3a01cc8ed03b203fc01c86dd096900fe26a808f0146009c02680ed00161b2401f408f804e005c10f84d300d20e9c00c8491191212d437680a70162022c2bc812c8117182c057809e80e31244045808e80d3135c032c02700021244002806500461b1c03480a31d4501a6269802700d1019601384d300ca01a6295806880cb134c0148065012e14343658001004e1564002406589a600a401380650002124408e8071017e029c932809d0eea054401540bf8002009c03884d30052019428680be80d301e4034800500da072405fc64f003d02f60b291c8813f002c037847f1f823f9c1fb809e8173134c26d8050815f02bc6bc89e715820e6c638408d814e0232057c0af00d902de08e800e816b1aac85540af8be202ba059c3d1015d02c6273840e801f140c00740ad8a0e003a055c407001d02a629f800e814f148c00740a58932003a051c0a509a6028a052c0150a3a00aa051c0290a3200aa050c54b001d02160c48084800300046c7409f8002046204ec00113e100fe000803e80f7000405240798002479a03bc0011b3101c600091fa80df00041964069800210ba032c0010f310176000814a80b300043b740518002445a027c00103190136000921e808700043e7403d800224e201bc001197d00b60008d2280570004566402980023602011c0011b45007e0008c7a802b00046a5401380024b9a008c0f722a1002e0008d9c80130004608400580022e62001c493001d000600080050022000c0058579026e07140118c7900121ac40ca88550f5a05141cb8147001e143400f9107214e00a2005c0230022000c0048011001600dc001400b8016000400285f30056008c0098b7501c9004e015801100b2000a005c0130002359c011819510aa1eb400880050006051404e81c5028e005400587df0569004e0078023032a214c7fa8005000201b40158013032a21543d68857008618b40b081c9028d00ae01180110012000a011c02d0023000c0158011007a18dc01181c5028a47a439c40238356008a01ec00300560044002804d0af200f2026c023038a17b40a28169245100f60288381036210ea008c04d082600ac008803c809b000400280f480230514008403d828a0004097885b0e9e19343d1802b0002051403686b502020bdc7b8828d0266062c23d81a4805700ac0ca88550f5a312407d90cc805700040a28459159e00142f69147238a01bc099401fa44a1c42009ca1f144a28648ff8a1c801701dc0e2801e800b134c0008005028a2b3c22c8d4c800b00140a28e5b10aa1eb4363800300da004c88380292552002c83e802b01f22882009c0050006004c026803d001d013636a81451cb621543d6850f009a01a2009c6d5028a1b1c0018077099e01740094005800600140588077038a18dc1858065028a396c42a87ad0d8e007c009c077038a153422f400580261b540278767015a051472d88550f821eb497d82a1158e0014534404f8006051472d885f0f0e21543e087ad00d201c42698c488027000c0a28e5b10be1e1c42a87c10f5a013c034807100263122038c00b0e763252034ca5300162a5a027c6950d8e051435c80ad1cb621543e0936b158e29a4529907d259201c48a684a50c320c02016c4d50059010e50f92a914a100f626c80030c6a1484271403789aa00b435983970139004e26a80090059000e001803d1571000e034804f006e004c00084d50086000a034c013028a013c9069106809f146401b803d09a635c2021c19510ae00f41bb82cd0e1900de0a2803d006d005672d939b10a9004e01e8ab9238200f403d400580f24a4a000c01500021ad40028027009d000600a80270002005404e81c500261ab41cb800f00d2051417192368003) (ReplayFast.packedGroup 5 0x9cc124400780120054013801100da00840808013000e25bc7a68f410056081479e402b9e9a3d0410882031e7d008e00486cf059e019c015401b80360022009c01301f6088c080806d05060044010801d001e3d02009c01f01f6004400981c9056a1ecc3b180310235004e008802f0026008a004c02700220022000c1570001001e003814c8073001c049403784960002018c007089100be0038964805b45bc000402ba0ca0002014c7150001009635380008047001c64a4021800e067a00fc0071351007600382948037001c17840158d820002007c007049d002e54b800b002217b2005c00b1a7e001c0008c9509ba04044e180fb030a003c0088d39033e374c36081c70432021470a8b7c801f000400384db04cd002e00580111a71002e0038557192a06242c2806d039a067c08080fb1ba640148728d468013001c07d8008800f000426e801b0002003c00f800b000e005414f839102ca007468a40158002009c00780fb00da0bbc00a4007800e0c2c31c809080170004013800f01f6001c03686c100160bbc4aa8a3b00422ae40e680ef003a2a1c0cc80c680430004007801f800e1b041434007800201b400782ef004e001c00d801f144228ec0e489550176031a00fc00100da003c177839105160a7c0e48b4880370004013800f01f60bbc54b89c317c639343d987630035001e000802701f6007c15a87b30ec6001c54b89c30037046c0c384db1a71001e0008027003603ec00f82b50f661d6c71b81650ec6136c01380fb000e343c4db811b030e2a1a003c635000d007e000837f003601b400786c1004e07140e4937716fa05945b8401b80da01fc00d81db004e040400f80fb016621c47ac401f8002003c0ed802702021b047338f5b017226f4073896e8037076c00d8927004e040407d8f568037000400782ef01a2007c2e389f6800f001c00d401f804e00c200dc001001e1b0400584291abd003e00084dd001e009c080801b038e21c402b80551ece3dac04d801900fa0f1c7b4401b8002007c3b9801b09b635c200dc0010036009c07d810100da1dcc22881cd003a3d541228f668037000401380fb0ee6114400d401f800201b435185e50ee61144013800f003e006e69f80630035007e01385570bda007c4f08ab9030e001200fc01d0249006e000802702021dcc0ed847d1ea900565ea80ef17fd004e2f680048023136c000400f804e03ea005c00109ba000436f86cf1cfa000438d93c100ae495c0a74009833e093c20f400581ee01cc03a400389ba0006013801f002a00ac36680fd0026010c001802b002a0144000848b003e04840ba812b01060164296830f016a)) (q (ReplayFast.packedGroup 2 0x1a1c011836705a2134438485dd0b0500360048003000e015c04c801500520094006802d096e01040198340801b0024001805701360054367802505920b3c020806b096e00da003c009000600a436784bd0a920124164802c8003002400a8007003a000401c8034800f002400a8029004a001c00686371db2) (q (ReplayFast.packedGroup 1 0xc00089f3000a003c07d8dad1331001600f80038022003c01385ed000a002a000c01b0012001c00180150052009402a8219002e0064000800d0d0a) (ReplayFast.packedGroup 0 0x11004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32263 : (runProg 6 (evenMask 217) (s32263,get4 s32263 0) p32263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h78 h84 h90 h93 h107 h108 h117 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,(R (R Z4913 u78 78) u84 84),Z974,Z974⟩,⟨Z1895,Z5497,Z1895,Z1895⟩,⟨Z2694,Z6188,Z2694,Z2694⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z3976 u76 76) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1184,(R Z5005 u78 78),Z1184,Z1184⟩,⟨Z2078,Z5591,Z2078,Z2078⟩,⟨(R u121 Z2959 121),Z6448,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4444,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1464,(R Z5121 u84 84),Z1464,Z1464⟩,⟨Z2342,Z5725,Z2342,Z2342⟩,⟨(R Z3233 u64 64),(R Z6891 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z768,(R Z4807 u76 76),Z768,Z768⟩,⟨Z1714,Z5285,Z1714,Z1714⟩,⟨(R u121 Z2548 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3491,(R Z7297 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z4934 u56 56) u78 78) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1937,(R (R Z5517 u93 93) u117 117),Z1937,Z1937⟩,⟨Z2741,Z6252,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z326 71),(R Z4079 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5031 u78 78),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2136,Z5631,Z2136,Z2136⟩,⟨(R u121 Z3045 121),Z6512,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z609,Z4624,Z609,Z609⟩,⟨Z1568,(R Z5165 u84 84),Z1568,Z1568⟩,⟨(R u126 Z2377 126),(R Z5749 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨(R Z809 u76 76),(R Z4830 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1755,(R Z5421 u93 93),Z1755,Z1755⟩,⟨Z2605,(R Z5871 u117 117),Z2605,Z2605⟩,⟨Z3546,Z7520,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,(R (R Z4966 u78 78) u93 93),Z1115,Z1115⟩,⟨(R u7 Z1986 7),(R Z5541 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z6324,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4143 u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1360,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5651 u56 56) u120 120),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u108 Z3117 108),Z6584,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z659,(R (R Z4736 u76 76) u78 78),Z659,Z659⟩,⟨(R Z1603 u93 93),Z5214,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2430,Z5778,Z2430,Z2430⟩,⟨Z3373,Z7071,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4864 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5442,Z1797,Z1797⟩,⟨Z2644,Z6076,Z2644,Z2644⟩,⟨Z3591,Z7680,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4984 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2943 57),Z6382,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4380 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R (R Z5069 u84 84) u117 117),Z1387,Z1387⟩,⟨(R u108 Z2282 108),Z5693,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3200 126),Z6672,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4758 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5240,Z1659,Z1659⟩,⟨(R Z2478 u64 64),(R (R Z5829 u56 56) u120 120),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3433,Z7107,Z3433,Z3433⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4891 u56 56) u76 76) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5469 u117 117),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2664,(R Z6130 u28 28),Z2664,Z2664⟩,⟨Z3620,(R Z7766 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z1023,Z1023⟩,⟨Z1919,Z5502,Z1919,Z1919⟩,⟨(R (R Z2715 u84 84) u120 120),Z6200,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4011 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),(R Z5010 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2083,Z5601,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6464,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4465,Z493,Z493⟩,⟨(R Z1472 u30 30),(R Z5138 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2347,Z5731,Z2347,Z2347⟩,⟨Z3257,Z6895,Z3257,Z3257⟩⟩,⟨⟨Z774,(R (R Z4813 u76 76) u93 93),Z774,Z774⟩,⟨Z1729,Z5292,Z1729,Z1729⟩,⟨Z2573,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2573,Z2573⟩,⟨Z3503,Z7390,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z1082,(R Z4953 u78 78),Z1082,Z1082⟩,⟨Z1954,(R Z5521 u93 93),Z1954,Z1954⟩,⟨(R u62 Z2777 62),Z6268,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4095 u78 78),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1276 121),(R Z5035 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z5635 u56 56) u120 120),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u121 Z3055 121),Z6532,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z621,Z4647,Z621,Z621⟩,⟨Z1578,(R Z5172 u84 84),Z1578,Z1578⟩,⟨(R u126 Z2388 126),Z5761,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3322,(R Z6992 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,(R Z5426 u93 93),Z1759,Z1759⟩,⟨Z2611,Z6031,Z2611,Z2611⟩,⟨Z3551,(R Z7588 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,(R (R Z4971 u78 78) u93 93),Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2868,Z6340,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z369 71),Z4224,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1368,(R (R Z5052 u78 78) u117 117),Z1368,Z1368⟩,⟨(R u107 Z2226 107),Z5657,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6600,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4741 u76 76) u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1614,(R (R Z5219 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u107 Z2438 107),(R Z5785 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3384,Z7076,Z3384,Z3384⟩⟩,⟨⟨(R u26 Z875 26),(R Z4877 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1818,Z5453,Z1818,Z1818⟩,⟨Z2649,Z6094,Z2649,Z2649⟩,⟨Z3596,(R Z7695 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R (R (R Z5574 u56 56) u93 93) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2947 57),Z6400,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4393 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5088 u84 84) u93 93),Z1391,Z1391⟩,⟨Z2299,(R (R Z5699 u56 56) u120 120),Z2299,Z2299⟩,⟨(R u126 Z3205 126),Z6702,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1677 1),(R (R Z5255 u56 56) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u108 Z2485 108),(R (R Z5835 u56 56) u120 120),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3443,(R Z7130 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z938,(R Z4897 u76 76),Z938,Z938⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5483,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2669,Z6142,Z2669,Z2669⟩,⟨Z3644,Z7848,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z4924 u78 78),Z1044,Z1044⟩,⟨(R Z1923 u117 117),(R (R Z5506 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2723,Z6224,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4035 u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R Z5015 u78 78),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5609,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6484,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4528,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1554,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1554,Z1554⟩,⟨(R u62 Z2356 62),Z5736,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3261,Z6900,Z3261,Z3261⟩⟩,⟨⟨Z778,(R (R Z4819 u76 76) u93 93),Z778,Z778⟩,⟨Z1741,Z5302,Z1741,Z1741⟩,⟨(R Z2582 u58 58),(R (R Z5861 u56 56) u120 120),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3519,(R Z7448 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1092,(R Z4958 u78 78),Z1092,Z1092⟩,⟨Z1972,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1972,Z1972⟩,⟨(R u62 Z2790 62),Z6288,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5039 u56 56) u78 78) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2173 108),Z5641,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3059 121),(R Z6548 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1586,(R Z5181 u84 84),Z1586,Z1586⟩,⟨Z2411,Z5766,Z2411,Z2411⟩,⟨Z3327,(R Z6999 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4845 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,(R Z5430 u93 93),Z1764,Z1764⟩,⟨Z2620,Z6044,Z2620,Z2620⟩,⟨Z3568,(R Z7592 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3854,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1128,(R (R (R Z4975 u78 78) u93 93) u117 117),Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R Z5560 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6356,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4313 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5056 u78 78),Z1373,Z1373⟩,⟨(R u107 Z2241 107),(R (R Z5669 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6636,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4746 u76 76) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z5224 u93 93),Z1637,Z1637⟩,⟨(R u107 Z2444 107),Z5817,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3390,Z7083,Z3390,Z3390⟩⟩,⟨⟨(R u26 Z884 26),(R Z4881 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1830,Z5459,Z1830,Z1830⟩,⟨Z2656,Z6110,Z2656,Z2656⟩,⟨Z3610,(R Z7742 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z267,Z3879,Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z4992 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2054 u56 56),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2951 121),(R Z6412 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4409 u56 56) u93 93) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5099 u56 56) u84 84) u120 120),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R (R Z5706 u56 56) u120 120),Z2313,Z2313⟩,⟨(R u126 Z3209 126),Z6712,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4776 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R (R Z5265 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R (R Z5840 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3451,(R Z7136 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z958,(R (R (R Z4901 u56 56) u76 76) u120 120),Z958,Z958⟩,⟨(R u68 Z1863 68),Z5488,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2676,Z6160,Z2676,Z2676⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),(R Z4930 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1930,(R Z5511 u93 93),Z1930,Z1930⟩,⟨Z2732,Z6236,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4065 u78 78) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5019 u78 78),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5616,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6494 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4579 u56 56) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1562,(R Z5151 u84 84),Z1562,Z1562⟩,⟨(R u62 Z2364 62),(R (R Z5744 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3294 126),Z6941,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z804,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z804,Z804⟩,⟨Z1750,(R (R Z5310 u56 56) u120 120),Z1750,Z1750⟩,⟨Z2590,(R (R Z5866 u56 56) u120 120),Z2590,Z2590⟩,⟨Z3525,Z7481,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,(R (R Z4962 u78 78) u117 117),Z1103,Z1103⟩,⟨Z1976,(R Z5537 u93 93),Z1976,Z1976⟩,⟨(R u126 Z2818 126),Z6304,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4121 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1352,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6568 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4724 u56 56) u120 120),Z653,Z653⟩,⟨Z1598,(R Z5186 u84 84),Z1598,Z1598⟩,⟨Z2425,(R (R Z5771 u56 56) u120 120),Z2425,Z2425⟩,⟨Z3337,Z7063,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z4860 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1789 u43 43),Z5437,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2635,Z6056,Z2635,Z2635⟩,⟨Z3574,Z7626,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3861,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z4979 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5564 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z6370,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4348,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R Z5063 u84 84),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5687,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3195 126),Z6652,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4750 u76 76) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1649,Z1649⟩,⟨Z2458,Z5822,Z2458,Z2458⟩,⟨Z3425,Z7090,Z3425,Z3425⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4886 u56 56) u76 76) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1848 68),Z5463,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z6116,Z2660,Z2660⟩,⟨Z3615,(R Z7753 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z271,Z3883,Z271,Z271⟩,⟨(R u71 Z1174 71),(R Z5000 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,(R (R Z5583 u93 93) u117 117),Z2067,Z2067⟩,⟨(R u121 Z2955 121),Z6428,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4431,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2320,(R Z5713 u117 117),Z2320,Z2320⟩,⟨Z3229,Z6887,Z3229,Z3229⟩⟩,⟨⟨Z754,(R (R Z4799 u76 76) u93 93),Z754,Z754⟩,⟨(R u65 Z1703 65),Z5271,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,Z7158,Z3458,Z3458⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4906 u78 78) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1885,Z5493,Z1885,Z1885⟩,⟨Z2686,Z6172,Z2686,Z2686⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z977,(R (R Z4914 u78 78) u84 84),Z977,Z977⟩,⟨Z1897,Z5498,Z1897,Z1897⟩,⟨Z2695,Z6192,Z2695,Z2695⟩⟩,⟨⟨Z296,(R (R Z3995 u76 76) u93 93),Z296,Z296⟩,⟨Z1193,(R Z5006 u78 78),Z1193,Z1193⟩,⟨(R Z2079 u120 120),Z5592,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2960 121),Z6452,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4459 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2344,Z5726,Z2344,Z2344⟩,⟨(R Z3234 u64 64),Z6892,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z769,(R (R Z4809 u76 76) u117 117),Z769,Z769⟩,⟨Z1723,(R Z5288 u117 117),Z1723,Z1723⟩,⟨(R Z2556 u117 117),(R (R Z5851 u56 56) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3498,Z7302,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z4935 u78 78),Z1076,Z1076⟩,⟨Z1940,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1940,Z1940⟩,⟨Z2744,(R Z6256 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z330 71),(R Z4081 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5032 u78 78) u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2141,Z5632,Z2141,Z2141⟩,⟨(R u121 Z3046 121),Z6516,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z615,(R Z4636 u117 117),Z615,Z615⟩,⟨Z1571,(R (R Z5168 u84 84) u117 117),Z1571,Z1571⟩,⟨(R u126 Z2380 126),(R (R Z5750 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,Z6980,Z3319,Z3319⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4831 u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1756,(R Z5423 u93 93),Z1756,Z1756⟩,⟨Z2607,(R (R Z5872 u56 56) u120 120),Z2607,Z2607⟩,⟨Z3547,(R Z7529 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z4967 u78 78) u93 93),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z5543 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,Z6328,Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1363 u28 28),(R Z5049 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5652,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3119,Z6592,Z3119,Z3119⟩⟩,⟨⟨Z663,(R (R (R Z4737 u76 76) u78 78) u93 93),Z663,Z663⟩,⟨Z1604,Z5215,Z1604,Z1604⟩,⟨(R u107 Z2433 107),(R (R Z5780 u56 56) u120 120),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3375,(R Z7072 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z859,(R (R (R Z4865 u56 56) u76 76) u120 120),Z859,Z859⟩,⟨(R u107 Z1799 107),Z5446,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2645,Z6080,Z2645,Z2645⟩,⟨Z3593,(R Z7689 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4985 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5570 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2944 57),Z6384,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4383 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1388,Z1388⟩,⟨(R u108 Z2285 108),(R (R Z5695 u56 56) u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3201 126),Z6680,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4760 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5241,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5831,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3437,(R Z7118 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z917,(R Z4892 u76 76),Z917,Z917⟩,⟨(R u68 Z1854 68),(R (R Z5470 u56 56) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,(R Z6131 u28 28),Z2665,Z2665⟩,⟨Z3632,(R Z7768 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R (R Z4919 u78 78) u84 84),Z1032,Z1032⟩,⟨(R Z1920 u117 117),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6208,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4019 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z5011 u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2089 57),Z5602,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6468,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z514,Z4467,Z514,Z514⟩,⟨(R u126 Z1541 126),(R Z5140 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2348,Z5732,Z2348,Z2348⟩,⟨Z3258,Z6896,Z3258,Z3258⟩⟩,⟨⟨Z775,(R (R Z4814 u76 76) u93 93),Z775,Z775⟩,⟨Z1734,(R (R Z5295 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2576,(R Z5858 u117 117),Z2576,Z2576⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1083,(R Z4954 u78 78),Z1083,Z1083⟩,⟨Z1957,(R Z5524 u93 93),Z1957,Z1957⟩,⟨(R u62 Z2780 62),Z6272,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z334,(R Z4099 u78 78),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5036 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5636,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6534 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z623,(R (R Z4663 u56 56) u120 120),Z623,Z623⟩,⟨Z1579,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1579,Z1579⟩,⟨(R u126 Z2391 126),Z5762,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3323,(R Z6993 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),(R Z4836 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R (R Z5427 u93 93) u117 117),Z1760,Z1760⟩,⟨Z2612,Z6032,Z2612,Z2612⟩,⟨Z3563,(R Z7589 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,(R (R Z4972 u78 78) u93 93),Z1125,Z1125⟩,⟨(R u7 Z1995 7),(R Z5549 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2869,Z6342,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z370 71),(R Z4240 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R (R Z5053 u78 78) u117 117),Z1369,Z1369⟩,⟨(R u107 Z2228 107),(R (R Z5660 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6608,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4743 u76 76) u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5220,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R (R Z5786 u56 56) u120 120),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3385,Z7077,Z3385,Z3385⟩⟩,⟨⟨Z877,(R Z4878 u76 76),Z877,Z877⟩,⟨Z1819,Z5456,Z1819,Z1819⟩,⟨Z2651,Z6095,Z2651,Z2651⟩,⟨Z3606,(R Z7696 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4989 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2048,(R Z5575 u93 93),Z2048,Z2048⟩,⟨(R (R u57 Z2948 57) u58 58),Z6404,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z436,(R Z4397 u93 93),Z436,Z436⟩,⟨Z1392,(R Z5091 u84 84),Z1392,Z1392⟩,⟨Z2304,Z5701,Z2304,Z2304⟩,⟨(R u126 Z3206 126),Z6708,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4770 u76 76) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1678 1),Z5258,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u108 Z2487 108),(R (R Z5836 u56 56) u120 120),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3445,(R Z7132 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z940,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z940,Z940⟩,⟨(R u68 Z1860 68),(R Z5484 u117 117),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z6148,Z2670,Z2670⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R Z4926 u78 78),Z1046,Z1046⟩,⟨Z1924,(R (R Z5507 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2726,Z6226,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4036 u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R Z5016 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2115 121),Z5610,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6486,Z3018,Z3018⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4543 u56 56) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1556,(R Z5146 u84 84),Z1556,Z1556⟩,⟨(R u62 Z2358 62),Z5737,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3263,(R Z6922 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z780,(R (R Z4820 u76 76) u93 93),Z780,Z780⟩,⟨Z1743,(R (R Z5304 u56 56) u120 120),Z1743,Z1743⟩,⟨(R Z2584 u58 58),Z5862,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3521,(R Z7451 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z4959 u78 78),Z1095,Z1095⟩,⟨Z1973,(R Z5534 u93 93),Z1973,Z1973⟩,⟨(R u62 Z2792 62),Z6292,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5040 u78 78),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 Z2177 108),Z5642,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6560 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1588,(R Z5182 u84 84),Z1588,Z1588⟩,⟨Z2415,Z5767,Z2415,Z2415⟩,⟨Z3328,Z7017,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨Z2623,Z6046,Z2623,Z2623⟩,⟨Z3569,(R Z7594 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3858,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1129,(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z5561 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6360,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4316 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5058 u84 84),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5680,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u62 Z3181 62),Z6644,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4747 u76 76) u78 78) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z5227 u93 93),Z1638,Z1638⟩,⟨(R u107 Z2446 107),(R Z5819 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3415,Z7084,Z3415,Z3415⟩⟩,⟨⟨Z887,(R Z4882 u76 76),Z887,Z887⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5460 u117 117),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2657,Z6111,Z2657,Z2657⟩,⟨Z3611,(R Z7743 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z268,Z3880,Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z4994 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u56 56),(R Z5580 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2952 121),Z6416,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5101 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2316,Z5709,Z2316,Z2316⟩,⟨(R u126 Z3210 126),Z6884,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4777 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5266,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z5841,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩,⟨⟨Z961,(R (R (R Z4902 u56 56) u76 76) u120 120),Z961,Z961⟩,⟨(R u108 (R u68 Z1864 68) 108),(R Z5490 u117 117),(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2680,Z6162,Z2680,Z2680⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R Z4931 u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1931,(R Z5513 u93 93),Z1931,Z1931⟩,⟨Z2735,Z6240,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4067 u78 78) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5020 u78 78),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5625,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),(R Z6496 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z4580 u56 56) u120 120),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1563,(R (R Z5153 u84 84) u117 117),Z1563,Z1563⟩,⟨(R u62 Z2365 62),Z5746,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3303 126),Z6945,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4824 u76 76) u93 93),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1752,(R (R Z5311 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2596,(R (R Z5867 u56 56) u120 120),Z2596,Z2596⟩,⟨Z3530,(R Z7491 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3800,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,(R (R (R Z4963 u56 56) u78 78) u120 120),Z1105,Z1105⟩,⟨Z1977,(R (R Z5538 u93 93) u117 117),Z1977,Z1977⟩,⟨Z2825,Z6308,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R Z4123 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1353,(R Z5045 u78 78),Z1353,Z1353⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5648 u117 117),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6572,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4727 u56 56) u120 120),Z654,Z654⟩,⟨(R Z1600 u93 93),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2426 u43 43),Z5772,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3339,Z7067,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),(R Z4861 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),(R Z5439 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2640,Z6060,Z2640,Z2640⟩,⟨Z3575,(R Z7633 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3862,Z194,Z194⟩,⟨(R u7 Z1139 7),(R Z4980 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5565 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6372,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4356 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R Z5065 u84 84),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5689 u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3197 126),Z6656,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4751 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,(R Z5233 u93 93),Z1654,Z1654⟩,⟨Z2463,(R Z5824 u117 117),Z2463,Z2463⟩,⟨Z3427,Z7093,Z3427,Z3427⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4887 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z1849 108),Z5465,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2661,Z6120,Z2661,Z2661⟩,⟨Z3616,(R Z7754 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z5001 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,(R (R (R Z5584 u56 56) u93 93) u120 120),Z2069,Z2069⟩,⟨(R u121 Z2956 121),Z6432,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4439,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2321,(R (R Z5714 u56 56) u120 120),Z2321,Z2321⟩,⟨Z3230,Z6888,Z3230,Z3230⟩⟩,⟨⟨Z758,(R Z4800 u76 76),Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z5273 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z5846,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z4908 u78 78) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1888,Z5494,Z1888,Z1888⟩,⟨(R Z2687 u56 56),Z6176,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,(R (R Z4915 u78 78) u84 84),Z983,Z983⟩,⟨Z1899,(R Z5499 u117 117),Z1899,Z1899⟩,⟨Z2700,(R Z6194 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R Z297 u78 78),(R Z3997 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1194,(R (R Z5008 u78 78) u117 117),Z1194,Z1194⟩,⟨(R Z2081 u120 120),(R (R Z5595 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2961 121),(R Z6456 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4460 u56 56) u120 120),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R Z5125 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2345,(R Z5728 u117 117),Z2345,Z2345⟩,⟨(R Z3235 u64 64),Z6893,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z770,(R (R (R Z4810 u56 56) u76 76) u120 120),Z770,Z770⟩,⟨Z1724,(R (R Z5289 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2560,Z5852,Z2560,Z2560⟩,⟨Z3500,(R Z7322 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R Z4936 u78 78),Z1077,Z1077⟩,⟨Z1943,(R Z5519 u93 93),Z1943,Z1943⟩,⟨Z2745,Z6260,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z331 71),(R Z4083 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2143,Z5633,Z2143,Z2143⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6524,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z618,(R (R Z4639 u56 56) u120 120),Z618,Z618⟩,⟨Z1572,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1572,Z1572⟩,⟨(R u126 Z2382 126),(R (R Z5751 u56 56) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3320,(R Z6982 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z811,(R Z4832 u76 76),Z811,Z811⟩,⟨Z1757,(R Z5424 u93 93),Z1757,Z1757⟩,⟨Z2608,Z5947,Z2608,Z2608⟩,⟨Z3548,(R Z7568 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,(R (R Z4968 u78 78) u93 93),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z5544 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2848 u56 56),Z6331,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1364 u28 28),(R Z5050 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5653,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3124,Z6594,Z3124,Z3124⟩⟩,⟨⟨Z665,(R (R Z4738 u76 76) u78 78),Z665,Z665⟩,⟨(R Z1605 u93 93),Z5216,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2435,Z5782,Z2435,Z2435⟩,⟨Z3380,Z7073,Z3380,Z3380⟩⟩,⟨⟨Z864,(R Z4866 u76 76),Z864,Z864⟩,⟨(R u107 Z1805 107),Z5447,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2646,Z6084,Z2646,Z2646⟩,⟨Z3594,(R Z7690 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4986 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z5571 u93 93),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6394,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4391 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5071 u84 84),Z1389,Z1389⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5696,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u126 Z3203 126),Z6682,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4761 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z5244 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3439,(R Z7128 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z926,(R Z4893 u76 76),Z926,Z926⟩,⟨(R u68 Z1857 68),Z5472,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,(R Z6132 u28 28),Z2666,Z2666⟩,⟨Z3633,Z7826,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,(R Z4922 u78 78),Z1038,Z1038⟩,⟨(R Z1921 u117 117),(R Z5504 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6212,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4023 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1207 u56 56),(R Z5013 u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2091 57),(R (R Z5605 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6472,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4504 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5141 u84 84),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u62 Z2351 62),(R Z5734 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3259,Z6898,Z3259,Z3259⟩⟩,⟨⟨Z776,(R (R Z4816 u76 76) u93 93),Z776,Z776⟩,⟨Z1735,(R (R Z5300 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2579,(R Z5859 u117 117),Z2579,Z2579⟩,⟨Z3506,(R Z7444 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z4955 u78 78),Z1088,Z1088⟩,⟨Z1962,(R Z5525 u93 93),Z1962,Z1962⟩,⟨(R u62 Z2781 62),Z6276,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4105 u78 78) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5037 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2161 u58 58),Z5637,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3057 121),(R Z6535 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z625,Z4671,Z625,Z625⟩,⟨Z1584,(R Z5178 u84 84),Z1584,Z1584⟩,⟨Z2401,(R Z5764 u117 117),Z2401,Z2401⟩,⟨Z3324,(R Z6995 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z828 1),(R Z4837 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1761,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1761,Z1761⟩,⟨Z2613,Z6036,Z2613,Z2613⟩,⟨Z3564,(R Z7590 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R (R Z4973 u78 78) u93 93),Z1126,Z1126⟩,⟨(R u7 Z1996 7),(R Z5550 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6348,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨Z387,(R (R Z4243 u56 56) u120 120),Z387,Z387⟩,⟨Z1370,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1370,Z1370⟩,⟨(R u107 Z2230 107),Z5662,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6622,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4744 u76 76) u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5222 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R (R Z5787 u56 56) u120 120),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3386,Z7080,Z3386,Z3386⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4879 u76 76) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1821,Z5457,Z1821,Z1821⟩,⟨Z2652,Z6100,Z2652,Z2652⟩,⟨Z3608,(R Z7738 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z247,Z3877,Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z4990 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R Z5576 u93 93),Z2052,Z2052⟩,⟨(R u121 Z2949 121),Z6408,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R (R Z4405 u93 93) u117 117),Z440,Z440⟩,⟨Z1393,(R Z5092 u84 84),Z1393,Z1393⟩,⟨Z2308,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2308,Z2308⟩,⟨(R u126 Z3207 126),Z6710,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4771 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5260,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z5837,Z2489,Z2489⟩,⟨Z3446,(R Z7134 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z942,(R (R Z4899 u76 76) u117 117),Z942,Z942⟩,⟨(R u108 Z1861 108),(R (R Z5485 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2674,Z6150,Z2674,Z2674⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1047,(R Z4927 u78 78),Z1047,Z1047⟩,⟨Z1925,Z5508,Z1925,Z1925⟩,⟨Z2729,Z6228,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5017 u78 78) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),(R (R Z5614 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6488,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4544 u56 56) u120 120),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1557,(R Z5149 u84 84),Z1557,Z1557⟩,⟨(R u62 Z2360 62),(R (R Z5740 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3291 126),Z6927,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z782,(R (R Z4821 u76 76) u93 93),Z782,Z782⟩,⟨Z1744,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1744,Z1744⟩,⟨(R Z2585 u58 58),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3522,Z7466,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3783,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1097 u30 30),(R Z4960 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1974,(R Z5535 u93 93),Z1974,Z1974⟩,⟨(R u126 Z2815 126),Z6296,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4117 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5041 u78 78),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,(R (R Z5644 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3071,(R Z6562 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4720 u117 117),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1589,(R (R Z5183 u84 84) u117 117),Z1589,Z1589⟩,⟨Z2417,Z5768,Z2417,Z2417⟩,⟨Z3331,Z7029,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),(R Z4853 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z5435,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2632,Z6048,Z2632,Z2632⟩,⟨Z3570,(R Z7595 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3859,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z4977 u78 78) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R (R Z5562 u93 93) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2877 u117 117),(R Z6362 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4328,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1376,(R (R Z5059 u84 84) u93 93),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5684 u56 56) u120 120),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u62 Z3191 62),Z6646,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,(R Z5228 u93 93),Z1639,Z1639⟩,⟨Z2451,(R (R Z5820 u56 56) u120 120),Z2451,Z2451⟩,⟨Z3422,(R Z7085 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z897,(R Z4883 u76 76),Z897,Z897⟩,⟨(R u108 Z1846 108),(R (R Z5461 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2658,Z6112,Z2658,Z2658⟩,⟨Z3613,(R Z7746 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z269,Z3881,Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z4995 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2953 121),Z6420,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z453,(R (R (R Z4412 u56 56) u93 93) u120 120),Z453,Z453⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5107 u84 84) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2318,Z5710,Z2318,Z2318⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z749 71),(R Z4778 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5267,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z5842,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,Z7147,Z3454,Z3454⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4903 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1871,(R (R Z5491 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2681,Z6164,Z2681,Z2681⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4932 u78 78),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1934,(R Z5514 u93 93),Z1934,Z1934⟩,⟨Z2738,Z6244,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z324 71),(R Z4069 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5029 u78 78),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5629 u56 56) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),Z6500,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,Z4587,Z599,Z599⟩,⟨Z1564,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1564,Z1564⟩,⟨(R u62 Z2367 62),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3306 126),Z6957,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4825 u76 76) u93 93),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1753,(R Z5418 u93 93),Z1753,Z1753⟩,⟨Z2598,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2598,Z2598⟩,⟨Z3531,Z7510,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z4964 u78 78),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,(R Z6312 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R Z4124 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5046 u78 78),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5649 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6576,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z656,(R (R (R Z4733 u76 76) u78 78) u84 84),Z656,Z656⟩,⟨(R Z1601 u93 93),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2427 u43 43),Z5773,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3341,Z7068,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z853 65),(R Z4862 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),(R (R Z5440 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2642,(R Z6064 u28 28),Z2642,Z2642⟩,⟨Z3579,Z7641,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4981 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5566 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6376,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4360 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,(R Z5066 u84 84),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z5690 u56 56) u120 120),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3198 126),Z6664,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,(R Z5234 u93 93),Z1656,Z1656⟩,⟨(R (R Z2475 u44 44) u64 64),Z5826,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3428,(R Z7097 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4888 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1851 68),Z5466,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2662,Z6124,Z2662,Z2662⟩,⟨Z3618,(R Z7757 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z292,(R (R Z3973 u76 76) u78 78),Z292,Z292⟩,⟨Z1177,(R Z5002 u78 78),Z1177,Z1177⟩,⟨Z2071,(R (R (R Z5585 u56 56) u93 93) u120 120),Z2071,Z2071⟩,⟨(R u121 Z2957 121),Z6440,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,Z4441,Z462,Z462⟩,⟨Z1459,(R (R Z5113 u84 84) u93 93),Z1459,Z1459⟩,⟨Z2336,Z5715,Z2336,Z2336⟩,⟨Z3231,Z6889,Z3231,Z3231⟩⟩,⟨⟨Z759,(R Z4803 u76 76),Z759,Z759⟩,⟨Z1706,(R (R Z5274 u56 56) u120 120),Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3470,(R Z7248 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z4910 u78 78) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1893,(R Z5495 u117 117),Z1893,Z1893⟩,⟨(R Z2689 u56 56),Z6180,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R (R Z4917 u78 78) u84 84) u117 117),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1902,(R (R Z5500 u56 56) u120 120),Z1902,Z1902⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6196 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3999 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1203,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1203,Z1203⟩,⟨(R Z2082 u120 120),Z5598,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2962 121),Z6460,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4461,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1471 u30 30),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2346,(R (R Z5729 u56 56) u120 120),Z2346,Z2346⟩,⟨Z3255,Z6894,Z3255,Z3255⟩⟩,⟨⟨Z771,(R Z4812 u76 76),Z771,Z771⟩,⟨Z1726,Z5290,Z1726,Z1726⟩,⟨Z2572,(R (R Z5854 u56 56) u120 120),Z2572,Z2572⟩,⟨Z3501,(R Z7360 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3760,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1079,(R (R Z4952 u78 78) u93 93),Z1079,Z1079⟩,⟨Z1951,(R Z5520 u93 93),Z1951,Z1951⟩,⟨Z2772,Z6264,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),(R Z4091 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5034 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z5634 u117 117),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u121 Z3048 121),Z6526,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z620,(R (R Z4640 u56 56) u120 120),Z620,Z620⟩,⟨Z1574,(R Z5171 u84 84),Z1574,Z1574⟩,⟨(R u126 Z2386 126),Z5752,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3321,Z6990,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4834 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5425 u93 93),Z1758,Z1758⟩,⟨Z2610,Z6030,Z2610,Z2610⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,(R (R Z4969 u78 78) u93 93),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u56 56),Z6332,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4197 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5656,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6596,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4739 u76 76) u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1606,(R Z5218 u117 117),Z1606,Z1606⟩,⟨Z2437,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2437,Z2437⟩,⟨Z3382,Z7075,Z3382,Z3382⟩⟩,⟨⟨(R u26 Z866 26),(R Z4867 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1814 u67 67),(R (R Z5451 u56 56) u120 120),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2647,Z6092,Z2647,Z2647⟩,⟨Z3595,(R Z7692 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z4987 u78 78) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2031,(R (R Z5573 u93 93) u117 117),Z2031,Z2031⟩,⟨(R u57 Z2946 57),Z6395,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4392 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z5072 u84 84),Z1390,Z1390⟩,⟨Z2295,Z5697,Z2295,Z2295⟩,⟨(R u126 Z3204 126),Z6688,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4762 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5245,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,(R Z5834 u117 117),Z2484,Z2484⟩,⟨Z3441,(R Z7129 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z935,(R (R (R Z4895 u56 56) u76 76) u120 120),Z935,Z935⟩,⟨(R u108 Z1858 108),Z5481,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2668,Z6136,Z2668,Z2668⟩,⟨Z3642,Z7835,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,(R (R Z4923 u78 78) u93 93),Z1041,Z1041⟩,⟨(R Z1922 u117 117),(R Z5505 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2722,Z6216,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4033 u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R Z5014 u78 78),Z1210,Z1210⟩,⟨(R u57 Z2100 57),Z5606,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6476,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4524,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R Z5142 u84 84),Z1553,Z1553⟩,⟨(R u62 Z2354 62),(R (R Z5735 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3260,Z6899,Z3260,Z3260⟩⟩,⟨⟨Z777,(R (R Z4818 u76 76) u93 93),Z777,Z777⟩,⟨Z1740,Z5301,Z1740,Z1740⟩,⟨(R Z2581 u58 58),(R (R Z5860 u56 56) u120 120),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3512,(R Z7445 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1089,(R Z4956 u78 78),Z1089,Z1089⟩,⟨Z1971,(R Z5526 u93 93),Z1971,Z1971⟩,⟨(R u62 Z2789 62),Z6284,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4109 u56 56) u78 78) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5038 u78 78) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z5640 u56 56) u120 120),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6536 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z638,(R (R Z4684 u56 56) u120 120),Z638,Z638⟩,⟨Z1585,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1585,Z1585⟩,⟨Z2404,(R (R Z5765 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3326,(R Z6996 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z830 1),(R Z4841 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1762,(R Z5429 u93 93),Z1762,Z1762⟩,⟨Z2619,Z6040,Z2619,Z2619⟩,⟨Z3566,(R Z7591 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3835,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1127,(R (R Z4974 u78 78) u93 93),Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R Z5559 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6352,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4244 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R (R Z5055 u56 56) u78 78) u120 120),Z1372,Z1372⟩,⟨(R u107 Z2233 107),Z5665,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6632,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z705,(R (R Z4745 u76 76) u78 78),Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5223 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z5788,Z2441,Z2441⟩,⟨Z3388,Z7081,Z3388,Z3388⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1824,Z5458,Z1824,Z1824⟩,⟨Z2655,Z6108,Z2655,Z2655⟩,⟨Z3609,(R Z7739 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z259,Z3878,Z259,Z259⟩,⟨(R u71 Z1165 71),(R Z4991 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u56 56),(R (R Z5577 u93 93) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2950 121),(R Z6410 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4408 u93 93) u117 117),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1427,(R Z5096 u84 84),Z1427,Z1427⟩,⟨Z2310,(R (R Z5705 u56 56) u120 120),Z2310,Z2310⟩,⟨(R u126 Z3208 126),Z6711,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4774 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5261,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2504,(R Z5839 u117 117),Z2504,Z2504⟩,⟨Z3447,(R Z7135 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z943,(R (R Z4900 u76 76) u117 117),Z943,Z943⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5487,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2675,Z6158,Z2675,Z2675⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,(R Z4929 u78 78),Z1049,Z1049⟩,⟨Z1928,(R Z5510 u93 93),Z1928,Z1928⟩,⟨Z2731,Z6232,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4051 u78 78) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5018 u56 56) u78 78) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6492,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z547,Z4559,Z547,Z547⟩,⟨Z1560,(R Z5150 u84 84),Z1560,Z1560⟩,⟨(R u62 Z2362 62),Z5742,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3293 126),(R Z6936 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z794,(R (R (R Z4822 u76 76) u93 93) u117 117),Z794,Z794⟩,⟨Z1746,(R Z5309 u117 117),Z1746,Z1746⟩,⟨Z2589,(R Z5865 u117 117),Z2589,Z2589⟩,⟨Z3524,Z7467,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4961 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,(R Z5536 u93 93),Z1975,Z1975⟩,⟨(R u126 Z2816 126),Z6300,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4119 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R (R Z5043 u78 78) u117 117),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5646,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6564 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4723 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1597,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1597,Z1597⟩,⟨(R Z2423 u43 43),Z5769,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3333,(R Z7043 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5436,Z1788,Z1788⟩,⟨Z2634,Z6052,Z2634,Z2634⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3860,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z4978 u78 78) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),Z6368,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4340,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1378,(R Z5060 u84 84),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5686,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6648,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4749 u76 76) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R (R Z5231 u93 93) u117 117),Z1640,Z1640⟩,⟨Z2454,Z5821,Z2454,Z2454⟩,⟨Z3424,Z7087,Z3424,Z3424⟩⟩,⟨⟨Z909,(R (R Z4885 u76 76) u117 117),Z909,Z909⟩,⟨Z1847,Z5462,Z1847,Z1847⟩,⟨Z2659,Z6114,Z2659,Z2659⟩,⟨Z3614,(R Z7752 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z270,Z3882,Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,(R (R Z5582 u93 93) u117 117),Z2058,Z2058⟩,⟨(R u121 Z2954 121),Z6424,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4413 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5109 u84 84) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2319,Z5711,Z2319,Z2319⟩,⟨Z3228,Z6886,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5269,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z5843 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,Z7156,Z3456,Z3456⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z4904 u78 78) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1879,Z5492,Z1879,Z1879⟩,⟨Z2682,Z6168,Z2682,Z2682⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4933 u78 78) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1936,(R Z5515 u93 93),Z1936,Z1936⟩,⟨Z2740,Z6248,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z325 71),(R Z4071 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5030 u78 78),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2126 121),Z5630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6508,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z603,Z4623,Z603,Z603⟩,⟨Z1566,(R Z5156 u84 84),Z1566,Z1566⟩,⟨(R u62 Z2368 62),(R Z5748 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3315 u120 120),(R Z6961 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4828 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1754,(R Z5420 u93 93),Z1754,Z1754⟩,⟨Z2602,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2602,Z2602⟩,⟨Z3545,(R Z7512 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z4965 u78 78),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R Z5540 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,Z6316,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4133 u84 84) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1359,(R (R Z5047 u78 78) u117 117),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5650 u56 56) u120 120),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u108 Z3116 108),Z6580,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z657,(R (R Z4734 u76 76) u78 78),Z657,Z657⟩,⟨(R Z1602 u93 93),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2428 107),(R (R Z5776 u56 56) u120 120),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3372,Z7069,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),(R Z4863 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1793 107),Z5441,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2643,Z6068,Z2643,Z2643⟩,⟨Z3589,(R Z7650 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4983 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2942 57),Z6380,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4371 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,(R Z5068 u84 84),Z1386,Z1386⟩,⟨(R u108 Z2280 108),Z5692,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3199 126),Z6668,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4755 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,Z5237,Z1658,Z1658⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5828 u117 117),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3430,Z7105,Z3430,Z3430⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4890 u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z1852 108),Z5467,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2663,Z6126,Z2663,Z2663⟩,⟨Z3619,(R Z7761 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z3975 u76 76) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1182,(R Z5004 u78 78),Z1182,Z1182⟩,⟨(R Z2077 u120 120),(R Z5586 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2958 121),Z6444,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4443,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1461,(R Z5120 u84 84),Z1461,Z1461⟩,⟨Z2339,Z5716,Z2339,Z2339⟩,⟨(R Z3232 u64 64),Z6890,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z761,(R Z4806 u76 76),Z761,Z761⟩,⟨Z1712,Z5275,Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z5849 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,(R Z7255 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z971,(R (R Z4911 u78 78) u84 84),Z971,Z971⟩,⟨Z1894,(R (R Z5496 u56 56) u120 120),Z1894,Z1894⟩,⟨(R Z2691 u56 56),Z6184,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32263 ok32263)
