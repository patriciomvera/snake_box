import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s26158 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328820276) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 1026932873280389196) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 7674539170375017906196) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007157)) (node (node (lf 221195) (lf 8412535038512355262492) (lf 221195) (lf 221195)) (node (lf 837764100167843978) (lf 1103512761596231716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912791199888) (lf 8781587010278994346006) (lf 114912791199888) (lf 114912791199888)) (lf 3162391)) (node (node (lf 7674638256168252833928) (lf 125351037141032) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 837769598262853778) (lf 828747002958528520) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1876195) (lf 1044936279626416164) (lf 1876195) (lf 1876195)) (lf 3547567)) (node (node (lf 120409073868947) (lf 125351037239348) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 5682272791614206427148) (lf 1581121) (lf 1581121)) (node (lf 16040960227) (lf 936859778536783940) (lf 16040960227) (lf 16040960227)) (lf 3391869))) (node (node (node (lf 1138823) (lf 102263910203450) (lf 1138823) (lf 1138823)) (node (lf 55528894308389) (lf 983136) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 8560081965106489327636) (lf 42336231399437) (lf 42336231399437)) (lf 1007707)) (node (node (lf 112711552868493) (lf 8412634117704157593628) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 1103509463866605616) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 936849887898239002) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211553)) (node (node (lf 10182836931262867980292) (lf 1026915279751774252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841255) (lf 747672309497905160) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003074085041039229092) (lf 1071957877524906022) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391821)) (node (node (lf 8117288054694580748428) (lf 1026920778652483638) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197695665) (lf 6493974566855176880140) (lf 141300197695665) (lf 141300197695665)) (lf 7315497005) (lf 837755301658050588))) (node (node (node (lf 1409392645) (lf 1026932871938015243) (lf 1409392645) (lf 1409392645)) (node (lf 56628003266595) (lf 1103512759717183496) (lf 56628003266595) (lf 56628003266595)) (node (lf 1062970472097464460) (lf 8781695095570539806740) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3162371)) (node (node (lf 81605370723245044590002182) (lf 864785690750451752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 134704133701700) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 101165807730720) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 12282224791) (lf 94566053740588) (lf 12282224791) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 936849886690279432) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135805324288199) (lf 1044936280431722544) (lf 135805324288199) (lf 135805324288199)) (lf 3211615)) (node (node (lf 10805829787) (lf 102262635233338) (lf 10805829787) (lf 10805829787)) (node (lf 1017928978064261315) (lf 8560054939110678544396) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 7449944113) (lf 3489988619))) (node (node (node (lf 1122439) (lf 85765396955164) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 1103509462121775126) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040730831) (lf 7674638250666331865110) (lf 16040730831) (lf 16040730831)) (lf 3293449)) (node (node (lf 2214731785) (lf 864793387331960872) (lf 2214731785) (lf 2214731785)) (node (lf 3288670225) (lf 630578719186059272) (lf 3288670225) (lf 3288670225)) (node (lf 1826911) (lf 8560226086891635212320) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 1515657) (lf 1026926274868150324) (lf 1515657) (lf 1515657)) (node (lf 12684992669) (lf 5534689831825006821388) (lf 12684992669) (lf 12684992669)) (node (lf 8121032807) (lf 130854232637508) (lf 8121032807) (lf 8121032807)) (lf 3408241)) (node (node (lf 10625756967207516225564) (lf 688200) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15503777987) (lf 7674737324360576057356) (lf 15503777987) (lf 15503777987)) (lf 1007667) (lf 837764092583575563)))) (node (node (node (node (lf 155659) (lf 425991) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 14630469716) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 828750302298767380) (lf 120410416455883) (lf 120410416455883)) (lf 958517)) (node (node (lf 1269899) (lf 7527109337371195686940) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 101166210834470) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027423888) (lf 6493974574551758274586) (lf 14027423888) (lf 14027423888)) (lf 3293463)) (node (node (lf 1812127763) (lf 14630469672) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 828750301493461000) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15504007363) (lf 6494019617145101828134) (lf 15504007363) (lf 15504007363)) (lf 3342661)) (node (node (lf 8043618171440365453450) (lf 15435874356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222913568) (lf 8781325796003048243212) (lf 175926222913568) (lf 175926222913568)) (node (lf 15235375275) (lf 8560226107782356140102) (lf 15235375275) (lf 15235375275)) (lf 3506557))) (node (node (node (lf 1204363) (lf 1026922978950807610) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 15436021862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531386436) (lf 1044936278552674324) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2105589)) (node (node (lf 112711552966797) (lf 10469670940) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 12349038660) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728663) (lf 936833390257668122) (lf 1728663) (lf 1728663)) (lf 3195173)) (node (node (lf 85771907383428) (lf 100067101294636) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505322647) (lf 6494019600652427411464) (lf 135802505322647) (lf 135802505322647)) (node (lf 1892455) (lf 8560226090190170095654) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 8117414157133615890572) (lf 864793388674187322) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595480224) (lf 7305631306099873546252) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15906676941) (lf 918820090991050763))) (node (node (node (lf 9463472261) (lf 688139) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 1103473177566429196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 6493974572352735019030) (lf 5436465223) (lf 5436465223)) (lf 3252619)) (node (node (lf 1695889) (lf 1026915279751708712) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1103496271203270726) (lf 7449468971) (lf 7449468971)) (node (lf 122610379350219) (lf 855771894694527008) (lf 122610379350219) (lf 122610379350219)) (lf 3178801)) (node (node (lf 12416458903) (lf 11543511084) (lf 12416458903) (lf 12416458903)) (node (lf 105015911211163) (lf 7305766411889671651336) (lf 105015911211163) (lf 105015911211163)) (node (lf 127008828350631) (lf 7453376415266868084784) (lf 127008828350631) (lf 127008828350631)) (lf 3342687)) (node (node (lf 10671579287) (lf 12483231802) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 7305703363693911605260) (lf 55530505183301) (lf 55530505183301)) (lf 7315529777) (lf 5637472267))) (node (node (node (lf 1122313) (lf 10469310492) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 101165808181280) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 936849887629803542) (lf 14966972615) (lf 14966972615)) (lf 3244301)) (node (node (lf 5436088337) (lf 1026926274868150312) (lf 5436088337) (lf 5436088337)) (node (lf 12886352044) (lf 5903624711100845686792) (lf 12886352044) (lf 12886352044)) (node (lf 12913153249393756454942) (lf 6494001601647080685604) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522875)) (node (node (lf 50031738740763) (lf 6443040820) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 6124985642184786214924) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047258153) (lf 1044946176573243466) (lf 7047258153) (lf 7047258153)) (lf 3391859)) (node (node (lf 106113677910173) (lf 125352379449416) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259987013) (lf 8560289126291302236172) (lf 57729259987013) (lf 57729259987013)) (lf 111830139851395718072385586) (lf 94563637493771)))) (node (node (node (node (lf 548883) (lf 100064886849590) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 15301640276) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 7674566191972782178324) (lf 14698537163) (lf 14698537163)) (lf 7986798647)) (node (node (lf 42334217805837) (lf 837755300651417628) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 1103478677137915946) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 7305631313796454940698) (lf 5704933395) (lf 5704933395)) (lf 3244315)) (node (node (lf 14161191059) (lf 15301640232) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 6125057697579801018376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876069) (lf 8560081975002093977638) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 18143888236557) (lf 8412553067204515938358) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 6493947545257412608012) (lf 106115691389105) (lf 106115691389105)) (lf 129757540335786) (lf 105562176487435))) (node (node (node (lf 1597587) (lf 12483387450) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 1103472077786349576) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 1044916484390289428) (lf 114912724082829) (lf 114912724082829)) (lf 2007277)) (node (node (lf 7527046286980775231620) (lf 85769960816668) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 134704134553680) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1630359) (lf 8560027928508030550048) (lf 1630359) (lf 1630359)) (lf 3227943)) (node (node (lf 1252030384766599174) (lf 102266124582956) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076653869361651826838) (lf 828759097586614280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61029808136231) (lf 1044936280029069354) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)) (node (node (lf 4228128799) (lf 8412634134196832010298) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 6272631652368769122316) (lf 4765294659) (lf 4765294659)) (lf 7449927759) (lf 981870490002604060))) (node (node (node (lf 11074117765) (lf 14630871130) (lf 11074117765) (lf 11074117765)) (node (lf 126455045701766) (lf 1103509461450686476) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989323) (lf 828752501456273430) (lf 6375989323) (lf 6375989323)) (lf 3482023)) (node (node (lf 1695879) (lf 105557411659816) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1103512764549021776) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 936836688792551456) (lf 120410684874907) (lf 120410684874907)) (lf 3375413)) (node (node (lf 1515671) (lf 837769590141796404) (lf 1515671) (lf 1515671)) (node (lf 855787295844155546) (lf 999873890375729160) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135805189808295) (lf 8781695110963702595632) (lf 135805189808295) (lf 135805189808295)) (lf 3514795)) (node (node (lf 14966841503) (lf 105561170018368) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115941660810297348) (lf 891813890684928012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1657385142991847472) (lf 126453166161960))) (node (node (node (lf 9740205138888510980100) (lf 774704905868115996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1103509462792863776) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 891795194289618966) (lf 53331750412361) (lf 53331750412361)) (lf 3162383)) (node (node (lf 11879456909) (lf 5637734440) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 7674512142180183867400) (lf 3691421747) (lf 3691421747)) (node (lf 122610177917086) (lf 6494019616045590200356) (lf 122610177917086) (lf 122610177917086)) (lf 3309887)) (node (node (lf 87421711769747) (lf 1026932871938015284) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405495) (lf 7010429357724455305228) (lf 106115691405495) (lf 106115691405495)) (node (lf 8121032745) (lf 891817184522174526) (lf 8121032745) (lf 8121032745)) (lf 3424633)) (node (node (lf 106113677893777) (lf 112156629172300) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259986953) (lf 8559964871516177481748) (lf 57729259986953) (lf 57729259986953)) (lf 2007219) (lf 1026915279751708683)))) (node (node (node (node (lf 1138821) (lf 12214255627) (lf 1138821) (lf 1138821)) (node (lf 55528088969251) (lf 125358956118106) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388921925) (lf 828753600833699860) (lf 44535388921925) (lf 44535388921925)) (lf 1693419988264583272)) (node (node (lf 81000834017453136398098442) (lf 105563585773596) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068532857727317475340) (lf 1103486374122078256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 828753601236353050) (lf 14698569923) (lf 14698569923)) (lf 3440925)) (node (node (lf 14161240211) (lf 819749693805723692) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 8560027915313891016712) (lf 105015777091735) (lf 105015777091735)) (node (lf 107598678076773038304280612) (lf 909828290939273254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162443)) (node (node (lf 1279039888305635340) (lf 112162400469046) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744817) (lf 7305604284502109274124) (lf 141300197744817) (lf 141300197744817)) (lf 893005) (lf 774704900767711243))) (node (node (node (lf 872488965) (lf 112155823800331) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 134699301765128) (lf 1368103) (lf 1368103)) (node (lf 1062970472298815690) (lf 7674755343157132083220) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1941693)) (node (node (lf 253963) (lf 1035913684256079900) (lf 253963) (lf 253963)) (node (lf 8707709974640019669132) (lf 134705745166440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16577716423) (lf 828759099197227040) (lf 16577716423) (lf 16577716423)) (lf 3457321)) (node (node (lf 1237139) (lf 11543314476) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 8560081958509419560968) (lf 1531963) (lf 1531963)) (node (lf 128108608643239) (lf 101166881472560) (lf 128108608643239) (lf 128108608643239)) (lf 3359067)) (node (node (lf 6375596059) (lf 102262635135034) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 8560027917512914272268) (lf 14161600707) (lf 14161600707)) (lf 16040902862) (lf 85769960259595))) (node (node (node (lf 73735) (lf 15301640203) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 1103509461987557396) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 828759098526138390) (lf 7449862223) (lf 7449862223)) (lf 3178761)) (node (node (lf 1140957193) (lf 8053489704) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 5682227753418909384712) (lf 35737416605737) (lf 35737416605737)) (node (lf 990912328639266970) (lf 7453376406470775062560) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506485)) (node (node (lf 1515669) (lf 864793387331960884) (lf 1515669) (lf 1515669)) (node (lf 12685107373) (lf 8560181037701221892104) (lf 12685107373) (lf 12685107373)) (node (lf 1908841) (lf 108863999754308) (lf 1908841) (lf 1908841)) (lf 3506533)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736542807803314182) (lf 891789696731480076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 974931) (lf 94561490010123))) (node (node (node (lf 9731907717) (lf 10469408796) (lf 9731907717) (lf 9731907717)) (node (lf 102815948431523) (lf 1103490771363348516) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223437) (lf 7674737329858134196246) (lf 6510223437) (lf 6510223437)) (lf 3293455)) (node (node (lf 14026940553) (lf 112155823800360) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 7305586267904576503816) (lf 12282388643) (lf 12282388643)) (node (lf 193520556703776) (lf 828759099465662500) (lf 193520556703776) (lf 193520556703776)) (lf 3440961)) (node (node (lf 120407060603027) (lf 8053751860) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144299327646) (lf 7674512144379207122956) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15638249700) (lf 936857579513495620) (lf 15638249700) (lf 15638249700)) (lf 3539321)) (node (node (lf 2617548835) (lf 119860458373196) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 828747003763834900) (lf 57729796874249) (lf 57729796874249)) (lf 1859795) (lf 102263909990452))))) (node (node (node (node (node (lf 155653) (lf 119852807651339) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 125358016593996) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500821782538) (lf 6125039689778361270292) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 991349)) (node (node (lf 352267) (lf 819740902141902876) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1103478676869480486) (lf 1417261) (lf 1417261)) (node (lf 114912791199888) (lf 8560289131788860375062) (lf 114912791199888) (lf 114912791199888)) (lf 3211543)) (node (node (lf 1204243) (lf 8053751848) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 7305604282303086018568) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15369789635) (lf 7674737337554715590692) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 6862900449933387776138) (lf 786484) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 5903633720499123699724) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906463915) (lf 999913472794427460) (lf 15906463915) (lf 15906463915)) (lf 3416479))) (node (node (node (lf 1204359) (lf 981886979388424203) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1035953266674679908) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551710733) (lf 101165002424340) (lf 59928551710733) (lf 59928551710733)) (lf 1007675)) (node (node (lf 95118293049477) (lf 918820093944234012) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 1044931878828441648) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531287650685190164) (lf 999900282681540634) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3244321)) (node (node (lf 10182981046450943836164) (lf 94566053478444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 7305658325498614562824) (lf 100617327796375) (lf 100617327796375)) (node (lf 1099005867797004452) (lf 891803990382641190) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490125)) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7121298999747529801888) (lf 828750301761896460) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1941733) (lf 837755296490422283))) (node (node (node (lf 2483134469) (lf 119852807913483) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 666609718516678668) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472298815628) (lf 5903651740395191353366) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 3187075)) (node (node (lf 1187979) (lf 94562832187432) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 114357464334404) (lf 7449485359) (lf 7449485359)) (node (lf 52232909840411) (lf 891813892027105312) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 12416376981) (lf 11543412780) (lf 12416376981) (lf 12416376981)) (node (lf 105016045559979) (lf 999900281473581064) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108608413863) (lf 7305766433879904206896) (lf 128108608413863) (lf 128108608413863)) (lf 3244383)) (node (node (lf 10805829783) (lf 12483035194) (lf 10805829783) (lf 10805829783)) (node (lf 42336097181763) (lf 828759097855049740) (lf 42336097181763) (lf 42336097181763)) (lf 7449747505) (lf 100059182333963))) (node (node (node (lf 1237127) (lf 837755296490520604) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 101165405528090) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893198023) (lf 8560081966206000955414) (lf 13893198023) (lf 13893198023)) (lf 3326217)) (node (node (lf 3288473609) (lf 102260219002920) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 7305541231908302716936) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332690034767) (lf 8781587015776552484896) (lf 53332690034767) (lf 53332690034767)) (lf 3359035)) (node (node (lf 828750302433935496) (lf 105561169854516) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 864795044787617948) (lf 5682263784414951669772) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047274537) (lf 936857586492899398) (lf 7047274537) (lf 7047274537)) (lf 3441009)) (node (node (lf 10625756967207516225552) (lf 14630469704) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503843527) (lf 8781541968785162420236) (lf 15503843527) (lf 15503843527)) (lf 811091) (lf 837764098019508268)))) (node (node (node (node (lf 286731) (lf 425995) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 125351037239380) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 7010483405318030360596) (lf 13893214411) (lf 13893214411)) (lf 2007269)) (node (node (lf 1400971) (lf 837755298235498524) (lf 1400971) (lf 1400971)) (node (lf 59926403964965) (lf 134701315031078) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 828750302701420570) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 5570224147) (lf 786472) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 720650711733633032) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 828755801064947750) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 8043618172539877081226) (lf 983092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421881) (lf 6051225687487578062860) (lf 106115691421881) (lf 106115691421881)) (node (lf 130857723248842) (lf 8781695128555888640080) (lf 130857723248842) (lf 130857723248842)) (lf 3539325))) (node (node (node (lf 1335435) (lf 102263910498362) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 134701181263908) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688531386380) (lf 8560145015501272629268) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2105581)) (node (node (lf 6346382602072256233604) (lf 981870488727535644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 134703463465030) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827015) (lf 7674737332057157451802) (lf 1827015) (lf 1827015)) (lf 3309861)) (node (node (lf 1237015) (lf 7527109346167288709164) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7010528434717234380808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029942616135) (lf 828759099868315690) (lf 61029942616135) (lf 61029942616135)) (lf 3260753)) (node (node (lf 1302559) (lf 864793391090106426) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 7674566187574735667212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15906676909) (lf 918820095219302428))) (node (node (node (lf 10000343173) (lf 1026940568519524363) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1103478675124649996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 7305631311597431685142) (lf 6376005711) (lf 6376005711)) (lf 3318163)) (node (node (lf 1302667) (lf 1035922479140667432) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 1103509465343000646) (lf 4228243495) (lf 4228243495)) (node (lf 122610379350171) (lf 7305766425083811184672) (lf 122610379350171) (lf 122610379350171)) (lf 3244337)) (node (node (lf 1319063) (lf 1026915281094344748) (lf 1319063) (lf 1319063)) (node (lf 102816351084699) (lf 7674701293364533772296) (lf 102816351084699) (lf 102816351084699)) (node (lf 135805726941383) (lf 7674737344151785357360) (lf 135805726941383) (lf 135805726941383)) (lf 3408225)) (node (node (lf 12819095707) (lf 918839882737614912) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 7674638245168773726220) (lf 55531042054213) (lf 55531042054213)) (lf 7047094321) (lf 119856096297000))) (node (node (node (lf 40134925950981) (lf 774704901304713244) (lf 40134925950981) (lf 40134925950981)) (node (lf 57727649128457) (lf 891800695001890848) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714439) (lf 999900282413105174) (lf 16040714439) (lf 16040714439)) (lf 3260685)) (node (node (lf 5436219409) (lf 105561169854504) (lf 5436219409) (lf 5436219409)) (node (lf 11879678096) (lf 828743704423596040) (lf 11879678096) (lf 11879678096)) (node (lf 1576312102422429726) (lf 828753601907441700) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3162431)) (node (node (lf 85231410240267290920763402) (lf 589876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 6272559594774731063308) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500738633) (lf 1044949475108126800) (lf 66527500738633) (lf 66527500738633)) (lf 3252619)) (node (node (lf 12953329823) (lf 15301640264) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 5682272796012252938260) (lf 40136939708425) (lf 40136939708425)) (lf 2023669) (lf 94567328809004)))) (node (node (node (node (lf 548899) (lf 100061195714571) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 15435874388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 8560009907512451268628) (lf 14698504387) (lf 14698504387)) (lf 2023655)) (node (node (lf 80999653353768227677749252) (lf 102265050841116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 101166479269930) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1794259) (lf 7674566195271317061658) (lf 1794259) (lf 1794259)) (lf 3277083)) (node (node (lf 10403111059) (lf 126451891093544) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 6272631650169745866760) (lf 105015777091763) (lf 105015777091763)) (node (lf 57731139018789) (lf 855785095410728998) (lf 57731139018789) (lf 57731139018789)) (lf 3293511)) (node (node (lf 15944730714125) (lf 837769594302578742) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 828747003226963980) (lf 106115691389089) (lf 106115691389089)) (lf 130857051963562) (lf 112159246352395))) (node (node (node (lf 1597603) (lf 12885426187) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 1103473177297993736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 1071938082557165588) (lf 121509793849485) (lf 121509793849485)) (lf 2007261)) (node (node (lf 253969) (lf 10469769244) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 114361558327376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2023575) (lf 828753601639006240) (lf 2023575) (lf 2023575)) (lf 3260711)) (node (node (lf 1252030385236402182) (lf 8412580083304722071596) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9076653868811560468630) (lf 792708305771692040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563847118798886) (lf 7453376411968333201450) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597)) (node (node (lf 6375612447) (lf 112162668904506) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 6493992581253686394892) (lf 5033730115) (lf 5033730115)) (lf 7449927727) (lf 85770967449628))) (node (node (node (lf 11074183301) (lf 1106016) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1103512759985618956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 8560027923010472411158) (lf 7449731147) (lf 7449731147)) (lf 3514795)) (node (node (lf 1695903) (lf 4832264232) (lf 1695903) (lf 1695903)) (node (lf 26941189365801) (lf 1103509466953613406) (lf 26941189365801) (lf 26941189365801)) (node (lf 999920078253867210) (lf 999887084515262496) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391797)) (node (node (lf 1319061) (lf 1026920777309929524) (lf 1319061) (lf 1319061)) (node (lf 846779546229620890) (lf 1044909887320522760) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076870068535266394310) (lf 104465953226814) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391845)) (node (node (lf 8191210140627843104918) (lf 12885590080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 909828289194442764) (lf 1630279) (lf 1630279)) (lf 1657384043480219696) (lf 9329115176))) (node (node (node (lf 79791760605864921497911300) (lf 94568469331996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 1103473179177041956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465225) (lf 936831191234412566) (lf 5436465225) (lf 5436465225)) (lf 3211535)) (node (node (lf 14026940557) (lf 125351037042728) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 8559955857719852957704) (lf 3959857203) (lf 3959857203)) (node (lf 53332689952801) (lf 828755800930730020) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 102815008792731) (lf 112158239719476) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 666609715228344332) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047028777) (lf 936853181466968126) (lf 7047028777) (lf 7047028777)) (lf 3449251)) (node (node (lf 12953329809) (lf 1026932871938080844) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874309) (lf 6125012668180596998164) (lf 57729796874309) (lf 57729796874309)) (lf 2023651) (lf 1026915282369413164)))) (node (node (node (node (lf 1204357) (lf 12214951990) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 126458467762266) (lf 55528894275619) (lf 55528894275619)) (node (lf 59928820162635) (lf 7010555462912068419604) (lf 59928820162635) (lf 59928820162635)) (lf 1693419988264583272)) (node (node (lf 95117487743109) (lf 85767544700956) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532859376786243596) (lf 134701986119728) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 6494019610548032061466) (lf 14698569875) (lf 14698569875)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 837764092583641132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 6272640657369000624136) (lf 135802505339063) (lf 135802505339063)) (node (lf 107598678076773038304034852) (lf 936849888703545382) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195211)) (node (node (lf 1279038238836817932) (lf 1026920777310175286) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197744801) (lf 7674539165976971395084) (lf 141300197744801) (lf 141300197744801)) (lf 892973) (lf 774704907143184412))) (node (node (node (lf 1409359877) (lf 112159514853452) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 1103490769484300296) (lf 30239321546787) (lf 30239321546787)) (node (lf 990906280989769868) (lf 8560226080294565445652) (lf 990906280989769868) (lf 990906280989769868)) (lf 1810621)) (node (node (lf 385055) (lf 126454307012636) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 127555697860712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966907031) (lf 7010555469509138186272) (lf 14966907031) (lf 14966907031)) (lf 3162411)) (node (node (lf 12282224791) (lf 8412634126500250615852) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 855785093397463048) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805726957799) (lf 891813893100847152) (lf 135805726957799) (lf 135805726957799)) (lf 3391835)) (node (node (lf 4228112407) (lf 12482936890) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 828753600296828940) (lf 15235342531) (lf 15235342531)) (lf 7449976913) (lf 85771236081692))) (node (node (node (lf 188423) (lf 983051) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 1103478675795738646) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 7010555464011580047382) (lf 14027448523) (lf 14027448523)) (lf 3211529)) (node (node (lf 2214731789) (lf 426024) (lf 2214731789) (lf 2214731789)) (node (lf 3288703017) (lf 5903588682303826657288) (lf 3288703017) (lf 3288703017)) (node (lf 14832853197) (lf 7674737335355692335136) (lf 14832853197) (lf 14832853197)) (lf 3522869)) (node (node (lf 12416458889) (lf 1026922976333217844) (lf 12416458889) (lf 12416458889)) (node (lf 12685107357) (lf 8191291192222633558024) (lf 12685107357) (lf 12685107357)) (node (lf 7047274597) (lf 111063023042628) (lf 7047274597) (lf 7047274597)) (lf 3457383)) (node (node (lf 53330676293649) (lf 12885884992) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106405347334) (lf 936825693676273676) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 974899) (lf 94567328546860))) (node (node (node (lf 79174032212100) (lf 6863008536317934354460) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234467) (lf 1103496268921569316) (lf 11611234467) (lf 11611234467)) (node (lf 6510223433) (lf 8781541974282720559126) (lf 6510223433) (lf 6510223433)) (lf 3326223)) (node (node (lf 11879587985) (lf 112156629106728) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 7674521149379438624776) (lf 12282388627) (lf 12282388627)) (node (lf 1859683) (lf 7010555471708161441828) (lf 1859683) (lf 1859683)) (lf 3473729)) (node (node (lf 120409073885339) (lf 688180) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583390) (lf 8191020978444014092300) (lf 105565935583390) (lf 105565935583390)) (node (lf 15638249700) (lf 999907975236206660) (lf 15638249700) (lf 15638249700)) (lf 3187075)) (node (node (lf 2885984291) (lf 1026932871938179148) (lf 2885984291) (lf 2885984291)) (node (lf 12101532530700077023240) (lf 7010456383720266088468) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1859763) (lf 112155286732811))))) (node (node (node (node (node (lf 286725) (lf 119856096297012) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 126457528238156) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 6272613642368306118676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 958565)) (node (node (lf 614411) (lf 100066027552796) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 101166210785318) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791199888) (lf 6125039693076896153626) (lf 114912791199888) (lf 114912791199888)) (lf 3227927)) (node (node (lf 1543675923) (lf 688168) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 7674539163777948139528) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15369789603) (lf 8560199067492894195748) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 8043492070650799079562) (lf 125352379449396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 6493929530858903093260) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040878251) (lf 1044949469739221060) (lf 16040878251) (lf 16040878251)) (lf 3441021))) (node (node (node (lf 1335431) (lf 1026922976333217799) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 126459138850916) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928820162629) (lf 891813891221798932) (lf 59928820162629) (lf 59928820162629)) (lf 1007725)) (node (node (lf 112710479093893) (lf 112160655638556) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 1103512762401538096) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827027) (lf 1044936278955327514) (lf 1827027) (lf 1827027)) (lf 3277089)) (node (node (lf 10537312403) (lf 11543150636) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 7674593206973476683784) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099008066820260004) (lf 936839987327434790) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178833)) (node (node (lf 8117414157133615939724) (lf 126456051843126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545776) (lf 7010483400919983849484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1941709) (lf 837755301926486044))) (node (node (node (lf 4630618117) (lf 125351037141003) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1103463281961631756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 828747003898052630) (lf 1695823) (lf 1695823)) (lf 3195139)) (node (node (lf 1187975) (lf 918828887084204072) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 134705744511044) (lf 3154468903) (lf 3154468903)) (node (lf 12765696389844703002698) (lf 936849888300892192) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391789)) (node (node (lf 1237141) (lf 119858310889516) (lf 1237141) (lf 1237141)) (node (lf 105015911276715) (lf 1044936277747367944) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407143526599) (lf 891809487940780080) (lf 131407143526599) (lf 131407143526599)) (lf 3277151)) (node (node (lf 12819112095) (lf 1026922977675739194) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692867) (lf 7010555458514021908492) (lf 46734143692867) (lf 46734143692867)) (lf 7315726417) (lf 102263909990440))) (node (node (node (lf 1368199) (lf 1026906483658653724) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 1103509462390210586) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 101165136642070) (lf 14966972619) (lf 14966972619)) (lf 3178765)) (node (node (lf 5435957257) (lf 102262634922024) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 7674476113383164837896) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690034719) (lf 8560289137286418513952) (lf 53332690034719) (lf 53332690034719)) (lf 3391803)) (node (node (lf 1269787) (lf 12885426228) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 5903624713299868942348) (lf 1564735) (lf 1564735)) (node (lf 8121032805) (lf 1044943977549987910) (lf 8121032805) (lf 8121032805)) (lf 3457393)) (node (node (lf 10625756967207516209168) (lf 8053850184) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1035941177349128326) (lf 8560226075896518934540) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 811059) (lf 918828887084204043)))) (node (node (node (node (lf 548875) (lf 837769590141796363) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 8053850196) (lf 15235080355) (lf 15235080355)) (node (lf 13758980291) (lf 720657308803399700) (lf 13758980291) (lf 13758980291)) (lf 8121147495)) (node (node (lf 1663115) (lf 8043618171436002656284) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 1103496269055787046) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7010483408616565243930) (lf 6107603027) (lf 6107603027)) (lf 3162395)) (node (node (lf 10403094675) (lf 1035953265466703912) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 7305631303900850290696) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859779) (lf 828759099599880230) (lf 1859779) (lf 1859779)) (lf 3211591)) (node (node (lf 1286173) (lf 837769591886659638) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 6125012663782550487052) (lf 106115691421873) (lf 106115691421873)) (lf 130857723248810) (lf 3383707))) (node (node (node (lf 1597579) (lf 12482723847) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 134705744666728) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124496039062568972) (lf 891794094777991188) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2105565)) (node (node (lf 7526974222789667537028) (lf 119857237147676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 108864000188486) (lf 103915460010125) (lf 103915460010125)) (node (lf 1826967) (lf 6272631663363885400096) (lf 1826967) (lf 1826967)) (lf 3162407)) (node (node (lf 10256632915856606773254) (lf 8412553061706957799468) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 7305676339897124077576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029942616103) (lf 7305703380186586021930) (lf 61029942616103) (lf 61029942616103)) (lf 3342673)) (node (node (lf 2214846491) (lf 918836583665827898) (lf 2214846491) (lf 2214846491)) (node (lf 9445602263833815416992) (lf 8560009903114404757516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15906480301) (lf 85770967351324))) (node (node (node (lf 11074084997) (lf 1026940571136852058) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 134702523580428) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 8560009908611962896406) (lf 7449747535) (lf 7449747535)) (lf 3350935)) (node (node (lf 1695883) (lf 94566053412904) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 1103509465611436106) (lf 7449468967) (lf 7449468967)) (node (lf 121510733373595) (lf 7674701306558673305632) (lf 121510733373595) (lf 121510733373595)) (lf 3260721)) (node (node (lf 12416376969) (lf 125355869110316) (lf 12416376969) (lf 12416376969)) (node (lf 855787295844221098) (lf 891787497708224520) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 135805726941351) (lf 8560181059691454447664) (lf 135805726941351) (lf 135805726941351)) (lf 3440993)) (node (node (lf 14966579355) (lf 918839885153534016) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 8560081960708442816524) (lf 55531042086981) (lf 55531042086981)) (lf 1657385143260479568) (lf 9060483112))) (node (node (node (lf 40134926016521) (lf 774704904257503260) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331929636) (lf 1103490771094913056) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040845519) (lf 1044936278686892054) (lf 16040845519) (lf 16040845519)) (lf 3293453)) (node (node (lf 9731940489) (lf 12885426216) (lf 9731940489) (lf 9731940489)) (node (lf 12886352016) (lf 666607516205088776) (lf 12886352016) (lf 12886352016)) (node (lf 14967070927) (lf 7305658340891777351716) (lf 14967070927) (lf 14967070927)) (lf 3244351)) (node (node (lf 85232590831888008332066826) (lf 981896874993221684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893667069982) (lf 6493920523659648335884) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66527500738601) (lf 1044957171689521246) (lf 66527500738601) (lf 66527500738601)) (lf 3375481)) (node (node (lf 10805813393) (lf 126451891093576) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874311) (lf 5903633724897170210836) (lf 57729796874311) (lf 57729796874311)) (lf 2007267) (lf 981879282806915083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884783653765174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 983124) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 8781370836397368541204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577781943)) (node (node (lf 81000833945388945089052676) (lf 7527136358968959959068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292772) (lf 1103509463463952426) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728707) (lf 6272631660065350516762) (lf 1728707) (lf 1728707)) (lf 3326235)) (node (node (lf 14161207443) (lf 15435874344) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 6493992579054663139336) (lf 101717107957927) (lf 101717107957927)) (node (lf 59930162274341) (lf 101166210383910) (lf 59930162274341) (lf 59930162274341)) (lf 3342663)) (node (node (lf 18143888187405) (lf 102266795671606) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744825) (lf 7010456379322219577356) (lf 141300197744825) (lf 141300197744825)) (lf 1941613) (lf 9060483083))) (node (node (node (lf 7158066364012550996100) (lf 6443040775) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1103478674856214536) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 7674737328758622568468) (lf 130305886871693) (lf 130305886871693)) (lf 2007229)) (node (node (lf 385041) (lf 1026906485001322524) (lf 385041) (lf 385041)) (node (lf 8707655931444491223180) (lf 134705074077790) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967005383) (lf 7305658338692754096160) (lf 14967005383) (lf 14967005383)) (lf 3309863)) (node (node (lf 10256632915856606773254) (lf 864785694508711980) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 7305703361494888349704) (lf 12953526455) (lf 12953526455)) (node (lf 131407277777123) (lf 7674737340853250474026) (lf 131407277777123) (lf 131407277777123)) (lf 3490133)) (node (node (lf 2080595991) (lf 102261024522298) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 828752500785184780) (lf 5033746499) (lf 5033746499)) (lf 1648378493358686254) (lf 85769960259591))) (node (node (node (lf 738671712145571973) (lf 125353654681700) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 126456052375686) (lf 134702523645972) (lf 126456052375686) (lf 126456052375686)) (node (lf 6375989319) (lf 828753600967917590) (lf 6375989319) (lf 6375989319)) (lf 3547567)) (node (node (lf 927828394321723526) (lf 112155286732840) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 35737416622125) (lf 1103512766159634536) (lf 35737416622125) (lf 35737416622125)) (node (lf 999920078253867162) (lf 1044923081460056096) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424565)) (node (node (lf 12416360585) (lf 100063611633716) (lf 12416360585) (lf 12416360585)) (node (lf 855786745484361882) (lf 7674737322161552801800) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076870068535266394278) (lf 891817192172601406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424613)) (node (node (lf 1318945) (lf 981890279936835648) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 936849886958714892) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1007735) (lf 327691))) (node (node (node (lf 9740205152082650513412) (lf 1026906483658752028) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10994466657705893576714) (lf 1103478676735262756) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750395977) (lf 1044917583901917206) (lf 53331750395977) (lf 53331750395977)) (lf 3244303)) (node (node (lf 10805715081) (lf 8053653544) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 6272568599774962565128) (lf 3959873587) (lf 3959873587)) (node (lf 193520556818512) (lf 7010528450110397169700) (lf 193520556818512) (lf 193520556818512)) (lf 3375425)) (node (node (lf 120407194837147) (lf 13690830900) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372703) (lf 7305577262904345001996) (lf 106115691372703) (lf 106115691372703)) (node (lf 66527500509225) (lf 7453376422963449479230) (lf 66527500509225) (lf 66527500509225)) (lf 3473785)) (node (node (lf 864779649745649808) (lf 112158239785036) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120437257) (lf 6272586620770541846548) (lf 44535120437257) (lf 44535120437257)) (lf 2023635) (lf 11543085067)))) (node (node (node (node (lf 1335429) (lf 918836583665713163) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 14630715482) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 792714902841458708) (lf 44535388921869) (lf 44535388921869)) (lf 206716307161204)) (node (node (lf 95118293082253) (lf 85769960620060) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1103490772168654896) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531287650685304900) (lf 101165405077530) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3522845)) (node (node (lf 1220629) (lf 864785690750517292) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 6494001586253917896712) (lf 101717107859607) (lf 101717107859607)) (node (lf 128108474425509) (lf 999900283486847014) (lf 128108474425509) (lf 128108474425509)) (lf 3244363)) (node (node (lf 1279039888305586188) (lf 12214501430) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557171377) (lf 6125039685380314759180) (lf 106115557171377) (lf 106115557171377)) (lf 7315693645) (lf 85771235524636))) (node (node (node (lf 2483101701) (lf 981896874993221643) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 1103496267042521096) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062963875027697804) (lf 8781587009179482718228) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1153055660864929980)) (node (node (lf 647199) (lf 10469965852) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 1103509464806129726) (lf 3288719403) (lf 3288719403)) (node (lf 16577716375) (lf 792721499911225376) (lf 16577716375) (lf 16577716375)) (lf 3195179)) (node (node (lf 1302679) (lf 918828890037256236) (lf 1302679) (lf 1302679)) (node (lf 11585104751532957909034) (lf 101164197117960) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131407277777095) (lf 936849889374634032) (lf 131407277777095) (lf 131407277777095)) (lf 3440987)) (node (node (lf 6375596055) (lf 981886981401952314) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 7674593209172499939340) (lf 14161633475) (lf 14161633475)) (lf 7449976881) (lf 10470121500))) (node (node (node (lf 319495) (lf 1138808) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 134702523662358) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448519) (lf 792716002353086486) (lf 14027448519) (lf 14027448519)) (lf 3227913)) (node (node (lf 3288473613) (lf 100063611633704) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 6272523563778688778248) (lf 4362477613) (lf 4362477613)) (node (lf 14832853149) (lf 8560181050895361425440) (lf 14832853149) (lf 14832853149)) (lf 3359031)) (node (node (lf 1319049) (lf 12482723892) (lf 1319049) (lf 1319049)) (node (lf 12953559213) (lf 8560226073697495678984) (lf 12953559213) (lf 12953559213)) (node (lf 66527500755045) (lf 114361557975108) (lf 66527500755045) (lf 66527500755045)) (lf 3162479)) (node (node (lf 10625612834976808796176) (lf 112158239719496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027736546106338197510) (lf 1044912086343778316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007715) (lf 819749693805658123))) (node (node (node (lf 1138699) (lf 7084369465202851627036) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 1103509463061299236) (lf 12550774955) (lf 12550774955)) (node (lf 101553310987325458780586000) (lf 8560199059796312801302) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178773)) (node (node (lf 14027071633) (lf 1026932871938015272) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 8559964864919107715080) (lf 12550824099) (lf 12550824099)) (node (lf 6913040483) (lf 7305703376888051138596) (lf 6913040483) (lf 6913040483)) (lf 3506497)) (node (node (lf 120407194820755) (lf 119853210615860) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565935550622) (lf 8559955859918876213260) (lf 105565935550622) (lf 105565935550622)) (node (lf 1908966) (lf 1044943972181000260) (lf 1908966) (lf 1908966)) (lf 3219847)) (node (node (lf 2886000675) (lf 112158239883340) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 693635711039127572) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 112159514787892))))) (node (node (node (node (node (lf 548869) (lf 125351036878859) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 13691191372) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 6493974571253223391252) (lf 113813212455107) (lf 113813212455107)) (lf 958549)) (node (node (lf 1155211) (lf 7084387479601361141788) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 134702523793446) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027440272) (lf 6272613645666841002010) (lf 14027440272) (lf 14027440272)) (lf 3277079)) (node (node (lf 1812111379) (lf 119854821228584) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 6272613635771236352008) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1892579) (lf 8560226089090658467876) (lf 1892579) (lf 1892579)) (lf 3227973)) (node (node (lf 8043618172539944263818) (lf 15301640244) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028256) (lf 8559964867118130970636) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040681643) (lf 8191291226307494019142) (lf 16040681643) (lf 16040681643)) (lf 3473789))) (node (node (node (lf 1597575) (lf 1026922976333217803) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 15301804132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 936849887495585812) (lf 44535388872717) (lf 44535388872717)) (lf 208915397509228)) (node (node (lf 112711552835717) (lf 85769960718364) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 16443179076) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728711) (lf 891797393312874522) (lf 1728711) (lf 1728711)) (lf 3326241)) (node (node (lf 10537312389) (lf 7527091331768779194412) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 8560036922513145774088) (lf 135802505322663) (lf 135802505322663)) (node (lf 1099008067021611172) (lf 7674737338654227218470) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211601)) (node (node (lf 8117414155484147122316) (lf 12214796342) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 720652910756888588) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1941677) (lf 85770967253020))) (node (node (node (lf 4630683653) (lf 688135) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 666609718919331852) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 8559982887014198624278) (lf 5436465227) (lf 5436465227)) (lf 3227907)) (node (node (lf 1302673) (lf 94563637493800) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 134706147213380) (lf 4228243499) (lf 4228243499)) (node (lf 12765696388194831515674) (lf 1044936279357980704) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3457325)) (node (node (lf 10805764233) (lf 94566053838892) (lf 10805764233) (lf 10805764233)) (node (lf 105015911276699) (lf 1071957875511640072) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143526567) (lf 936845484885573680) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 792710504794947596) (lf 46734412161093) (lf 46734412161093)) (lf 7315726385) (lf 112159246352424))) (node (node (node (lf 1630343) (lf 85769960357916) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 134702523744288) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714443) (lf 891813891356016662) (lf 16040714443) (lf 16040714443)) (lf 3195149)) (node (node (lf 3288604689) (lf 12482723880) (lf 3288604689) (lf 3288604689)) (node (lf 105564995944592) (lf 5682263782215928414216) (lf 105564995944592) (lf 105564995944592)) (node (lf 12913153249393756454942) (lf 6272640672762163413028) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440955)) (node (node (lf 50031738724379) (lf 112155286896692) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 6051198665889813790732) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258185) (lf 1071965575314260038) (lf 7047258185) (lf 7047258185)) (lf 3482023)) (node (node (lf 10805829789) (lf 786504) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453701) (lf 8781587004781436207116) (lf 44535120453701) (lf 44535120453701)) (lf 679987) (lf 918828891312324652)))) (node (node (node (node (lf 286739) (lf 837769595577647158) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 786516) (lf 12013887651) (lf 12013887651)) (node (lf 14698520779) (lf 7305631310497920057364) (lf 14698520779) (lf 14698520779)) (lf 8121147447)) (node (node (lf 1155085) (lf 8412553052910864777244) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 1103509463195516966) (lf 59926672416805) (lf 59926672416805)) (node (lf 5704933443) (lf 720660607338283034) (lf 5704933443) (lf 5704933443)) (lf 3195163)) (node (node (lf 12013707411) (lf 125352379449384) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 7674566185375712411656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859747) (lf 7305703377987562766374) (lf 1859747) (lf 1859747)) (lf 3227975)) (node (node (lf 18143888236565) (lf 837769592691966006) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421857) (lf 6272586616372495335436) (lf 106115691421857) (lf 106115691421857)) (lf 130857723052202) (lf 9060024331))) (node (node (node (lf 1335443) (lf 12482723851) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 1103458883646619656) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301387) (lf 936830091722784788) (lf 121510062301387) (lf 121510062301387)) (lf 2105533)) (node (node (lf 7527046280383705464964) (lf 1026906483659112476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 111063023444042) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023623) (lf 7305649331493499338784) (lf 2023623) (lf 2023623)) (lf 3211559)) (node (node (lf 1252017190627065862) (lf 837764096744439852) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076626847213796245654) (lf 7674611221371986198536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57731273252903) (lf 8560081977201117233194) (lf 57731273252903) (lf 57731273252903)) (lf 3375445)) (node (node (lf 2214846487) (lf 12482838586) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 8781370831999322030092) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 981870486713761803))) (node (node (node (lf 10000375941) (lf 14630469643) (lf 10000375941) (lf 10000375941)) (node (lf 100066766635142) (lf 1103490769752735756) (lf 100066766635142) (lf 100066766635142)) (node (lf 5302214727) (lf 6272631657866327261206) (lf 5302214727) (lf 5302214727)) (lf 3449251)) (node (node (lf 1302663) (lf 11543085096) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 1103509466014089296) (lf 7449600047) (lf 7449600047)) (node (lf 122610245001371) (lf 891800691847757856) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 1237129) (lf 11543707692) (lf 1237129) (lf 1237129)) (node (lf 855787295844221082) (lf 936823494653018120) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407143297191) (lf 8560226095687728234544) (lf 131407143297191) (lf 131407143297191)) (lf 3490145)) (node (node (lf 12819095703) (lf 112163071557696) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 101164465553420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1657385143260479536) (lf 125353654517800))) (node (node (node (lf 9740061023700435124228) (lf 8412490002516081475612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920940892388331913224) (lf 891800695404544032) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1712209) (lf 1071957876451164182) (lf 1712209) (lf 1712209)) (lf 3326221)) (node (node (lf 10805715085) (lf 112155286896680) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 7305577260705321746440) (lf 1466419) (lf 1466419)) (node (lf 14967070879) (lf 8560036937906308562980) (lf 14967070879) (lf 14967070879)) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 112156629106740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 828743704692031500) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8121032777) (lf 1071984267011932264) (lf 8121032777) (lf 8121032777)) (lf 3408249)) (node (node (lf 12953329821) (lf 983112) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453641) (lf 6493929535256949604372) (lf 44535120453641) (lf 44535120453641)) (lf 2007251) (lf 981879286095626284)))) (node (node (node (node (lf 1106053) (lf 1026920779927552054) (lf 1106053) (lf 1106053)) (node (lf 29139809902627) (lf 119854821277786) (lf 29139809902627) (lf 29139809902627)) (node (lf 1679437) (lf 8560027921910960783380) (lf 1679437) (lf 1679437)) (lf 2023607)) (node (node (lf 81000834017446539126980612) (lf 864776898415689756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786292748) (lf 134702523875376) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728659) (lf 6493992588950267789338) (lf 1728659) (lf 1728659)) (lf 3391773)) (node (node (lf 12013756563) (lf 983080) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 828752500516749320) (lf 105015777091751) (lf 105015777091751)) (node (lf 107598678076773038304280644) (lf 891813892429758502) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457353)) (node (node (lf 1279039888305635348) (lf 864791189650931766) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691323553) (lf 693631312992616460) (lf 106115691323553) (lf 106115691323553)) (lf 893029) (lf 85771235426332))) (node (node (node (lf 1089541) (lf 1105992) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 101164197568520) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301325) (lf 8781541973183208931348) (lf 121510062301325) (lf 121510062301325)) (lf 1941725)) (node (node (lf 647185) (lf 125354795368476) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 122058139721822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14967005335) (lf 7305676353091263610912) (lf 14967005335) (lf 14967005335)) (lf 3326247)) (node (node (lf 12282159251) (lf 105564659515436) (lf 12282159251) (lf 12282159251)) (node (lf 12886417590) (lf 7674638242969750470664) (lf 12886417590) (lf 12886417590)) (node (lf 128108608643271) (lf 855785096081817648) (lf 128108608643271) (lf 128108608643271)) (lf 3539285)) (node (node (lf 4228112411) (lf 1026922976333430842) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 7010501415318493364236) (lf 13624729795) (lf 13624729795)) (lf 16040911055) (lf 85770967646236))) (node (node (node (lf 1105927) (lf 15301640199) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 101165002874900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 7674593214670058078230) (lf 7449731143) (lf 7449731143)) (lf 3383707)) (node (node (lf 1187857) (lf 6442876968) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 5460866824533992112136) (lf 4362477615) (lf 4362477615)) (node (lf 999920078253801626) (lf 1071944679626932256) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473717)) (node (node (lf 1220745) (lf 12214255668) (lf 1220745) (lf 1220745)) (node (lf 12953559227) (lf 8191246156226359771144) (lf 12953559227) (lf 12953559227)) (node (lf 9076870067985174806694) (lf 1044939579503476798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 53330676293663) (lf 119859653066816) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 1044936278015803404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974947) (lf 1138728))) (node (node (node (lf 9740205152083120300038) (lf 85769960456220) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 10994520702000933650442) (lf 134702523777060) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436448841) (lf 1071939182068793366) (lf 5436448841) (lf 5436448841)) (lf 3260687)) (node (node (lf 11879456905) (lf 589864) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 675614715459846152) (lf 12550856883) (lf 12550856883)) (node (lf 193520556818464) (lf 8560054952304818077732) (lf 193520556818464) (lf 193520556818464)) (lf 3408193)) (node (node (lf 102814874558611) (lf 6443139124) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 7453151215494289850380) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638249700) (lf 7674737351848366751806) (lf 15638249700) (lf 15638249700)) (lf 3506553)) (node (node (lf 1335331) (lf 13690896460) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 6493947549655459119124) (lf 57729259970569) (lf 57729259970569)) (lf 2023603) (lf 102258474123275)))) (node (node (node (node (lf 1597573) (lf 102260219002891) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 15301640288) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928551710789) (lf 7305703368091958116372) (lf 59928551710789) (lf 59928551710789)) (lf 206716307144808)) (node (node (lf 112710479126669) (lf 10469572636) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511147) (lf 1103496269726875696) (lf 103915728511147) (lf 103915728511147)) (node (lf 1531287650685304852) (lf 891813891624452122) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3178785)) (node (node (lf 46732801187861) (lf 918828887084269612) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 828753600028393480) (lf 135802102669479) (lf 135802102669479)) (node (lf 1099008067021611234) (lf 1044936279760633894) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3342667)) (node (node (lf 6936696433977169445004) (lf 119858981978166) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288670369) (lf 6272613637970259607564) (lf 106115288670369) (lf 106115288670369)) (lf 7315693613) (lf 819740903416971292))) (node (node (node (lf 4630585349) (lf 981896878281670732) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 1103509461182251016) (lf 30239724199971) (lf 30239724199971)) (node (lf 8707854109071898132620) (lf 8560289130689348747284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2105536)) (node (node (lf 647215) (lf 837764092583575592) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 134703462531140) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568218308758) (lf 7305703374689027883040) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3244331)) (node (node (lf 1499287) (lf 112161729380396) (lf 1499287) (lf 1499287)) (node (lf 11585104751532957909018) (lf 891813890416492552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407277777063) (lf 999900284157935664) (lf 131407277777063) (lf 131407277777063)) (lf 3162463)) (node (node (lf 6375858207) (lf 119859250413626) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 828755799320117260) (lf 15235375299) (lf 15235375299)) (lf 7449944145) (lf 94567328481320))) (node (node (node (lf 581639) (lf 774704900767809564) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 101165137092630) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 7305703369191469744150) (lf 14966989007) (lf 14966989007)) (lf 3260681)) (node (node (lf 5435957261) (lf 12214255656) (lf 5435957261) (lf 5435957261)) (node (lf 4362477609) (lf 828739306377019400) (lf 4362477609) (lf 4362477609)) (node (lf 14832738461) (lf 8781541979780278698016) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 1515681) (lf 918839882200645684) (lf 1515681) (lf 1515681)) (node (lf 12953559197) (lf 8781587002582412951560) (lf 12953559197) (lf 12953559197)) (node (lf 57731273498665) (lf 127555697705028) (lf 57731273498665) (lf 57731273498665)) (lf 3285391)) (node (node (lf 10625756950164884652048) (lf 13690830920) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13893165251) (lf 1071933684510654476) (lf 13893165251) (lf 13893165251)) (lf 1007699) (lf 819749699509993516))) (node (node (node (lf 106507) (lf 819740900531290140) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 1044925281758674980) (lf 12550758563) (lf 12550758563)) (node (lf 14027440332) (lf 8560226081394077073430) (lf 14027440332) (lf 14027440332)) (lf 3195157)) (node (node (lf 14027202705) (lf 13690830888) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 5903651732698609958920) (lf 12550824083) (lf 12550824083)) (node (lf 15504023779) (lf 8560081973902582349860) (lf 15504023779) (lf 15504023779)) (lf 3522881)) (node (node (lf 120409073901723) (lf 14630469684) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015844192414) (lf 8781316788803793485836) (lf 105015844192414) (lf 105015844192414)) (node (lf 1908964) (lf 1071965570347876420) (lf 1908964) (lf 1908964)) (lf 3375485)) (node (node (lf 3422871587) (lf 13690994764) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 7305604288900155785236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1108019663920054450) (lf 5637570571))))))
set_option maxRecDepth 524288 in
private def p26158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f271cc6d70d8f1d9c36341a181c638e20cfc1a10c76067a767c5ad05651bc616080e707060b8a349c08102de1a4c13b46ed89e21b0624984d88d271b0434946b18e8e1bc21d5c6b10ed61bb21d1c3ab0c5e0e8a38fc6f30e3d1a36332877b0d193b36011802f049d3b2e03f80dd051a010c0494ec9820a04b2763c33505d93b1604481cd1d750db61c0836c9d8703dc1764ec1838603523a2c201046919de09b811a8467080411940c1818219dc3af874509cd3afe33b80c09d7b03fc22e80d49d7703fc356c45f01a919d63568096826b01640608059049e19d418581349d731c2c32c4eb780b202143258e929d6b1a3c3864eb3882e120a758ce5d03c53abe1da8404849309240604df9858a37e2756c0ff1d513aae386871b8efa1c6a754c08b01a93a2e02c8e8a8e1f01647544671818219c433a877b0ed619643878ea980e2001c1ea4ea780ca0352752c3f508f93a7e0db80811d3d3a8e06482ea9d430c3435a4e9f82123a761868e3e9d3700e404b4e9981920bb274bc65d0d7d3a0e071844f1d053a4e2238059076a3a4a74ac0591d270fbc1eb4e8d9d1a0302748c08d01a93a3e07780d49d1b19d432e80729d17001c038467b8cf60302744c28305d504be02c812e9d0f031c1754e858cba1ca2741c26b07e2192602c86489d030b6c16e88ec8ed319c40604237846e09122f4c7830ed217a273fc05904b600f403746cb8cba1b2a73ec0e104be0afc35a4e2b80b200fc1fb80709c0306ac063836d07020bb235ac0591c461d1c35a8243001e00147004e2380b219843448e2a8493388c1244e7b80b204ca377c75f0ddd381e0608e0703c539e61c08e7785060b9a73ac6850d21383e00a80c11c1e1912361c7470d851c1e3b587068e2b1bcc38a4e7387220bb2356c6ad018139c602882a51cdf080c11746738ce60302736ce55071138661008e189cd7014c7234e6980b2036404980711ccf19743344273867609ca732c1cb06f5398e04182729cc30acc15c80f105d91b963c186e49cbf016407081af03ba04b472ec6850d451b063af86c09cb7031c1764e598e5a1bcc3374e5781f60bb271bc08701e20a9c71b4e558ee21be230dc61b1ca7189c3b787830f011ae63b386b88ca7194c39a4e51891213da39dc7830e75393e16f83848ee31dcc3b846798cf20302398c7830e611b8e30482f30609195e1c286570dc5393617983029c97072c1bf4e4988c20352326c0ed0c99391e100822e8d771dec35d4e458ed61ac2721c1091c7d19763b5865c9c73017412f8e389c83016c0974e3f80b638823c6c78d0dc538f6069837e9c7718241818de10c3538e601d806e8ccf1df43334e3780a202aa717c08300ba07f471782750d5e1af63be86bc9c47388c3584e1f80ba38ba356c6710ef61992326c087009202aa325c7150182193433d46438d5a1ad4321864b0cb21c4c70f4e358cea0302324c0c10ce219d432186490cb21c3c70fce1f00e538ce06083d70cea38c63b5870e9c5f07f41224e2d876a0f72715c06f000604b2714c04d00f5389e046845b01a9389671280c08d0b1dac3424e258d0a388e3b586749c43030433a81358c921a1409a46cf8c961b3a70fc00707ad1a063bd86809c3b08844924e0580b6381270dc05b007a03846fbc06f018237dc32c4e1980ca0c5c1274e178ebe1a4a6fecdfd0d5938560da812c9c271dec356468f8efa1a3a385c77b0e15384606086750c921c3c1ea4e0f8efa19ca706c39706f5382e34f81de9c13039c0ee80c11c0f37dc34f41878112061a702c1091c07030433a86490d0a04ba343c6870ebe1aca700c12d00de37fe3408dfd8ef6196233fc77d0cfd37ee32586b4846f1ad4060864b0cf108c6118801d046d062e044818a9bf307f4121418b8226062a364c2e301821b246fbc77b0ce137d6063837e9be70194100824e8ecb173c328c6510ec937c600f8033045d1dfe3bf86269bdf03dc1754ded8112062a370c0d306f5195632a86e08da31b443714deb841608342ff4dd786be137c6eb46538ca61dda6f4c13f065d379e04f84429bcb059c0cb4de389c211ec27a4de18ede1b4e3c186d28c9f1dc432786f90709377e16883848deb36ec01a46578cae1bd236ec78d0db9377639887830e951b463c686d09b7b0c1436ac6271b7a1b5230ec6030c391cce3b987328e731e3439c4ddb8d3237663b986d49baf07c404f81a49bab169426d840f08711d3627a84898ee21dcc3a6447f88fe03242444dd3840a080c1a94dd184060a8c1404dad876e36b26e7c35906a5373606380c909e11bae3bd86ea9b97019c30983e49b931c446e3c75f0d0d37161f285370a8217fa6e1c0cd01a200d26e0c6050a3636fe31387551b7b1dcc3c24dbb840a081c2ff4db988da035239fc77b0e7d26ae49a8359135501ee030807a9b6f117c2434db580c203dc03d4db381f636c61cf82ec9b5f11f4385877b0e4936b60468463082936ae22f8487018e13c26d4c45d090d369e31383850f021e0c37b4da589be0d8431e4da389be18f26d0c6270e721e343bf4d9f84120a026cec6030c3614643b787538f061d4a6cdc2950c4e1b1c3b387869b33153c12b4d97823206126cac6030aea187a6c9c6030c1e18726c8c6030c3a176c1814d8f8c460bd41b3833c84af082412b44298b3210a230cc6030c31363623b847b13f9) (q (ReplayFast.packedGroup 6 0x3f362d2858c9f9704140848b629f93045c6f64e0380b6380a74bce971cc53f1e1438e9f83fa398a0b5c1b51d3e1a440b54fc58a1218542ff4fc385ca0d742d680a1056d3f0629285a90b5602c27dfc2bd03f60a1413a4fbd88ae14ac1eb4fbb81923ee61288fb7803a01ea7d4c4631f5138960d78e2502653ed60e5834906f13ece1a482809f63176430c4faf86ca09c41a64fad89be02a40d44fab89fa14627d4c3b707c93e9e34e819a9f4b1e1432885d29f471cd43c34fa18e621d4c28b85e3093910b61e6842c9ee316647b84f9f827e3e7630b84be9f37185c1964f998c2e04fc1964f9784fa373a7cac5650c313e4e280858a9f23136c20784d29f1f1ccc24f4f8d8ee2127c2ec861c885711e42cc842a9f17103401a4f8982f63e1e24984d49f0b39541c3429785ba0a5a7c1c11f03353e061b283869eff09f42c64f7d82b2068a7bdc6270baa18727bcc77f05e61e341a04f7784fa0d327bac2f306813dc6042807f1ee13dce729861c9ee311e42154f6f83b206627b6c48d098d392e1a48e4a9ed701743898e311bf638d400582449ed3021422987509d1f021c7474f67803608ba7b2c4df1bae0d7c06a808703493d8e26d84d89e23077478880929ec3199c3864f5f876a0fc47aec3d71eb73ae40394f5985860b3c5e24f57838e03f43564f5580b61df46e4812c9ea7010402d80db1e9e1dcc7a8c6810cc93d3e0ca80929e9b0b041c1836a9e97182c11a4f49807e038c13583f700e53d1e283858a9e8b0b041c186790d620daa7a1c0dd0842011433a4f41807e0fac1eb8f3f9d7201c279ec04901593cee276849309a53ce60e4811303053cde2d684409e6b032428385b89e6706ec186812c9e63037c0228427012d3c362d18f0c9da7060c0c3811909a5152e2878ed28a8b15142a585fe87730eec1dc85fe9e5f1c541ea4f2d87223c9a795c45d07c93ca60fc8e7f1bfa090a793c0ff05d93c962258750873b0e7431e4f239cce0252790c5a50b21382e3408e0a9e3f140428f4f1d86f60df41ad8f1c9d83018c7604f1d85ee0d4a78dc37301a936e60e88db89e3316e478bc5070b213c561d883d49e27169c15c4f118cce1a82787c46d0b713c3628085909d0b3a1423e433d85e60cf2785c42701293c2618583789e0f03e403d4f05807201ba781c3030da61bdc1c24f0180c6073c06a4eff9c821a1c12542af855e0ab431e4efd9cba077277dc5290af93be61ca863c9def14f42dc4eb79d6e196277ac7510cf6196438a8073000e0f5272ece5d1c813bce0c681289de3390473a816c804b00941174eef86720de2776c33902d53bae32e80729dd30ec41eb4ee78b4e0aca772c1b50212390215ac46b01a90ac615a863905613b8e2cb87569dc3371c7204edf8b4a18f276ec33907020de2764c65d00ed3af632e806e9d6f1a040974eaf8b4e0ada752c6691d3f1a147204e9b83721d4274ac06f1bfe3852741c7870e9e13d273ec0fd09011c8e39187869cd312341e3849c8663185c199432b865617dc198413580ca04d233ac07f0ce908de02e8236849301741244dc580ce3712717c0851d0538b62278eb68c87017c3214e1b835e386a139c08304e51e2e0728ea48f130214757478388b213aa3c0c2cb1d3d1df62288e2c8ef701fc7344773835e3b223b5c0671d7904be0d7812e8ed306bc73e476788923a523afc07f1d351d761628e2e8eb7014c117407380b201ca037c05900dd01d602c807480e30164038407780b201da262c621098905ae040816a84870174121409780fe025a13ac08304e905b6040816c82df02040b743d980be0f621ebc05f07ad024e03f80928803021420043d580be0f521eec05f07b90f6e02f83da848f0174123424b80ba092a122c05d048904c602d81308267016c099412d80b604b21ffc08507fd100e0428402812b01fc04a409980fe0262214c47908510c1e3048306860b182418243098c120c22251c6070945128630384a0893f181c24f43038c120c0a13bc08304ed10160428404867b188c19e44c78c42131a1a0c62306810cfe311833e8c3f180c30f449d8c0e127228dc6050a35145e30285168a33181428c46df8ee61b7a3aac7730ea91d5e3c187808e431e0c39046c58f061b1234bc7830d2d00563b580148ea31dec3b446418ef6190238cc77b0eb91c063bd87188dff1c0437f46e98e021ba236dc7010db51a76380869c8e9f1d443a747358ea21cd2391c7510e451a6e3a8869a8e931d9c3ad47178ece1c5a3a3c7670ead1bce37987488e5b1bcc39647098de61c22355c7470d551a963af86a48c8b1df432247058efa1c12354c77d0d51189e3c586268f0f1e2431347818f02189a3c2c7870c4d191e3c28626802b191c00a46458c8a0052320c641002906de19d81b7058e0daa6fcc05d1bf13856084805b1c293b560d68ed49c9b18247264dd18116374276dc0f91b513b6607e8db6882b023420a40b1810e02c2057c087015d148630585209b3301946cc424f80ca093a129c06504a50946032825084ab019412a428181160a026cfc08b1b3d0f9603383e4815b021c05640ab810e02aa28fc60b0a3d149e30585268a47182c29145258c1614926cbc0891b2d06160448184830702240c14189811206226dac04d1b693b5e07c8e2884af019412b4ed58102041c0c7816a9da7143401a4ed18c7e) (ReplayFast.packedGroup 6 0x3ea425f483b838a3aa2415c5970ace20a61e58fa0902f06940d1804f015d20566e88f0c8e47103c22044298e4610a2408c3610b5a02a415b480f8b3e087c16c829a8ff302340458f168fc735845a383eb1acd1f5e10a87d38c1220523e2cb1f1a2a0fac68b47ab8eaa1d8a3cec5710fad1a4e046808b0fa615a480946558c12191c6ec83028bd317a44158155101e183c32a87c506ca1eac30786030fc61e7404580890ede1db436e87570c4217845498a5f14c60c3c16281fd036a042434947c58bd2055440787e30caa030c01587c505b6093c1758c591a1a0c3469b47f39a622f5c1438d408bd317a442e47ef851a2efa3f5cfcf09ed1f9e39a849c887f137c21f47db8b72164a2f4c5e90c06188c3e587db0c1e18743b787df8b361d5a3edc603202e205c3ab876f0c3e15ac40845e98fbe1fac17a860f0c4617a23e7cc0917f206445b745e98c060234045861d0ede1d5c2ca87db0fce1f3c80a85e88f9f0234044848b091a3d8c3f7479b8ede1b4c37147979cba078a0aac85d02aa1e5c3e787df0ff20bd4307879b0fd51f6e046808b0fe51e6e3cd87db023e206e18287fd8db61de430e47f98fbe183c1af87eb0c3a1dbc39881ef010e02240d2819f09ba04745f687ee8fe7167478687f28f9f206c3e5860f0c46180c3fc859517661d5c3e7876f1f291fe61ae80870032022c015823505711f2e046808b1e191ef6043808b056e0ac42d588508f63146436bc7470dad1eae40287c48f2f05543f187ab0caa217440787970f4a0d743078087011600ac044824f0f8a15c440287750d721ec410a85a7056e0b441c8839f04da1ef441d830d17d6063c0c98b828f630d74043808b1e251eae42e880f02aa1f8c3cb901a8f3f0bc418247979ebe08543cb811d0ff20bc418386db0ef2364a3cbc35d010e022c044819f034e0e7c31b82b682ab21740aa8797101d1e76046808b0b3e3c3441447978f8a183c3fc821d05e22fd4181415590ba19543fe87ab02aa1e5c0af901b173d05560158283003208bc0aa802b049e0a0c0458089192a339c3ce87cb19e11e76044808b192a00ac12783911fd21ec20aac02b049e0a0c061808b043a2c4c0aa879d163609941758d088f3b021c045825b107e2bd456e83911fd22cac583830d03221e7a0aac15b02aa2e7c3ce4b138506030c043808b011230145c747cb84be2c4c0ad87ca8f570a0c06182eb0f5521367d386269077021c0448b810f791eae3d5863b0c5a032c5d88283010e00640158393109a0cec41d822f176d2136141801900562e2a41fc25b04b22ca241dc289050a2f1240ac6d51c991eae42e87fd05060064015822f0f562e423e5c08b19e21f2c16d87968f63313c3e5879e8f570a0c06182eb0d821eac30788150f3d1eae046808b1e1a03343d887ab0b4a302a3d5c7ab02ce20fa3d8c5a110761ec44264c9b8ede1b4c7264b91850600640158c9b20162e2e5c8822f1715326e14180c3010e022c0448b8f18863254602c28d05d6326a5c8c08701120a241428b90976f2edc1438cfa97eb1b6c3bc88049767180c67a4bb186fe0ea25cfc08b17ea2e7c0c8819318092e7e5fa808701162dac0c78b9e8f97021c0458bb1032232b23d8c08710761ec43e5809105b6087c5d9483b8c46180c41d879719eb394c402483b810e022c044816701222e2c5c88285171d20162b886189003180c3c386470e6a3e323fec35f019a032c0108087011207bc0cf81a51eca047426e87fd0dc61b6436d8735100220ec5f6883e9003188c301901e8ffb188c30187fd100220142d09006989f33d4627830d19cd407e2d0862697db123424f481582ce20525f5cbeb16c206445f64c97893e0c1439bc6db0e6d2e2e043808b01122e2c64a8287192d3d7e1af80870116022415882b9073e18dc0d24c43803200ac1174b819ebe0c345f58c43032a2e02807c2ed05613ffe29a85fe9ebf021c0448c8517e606545c64f199e960ae23b2c7650f09321e3c287470a2d2fd6043808b01122e3c643819517e9195632a8637191b022c066808d18173c642c74ba5889e3d7a5cac4ff0bfd214600c802b046920c631187568f7b021c0448ba51729195680787bd106205140a8885102961952188c60f062121463608850974b3ffc605819317492e565ca8c8c97f71b6c5fd465582ce021c0448c8b172606545fc43118622187432a8778a02f0234045859f202d40761798dbca03700a400c81288d83023404486c0a03300e40388e670ebd405e7868816a02b13ec2c850139e1a2152808c653093d403e0438089028a052c0cf500d823e1fe25cdc195031e2e6a805c28301860baa804c6510f09401e2468f8f9f1e191a802cfa30939400e3108756a003180c30c876f0ea61d5c2ee851897f71de430c4b9597f606545ca4fff831e06445b84ffd841209427fdce2b120337fc09648f9920223e41e488f08423083c10885fe9ff30804128464180ba07e43204ff7810a11443a84ff584d6347a7f9c04f01e20a840574ff183963fbe1a481829fdb03ec7f5c1c501a93fa61cf82e89fcf03ec0e380d49fcb0a747f1c20305013f865eb804118513f7e1c386f70df21b4c3b88d909fbb165c7d54fdb85ba369a7ecc6510ee93cfe79f83d49faf164c2d284149fab03f40778b789fa711241f78f5b9eb60f6a7e8ce170cd602527e7c74f0f0d))) (q (q (ReplayFast.packedGroup 6 0x7f416280d900fe015c73186bf0d860054336875f07870f0c66743c590a6019c031823b189604140328cb51606033c01181a1057e196435d86811e66332c1e2818d0f2a2ea45cc8ff1030632dc19c8fc68f2b214c581823b00ce0f140c68063189604140328cb5034219643408f330cc21b3c32d86a91c260afc12f80e30076031400b80ab05060b8c1c386ff0f2a33741fb8cce8f2b01940338cb514d629bc3ca8caf054a32dc77d8e1e8f2b0a0c0fc82290f27165c31343c580ce018c625810500ca32d40d086590cb619fc33380e30076015c091879519b6333c1e383c5012a41845d48cb71ce232bc32080850f2610c466c479580ce11bc1fa8cd084772c0c0338063192e08ec3ca8b0d035e31e41fa8c70961b2c0c429806700ca018c5868d2718f2352c0828472961b2c0c42980e100ce01941fa847b03be1a8c32e8b0d0342348a586c0671a891e56596879508f62c0c1fa823b10a6038402b8bd9035e2c341c881df0d461a143b9830b066d2c364298b0304761e541fa8ca717b204147758b0c994f019c0328d2297b3019c0318c70961b019c72f830d1ae11e5611d8c971606214c033806500c6358c6938c79020a33ec1c083912046397a11dcc971606214c07080cf018a019c03280630046005c0c68195031e08ec6938c7917c232ac0d780ab03060a0c19c87951c6e0a846818d351cfe07e41628e968f2b008c06781830672018c0338c7900ca349c6a58b0d0342097c75086591aee1aec7f88e9f1a6908ee581806700c60fd46388b0307ea019c0328d2310a6063458183f5194e0654033823b17b111ce75b81a08477033c0118185192e2c0c0308853023a03140318017015a02ac2d6823b02c6136c0339035074108ee2398b0d019e008c0c2818306720fd403384cf1af613cc2258795047511ce58680cf004606bc0c1833901c2019c6768473047533b604180851a6635241a4825f1d4235d2586c06700460afc16582c51a863fc4696423b818a005c0558283035e0414070803b00ce015c3a886731c42196435e806f03422c3411d90631cc634b2653c18f00ce329a596c853023a018c0308162961b40bc0338ced04b633f2012c01700492c0e030806700c62be44298b3f02be2c340d781051c821a143518c9716aa03a423d81df031a065457180e900c2019c0318af9035e04147208dc700ca2c8c0628057002e02ac1418b03165a0a8423d8473166a1e5415f8ebe960703a4030806700c62be40d781051c821a1435186830d7a019459180cf0046020c16281fd1c06398c238833903be060c0c78b02a0bf065482f5063818a005c15280aaa0c3020c0fe8644a0bf036c04a468d808e1a3282ecb3d07ce2d02587c06700c22c2e5858b0f07ce2c3282dc06700c2416c5a68b5507e62d6282dd02516a60f9c5ae505987ce2c9282bcae507ce2b8282acb3307ce2cda829c06300c22bdc57dc3e715f540961f69024a0a30c2c099504f861a1da2826c613097d412e1468096a09313fc28f504789ce1bcc3455045a03e0e8667d839d87420e72821c6f309cd41061c88cfa8ca7194c30f503f8db60c2281ec5fd0bee12fa81dc6530939378630c8de1060940e6071825f057e40de3a88e030cb2000c037503595920fd455f503386121b5e36b851aa0630b1470f4f2984b63ca2817c2d104be33b2816c259180940ae06282eaa05305ec17b834e8ffb1ff43714cd1999e0fbc66850078bb60c12429d00710a5408e1868d76a00f018423d90072046325c57850278e2238c46e38e3500123902812c3e9169d408e80380d1018a121c8114dd189fe1482593cdd1164d408e030847b02b22d02810c57f0afa13fc292501f818a15fc2d582eaa02b133c2785007a00e056480a501b85963a8280bc6d30611405623d80d1018a019c80a84871869405623d83eb192e30ba809c3eb1ab9401e23d900707d6402e64b8d5ca00f034406280671923121c6b14b99973232440c98ba8973306540c78b989fd31a040964fad881e162a7d3c30d059638927cac5ad0152110a325c64b07b938161da83fe95ff06d47024ae98ede2b9e369830295b70884726479b8f36187a56ccad915d22b5c0c88ae695b32b6456d819315fd2b660ca818f15b13e366ac8b3e9ebb004c0028f5c9acf0d6c6b34f5f807e01c41e787050cb53d361f783f518592bbe57783e715d935661f783f51ab13d062cb87ea9e070bc47814f198da61bdc78bc2df0711343e1d88f4099db019c0328061164633b41328d0e9de31b5c1814eeb870233ea6e8c2591671368e1b08fac9acf13740bd81a29ac31b4c1824d09820a380a67dc0c505d933d61ab83a899e31cdc3714ce784be096c67c4cad80260f7264bc0d1018a121a64ac6351e31316600e824e8e1f197c38883ef0e1d313e0d88f4c981337fc0994c05857e08da321c64304892e461ac834e8d1b037c0dc819309863c2c3468b9097f313740d44bf583f22fae1668244978b11f47758728976f370c1f24bb188d60f925cfc5431ff12e46083819302d92e3e16180dd1c692e2e6f5824e97070d6c6d14b81898605ba5a3c05b037a19e21dfc495077e17fa595c2c504952ca60dd812c963706d4084818f1de12c4e076807a960f04346f64af580ca094401580d495bb0d5c31e4a938c2e17fa531c13f0c2e20fa52fc5d90bb6325a41fc49309a6) (ReplayFast.packedGroup 6 0x165c7c2501d805e37b280ac2f1060d402e24a8034a00f0b441c44e6d9cda18727eec1e701a93f5e07e81a49fa7184c2ab4fcf8c1240726d0cda11ed93f1e0e4811303093e9e30e8e2d8ede1b4c3988e2c9f4708542924f9581fa121a7c9cae90c3d3e262b285ce9f0b15946c04f798eae191c3b78dd9200e186239bc737093d3d767d184a09eab11ec1534f4f8ec2173279ec377065934fe6ec8308997334f465c84f31a7d3c4680b876e9e1700d417f8efd892e17fa77dc49702353bae00f82349d6f0b9415d4ea58912187a368cf750da2393274fcf851b253a5e11685249cef376418249798c06181c4bc4e7583820352712c05b1c49397616f8fa49cab1dbc30c47a7802e1e9a39bc7370611391e0ec81969c5b127c710c5e70609387e3118f789b03394c30f4d7d8c1e255a5e2c0e517890dae073836a992b18c464a470f81ca1c3a5c7c07f171d35e60728fd29aeb06f47aa4d7381ca38b2597c46f165d29be2d38a6e9ae3010c8254d4987e240925c0c1b917011c8e26d87229a87037c785416b821205aa69ac0411e9d09ce16382728f13113c3c44783837e1e0a3bec05f0ef91dee01c877a99b3137466c4875888e21d2432c1cd10c908fe0e6823e9a67010482f4d2d89be3e52684c55b1fb9340e0e8837c99fb13747c4477380b61dca3afc0d90ebd33b62d18f9294d714e45354b1380922c4a66ec5310c85178e2f184c699b305ec26b4ccf82f632de26a85fd06a532d604080831ee932be23c84f49957088c14c4ca9805e006c11a46718ce200040068f3e994f165c28b4c978a02148a648cfd70b19312e2e98fd90c3d2fae071864297b737fc0384bd9809a391a378c2850de1190e7ae8642975311b45afc1d109e12cae0fe8b2a969f014c09449ed8ace27b2597c3ef05552cb630a84ff0aa527a64f689e90ae223ca4f6c5730ade243a477c3cd079623ba3d5c55b0ace15944f6451b8b2e146c3d585ce961f03b479e4b0d8a1600d243ac3b308320ffa437c37f06fa0d5c1a9486b8a7a2ec2432c465202921862d2850d081a162a42fc85f10c221ac110886e90c3087410f887490bf217c432822310c12c1630985529607073c1be4a6f84fa0aca535c5f30bda17e4429cdeb04a105be73a816e8f8f167428b47978a622faa012c4df0351005e00b8025192e1e5a1b5c19506d51ece12f82bf1bed1e5e031905307d60fbc639479187ce2d6a29ac48d09390f162cb85cc862707e481642af8c9e187a153cfcf09f1090602081050f8d08fe267818481a317bc2f584be80af06bc5354017992e00940688061054e41541e2815f161e039c0d78853020a08fc82b8535002e11ec3cb401784820afc0af8b0f01ce06bc08280cf00c2008c00b8f33061a1a2434286b10d46313c0ee8339031a063c0c18b04802f01845a780470762416c0af8b0f035e09040828b4b00ae0e542bf857d09fe3bf40308a3d019e03140118017031a063c05580ad1f822c1415784db0309015e0d7810500c2015c3c88e5d03ba1ecc1898b2f20c219ca29ac06101a20a9c012905520b60f140af8b0f07020e0c29a844906262d2a29ac06101a20a9c0129055078a14d44294a6d86163ed229ac15f161e090415f80e7035e14d468447b380c2008c0c6818f1fe22c1229ac2df0f1d08fe01280d1048201841539055057e0f140af8b0f01ce06bc82d8853020a015c03f8041032a39740ef81dd08f60e041c18b4f16960ec41898751047e19f41e381228627018451e80cf08ae11545af8b5b1e1e0df429d8535062612942ff42a781a20f140af802510a6018464b8b0f20b606bc80f902b19f640841418381054e415c02087ad832a191606d8f1088e737241ee424180ca018482c8b2081a3325c01283ef07d6214c1e2815f00ca03441208d2507d60fbc1f88d8507d60fbc5608105208a11cc6a3424187d6019c66840d1804a0f141f5815f00ce334401283f107de0fac42980cf0046034426f84db030a32a458d818f0f6e1eb430f848d2075034601283eb07de019469281af01c2214c01d810501a2015c01387b309ba10546c08085089e0ed40978e030d061a2c322871504820f723d9c3c5004a0fac1f783f100ca34940d780e110a6031402b8017015a2f6c03f81950f661edc30f87770e9e13d422a8fa7207235cc8208d4694d7039c70143c5804a01841e28c9720b91f361f38b3c847f010403f8105035e417c06d86690cca1a1400a8751047e04b23e3c1af1d4a417a3cac1af0cdb04147204437837a39021e2c02507d60fbc805402581a203140338b03004a356464843c39caa187a1b5c28d01250b9e0de812c804b057c01242ab85560fd41fb8d88855735e41fc8d7c84770fdc55f40259606214c03380650476330c65a83c5197e009481582ab054e32bc12d80c500ce03443e384810f9a11d466d42aba0560aac0338a6d074210dc1b5402580ce018c625810500ca32d401d8057175201fc06c82e70cda19a40498095050600946578e7f03f2196c1e186448cdb019c0318c4b020a019465a86851e66332c796836b999e0fd466d42e780ce2ea406c8063189604140328cb50076033c0628023031a2e640c183390f2a332c0dd82cb061a3ccc750868904b61ac4657836b07020b9c141829d0cda32da3cac023019e060c19c80c500ce0e447f88cb71cee19b60328067196a)) (q (ReplayFast.packedGroup 6 0x35c606e8d708e4716943914d3581b634d24b6c4dd12d93d1630490249c030b3c7004f418c0a3d0279fc1b11e8910f602d9026887710f431b843a8d670fd401f8070800b1acc32f806f000a0912387c70f07de371c097801100063cfa883c08115fd441602686f48fcf18143f3510385ca0352880c11f0dc5376e6ed86e29d6f027475b50ff810e023422050fd8112023426c50fb89663dca78ec5fd1f3517d62fa85f7023500861ad80890116032c78e8020a1f3424401a812502ee125c87c50c589ba43122a6c54d0bfd431686284d91e76073406a5095806a05dc84a50f98272046a87bc2f71bd142ae30b90aa8cef049433b464f8c9e0cc2853c1c5214d43d63108623137d3bf61f284f1097d34ae3098efc99e7022404583528c5f18bc0d44055824e01523f7cd2b0fde33ca80ed01d050143ce0e8834ea1e30d9c4ab50ef89662a4a4b6c17912d92a4e2498a92a15f031c8574d43808a350a876c1cb1bd93d9e0178f66a1d7140c29250e980121d4285ec3bd0829352e2fe85fb217925e630489789a8f09446f44b37966e351c1f58d4a82eb05d426a50e78c2a12cc2ff429b8b420a6a867c1af1c05339e8678b1719ce33aa08ac32f022a17fa872c0c706f53dce30b8efc934b180c4d28f7289670be487244a9896612a42ff50df89264312867d0df219d439617d8034a1c7117c240503980ba40e2870c5d9093911d623a84f8a1bf099412c8b1ea1bb2d146a0825f1a3d079e0b8812503ce067a86dc617092e0bec2ff50d98352069c0f38deca1af04f40e94de98c2e37a286ac9bb1c9a25ea21fc0a9087d434e09f832aa1a3182470f50cf9a1a339c598467180be19c2866c10f022217fa865c1190bfd3f760f68fdca19307141bd47658eca34341318b30a18f137c79b50c589ba134a1e0c4950781263e17982f1131d3ec63b18590996f0bcc7c94b03813a06924b6c49b09a91d96130826b163d1d8e23385b8804f0d8413e90c5004e05ec26e8cb706a2074478e40278a02169c13e858d0ec6147c2ac8027218a16bc50e8621142a281c4ed89170c0e166416f87648ec7431428085a704fa164404683610152137c74b8811081a0ae411582ed018a03ec01a81770349009e28085a704fa16342c884670c1610541de802705ee3f142dc40278b4e140413e85910b1a119c20a8525218a147c10a83bd004e36b41fe8b0306c2027415b82d10ab216bc85f834d06a20bbc0b2896d0ec6173c2cc85d113be11ec4ff47638ec21d8c39d87711f62131a4b6d0c70b323e4c4b650c78c06427c4bf4b03a18a14042d3827d0b1a1644233808d2192373c2fb836121920d446dc8b03097d431628085a704fa16342c8808d218a431c13e85010b4e16442c6846718e60d840468415004e3c6c1a890c982e60352863c27d0a02169c2c8858d08ce31cc05484df090e110a862cc7306c205ec26e8cb706a2430e00b8db898e70d8404e82e5056d31c630985548daf1b5c1814af798e62bdc1f78c70a18305ec26c50bf818e0df285ec3c12121146e1e5851aa1771c6c3934d839b061462586c6130bfe14262848b0ca1731cbc24f50b79cb211f2582c5fb160942d63808664a0d341a43234d09814a00923aac7551a11418e11190631249146e2b3851aa1670f2c29a4f4f90563d3a15ac067056942c623c8fa4989711ec62550af81a61202856c2db0b9d42ae24a85fea15315c416d8c4aa14f0df41a74f7d85ba173a3a4c15f1ef914ce3ba87490a6542961788dbc8a4713fc29150a3866a3e623a6c74d0c390cc609f8330a14317648024b958c162e5284fcf7b0db60c0c2f085db1ee542760528442852b0b6c14a50858c7e4212010c0890042425284dd09106992696307860d1349259e23c847b12cd426623c85cc91a715bc2b888d2a12f15bc4b44d818c06360284ac34f06a2022c84850938112022c1a8509185fa0bfc01a508f8112021c0d34dbd8c1236f27bdc7791ef542360798486a11715bc30f508985de0c0a843c21d0605421630585a917053bc60b284c69cef087482d4d878eae1bdc1c4481b9cee17542f0881a95cf36743b785e515cd360e2ed8ef096b7360c6c383eb16b5193e1b2864ea107076427b50818c2a142c2ff507f844608844664e778c0639da83ec6031ee541ee23a84f4a0f3346c12f8b408c37180c30d50778bf60d32728ce510c3941d610f88da9cef412c32385db1ced28163068a04a0e718243ab464f8c9e186282ec2d120b91f9e2cf87568eb31f9c3ac48c1844608844604de789be379a400c11f100141c636d9066a0df0f2c24e506d8c1a412a835c3cd1f4141a66ec90678bb60c0a832c5eb0bda154a831c221119d3e060ea8f809bbf0d946ef50618c2a0cba82fc4d10bfd2e5630b8b94a00b181c8024ae995d2364a2f7c35b02f617ba82ec1d507111576306855ca0b70bc41814ccf89ba0d6c667503fa07e189a2f7c4d50bde18f282cc35705ee0dc41a75057823e3e9a82ac0510159414e16882b29f4f297c7d3455d8aba1862250c6d90db61cd431385df0941388671084a0a09718247b9504585ee0ddc1a650419b9e40ee1a681cb030940d66df851895d30bc4574502f89fe184c2ff4f119e221872816c2ef1f2540ae069837c891313dc2448618a04b180c3028984906f11ec27c4017802e20da811d0210a4d407e0b28f749f0b) (ReplayFast.packedGroup 6 0x3dc06a51dd86160c9470a8b60a3b70ce40c68182a3b306c41608750a3af020c1638e34829305245b74ead857e0b145b68ead16d537f66fe8076a3ab096c5b7831d16d1474e01f8b72a3a3172c5be51cfa37e2db40758265007a01cc32c870b239a2dfc233911916ed47362e18b6ca3970a145b551c987ce2dca8e3c39116dd0836522820d04164662356c4550d5a2dea8e2ce57073e2dba8e1c5cb16d94706072807282b7056c5b751bf87de46f60ae8ad6a3770c745b74c5998b201ea8dcc07504c609a45b491b79be62d9a8dad12d23670c5c5b751b1861646be5b58fb516c546b62568b60a357096412f8b6715ae170c76b8b78a35305845b751a781d60b3412f8c0387de300a356c44f08922ddc5bc808d0d5912ee25d8b7a9d433a845b051a3829a2dba79ac26516cd2e2e0a88b6e829b05348d044b78b862dfa0a6c1ab035a06cc0d88b6316f62dc425b84bd148a05345c58b68829b12ec5ba814d15ae12dc25e808900c629148d18b7f1b720dfc1a38f350bfd468e22b8531234646966878b72a34703848d0c14916c9467e0a68b6e86870d0c1b082809fff14ec7ff47cf86c202740d445638ac61f3a8cec21d130d466e4d189d906ce271a8ccc4af094e17fa8cbc4b5097237aa8cacd931345464e07081dc99d30d64674519193a2225c08f896282eb13740ba518f89be10e261cd18f187210845bc518f884e10645bb518d867609da8c5c60b0e8946260828e3ea033036480c4129809e04a28c3cffd1ff20ae286ec4591c35373e19b8ab8962f00441ea425d84ba340468f825b168909766e7826304ba2c5a6e7cceb04d22c7a674cdcf03960d323b2c76521b92c6610a8a6e962b13c436080d49623045c0c145a196322c4467485a116322c446748b14a30b09441994b1d933a26ec1b389d291a3234446088e896232c64133826904ba2c722d0c26116210a662d08298a307188c4d74b5387de0f9c5a9479d83b23792349c79d0d25460623c84f8a2ff047c6de4d878c06361a8bec3f907ee30ba8bdc35719e53f6e2d387f89b4b16b46d248558b2e1f2c42a4c898b363f6a155c55907e20aaa603cc071742064c6444ce984c609ac1348ce8a2f319a48bbce31223145d617b8cf2973b022c04482f71b9d2e660c98b9c97272e645c9517396ce144c5b947db819a023404587daa2e314a41ee516f8116022475ac35706a11df63be8eb5170145b60198031060145ae1ac82a106a6072c06a51458ada45128b4c501006209f417f8f7f1e1a373c233818108293e262cb8f88992b28fc64a8acea2cf0fd45624c9587de2b2a2f4c5f10c6a00ac0458019010e33cc64a85e895cf167457351658726340a8b1c0e501c62a7a098c105026107fe0fc81ff0605091e0fc825b048d2fee3078bfb20b517962f28302a2c30384038485f832a217a8afc60b0afd45762cb8ae69d733ae488c515b886203cc22d84829f43167c7d0515983f2455e15f8244a2ab1c2c381515381ca1aca8a8c60b0ab5453e2bf8c70a29b169c8a5c5070b1945261b38d8f070a09c482944a58aae12945c583210bfd451e86680349f43088c5734e559f4239528a2c22115cd43ee3108646a1e743ec01a505f88da3f9a806c40f19b1337623684651e8d2c9e0e690f2963333745938b1899bb337412f825b19fd337667782651a21323e02c80e3057a3afa365d13104ca1b2a020c1950082036c04985a11a65246e496891b044222fa645d05f06a520163078804921b169c13e8351069a17ec08b823f0b21158e64585631219149e2d48526991706544864b8d832a063c5c64c0388ae33725ffc0d900e51846308823d2211195e6c783670cad2fde5fb8d011a82096468f4bf797ee099c12e8d0c97ef33e41308cea974f181c3ab4b97972e064c0c78ba6972f2e5c0ca8c8e97272e4c5ba491392262da2410d00d10412fce0c88bf697472ff40c88c0c9727303c0c88bfe92272fcc0c88c02921b2e8c0c78b928ac7064c645455b921a158c487855b1225450e48788d9044623327ecc21d043e2612511cfd90ba524362b885650ac2243248cc221043e24622b1c5690ac6288a898c03d226145061358076a27f00f403846cd8d4a1b3289ec25f00090c7e12a8251063e37aa89dc039012544e6084816ca26f0d7c0d24ed383960d24769513589820612899c21105011b2e36582e29c0f0b04703513184ca01ba758c03900e10cfe17a833e8e1306bc758812c8cdf1c24337512f809a08d411785ab0a3d352e6a5834ca25b0824127512b801a004c11b51299d3216e288ac459089a13d27b1c5a32229360e2078f6295cf2b9c2eb8d8295cf2b9c30c51278aca44962cb91238c0a40042eb85d52069448620984d297d70afc5f5511f86b60d3c2f88b838b4a2e0a88ec1c1030538360e28e0c9d1b016474647bf8116021c15887bea23706f433646ad81f201840e886aca233113c1da83d4a22f044c11f438f87360e3c31e4f519a663d443b950e381f2438a88ac5010b193d3e23d85971e9d444e0718072a223141c7bf44298c461664214510f82f617f41a7510d823e1e7a885c2f3067d36161f58d849ca307547284fd99fb21862808d0110c31442617a8367061d3dde1ac8f76a18f3dfc13e90769eff169c7bf50c18a9e09421b5c04106d5409e05490c6a04b13748604e978b5a3a5a537c35914dd)))) (q (q (q (ReplayFast.packedGroup 6 0x11545ba845908a22dfc5bb83b710d50a2e06980c7090d09ce2c38b6a84cf196403b41cf81ce038c0ced1bd16c9033e071913080db033c0368ad72376099a036d1d3019e070c5b280e103922d8c0e78b7100da031c03786590cc21aec367819d049e44b40fb820116d62d9c37882731d122db20ced1bb019f46a40674135a3662dc2095c54304a1033e5b08ad702562d940e28b71038e2dec0e08b6300da033c12783d906162dfc70a8459059e1a2409a86b101c63802067cb65038a2dc40e08b6300da034c06780cb1486291c105820104122d9c5b5835506763f740f5886311c2067434e869b0c4e1bf414588bf200e0ac2095cad700da03842398b7f07b208041048b6716d600f403786590cc21a04367843d16e204ac3788f12887b06ac21e447395ae038403681ab21ba386c2398001000600f471f8b6705860b247fd8b6d239e2daa239c06d1c3603840d5847300de0024480447380b201b40d580e11c363a546fb8b63059e072c5b84267818e3162036c26716c2467c036426788e6099c0364473849e0074063807b00d910f672081cb1f95099e715852904ce14fc2a18b7f16ea115c5b9830b02b62d9421e847316f110f622b83b101d20f9c21e83d716e21c440e581d11b8e3f2c1738b7a84cf09345be8ec716da099c5b38fb9809a08d427f912e9c57031c7dc4db188ae2dfa036c1ab15ae01b47fc82511ffa09545b3917316d60c2c13291d516fe020c1648b6d16c22dbc86083171e4e38ac5bc8b6523ce03940e08fcb1c7d01b66d88b7d15ae14a429f854316fe2dd422b806d16c2070c5b2918d81c24692036cdb116fa14fc5bf854316ea115c56b806d15ae031c127820116ce09945b682ed21832b5c5b7826516da0e7c1c88e2b16c901b65ba8b7f0a5206ac18581330d161c541ed83dd00da00340088e3f059e0b248da8b709b632b5c063826904d62d9c5b78b6d1be60c7418b8b61025636c45b243d984a214fc8608b75049e04ec5b08b7d0616094429481ab02661a2c6e387150cbe46a456b83f100ea001c1ec517396ce09a41328f1396fa3c4c5b650dd88ae11645ba8fb789562dea700ce0116d9386e18580c7049e44b41008b6b16ce020c1648e1b21ba3edc56b4e1b861644b45b582c90106093c1008b67003a0954063807b15ae04ac70d8b7d08ae150c5ba4e2b82562df456b80e122e60c2c12a85290a8614fc7158b74a2e704ac5be8ad701c22dc45228ffb16ce09945b68f1316fe0b3c21e8b750a8609447fe8b6b232e020c5bd84591c493c4e063853f05d60bb47fe835d1e2510f60d582cf08ae10f4712808321d300345b583dd0a523ff27fdc12b16fa2b5c0708b9f1ff22dd4294853f1c572dfc22b91a482572b5c0708b71035604ac5bf8e2b04d22d9c6f991fd06162dd48fd8b7b039a3f2c8fc4e2b82562dfc56b80e116e206ac02c8e2b061637cc5b3803d04aa093c896806f0a9e07dc5b586590cba2dd416391d70d7611545bd81cd231a2d8a715cad701c206ac7158b67007a37fc0374e2b82562dfc56b80e116e247f45ba83f123f601dc5bd8659039a388e3408e1516c52e9656b826b16e20e0c16080e11be62d9c01e86cb050a2dac6cc825716ea14a42c38ba516ed04ae8b98ad701c204ac5b181cd16f611648fb81ab00b2388c1348b671be60c2c5b98e2b1ff643a432c4e2396f61164711830b1be62d9c70d91ffa25a020c5b54e2396e203840d58e230d6238028fec54f1ff147ee07081ab018e0fc422a867105820b1c5b68b6b23eb0a74175412ba3ee06ac56b808102562dd4295845707e2192409a826904022d9a095c1d5025605940e98a45232e042456b91f503562b5c6f9830b23f33fec5b94135821202040d58134a3ef2b5c05a82c9059e0b0c5b58b7116da08240e781cb16c22d8c8e791f596ce00f41348e9523e70c2c12751cf9be60ddc7f250dd838a07445b290dd16f512ee1648b7f057a2db425d91cea3df1a4c8f68b7123de46d68da8b6aa3e33b1c89651ed85820b3c8f651ef857a0b248f6cb6d16fe03fc2308ea6a3d744b45b54ec781ee3b1c5b74ec181f63b021d9c44707661002239c0f902b62d940d7807b16e600741d882510a5211cc09951e98b7e2de28b9c5c116d93bfe0dd805b061a301471a8e3f1c8a003c1254c058012002c77f4313810607f41898c0516ce097c7148ad69af32d841928b70897714fc5be80c9018e030c25d8ad701f2477c8e18b78897707ec10a854f16ea14fc5be80d7007a0fc413480730cb2196c25d86a916da0a148b98228897703fc5bc84bb089211345ba854f16fd12ee07f8b79007a14a425d8d7916e912ee07d8b6501ae0164041854f16fe0b2470d875116c206cc25d51cf81ee2b5c07d8b6501fe2de406b91cf16d247a48f382509bff37fc73d51e981ae03dc56b80ff16f203ec5b291cf16d247ac5ba91e904a147ae07d8b6501ee2b5c07f8b7901ae1c3a8f4c03301920f928f3ca450892112c5ba919716f5473e04181af058a096c7948e1b20360c2c2258b6f16e22dec76ec3911a05398e15e82850d963b747314147837a06cc5b08b65028e473c56b4687948a00bc08b86870bfe3dcc30982528d0f00bc2a391b304a509165b78e1916cd004e00880131c821a1c12251e58e221c4c6e38dfb1c82478e00782449f77150c7dd83e4a3c3030c03d51df80c2) (ReplayFast.packedGroup 6 0x1534186877d16e115360028b750a9a2dfc298813916c206f408a81030bea301471f477d8efa2db4036830b195a2dba384c70916e11e0677f8e1b16e1153609c8b61037a0454081854d0f011df609c8b61037a045408181cf0efa2dfc3c0c8bf1c051df60e7813916c206f40028b75022a1c7e29891ab0d5b3dac89583dc89871df45b8802915fe2db4011806d039e1e5c06a871f16fe130c5b4813902ca00145ba8b610062006c5c0844f08921ab45bb8fd515ae2d943b4830b0b0e1e025c0c77d16e200a4011806d02720594018801b17020c2c1bf90911df52e06040813916c206d457f8b6d039e3b823becaff0efa2db257fc71f16fe04e45b08081000a2dd408a8023005201b42a6879701aa03fc5bc844915fd1e5e38f8b7f02722d840da8081000a2dd402d8115088a119c230867b16ee2de438a83b523920f523c0c37f212221ba3bec1cf09862da409c8b610f0200145ba813916c2008c014806d088a112406a8b7901f23f5456b904f16c91c7e0028b7509862da4298813916c2040c011802900da1e5c38f80d7033a073c2fa80d516f22db4186845f08b62dc45b78b7b16ee0e44777877c8e3f00145ba845709862da4298813916c206d4040805b022a19e433d8dfb0e2a2e045b691ab0e3d2e0609c8b6109862da45c08b6f061a2dc43cb806d19592e060028f0716e91e5e0028b7508ae130c5b4853102722d840da8081022a040c1858e3f0beb00145ba813916c2040c011802900da035c0ce80d516f2117c22d8b7b1aea2dda261c165098604e4017879704a5130e01784c32366093a261c13902ca17d401784c3033a073c5bc8b6d049e46a479382fb065a2b5c1cf80e116c9130e2618b7d0a7e2e040028b7516fe3c1e22b813916c202040da8ee18206045471f4b05876a0f72261c165000a2dd409c8b61004600a40368559160a15347708445089203545bc8fd5098603fc07c8b650cb22db43408e1506162e92770c139000a05942ac8b050a9a2d840da808100b6045475f8dc717023852582c5f5160a154c2fc811a892f11745bc400582722d8400281bd1f6d001609c8b61092e3c1c5b48b6f061a2dc4185806d000a2db4656c39106f9001609c8b6123522b5c6568529022a040c0e7825f1dc20012783cb81092d3b361278b68995b00c465683e49c03170c7004ead9b8e197c0e14e0d86922daa656c13916c20454081844508d2118c22e8b7b16ee2de40de8085033a380a24bc13916c204540818497088a11a4231845d16f62ddc5bc81bd010a067471f4497803632b45bc84971e0e2b5a24bce0d16da00c424b83e502722d8408184ab16f606f40968dc7039e14a409c8b61022a291489e8b690a8e153c08b8b7f16c611648834e0d995a2de4014806d0ed532b67db819d00620f94294849702722d8408a8103148a06f42258e3f010230145b18b69022e151a5c0c02f23e51e5e17d8efa8e3f32b43cb47099e5a2dba34ac06d04c2098c5b691df15ad1536011802900da035c0ce80d508c22de22a3c5490aa217fa261cb7901fe03e45b68ad707e2450225ec02f04a1045608a84bd026a0bec52282cf058e2dfc5b585851ee512f6766811486f3151c2a6411596d20b145b582cb16e20de41a480310052008c00d9091059a2dfc0178a450b0a04545bd84971e1612f408d411596d20b145b582cd16fe161c5bb82cb16e20de41a48b6306720afc5b68029022a008c7f68b651d5a2de405f80bb020613cc2618b8120861a521bccb69057e2db40368029022a0b2c5b8802301aa0b145b582cd16fe00bc52282810b0a0b9486d8378822b008c5b48ead16f20b145b582bf16da0b2c5b882cd16fe02d4081806d148a11b45bd871f06fe38341bd830b05f62d941c083910b0a13cc08a83290e122d8238fc2cd16fe119c5bb846d16f6008c7568b79058a2dac1658b7102060ce41a48b6309862e0434a871f10ea2dca756c2cd16fe01b42308eac829b06fc0a6831916e143062318592a00f113422b845316f22dd45bb808d0ed51d9e0dd865d00b606748eb8b6b0cb21c2c00480110ea20b2c1608b6916da47c456b8ffd0a52153c3b38b749ff706ec7898dff1e670674522807107de0fe45ba8b7d14d64662789c1bb00b606740008007000600f40968b670d161a147fc87150a521d9c5ba854f16fe11341678e349d3b01745b580830cb21d445b78e9196e206ec5b081b123413a2612f91129d0b47145b24e2b88fa105c6d684c109cd386e8e38e5685930b2413a4e019e1e2dfa21ecb7d07b317045bf428b9d222dda036c3d900da0a2c5bc83f516e501b61458b7900da112c5bd843d17b712ac5ba406d80da0f620e0c2cb1dfd01b61458b79033a01b45b481c1010200040048b630392072c5b08b7117b63cca0e0c1c116ca0a2c5bc819d00da2da47008b7f16e6386c16582c516e22dac0e8858716f61acc61c84f31d09386e5b9828b16f206740368b6900ba06ac71a865d0d6538061458b79033a01b45b4805d03560b34470ce350cba070e3598b7283830a2c5bc819d00da2da40d581c3038207145b08b631f962dc404082cb1d39067607280e9033922fe041808516d6161c5bb447387ce3c5221ec43d027a2d8221ec28b16f210f45b2844901d21c3c1ec443d85162de4224806d16d2056c0e081c515ae2d8c5b880e50f010f668d48ad686ab)) (q (ReplayFast.packedGroup 6 0x10bc24b407580261a4c036852d0a5e2dfc15a8b7480272dbc03a8e7323522b5c0328b6904c6018c0098b7105960d5203ac69323522b5c036807504c609a45b48b6716de3a9c6f9831d088a004c5b983f70266343c5ba413396e6118c22e843b1872277a03ac67116fe1a4c03680750d962da203ac7090ce22dfc34991a915ae01b4753844507c62dd41f8877d16f2116c22f91ef16ee2dec1da81350e2a198c0998df316ce00f403a4133a3522b5c1da81350e221bbc04283f10616130c32480e100262d9419281331cad1df68d48ad707e22dcc2a6803f0e2a198c8e047098d2646a456b806d0e122da425e8ff916ce02dc3be8b750ed610bc5bc477da3522b5c1f8803d088a3d6a384c67116fe1a4c03686cb81aa0b3434991a915ae01b422280b70d962dd43b591e88d970fc432140b7a3522b5c05b80128ce31a4c036867101a91ab68d48ad704c609a45b486879ff22d9a338c06d0d26008c5bc91a915ae119c5bb846b16ea3a4c38a866307f2067403891a923a62b5a2fac39716c916fe5b691f516cd0b261758283059112e625c81828a9b11241f38ee882b72dd45b482bf00be067422285c316fe119c2368b7716f602141da91c91c2206cc5b2815b15ae446438a866300ed132e0d98b64828f0b445bf846716ee11b45bd91c9076a021402f819d088a08041048b6716d60af40a38e10898706f40df8d78885f10bc2358b7f041a16fc5be442f885e01b457a4115948a045225ec06d085e3a9a25cc339189d10be12a80ff16f20f6e5b7830b063a0c5c18a8b611ff62dc21cac25f039e3b221b6ce0116f50d565b081bb1d410c7e1bc80f915ae0db45b68b7d08c20e541ed8b6904be0afc0e781490a5214f45ba8355063e190a1aac35516f600348d643db8a7e16e21d0c53f15e90e5607e837988c2121a1b6c46105cf03fc243414988c216e2099c36d16e102de070814916c9004e5b08693039e2db40ce8b7900da1dac5ba83f1016e02cc05a813316f63aec22f806516d21a54297801323ca0f5a099cb610d26073c5b6819d16f201b43b58b7507e202dc059813305ce0f6c032852f16d104ce1f887110e2a371c3318133086e0c2c00191b885cf01b406b819d16f21a4c0e78b6d1c922dfc3b580d516ea116c09a83b516ed06de1738b6b036e2dd4106c543041a0942173c45305ce3ff2193c5a705750b9e38585290a862c145ba41b788a61c041da878909821c2c8b886810d760014036825504a207dc13b83391bda47745b1416f8e16446209ccded16c504d61f88fbc818b06cc7fb402b8706078a011c0ff1c9100365b28ad7001a008c5b6870900ce2dd42278b77016e02fc0328b6916de03142228a45061a3ca45b382eb05520e842178484801b00a40368ebb001900a6002802b003200b4046869316ee2df42278b750a7a2eda011c06d00ca019c5b48b750ed2413c227830b16e22ddc432837f1f962d8c19c8022801b2d9456b8b6d001a2da40148b7102720c2c5b2838315ae02f4222806d148a13c409a8b631cf61a2435881b716d61614549831516dd04e65b8838315ae02dc05f8ba51be62df45b3853f0d96095c8e54135948a04d2014cb6515ae00345b48a45005204d64328b77089e2dd42a78115a32e0942014c06d1f962d8c011833923660dfa006c06d0ed2413c5b7830b16e2340c1bf8395067200347e58b63004702f45d484c102de04ba006ca45068e21945bb844f16ea2ea425a84b9099617fc2c08adc800b00145ba84c316c6003422a844f16f621945bb400d89862d8c09c8b61022a040c011802900da00345bd832716fe22fc23680d5026a2de47ea8ec516ca015c5b64135826a0b9c5b24135800a2dd409a8b69237e00a4011832716fe00345bd905f16da0de40ad8ad717d614a47874379864e2dfc09a8b69001a2dec011802905ce2d940ad905f15ae097c5b642e7864e2dfc45f800d16f60b9c09c8b61022a040c8674327801a2dec17384c316c600145ba813916c204540818023005201b41938b6d1d8a2de41bc8b65035e1c3c56b91df08ca2ddc0428e0286f300345bd832716da04e45b0813516d20b9c08a800516ea14c43c04327800a2dd409a8b690a6200345bd82e702722d8408a8023005246ac35681af16ca056c7ab8ad7234e2de209ac00d16f6130c5b18119022e04e45b08115020600bc52282e7026a2dfc1bc88bf04a60c2c71f81bb0d0e2dc209ac327000a2dd409c8b61020600bc2a68ad707de12f429483db0e22371c127830b165204d22a6c02f049e3b1c8e64327801a2dec173813916c2008c014806d16f23d5c22f8b6501aa06bc07c8ad7000a2dd408a8671063f0fac5b942e7804600a403680d7033a035422f8b78801b00bc2a68b6923e615345b4831f02722d840de800516ea130c5b18119022e0454081802f148a0b9c34587150bea38fc0418085001a2dac5bb83dd0a52094c2c483270bfd17d601785f4863f15345b4802f0efa0c7c2fac5f50f2f14a4128431f96e20c7c0028b75020604e45b0877d05ce1a2c38a854d16d206f42618b63022e04540178e3f001a0f742948f9b04a50c7e0028b75020604e45b0877d05ce1a2c38a86850a9a2da40de805b022a0c7c71f91d721d10c7e2618b630232291418f85290be91df62a68b69061604e400284e109862d8c08c802f209a094a2a6c13916c2) (ReplayFast.packedGroup 6 0x15320aacb8b16c206ec00980d723522b5c02c800500da2de47ea80ff16ca2db470a83831e7e2d8c8ed9192827346a41ed8ad6826b0c2c5c58b6116e206ec00980d723522b5c02c901b04be2db407f8b79016f2384039c01301fe2de45c58b6101ae46a456b80091d5a04b2031c29d05d100a606b91a903862b5a009c06316ea00a40098469016e2dea009d1a915ae004c0398b6904be04e45bc806d00c62dd40338ea916d604d429490311c2619640aa4135805204e45bc8013026a2d840de836c805300a45b5808b00c62dd4033806d01aa004c0318b7502722de423584b6805304e45bc8029002601cc5b482bf23522b5c12f81cf00b2020c71a865d02ab2dcc0a3c03f07ea470209cd1a915ae004c0398b6904be073c5b9803f02723af438e413980c62dd422e81390a520f941d7814716ee00a47598400829b06bc5b24139828e2ddc0318b7508ba01b4033814d1d522dac0398b6903fa00a400982bf23522b5c12f800520621abc35e871b04ee0ce42418417080613040b48138829b004c0398b69057e073c0a38b77010a46a456b80590052097c5b9803f1bed051e0318b7508ba00a4033801300e62da40e7806d1d522dac7d48529062612c42558b61037a2dea014c14700522de20a3c14d16f6004c0398b69057e073c8d48ad704be04d41aa8b7100c62dd4033844d088e2dfc5bb808d1b7100a6036806316ea019c0148b7f08a6051a014c14d16f6004c0398b69057e073c8d48ad704be04d41aa8b7100c62dd403380291b7105360318b7500ce01b4225845116f2051e7138b76826b018c2588b7480c7018c09a8b61095a052c2658b7a826b018c0d78b650267057c5b74063802601cc5b482bf039e018c5bf84570e3d018e0318b79002601cc5b482bf23522b5c12f81cf063e14bc1f88e2f16ee161c5b58dfd2061018e1e9801300e62da415f91a915ae097c0e7806d234e056c1f7844916fe190c294813316d6022c06a806316c205343c78134826701cc5b491a915ae004c12f82bf0892073c1f786430a52469c5bf83d302b607f40998b71028e05345b08f01011202345b18b77076a0e5435f871d04ee05a4202414d837a3c3c5bd414780e62da4041844923522b5c1f78013057e097c0e7813580b23bd2099c07316d207f4041844923522b5c1f78013057e097c0e780591dea11248d48ad707de004c0398b69057e097c09982430d6e384c32c8e89000e3cba099c1bb056901ce0328013039e46a456b805900da01cc5bc8e2716ee021409a8b750266113c1da826b04ca0c7c5b38b6f16fe3fe470c8df3063a0b0c2948b7116c206ec325413580e62de4032806d08ba0354016869316fa150c795413380e62de40998db716f504ce0398b79002646a456b813307e20c7c5bf80b705860ed42278085039e46a456b80591c6a38c41ee82c3039e46a456b80591ed219642948ff922622d9a099c44f010a01cc5bc80650026073c8d48ad702662df418f8b7f058604d43248e8d0a5200f43434135a3522b5c0df8b71036e099a099c01323522b5c036869301aa11845bf852b058638bc05bc14d16dd01ce00982d100e6470c5be4073802601cc03ac53f096d01ce1068b7500260b4403691cd04a2051c57a4013a3522b5c5b6801316fa01d405b8b7900e62da42a1842e80e702dc5bc8b6d00ea019c036813500e6111c145407382de04d40998b6b058a020c8d48ad716de02dc5bc819d16da01d4033807300b201b471a8e4516560c2c17680d502aa0e448b7416f96de2db47398e90826b04cc5b581fd058a46a456b8b6f016e2de40ce8b6d00ea0164222846908d62dec5bf8135029b05340de8b60826b020c33c86c3059104ce8d48ad70266096c2df4133816e2de40ce8b6d00ea019c039806d16de04d47548133088a11a4231846b16ce2dec5bb8b7f03f202145fa82cd1bf605bc11b413596de02dc5bc819d16da01d4033807300262df48d48ad700b201b45b58083058a40c46fd813501aa1114234867916f605be0a68b4716c104d604687d10a6e14f42c94133a3ea2db205bcb6d1b5201d605b8487016e2dd4039806d16f204cc5bb816f16d6022c7548ea716d208a40318b6123522b5c03a8d73059604d203ac1af037601d20b7cb7500e646a456b8b7902662ddc74987131bf60bb41398b69058a2cac0b78d73056b0c2c8d18b6084e709c409980b700262df40368a6b0742164a099cb7902660bb2114c06d19f63aa2099c0b700da02347538b6916ea01cc0998b7f01aa018c5b0827302df11248d48ad7033a01645b7839116e23a4418691d71c8a2caa099c44923522b5c1f7819d00e60164166813304b62d9c5b7839f07222d945b881b123ea2dac74e91d71c623a2c1eb40b7816e2dd209ad1c716e104ce8d48ad7033a300a05bc073088a3a148d4918d15ad01d62fa8b7080e70bac009807316d202dc5bc82830a522df48d48ad70af2144403a8b750a620fbc5bf813316ce0a742dc84671e1904ce12d81f9007a470411486ab0cc101d60098b7d0a5215e40368fa900ea04cc2358b7e826716bc676407580ce01d406a40b78a5201b418f8b7f0a622dd422e876b00eb00b41f240738a520bac176835d0b4e461a009d1a915ae1a4c00985290d5a01d45b484bd1ff202dc5b3803d02662dd429583f116fe01cc233865902de2dda099d1a915ae))) (q (q (ReplayFast.packedGroup 6 0x1ce22581bf0ea101b61af83a8805300a4697828919fd00a6146828719ed004e316862e801b03a47924009810e0d6c004400b81e20a841754009814a4252002c40b000716947a3400180060c2c0058b6917162d8400080131be62d9c25d91ea8007002c5b48b8b16c246a456b81330002004c06b800500da000c5b6810105860af4160800916fe2dac5b88b75063e08241f89141001a388c32c400380162da40008b8b16c2004c0148b7100062dac25d8244800700a45b8800b16d2000c5c58b6123522b5c099801301ae00140368209001a2d8c74a8037007a2d9c14e822e8053004c07f8b7900162da40018b8b16c246a456b8001017e02ec06b82cf1e262dfc03786590ece3fa2006c3491fe23ecc6f684dd0f9d002e5b7801300020afc5b682cb16e20e4485f8b8b16c246a456b801301ae002c5b38e7f0cb21a0400080bb20a1002e00082cb16e20afc5b68391058a018c5b54003800246a456b800316d20afc16582c504b62db45b88b6b16ce2dbc1c880628007000405f8013018646a456b806d00062dc416091ed16da2de41ed81388007000405f8002801300041608b71057a2dac1618b7f057e2da48d98d9880032e2c00980d723522b5c000800b001a00247ea844b00ea2dec5b4835516de45945b8400d816e2db48d48ad704be00a45b44009800246a405b8013020200345bb8b6500e62dd45c58b6115ae00245b480b90cb21a047098fa90a52478c097400d97162d848d4845308a2003205cc13516e5002600591b723522b5c05b8b6d0016004c06b806d2262196433086bb0d9e02e45b586f100122dc205cc0b716da002c000807316ea095c6cc8543087900a605b8b6d000246a456b80291e6902de005800100e62dd405e8b8b16c2004c06b80c9018646a456b806d01fe401c5bc8b7f089601d45bd8b6916de3b745b8901b0d2a3bdc5be400b800202f45c58b610026035c8d48ad70616002c5b480b716e637fc35940b797162d8400991a915ae2de47ea80ff16ca1da45b6400b861602f45c58b610026035c8d48ad700162d9c03a8b7901fe2db4604913080eb01cc5ba844b089a2dec5bf854f0229002e0398b75173e2df4100825100162db42a783d880e72e2c5b080132352112422b845516f23f54006cb7f001a2dea014c20123522b5c128800b16da09ac5be8b9f0a7e36c45ba400b802601b407f900716f22dfc224854f16e90006005802916d20004001d1b317162d8400980d723522b5c12a8df316ce09941348b6d16fa03fc07d854316f22d943878b7480032e2c5b08003029a000c0ad86590e161aec5c58b61036a2d8c005802916d200040398b6d000a01d419080b716ea02e45b38fbf16d608247f88fb306860c9a05cc0131faa08045b987970a9902de5c58b61037a2dec5228115096a151a03ac0130006056c32c86bb17162d840da8b63001600a45b4800100e62db406b91a915ae0014036807516d6002412240759fe207c47da400983f6398a001c00b00522da40008b8b16c2004c06b91a915ae01646fb8003007a38fc5b3830b1be500065c58b610026035c8d48ad7000a01b45228083010a020405c800100122dac5bb8b6300de08241a48ff10cb23ecc6f686810b4e133409687cf071e3c22014c02900162e2c5b0801301ae46a456b80591486291c03a8b6d016e0e040aa86590cbe19840b486a50d9e2d9417181af2326166c3a8808110990556014801301ae46a456b806f02b600040aa416987262dba05bc02900162e2c5b0806d016e05540da81bd16c62dec0ad86591c26340c185837b1bf238320adc01317162d840d78b651faa06f45bd80d723522b5c03b91bf17b5055603a8b6d17162d848d4903915ad02de5c58b610026035c8d48ad70106020405c8b6b16c629b435a40758052002c5c58b610026035c8d48ad701f62d940d786b516de0c2c1c88073010602048d7407397162d8400980fb16ca06bc06b91a915ae016481b402980162e2c5b0801301ae46a456b805904be2db45b780ff01f60e445bc8b65035e01cc3a88659005101ce5c58b61002603ec5b281af010602048d88072805300a4009400b97162d8400980d723522b5c02c8b710376002c5b680ff16f201d45b4830d016d01d60058b6d00ea2dc409cd1a915ae37cc5b3803d00262e2c5b080ff16f206ec06b8059049e44b41058b6b23ae1974799400b80ea46a456b800b04ca097c0aa8b6704022da2005c01301ae46a456b805917162d845b881bb001638d4722868502722da4186815b001e2ca209cc07523522b5c09c803d236d04e65c58b6116e206ec8d48ad700b2004c06b800b1bed04d68d48ad7007e04e2005c07516e22e2c5b080830002002c5b5813516ce080c0aa81390cb2384c0ad8df316d1056e186824282ab46a456b825f1d9904e600980d7235201bc56b413580ea2e2c5b08b7123522b5c132813516d20c343e14135a3fe01d65b8813516d22dcc09c800900020c2c5c58b610376004c06b91a915ae01d45b680ff16f20fd4480807080eb04e40408b6301062dac004830b17162d840dd801323522b5c002806d00ea3f545b28383025a397c344818d0d6212e203ac0750e1647441048ffd0256056a03ad1a915ae19647a48b7d00ea3ff209cc30b17162d840dd801301ae46a456b80590ea238d434f8685027205520adcb750a52) (ReplayFast.packedGroup 6 0x666356862303321d5c3a588012106274a0ccc8931152188c82587d31b0241b42ec82150ab222ec8028dd10a25056e1b083590d5e10a41b0835d02b612cc44c415b80ce10a430183610c461d5c3a5815b09c206644c1908310f10666214835906c2056c2778b1102ca019c249862320da36043e9821521a209c4301877f0f1a442c17986470e661d5c3b7836103320cfc45488bb048a2e54289c5130d25066630187870d360d848bf86cb0332361c047851b85a20ac2214c36106b2056c270835d00ce22f4510898b13b627240ec86090657188c3f54315917a262c4e48a15053f188c0b4415b86b2019c0ad8559053e187c3b782a306b20d84356855900ce05f2151c6031062257214fc35d06b20d84033898b0c1222f451089db139227bc0ec86231ea905f63118d8082b718ec1b083591e7220fc0be8493097e0d7403386350a0e466417786c302b60854151914d0b5e084451389ef0656146c50a42118ace1b6c1819127130d056e0be835906c218d42498f39097e18ec41f850723322c440e586c31e8a3e4485780c708060bbc269816506ba019c10883150a9e4534138829f02b632e419585670dd20d044ae89c7228a239a195c91705be276a108cf4507fa0cac17681610b42099c47f88e70852242a0bec4930c760d841ac8f39097e0d7431a86b3018e05f418f883f0a0e4664180801d042236ec056900e8d7731b4628851318c9130e27984c28d67124c31d84d306c20d6479c84bf0c6a2c442ff85071f511016304811f1f0a224219fc36711090cbe2fd832e82d3047c7e7406782d2019c27686b282d30cfc0b4806706c213842cc835d140227f445189f5139a25cc4ee83cb080a420a19fc06709da16641b0833f0d6737548468722867f0ccc4ba42778d26261a0b4c0670c760d641b0833f0b320d7431a863902d2124c207850121b609da259c9d320ae25920b4ca070d9e13840b484ff140a18743bb874f13fe420c45241699526147c2ac89751f4605a2199c8a520ae27da0b4d02d140d019e35d86b3092618ec269833f06c20d647c38f391f3a0edc033861721fa18e43618169066612cc11690208d9f272c4af905711291b0e249863b09a60d841ac8f871e723e741db806721fa18e43618b951ba208b425946c38c76298a35dc3610c76166424984d3081e165c50088a113e6415c4b846b386b218ec7c3835d1cc90cfe1b0835906ba1abc35986bb067e0d9c4428b1d023e3e9c4d3433f8d861acc1b0833f0d97283c0ec88a8867f1b0c35d86b306b20d8435784c1067e047c0ec8fa714410cfe17988bd110a3e9c1888d9316360cfa361c35906c21abc35d82f30d66124c31d83870dee1bf436986e50e9e0c14885816509aa138427b86bf941e047c45946bb92ae1acc1ac83610d5e0d9c4c58e9f10f207644c146b386ba1acc4b246b59bb6065a359c35d13b60d741ac83610d5e1acc43e9057132d1ace30783dd0ff91abe4ae86ad912626ec82b89c88d5716642cb8a028d2b0b2c1638d0a880b377420246939422415c45b468792b626dc4479057138909de13b84d88ce3045c0c446618b363df2325c59d20d510be07e842e8c9306bc73d43ed87da2d4a321c359121918be0418c8e8beb0d7c75b45ef84be3fd22f2c44f1c090ece20c83b288e7112423945dd81ee31622e2c0d91d61019601c8bfe805b01947544021805a00820c5c1c9031516fe03091048b770d6c84a45798c12427a2b3c6031ef5128630384a08a8f039c79f452f8b3e32aa296c59b2151008600c80208a570be4840451789ba17ba265c45d1cf9130e823866c897b118c7d484a70a8e371463844bb80a61bd225cc1eb074512de228841909e621d485d878a896b0a1c89d43998692031c876901d021a1f3a1c6c38d073218f2251cf8d1ac5125e1e68e54892314442bb433f8ede1b9419f448f8e2a153222fcffd069910fe2cc9098887b0934109443b8b36191a217c4611fd50a562cd8294880b047c2514197823e065a201c2f7022e44721eec9d3023e22621edd0c5082203540bac4ef02e90f662dc858a87af3d9c5a743a184fe084a197c853065d0e563038f8e87270dc417b8f98871f183c30d436d8b46408a1aac22106190d0e26d8a6286770b7c467431f89263e42186c6090f0a189c3a386db06190c4e2cf82230ea61b4c186c5e50a310b2660b8cb11772314c6828d07083a3d4215ac5670aca27ba153c4490e1d0a8617986d68173140405f85a920461c8c02882a501710a2e29f825484ef060c0c481cd09a5099e133826911f909ce04782870fdd09a647c8267078e23ca133c8ef11f10916870861c809f069402781a2848701643d942378186032c0fa42258c8e177428b41118222402a0edc35904fa45a4013904083af182423d83cb0b2e159c4158f4f1b8240141538fa50e96445410d8225091e12440ed81d705ae383a114c10d030908362d28fac83f7143c05f41f9966234f41fa8d3882db011406d81911fa205b20e7c5a704fa0d6415c41c38c12369a09dc13b05ee3cf20dbc5dd1b3906766ab8d31067632920b7c94708f224f20b4c5431f5100a60148bcd17720a145e0415b9306387c4e141558b7617242e28d50829b16ac29241398b5e3d8a09ac6d51ced04ce2d18f1e822b169c13e8590817f103c79040b9815603cc6ea40b781e602aa03ac5ad087d)) (q (ReplayFast.packedGroup 6 0x335c247812c8d0f2c4c188804d00f603e4100824f06160a0c3a58ff90a52055c18586871ea61dcc5ef848f891e1a2a343c00118661a1c2a6474b99c62f9c0ab8f5318791d1e3978061009a01ec7fc80c30402093c36b82830a720c2c6da83111626462c39982c3059e3d6465d8f5302ae306a397c72f059e0b0c0a7804d00f63fe403080c30402093c36b85391b6a462c62d873386421bda397c14f02c231ba38fc201027e093a389c1af03763332387c0811c851c266bf842717c51bf66528d5f198e2f5c0da80450322191237dc35906991be6223841d08fa396404b46f587621bd237bd0ab21e51bd602f84571c651bc624d849900691a3663a8c7f170e311c5f88c830d1a31f236fcf53183d1b5e1008b2d04691b5646682dd11d51b3e1418bd88d9b2d3c29246cb822a119c7bf46c380a208d2163c623139109d616382748d6b169c287827b0b191abe1ac827d1d5d1a6e304811f207d046e24d811a8d333eec2a1803304a11a1e7b08f308ce3020474d465783960d1c588465387de2faa308c8c9118e0f2c46145e5993618622edc357069917260d981bd1899171e22584591b15164e63886131bd515ce030804b228d15ae83188db0967087c70e4355824a067a156c0cd0822135c26c8db90bf2164a109c19f03521374876406f8076038403741fd81060af471a41d789420c120ccc5e51d5644620cbc27d1ec5053613d850f0425019e1ac836103fa019c4488623029a22e40eb8197033222d4433855f06a906660cb835906c207f403388910c46075c3eb836c832f0d840fe8067032e019c0fe83610b32228c2cb88b50a023a5c0a688b90f6e1eec1ac8891033218d4115881510ce103401a84b321b6220a0cbc59706da22d2033c1fd00ce06640eb8359032e27045068a1702ce047c88086d90d360ab20cbc1fd00ce06640eb835903b215ac0cb85731e32241a0cbc19702ce06640ec81fd06b2239478c81d706b2065c0b381fd11ca15ac08f836106120854110836d0d0d065e0eb856b023e06640ec81fd00ce0d640cb86991bb21ccc5f68573a20226f22b5c1fd1429146e19f905a89670d9c30886df0df2393a211c57d026506661ae836100ce0a0c0fe819913550f0e30285971061075e0fe898a829b07f44c5835d03fa276c0eb81fd00ce05341ac83c3138226f44dc81d908461bdc1c482df11c9108e3988bec87871b8c36c869b055a059c50e42ad9c8e28820ebc1fd029a047c50a414d80ce0d840a681fd115505360fe8361116218e41ae836103fa18d431d8897078621dc30486210f4e1eec3dc87b5113a11ec45381d7116a13fc43386af21b615cc7d2859911463a5c156814d088208ac7c542ad9d2e0d841568fc087870d840fe88b106c207f443b835d06b20d840fe88970c72220c1e1889111060d9c30486210d5e369c7818597042a374445a43c386c207f42ac835d06b2225c44883670d5e195c1c282710df64534328889d0b5e11ec2e842c58c1e37820fec3c303fa0b1437186db0ef2422c1e181fd058a108c37186d90d36279c033851b0f3a12ca28dc1fd07860d847d3889a89673e9c504442988f2174a211c35d078607f47d389d2883f180c7bc42c587860d6416281fd1f4e26d2162c41f03fa0f0c1b083591f4e222c0ec82c4883f0d641e181fd06ba3e9c4d442c5858a0e2473686f7080b176c6b042c59036171c0ec881b0c3e1ddc3a782c487870d644ae806703fa10144be897707861cbc5f643c38c76019c0fe83c3080a25f44bb81670c061ce47b683fd083e1dbc34b88310336023c2118f3712dd107e84b861e880b019c4bf81fd078610140ec84b2880b379434c873317da25ea1e1c36110f10c4607a8e2885c719c40c381cb1f3107f6171806712fe25ec171836110f20b8c0fe86230c7618e40b3831112d2235c2ba8d810c3e1dbc398873b0a6a3db420f83cb07fa25bc4c08441055a408a188c1fd02ce0b8c1ae86230c7618e44698d810c3e1dbc34b87310e7614d47b6841f07fa25944ba8f6f011e1102171c2e306c20d741ee42e383fa0bcc033836105c6047c44f88ad091a0c4445b83c30aea21a21e1cf93067f08541b643118ad6194c837430f89fe0532171c3611152019c50481fd05c60764033836102ce0c3c2b78428861f0764179861f1f261dbc3bc82150d2e1b9437f8f6f06820e24047851a85c70d8435f42c58b9213e20fec35912ba0d641b081fd067e019c31a82c5023e22343d087a50c42218c20285710d0e36042cc88890a02436c0a68e9704563e2c40a42c586b20d841ae82c506b20d8444589b503b2238c2b883c31e2d07f60fe835906c20caa162c88712b2047c4d441fd80ce0d741b082e305ea183c14183671b263a7c188876f0eda1e5437286dd0d06363c18786bd058a07f413a46b388ce1052214c9e1113e25ac21489e28d5f0b7c433451b84e2146a356c56513d1159e2cb85991361144e195830889670d744b2442982ce047c35a419993a2258c4ea919103310cfe4a8887b023e2632195c95d062b224c08f89ba85c7275c4b289d307ba066214fc0e705c61b340f1424581b23c120ccccf117d9056e878895c80cf0d641b0806702b6184c30b8315134a188c357415b86ba0d641b08067092618ec0ad84d509c20c544bc86390332260c43c896512ba07641954199833222cc4e1829f141d) (ReplayFast.packedGroup 6 0x8547d54017802e00a237bc0170ded12ee00b84ba855b005c15643db802e0f6a217c017085d044600b81108a13005c2844781802e2c32004c01700111dfe00b8e268047005c011477d802e45aa3b4c01721cd1d9e00b8b148eb3005c84d474d802e352a3a5c017220516ee00b85ba8e8f005c87c4733802e3f72397c01721dd1c7e00b8f1a8e27005c8484709802e20ea37ec0171fcd1bc600b8fec8ddb005c74746df802e3d9206ac01701a900d600b80348daf152c7bf45d985a23e2224bc3cd092e175c2ec87590f8d18461b080a9204e069c1fe8ef08a2f16b405482b88913165c30d446986b211a218fc27d20ee045215ac5170c42278c8c182b5063e103c24480b8863f279c4ef84790c220c7a058c0b100a20db2308c4e113ce17543a689ee863f0ad428085a313c218844f191830bbe17544f78cfd113e147c2ac86d720210ad64f58611063e138415a448986b6443c81242b593ce278431089e32306177c2ea89ef056a1224808896b03aa047408f8d67113d0c7e310831f13c51b5e08f896a8d331a641a48d828d9f11b437646998b4a103c05f858f0a0e3c3a346cf91201a17e4346461193d627844f389df08fe184228bc9ef13ce25ac28b84e113c218844f191830baa3e9c08e811f113e39446b3451793c225ac4f7862113c6460c7d3811d023e227c28b8d67073618fa308c4790c211a3626d840f017e3b4c26b4583802e1bc489080348a2f336428b8583199d1a1e2ff854b802e152a315c4db1dbd04e613881388c230f3456145dd8b4e18f22e3c17706a90c5e18b912c8b270d240c3457387d634922a8c59d21f5096612c8a3283cb2c245a184f316810786310861a8167079405981e08a730fac66d453386b640a2291c4c108290b1617882c48a430d8405485ad0575130e0598070892f167424b44bd89fa14ca252c1f11605128613f835288d309f47cb835105ee340a1f6c5ff069644ca1d3c3a716ba36146c443ada26616421d3cb2f07da2d621b8c47b08f226b2171c4a1060a17842f38f5c859314141008520825b10743af406180c2064c0c88c1080c300040c78baa8053022473a401982c215242a8854f008a1a642918b13075a00a407b8ec305d601ec1c0828306ba006400d804b0d16053c0ae806101a611742318469025a0dc410981830dfa1a32119cce117ca3d4c61d412d86ba08cc1d3406182ba053c1ae82830616018488184ab035604ec1ba8edb03a61b3c29c83a70d0e171c00982e3098204b41648f31175a130c5c342c98cd21994342873f0262139c2798c4c805305740ab802885631a2c55c4029875a00a458981610d32011476d83250a9e0c84185854905620b246a08bd7185231b4663828d1ea50b2653e84bd05910ac6291868a846718ac2c5402982ba011434c854f0aa215240b083ad049a0c2c5898523027e3e6c17785f105ee12942558edb0052367c0b7c5a7046500a634582b100521b3c343816f0c2108465eb8195198d05be3458029056216342ca85a50ae605bc4a684b3042115ce3458d6a894b012c8f08572875b1b7c0b085dd0dae153c89685490d32093c00e807b01ea0eb42528592875b18a431a83ac8dbf093c34c80450a461b5c3458dcf0a9e44b42a48551094a37aa36bc0c918b11b3e000807f0a7230ac6208bf11826116416780db1c491a2e35689ed13d215a447a468797ba33547a98c748a73320c6728be91ea630fa252c4931921123e1428bb48467019c15d404584023fe402286991f7101161008ff9008a14fc7dc412d97ca31fc7a98ce0808b055c1198b13008a05845e84045891e08cc343812d009a01ec7fc80610186080412786d70a720c2c06b8311231601fc0228c0f19be04142268e3f03761ccc6654045891e08cc343805b009a2c4c100824f00f604b418580d7035e129461b8c2d089a109c02286cf0ce912960d7807f020a3d4471f844d0e11123e1198687009a01ec100824f061603e41888b1317c2336c0ab8c350d9e3d4a119c161009a01ec58980f904662f54026807b1ff201840618201049e1b5c8c5831101ae03e41858539025a1a1c119815700fe123c6088ce3020a115c71f87330e25123e03f831104020134127830b00f603e406b8b13091e115c367874a891f06bc71f8105184d08ce343812d009a01ec7fc8201049e14a406b8db506222c4c2478233094a15343888dc702ae0c2c00087730b862eba252c233162605845e7423384020134127831100f6035c7fc8529025a1a1c22486d70a721854185918b00fe08cc0ab81610d1630340828e3f037606f466484a519a51a2e22481af1c7e041461142338a9a1b7c38685110cce08cc1418f30891f01340ab830b046a1444345800117422f1c24787728d17112403f86df197a30740d791888d0f013403d8ff90a5203e46da831116261a1c38f868b18922e14630815717de065462e8d431ec21532345c04d00f63fe410086870e3e14a407c8b13046a14443458c81171231dc36fc427008a0f9c1d8854d22aa0f3a345c04d00f6058438f80f90b8631a2343c14f02c2319a096c201049e0c2c6da8311162604b45ec82830d16053c343468b8d160b0c5f18cdf1ea6055c61b468b997e2f240ab86de8d0f31ec1618c5e825b2f6405d804d00f63fe4100824f0a520c2c07c831116260a0c39787470e961a1c0ab8c15020a))))) (q (q (q (ReplayFast.packedGroup 6 0xe82285c25f0b2510f6285843c8b0714344714137a11e04da24ec49d0b05194e34c868c8beb06d438745938892194a156c0c905590e661cc859282db06b40b6433381e21df212ec2550aee09746f78bf684bb15dc12e417d86da1ab40be41b782fe3ad20bec17d137a06dc19985f513ba275447f89b304421f4a4eac9d5092e24124eec59d11fe26cc1108cb6866705f44de833313aa21a64349057120927562ce914493a3451447f49cda28a237c434879d120905f64de81b706da1aac4e6817d138d27361b686930beb169c53781cf0bea021c051878f0e3e1b2c2fd854b02ee3e5a4e5c1150d9610524e2c59d20e52706307899c937b0db44c389751377236c2b6849712f51e3e13e831f1d6a1edc233878e936f169c13e8f7f19d21e5c44e41b786da26dc0db88c70ac23e848a288ce836f0db44db856111b612cc0db88c70c0636fc0db85190bae2eca4dcc11f206526de1b688c7130e24444a6821d0af2261a460c8cf12223e8446d425d84aa09721e4c3c9118126b630189ad0ead0efe8b683be85570aac0b0882a893b022404684d68647150c19143c7878e127249fc599127d015605180548df3037c37c49b58fa21d5a4d6c62112891276301849d0ede18642ea90a0893b1cc424e43dd87ba2592197c5f9065d1b3686686cc87270cd41c944bf872e434a21ec2f90879125624a80350bfa0f8425f49ab823e297c71686188f3b183c3ce49278b36166449344298b3210a24d4c6211b01247e2cc859b123d26962d582ba932f188c473429f85820e0c14f4995839a035224ec49d0ead26467fe8e60923314f46d68cec843f087c311861b0bae183c48c88fc843f2654498860f043e4002495c59b0b3224aa49ac09d1fad1b5649a86d4931b169c45d49818116021c061900e92fb0144055497782a212fa4b7cfa91762163a49ac2df126925a620580d492bf33a40c2495b8b3227ea49ac2db12690d061a08f6d04e225661fe8f0c92a317e42c549478ab204ca455ca0d079a27f2449cb371156224a3aac7550c8d21d623b8874927b2e5c5d18000913716342c7850d08291ed644d808b0a961ed401a493b88da0f62496c5970b3624b229cc62114390df65858cd107ea14e21a6c34d06fa0d340e58352923b029c01a49158b36165c4a545818a1e1602489c5331f2916062a585810116226a480c3df07b123be58489011981161606485b88b0316142c088ee921b166c4a149078aca125a452cd8d114924061f58cc291fb181481a48fb8a7e163247cc281113923ce0de8ca291df143444d8dc30b71238e2068f2091c311942c748d788223cea469c623138d231e2cd85990b2e24ea461c5a51139230650583c713f50f261e483cb13e122fe2068f0c91771fe445c429b828a12fa048c091053514de29b9198914322841f583f51aed228e4518afc9173141c24a48a797262b641f58b970002229c0c88bfc892b34ac24a8034916b3ea45d88cec91633d3461783eb186922b622a844b16a922ae1fa83ef1a8922a65778af0914f30341f58c0e875311ec23b88fa8427004c10983a8914b277423c89e4914731fc1fa8c7491432d241f38b4a913f227c58f489195ee224457d8af8913f345c1f78d1a913b3ec42c6479196a21e445ab489b8b1a163c046854a913334ec69c83eb166115ce2b98b2516420f9c59145738ae60fd41f78d228ae715cc693403b807600e4000489595c22b941f38ae291272ccc1f38b34874f03840f142ab85560e9a448c3f507d631e2447c88f0f9b1f341fc83f316791f365a283f51abd128e25187cd20262d023e6cd590f99223e6b58b4107ee3572112c6190ede1dc43a98224911b11e42cc843f230232bc2e99115058606cc704461197da047430842b98116021c15c488b96262c7a444c21517f51e76178879c910f021c3a3436786ce393a293c5a92042149a441c22120b521f673b887290f7097c69b48779182234410f891c90eb11ec4fd486387d62d122a4c5f30a910c8e2fb8322894b0d7425244b581b212d20dbc5d5036d0a9e07082a68b27072c2c9431f86b20c7a429c609106108963028224909b01646fb424381c6090a3bec0870ef91d36849874c87b7124c1ed4269882e09a20dbc625036d09ce1688272907f039c8ec400d8366003241dc3f922cd1f4e31187d28eb3424c3ac482b9abe35941f38d6a8f030f841e046c18d821e0240dc11f14ae45fa40ace4d20b62642400c17f1002135c2fe8b26900305fc26c47fd92262e345cc8c8483af0bc408f83cd03ad1f3e3e782b285570aac6a48b4d07e62d523f5c97b15d2267224ec5df09391e0624987808ae3014402981a8826f1ccc0d4411b826e049408d45618fd615c42b0891487170e2c77c47eb8d16168c27f85590a3d1f5e305850121b51f4631189ba8f9f415415b45338192034c0fa4179823a05e429947c78b3a1d5a22fc2f708be0cc20bac49302e91f0e1af8bf88f770ddc06a43238bfa0c8c25f47b985661b0c15b45498bf2152425f41799f02359a08dc17902350dd61ba80d48f6f0d648634495892a1e023dac4130b151ece1b087a78152137c0d247a193d625ac2cb914511ed1e7608f8de08c23137c30847978b6e03521dcc3b91b8917662d785d88f1f05cc3a547898f12107420c8bce8f13356c2138bd28f0f04746d1905d0a41145e1b085168053) (q (ReplayFast.packedGroup 6 0x11640d986730ea2199c34f884d00ae30640ca8d3505b2077202bc0fd196606cc0798bbb00fe03e458f845901ae03fc68682c31a2a01645c7865d08a61f144f380c3150e014c2588c55094e12bc02b8dbb020600d41db8d191e860a0c6f844538b8a2c7a0c5c65b0cce196468a80ff1a1a0b0c07c8b1f00b203cc5dd803900fe03f465980d708a620fc3a88d13035e315408989e90842346426791170316063425a83491a1527a604b8095050e06347f88d0a88a7114c68c84cf1b99279e03f8b1f0072339c42649e5836606bc68e89e1895a31523d3cb1f1a360fd468a42c98592093a3cdca590c79069e0d38271203d11a60bd827d08d11e1e179861f0f363e4c3c38778881b029422041f186c2137c3058edf0c7e0d840f88da30f4e04341b687cb081a27420f8c1f103d2409c3bf8d2c8ec7009c3b1446988d2333a3c3c2150dfe1e1a171c60705c525661388959098d0a5610e82948abb42d404a44bd8c1a12f42ae49df83e203524eec23114fa248e491914293ab15c4117492393aa3f6483f892293ab243c7ec894a9267180c8348bb291c7166c85648bf8c4e41c430d47638a023a5c30583590ca609f47bf8115117e1c4c3b18f9711c633a41a68d970bad145639886d30a2a2e9a474cc891f5e366a21ec43d11d20b6c49949af92d639344d749d1845a08ac01a403b807601c24e6c1eb21ad26f6070807692c3017c042844f1c692346213849187ce19a43838e31076215341e7852909211e3e3c788d112c2087449947558b2e1d524d6c2150fa526a6304903e92e30a74118496d884e36bc2a6478b9ffa2272223c44708321e2a4b4c3471f9110de340870b08aa2c5c21b493ba14e2e42498cbd115be0fac5e7492980b2017c59f476b984a2bac1f58c228aaf1dac2ab49059a2e115468e48fd984e308c1f38c24887b0b7c16e88c884f309e421e48fb8b6e3d8a030c061192601845cd8c0091e71bb415d479196b61e441f783f51af508ce1198c7e829b08ac0a645058b561414115852480032fcc00048c18b36248a458c493075b182c28083ac8a73182c163853905ee140454948a98b36402485648778a0e367c47d4861916e261c08f8a1090030a9479b47f98b4e104c2b6825c8fcf0ba4345857f19fd1f1e30287c68fb7141c3cb80d52182155a0e3c8b1115105060a081c71e3a3e72206c40d204d088e2cf8222824f0d7c0f781268f3b0bdc7bb4223844623f205bc051016d0eb620783ac879b281c1e68a148f1f144443b42a98b5a0aa420f4137962638a407c8442824b049409b420999522d3a0a6c43d05f208240a646cfa29a16442db90bc8bb317f437b45c789be42722c4c17706a515b649d858a86ff15941bf44b3881a00d224ec0a90b4a137c2908f2708850dfe244837f00120cdc288857f157218fc6d2437f8b2e12241bf879d074212721bfc59706fd127683e862312ba3e8449843a186b624a42fc86ce86ff187c3b7856d1359097626e896d093900262b28008839705dc09281a2836b16942058461231d02262068780804b00944798c44804b06d40dc8c6a801312240f787e7001216b424480a909be44dc04485ed004a392c1c68810811312243f380090152137c89b808906be144401281cb1c963f0c28b837f0ae208d410289b6843f1e3c357402589121f9c00485110152368c1418381031a15fc0ac8cc71aae2f5c0ab81b10c8a00e45a24009891207bc10f851104621f9c2d2848909be00942f6850700120e2c12e88c0804b1f9c2d2802507331fe43ed402589121f9c10f802506be137c0b987490b110096244835f0fce049c10f86cf0a2208c426f85d912d2027c6eb80250b8e20042d7890505a205641d18399068e160c460803509660e841458d00900321844d48fcc8bb31f9c244835f043e187c3ba8651024e14441188577137a200412a89710bb22fdc460497189121f9c10f835f024e25c44dec5a5013e161444e85c710c226a613f803492e314442bb87e7100209544b88ea30b7125c6288823112e205842d049718a2223024b4c7971001162674383730745049e0938d08843f14442cb821f11810026287850d0bf6169426f85db001216242204929881e4092482c61f0eea19447c448018b4a25a42c546cf89be103c106900d02f6200436748ff80663baa446cc730e3d1f9e0be8215224d1d663bb874f0eea19443b787211ee222322ddc7e70b750cce118817c810f0d6413e8a6f039e160c04380a70e261d6481583328fcf09fc3ac479d8c1e23fc6be456d9f421f9c310897e891315942448597139912263ce856d0912165c32989a912fd1e763ce89250b3e41d4891479d9f4224a44a1879d10e512266be895d0c46122247fcfa11251194e2078115063e17e432948e384fa3ddc3658fc30e3d23563028ee28adb14442b6434d84fa0d322b6c5650ada107c10a915c8adb1c3c2b6841f042a164c891456d8ada2352387c5650b3a107c10a9122883f107c1b6870f14051df617e83a0883f16641b6870f083d1da617b868c883f1ab445b8a11083e261a1b1c06706c51c3e11285970d3327444ba468d9eee377c5374515823e0c2428a8e20844b08944dd45d78a0e1da2112c59d228a16742b08225079a2412112c603044a175c2ea8c8683af16740eb45938b2e164a20fc11f083e17542f08de08b2716644b843a18a1e) (ReplayFast.packedGroup 6 0x3262169c03900b201fc3488e170cba19ac75f806505a6024a0c5c0fb1a1a03d458f8245018a1dea05dc057001a345c68e81bd09623152039c12d196603ec07a81991776015c68e82db017601cc2a28d170316346216dc0d7001e346c12280571a3a112c0cc8bbb025a32cc07a8b1f01f6343427380390e861d0432e866700ca0b6c049412d801e346c02b8d1d0896035c09642a7884e42dc6a1422980ae34740d9800f1a3613cc225869f0e7e13a20ccc00f1a36015c68e844b01ae03bc659812d89e606cc27386f30d4e077a062c0070bf617dc2fe8a8705060a1c0624057801e346c68a8057163e454c32c870b08e603fa02bc05701ff12ac68b40579a2a03b402b8bba818b0fb468540c184523262003c0070182345c0968bbb018a345402bc00f1a3603dc68684b500be003c68d8449084e03fc6898057175105b620c847c81ff03d465980f71a1a01fc41f866501fd015e0078d1b084e091426080571932133c0cc8d1880af003c68d842701ea32cc0b6810700ad03160968bbb0182345c0038b1f018a0a9c68a8cb3001e346c22484e1048a035c54483b10772019420e83d587aa19a220ec0c301921bf468682db0ebd106639483d59c6211ca1dcc0390cb6198c382872d079e3d0423e42a7825a0af45dd40c5963e003c0628d1a825b003c68d80070182345c0768b1f01de32cc062c4ad054e3152060c4ab000f003c68d80c9150e347400384f3196603ec686800d1a2e030425784a7077103060078d1b0b96347a006c00f1a36347423c800d1a32031c064800f1a3613cc65986ed177603ec68680c1050e0312060c0c70192003c68d84f319661bb45dd80f5163e1d7c3348e3108e63452006c00f1a3613cc65980fb1a1a031c06486ed177603d458f844b048a0ed40069179025900360078d1b083a0914200871d0cba0b6c0324007801e346c68e844b048a030468b80071776003465980f501f62c7c68680390316346420e85450df20b4c5e2418b81ea2c7c07d8d0d07aa003c68d844b048a035c15e847d0e4e199c0c5875e857b003c2f78d1a801b01fc02f800f1a36112c12280d7057a003438042bd87aa003c68d844b048a106458f80f71a1a0af468584470e5238c42c391191a31111e122800f1a36035c23e841d0b0e346220cc00f1a36112c12280d707ee1ca435443f7848a19742e243d59a420fdc68680f701f6017c1ea800f1a36112c12280d70b6625b468a43d5963e32cc03f800f1a36091400686590b89001e0608d171a3a001c68c80ed163e003c68d8d150767111c393871b0765001e0778cb3036603c4686805f001e346c22580d7000e19740fe80c58b86031216ac5871a41001e0778cb3036603c4686805f001e346c22580d70b8634842c38d0b03fa001c71882d4800f03bc65980ed163e0914003916085ab09140078d1b08960f52060c0c11a3a0b5420c8d190b0a2c7c07b8d0d05860af4062c0c51a41161620c8d190176003c68d844b048a035c2c286590cc61cfc3968e2a8b0b09142e24419801e346c22584190e4e1c6c0078d1b0766345220cc245001e346c06b847d0832345216ac07301832eec0788d0d001e346c2e185cb1a42347c29e858480e7003c68d8d1d0896091406b807f00e6315402d81bd018101ce03f800f1a36347422580d70192030c16a8cb301ea3b0458f80590eca19c40398c991a26044c58f80391a1a09140078d1b01ae171432d86670bde27a23b2c245001e346c06b87018e4a1aa623e85ef884e34522a2cb1f00720164686807f001e346c225824501ae107437c847d178a0a0c143872519ce342c33880731fc632641a48d1285ab34740d9807f001e346c225824501ae1514060c75101821c94260847d082e107416a4545848a20d225ac5c31a4109160078d1b048a347c1fc8b1f01ee172c68642d59b5a3462122c245001e346c16a853d1a2a1e9c7d480ed01ea34643c48bbb196603fc332870107650b5669082d51a29114e0ca8e0b0f290fde00785c31a350b560078d1b07ea2c7c07b85c31a1909160078d1b1a2e0f9c68a4227829e315207fcd3300af055c60c400f81ae03cc07c8bbb163e00e400780710f8a015c69080ff1a1a03e458f80f31776003c12285ef0a7a15f2007c0571a4203e458f80f317761964380800f044e34743e28d1507ee347c29e886b1f520ebc68c842108a21002113c4ab0f89062e14380c58b0e342a007c18b001e34640628102801f035c23780ff1a1a03cc5dd80fd196603e458f80571a42279416a8c19031612c462a865b0d52199c32c8681007203240618a87076e3ea44358dcb094e15143b28e41021e003c25d8ceb11e223d4765828d20ae089a062c0fd1966015c69089e501ae11bc07f8d0d01e62eec07c8b1f05aa306432f86a50cb2016406380c505820af46898d0b08a607740c68191193204347f7445381fe0b5c68642d58cbe1a9432d86670cb201645428a89032a34d402081df03ba12d416a8d0b0b0e3a0c0628d188317345c32c86810316113c4828d19095a315477288651931062e32c870b1e2a345202bc0f9163e03cc5dd803901ae114c3e2807108a6345c22b80571a3a03fc68682c301f22c7c02c80f3177601fc07e8cb301ae19640c58751035a3262229c057020712ac68e405781fe343416180f9163e01640798bbb007201fc07e8cb301ae))) (q (q (ReplayFast.packedGroup 6 0x11c78a87110e2a371c33184c30cd900fe01d815d196500ee68a803f00ae2eec01d8d1b09e6003c68c83b3111500fe68a803b001e34640068c19007e2eec2108d330cd2199c34280970022345a01fc065007606cc0078d19001a306402d8d17007e258405a868500e61f1202dc065001e346401d845103660214258801118aa371c02d80711d7d02d6032803b0366003c68c803f22ee258204bc065001e346401d84510366021402f803f0ce501c6070888a80cb02d40068c191a2a011c0078d1900ca31540388b1f0962345c3e280ec80e3089c032c00f1a32003460c879500e22c7c04b806480e3371c32f80b5001a306468a8047000e01a40388da90f8901ce0a7807280773474255803b0176015c032889e817734740038db680cb2c4c5dd403b8076347202bc00d18320654060403f81b603844458bba807712ac68b800f1a32003460c84ad2232042c62a400f801e00fc081400f81762eec01d8cb3001a30640ca80c11a2a011c02b841700ca2c7c3e2800e807f00ec65980bb1776003460c81950182116c00380110d06199c01f8480817700ec65980ff1a3a06cc06c84311a3600ec65980ff1a3a13cc06280e9086a10cc68a8a87024206340f18381017619648a98b1f0c9a019c76840ff821e03fa090c03b196603a468e80c509e6077a087c00d183200ec659812d1932063c0d68107010204a408780d90862346c20b8d15011a001c5428a89024203540e88d13059e0b5434a412187ce11241d8805f01d2011c3a88e351c1e19f43818e3102420f3c2a6821b0ea904b6094810f011a001c4ca412981b210c468d8d1507ce112401d8cb301d2105c68e84f302d9043e06c84311a3634541f38449007632cc0748417001a306423284091a3a03140d984f303be11f40c6818f0e4a326421b8fc718a9036602b8d1b007632cc68a800d1832036425584ad1a2e315422483e71e2a042e6e4879481b300ec65980571a3603a468a8d1d036613cc06281df031a2c3c58f915301761962062c0bb0d3d00ee003803b1776031422d84310909031668d8d15017619648a9815d163d02ee68a870b0d0211cc0628d1680770574047800d1832001c58f80d90176064c64c803b017b118c00b403b963e34540068c191a2e1f1401d86590e161a0478a80bd120a19b44f040bb963e03640068c191a2a011c00380c108b602ec3e28eb3001d02ee060800d1832345402384cb0956105c68e80bb012903b675c8070818b12ac0088d1c8183346c68a80c50182345a062c3d51a8503062558d1d00221a0c3338d431a2902ee33486850023003460c84b10021025e0068c190f2a1a0c3338d3308423452032c03f0cd21a1404b80651931025e772822680cb003460c8065095a01ce3ca8c5480cb003460c80071a3a06cc3368c5503921dfa02bc45b000e120201fc00d1832105c2188d331775004688d8c54801f171406c8f22801b34540ab8b1f007e054c65980e1028a315408e800d00e2196432d86810e0a192409780110216003c2888f5f07a2105c24f847f0e6a346c3bb8d931149003668a8007001a1f1401ccda91a35003e2bf868b1a3d00361fa8157163d001e0328bbb01da2c7c02c80f11a1a015c68e8039196606cc0078d1b09e600342258007048a035c06380971a1601cc14182a519ce26f414f86590cbe344c352896903c6326416b8670812f01640d984f3089618bc0fe86a50cba078c16f89bc80e701945dd80ed163e01640788d0d00ae347401c8cb30366003c68d84f30896001c2fd85f70bfa035c543820f05020fb41a28c991a2602041c18e0680cb015c68e8039196606cc0078d1b09e6112c12280d7057a11f439586a503be019460c803919660034063818d03220302032c00f1a36015c68e8039196613cc225824501ae06541538d148073015c68e80070192031c37680fb1776343401c8c1900ca1a440398283050e03146858c990372083c1408193020e3bb2039c0650cd2031c06486ed1776003c68d8f311a29019606380c90dda2eec07a83f7163d00e606380c90dda2eec07a8b1f0072001c2fb85fd048a003c68d80c3150e043c0398065040a12ec1d78235045e14441418d15084e3cc433783ce80cb031c06486ed177603d458f803901f634340078d1b048a035c6738ceb00ca0a3432d86670bde025a039c0fb1a1a031c06486ed177603d458f8245001e346c0298ce719d63454032828d0057399c798400d80ae001c2fe800f1a361304006802b1932135431b863b09b601cc5dd8191032632cc60c80f501f6343405d805319ce33ac15d8d15051a109c46240bb800e1304006802b193201cc5dd81931832043c7794073800e13040158c99001a06340778cb3031e30640878128805700340c6800f1a36015c68e844b000e031c08b86570306344c1a581bf1a1600ac5dd80ed01e203bc58f8d0d196618bc27983830d4a0e9a015c007001a063432b8d13022e031c0c1834b1a16015c68e81bf001e346c22580d70056343407b8b1f00b20fdc8eb402b800e00340c68117018e060c1a58d0b0cae344c34a80571a3a06fc0078d1b01ae0a1c0398b1f01ea32cc2798229005501ce0078d1b00ae347422580d700b200e42f78674801b003c68d80571a3a112c12280d703322eec0968cb301ea03ec58f8d0d00e6003468b80bb0962315416991390316) (ReplayFast.packedGroup 6 0x216589815717ae3f843d68c288107260c4c782a481030d7c1b98173018a068c0d2911f1fe63ad203fc11d007d011e42d80470ede01f62b0861e808f01f410a8047109101f603e86d310b61874833880a808f0214040873b1eda01fc1b6804706ce213a023c08501021cec7b6807f0e421b94023838110b6107c1c783d5074101fe362804700fe020c0c981790fd20b6c3ff4179842a0db439086c503060f540bc4193832601f4369885b1b221f620dac5a5081606d42c5416d821e076a03ec6e500fa05b4149829910720fb440f8653069a1d8c422434d853205b441c82930ef21bfc42187ff0e761b4c040808506d2085418185e7098d0a660b682930ef21bfc39d86d30d2e0204042807f01063db414c837f042a0ebc1a683a707663e0c184827d0f5e047405488111b4636cc5df434d8ca60d34329840f204e0f121d7c08501021cec7b686e50d2e011c1c0807f107a1fec65a8f83103a11a43d4437f810a020439d8f6d0dca011c1c0885b06fe107c1d0c83d08d2207465a87fa86ff0214040873b1eda0d9c425836990b6011c1d9876906fd0d9e0238381081e194c1a683c50a423c9c03a434d875e201a14cc08501021cec7b682930dca0a6428887fb107a32d41b4429983e201f43b180b907650a4e0c1836d042a0a4c14c834c85271b14023807f01061fa414982d90f91060e362804700fe060c1b387e9101e1f221b3c1830d8a011c03f8083069a14bc40787c0869b1f943ec808501021cec7b687ed0dca1a5c03f8cb51f061f841d08798853301fc1a6804683071b140bcc04700fe020c14c416d8ef21bfc362804700fe020c1b3816d030605e41b6829983261fc20bcc08501021cec7b686e50da61b1434b804700fe085414c87ed0fb2416c65a8f8306121f743f081790f31060e04280810e7605b47b684170dca0e3c10a8182871f011c1c0885b06da107c425846907a1060e405885b0ac21b4c18185e1030505b620b86e50da61b1403e884506da085414c87e90ffe416c65a881302da207a14cc07f01060a621b3c72107aa2122023c85b008e1874405885b0c1e20641b3838f10650d9e0408083196a1ba436882150baa0db41b3885887db32d43ff43d5810a01fc2ce842c878b1b9434b808100fe32d41e243d1900e32d441343b38e761b940408085074e0f4465a83b287a31cec372881f196a0e9a1d9cf6d10450e9e04080850765011e41983a710b6002442c880b07a21dbc1ea86d300fa1d8c1b68047042a42240ed43d58dca32d4369851b10190f463b786d30fea202c3ea8e7710310f167c187a287731dbc301900287671ffc7b68802874f0e9c41943af87861fda1d3c80b0ede1b9465a838f872620ba1b4c81d021e21021b3c6050f250d3604186c503250d0600f850d0f021fe2197c18b02290b6e10e87c885af169c13e888c85ab363c88483670eb9083e16a820f120e2672107c9bb0b3a0b4c4838a0f12861594107838f17f60b4458c87d085ab165c1bf8698814b137c2d2918f0886029415742d38a220b4c14180b485a715842cf91228593166c49042bd8066169c287827b054d0916679824500690abe04684b2854f16343598590854b0c0c4c1429f82c2158a14bc6271b7a1b6c179830911ca0874497428b93220cc2143ca550c7909d64688f30848f08043614245840a080c4af8dd284531c7c1a740ab815602b40338ece844f141c29e8dad0b15088e62b853118f1086e72689c2842f13f4111421386c21772107c60308f242c42ea8a2283fb0b7c21441e389fa220c110855f0f61077e10e87d2821f1f2c0874097a2f6025a01dc3610075076626f840c83a30a2c1644141838a05020e5c35b039507262b283c4832b17cc0ca41b985f619da0d6c361126900162db8004834f184c24a419986be084a0cac5ed065d064e2cd82968317141c2c041838b3205520b6c2f7008e076a0aac603117d0516304843b043a34fa09cc9ab141d04be3dd879c80831cc439d8040825b0d641a641298b2e256a090cc730c6e1292087c04706d9042e28080bf1ce21c8a081cc3b07ea30c207fc6d3110503b651f80e995960fac56240e18726002206cc8210f4903161b98cf4818321ec59d40bb8c1640ba05ac56b122246744a640978e3e176a039c4ed19f901c63cb911080df0fcc576406589a2365a02dc167210607647b78f6d09c613941c3838906d20a447a140578e7a1b9c1a040478a020454115822d22d2104c01a4041891a184201fc4df06c202a40d385168077028c15b40398c1204d2008c59b0c12087445481391b35000e01c80030022449400740398ad6000e21e800f002208c4174861f0ef21bfc01c878f055e0e2400185771a822a8c19b815902a205841858c2118c62ce43b986831b8e1af432f8d8100de166c2d089211ffa085c13a8d2e800710f400882e9000615fc6a040038a5210f400780110c3e1de437f80390f1e0e243ba865105d20cdc185857f154605640a881611842318c59c877301c21a0c3448dc70cce37ec32f8247227e34446c088c700822f3401d85d11a9e16bc2188002807705541f7854f1a9900e621e82310fcd00462b0800f84621b5449187e6801b019c4d24007801e347468a803f163e003400380111b8e197c8a98038801f12ac006c03b1966052c0068c1918aa003c68c8d17089e345401f8b1f0f8a)) (q (ReplayFast.packedGroup 6 0x29f202ec0230c16017404989170ad215fc06f40938c1608c44918a2b122a18044878985129604d44d0405d8c16010e00486ad134602d45fd898680473c9c761860b056a15fc3458acf22ce28fa007c5ed0bd6008c2ab400b8c1615dc305855b001e2ae41cf8a7107222af40d88099145217b431880df0506024c06985b9113a0f6456a8ffd00160ec45478a5114fa0174298804301b62b2c1db85b1059e034c33a820b082e1bcc20a84c109de1e0c5694093801e026406f828315720e7c5388391157a06c41cc86330bda17c431a86310e96111444e8f7711ae3ff400583b1151e29441a68a7d00ba0b2c02180db030e077453286670322024a06fc60b13b9003e305855b1b9e396c04c800f0bda17c431891290f163dfc1bd8330813305248a8807d0eea19443b785ed0c6222741d9800b14a23ff45478a2d05a2165c7c485d3142602640a489888133037c22682cd062614544e280990cca1c642da43b38292182c51241498c16156c2f68631113a05242c38ad51ffa2a3c2988fa915950ec63058970829318342f6863105a215b41ec8acd0b1611142d7814908d62b3c0688acb076a0ec430c870d0eea1c6c32884010836173a1d8cacb2232053c64a43998bda18c41cc43af959e28fc8b382b4875705ec02f43a7813a028c3ce82f70f763e5c36581770a950e964b3898286e30cfc5fd42b593de1e844f7837100fa1dbc30182b50fbd0dc649c896b13de01f43b786d3067e1f2c1818371135d0e862cc89ad06d90b5e16b85070d950e564c18139115d0a2603e876f0da60a24726892c8117022c0468f20871f0bf425041299306270c09488528707085410d433b8b2e0cea1bfc5971051055603e876f0da615841b6821505be05521bbc16100250dc6177836b8ec605b21b4cae9124e15e21b3c11f2171088e1118c80802b1fbc00a848f17850d561aa8fc921950cee301833a854f39bc153434d834a2c1c0d443499d4a13da15cc41f042a1b4c30187570b2639342b342a98f7a214415482b88677394c03e4325874a10bc41542df923e393449542db930625d483d896a8437086c4c1423d92aa08f446c401786b214cc00b81f512760ddc1a7405b80fa1de437f87770e9e1dbc39d87310da61a5c12b805f21aa0b244c1896512ba21e4404805b0a690b26726851284f309e427f82f7173a182c12786f685330ee403e42938c0643ea0e6c0eb08960732148c35b0b75077e2cd81de851b36f42f383948513165c16440dd81ba43da13cc22b04f109ce2cd893e84af01f43b7860304a71d5c310805e849f08b41b6424d86da000a125ca1f05a62522124c231083d05560aa85d50bc238ea121c60b0d99011e02386f4847f011c1214219808e38fa108c0471c05082e023867a83ff011c75f41dd808e19ca0edc0470ea107360238678833f011c1244193808e1b220c1c371138505e6740833b126d03761c98543032615fc1748179033e03740c1419f86da15fa06ec53f0a86093430a83390ab20c2c7358045045e1dac25187e300a224c40ed80dd02763d8c67681cd0efe03f447781631a6a0c943328d550dd6313a06ec0dd0a8614fc3f18615033e3d8a0edca370b7a36020e6c291039a28dc6c041cd852203740cf8aad1b01067e16182f706720c2c22b83eb033e0c941a48c650bea059a0cfc04712520c2c1968d530296151c477419393de0e4c36a82e90afe150c1b68183808a22620bcc9ef12d60ad447b8939043a166c4994167993e32741f58b00820f357c4318d6481ff1b841f1918481ef1e3439c816712b23dd2062c25304ae082c43740959d0e12e2042c0f9090638a4293405f93c6242450e85750c3e1dbc3bc86d30dfe021450c805f133e25fc11090171c9a0c4c08e89bf128a0bdc070827d1f2e1e744eb8ce906ca1a345738fdf195227e40ea8da30309017e0428a19121228742ba861f00be1dba042c909143a15d430f876f0da602141b6821520b625fa042c36d121228742ba861f0ede1b4c4bf82151c9a26fc0428a1b133e0e4c4eb82df121228742ba861f0eea1ae41368239133e1dbc3698e4d137e0bdc306864e810b267c2948095010a0db204ac9d712fe242416f8a1d0aea187c3bc86ff0eea1ae43b786d31e2e393c0d8833f04da39340ff82cb06de0eac1254085842a242450e85750c3e1dbc369897f1c9a0e4c4df40798a023ea448088b480bf03fc4bf40158fde09cc1448cf88027004c03c80f91ad603d466380f71a82035c5898bd7029e055c6368c29035e00546b6805f010a3d4c1c083830616340c6ab405f9a822f5c141828d0fe639bc6804015835e13cc229401396262f5c03d8e290096340461480131ada017c33486a3029e05742e48cc70422036c1b58d3503ba39e46a04013818a2c4c03d801b0096041c04a8ab9002a35ac0ae90e30026067c26f8d091706073431c8ded099e1102083cc2902ba084204ac095018b12ac6b2409580f6357c01b801b16262f5c1d8815d198e036c04a8ca5039a061411f84c11ad2113c210855d07fd02560238b1317ae01ec00e8d5f009630a400a8d6b02ba331c06d83b11c52340401b8107029e438c63684171ea2025418586650c82093c003405f8d0a053c88d8c6c802b011c6af83b100be01ec0258c291c52340401b8b1317ae109c6a183e70cd223dc38383cf029e1aec10c81050029) (ReplayFast.packedGroup 6 0x34626d805e819f25ec82d899c817f14d43f540998c36183c4ce83c71331010e1078018808315bc2cd82dd1895006602182b500820064440895320ae266a020c9d9130e000c2d383610082466c8ca876f0ef21b4c37286ff102a0e1410a82d1056609c419e89c6808346543b78a110e6211a402f8e690082280a021c043017e02640048692817f026400482b5134624446ca876f0da602fc0f78a111b461ecc020811d00be1b8c0bd89c6817f0ad44888a1f1b2a1ddc3a7876f0e621b4c2ba860f02fa280c10a84750bca40540ea89c7023a359c5088e6900bd02660048986801f168c0e8800e81270e9c0e74081843a0b6430488e880f711dc15a40778b2e095a03ac511000501761ac824480b3251c1b8404b8b36095a023c3351a8d00f635a82ae8057143c017827f05fa0e3c05f903a80331ab400c830b058a12244304019861612244c3400fa25a452a005c00b029e003a005c0190056003c305804722be4194025855b0056002c01e404b81f236da023c4ab0033003c00c80f91dae003c589807b00960584318800b0c6a0aec00786330c1618a453b8287149a057453381a910bd0066305857f0056003c2f685eb01a2011c1f080190aa9011e015800b0c16156c01ecad51542170c567402b801e058400786330c1618c415a802b157200f45588047155614f45538fa9095610e40ae8ab5079213cc533404795620ad41f38aa6807b03e41bc402b856a00ac55583e9154d00ae15a800f0c6618d4314863108d62a9c1f98ab102ae05740a780f9050e299c52e84810f2a105c34186671a662c4c526400f808e0164005860b00ba14a40078075007a28d45488a8322c640c4709865900ee27b4015403d80ea003c02e8529008e0164005860b0c6a18c401e82310f7207dc040916301262a348ab8e130cb201dc4f6857f159d024e15a860b0afe20ea040c00f0c62002c31a860b007a08c43dc81f700ea0174294804700b228f451985cb0b86033c8ab4075808e182c03a80811466024c06d40818c1609ac12f809880eb002c30580471506024c015c57f1541003e02c800b0c16003c1188e71050600ac54f8a351496020454d402b8056003c3058231050639c4023805900ea097c5468a491516020621383f5203101d602c800f1ce200ac1018f4b006e182c118828300ba011c51e8a33145e28e404980808057003c738805904063d2c01b860b04620a0c02e8047005601d451e8a2f1472172c040c5c31e62109c51f8a41092214f451d40758c6218cc221860b00ea099c56040758a52172c2e18075158a2a2c563850b0a7a2afa03ac529028e196432d870b0cce15347988a5114a614f4527402b80162a7c51a8a4b153600ac0a3400f801600f48af800f154100f6023807500ba14a402c8081007a28f451985cb0b864564067ca3f14821adc29e87151476153451c403d808e0164305803d151a172c04cc57f151d00f602e804700ea020401e852900b2182c8ac8e130cb23a244f6857f159e051c56240818a52011c02c8a3114e629ec28585cb0b8629e453e853d150101d603a80811462097c539408184ca096203ac00b146a29d412d8a8280bb016430585770ab60eba023c0590016182c31a86310472011c2bb855b1ffa28fc5508acf00ba01d453e82b304ca248c46588c90b8612f203ac00b0c1618d431882010101017630582830462002c5508a7d050a2a52023c075008e017402c85430a9e2b3c2e18ad480eb017402c80750a7e325415a40758c1617b42f5857f0aa5011e02e852900b2002c31a863115422a7c51a85430a7e039454e8aa507de01d404c82b3225a2a5c18b831d1532296c16781bb008e2a6a04cc00b00b201745508543153a2a7c03a8a750c1602d203ac00b0c16462c1238231153600dc525828304e90176005805d146a016454f83f90569017602c805d0b82172c568854f15920fc415a405d80b2172c51e4059801e0ad402e800b0c66182c318809901be01642bf8aa114fa0994071803d00ea2b14133826901d243fc067852908ba002c55086590cb6384c33391591ae22a3c528854f01e6456c56a80d5159a0b0c0d58f6881d311740058aa109560f947d484b115a600cc56685c904a2114411f8a8e81bf182c06dc57f147d02660a580fd1db2121c22e80d08127002c1318261146902063dc823080bb0ad48af80810126457c005860b0c6a18c422e800f147e2a8402c80e3046223fc14183e50a5212ac2588ad314c206f402e854f151e097c04c8451159a456c2c382b681330afc0cf819306160e0419b405d837a002c55080e300b218cc2f685eb0c6a18a43188ad50aaa0b0c22c805d03fe1e6c6e3866c8127182c007809880eb01a403a80e8810303b403ac075047628ea03ac3e907e228e202ec0532315002e8af800a80470e7c1cb8f9a8017002c01183350c160ac2007c60b0d15002e011860b0126002435689871346222401185e900ba002c04980090c161ab44d18911100a1dc43b786d30dca02043a589871422443445b85ed02fa145c896914f001e119c03a40818c16261c508910d116e18cc314860103d205d404090f5138e2fec3718647042a047401f86aa8127182c48b8a270ad2024c04cc57f1571024e3058a270b2e262c48b82210ad22854011805d05ca17c41c8809323ea176c4e482a107960ad2049c60b0afe)))) (q (q (q (ReplayFast.packedGroup 6 0x834129402180fa1dd4328856111c61dbc18988da802b00542b0857f06ed005623f82b5002a01f43b786d3027e185c2b0830b0046107c10a80030afe23fc14180210556129c0a4805104660e94726818305ee06ac28385a704fa25ba011c47f056a005409f86170ac20c2c001857f00ce223c45182ab02b2129c0378131020a1a0c33f802513020154011802f00620bec08d81b90e8e05c407f81f71df9009600182830afe063423f82b500fa1dbc39885610616052401b85710146048c26e823300be42cc43a402388fe0ad409f85610afe228c185888f02b201bc0988dc70cbe0aac25384ab0006185c4c0805500463ea401283e5176e3a640a785a1075203a2012c3df0776169c1ec40238a12059c0d340218412107a00ac023007e185c010815f002a0bdc1c9813b03ea03d407e82b5111e0844251401582ba00940f581f302be008c01f813f0ac200840ea802d002a13841a48983027222ca00ac01520c215240d582b50ac215fc0834015872e0c8481e83e306ea1bb43848851002a339c3df402d856a054c0f581f3004600fc09f85610042075485190d31e3a100c01984e11f3e0c8c1f18c2901aa00b40ce80d8806701f43b785610692283c1bf8394804b057c011803f00fa1de437f876f0da604fc30b8561061600840ea8533046e432419690d31e3a0d8c20182f902ba054c01281411f3e1bb427086fd00ee0d241c18326804b0754255854f025600946368c29168a355c6b78d6d194a042422c82cf04320f740718388804700fc0108073004614cc01980b301de03ec35740338066094401190c9007e057c86940338042008c039803f003a00bc01982f90156081c10081750662017486440ab807e0be401080230a6602f40398067083e16b414581c50de223ca011c073007e04fc010833503e603ac00e82f91bd2008c7fe8745015605ba075c03f066a01cc03e87770e9e1dbc369802103aa03ac6a382ef037e085402682a509f20ad42bd87cc837f0cd4033841f0b5a029c12884bf057503ae01f833501d60bec6a340eb83e600fc19a80bd00e6019c09f8561004200d40ca8235083e16b412890d306ea0e6c1cb82b50af60f7c20383250b1502f6039806700420aa2039c03f004201cc05e84e10686017c13b807d0ede1cc41698873124a250c08f8bec817b01f43bb874f03aa13dc12540778ac20d244c18139072a0b4c43640738042092201fc0210912261c01084890d250086021803f017a0084507807d0ede1cc4039805f056a42cc03b402183de02f40108732817b260c4e18a0f00fa1dbc37286d30ac201dc169864b129201fc4ff4077943e00fe0ea81ef039a01f43bc86ff0eee1d3c3b787310dca1b4c3b885610616180c27c8349089601dc4c3885713b23e9c1c48387023a03ac16081bf041607fc37986ef09d60dbc87d85351c9a109410a828f140600fc4a6407783da15840ea834909c201dc24990df09ba3e7c05e84d4839b274c5078261142215841a4807d0eee1d3c27c87790dfe1dbc185838707120b040df897b108e0734358836f0c461e1c3e389f684c32844169894282f711ac7ce4149829208d20bbc17704fa0cbc08a858f0076141c894412182f6137413e84691d6a0484156871e84b70d64730410385860b34136406f820645f40378af08207040c579407f9c9a1b8c10a807e8017002c1aa425980160efa109c00b0425091e00585d6848b002c2ee41a78016069a11fc00b131908ee0058686844f002c45d4211801614da107c00b095107de00588b883bb002c36041d180160e2a0dec00b0c5506ee00586f6836b002c5c141b180160e320d7c00b1ffd06ae00591988353002c64541a1801644ca0cfc00b1b49064e00585be8323002c86d4187801642aa0bac00b152505b6005872e82cf002c295415780160e720a7c00b1bd5052e0058fc48293002c6dd4147801618f209ac00b0bfd03e64c582f3139103b600585f90bb1039e2d38b9d0f3a09f409790c311c103964cb88d48167019c5ce87bb08bd011617b816c8027037c05983110166053c059801301be02cc71480d71626187c3ba87170eee1d3c034876f0da601140038db5042a010c15a80ed01ce03e41f384491982319469c8105035e039207ccd3b1986319c5e882bf020a06bc108847108a5039e005851d042a03e2034c069056a0fec1e9814f02ae039c76b88fc81cf01140038db51dae331469e8c6901ce0afc08281af04222c4c22a8bd509ea114a072c2bf042102ce06f8215016603943b786d3019d02ce00580df042a010c280861f0ede1b4c05980f9a1124662059c2b5094603e402180b30a0204d448981b51f2904d602180df042a187c3b780ed023a1b4c28082b5028e04d203cc22700f103e6005804301be085428080f9205a466207cc2b508fe128a059c0f901be0854021861f0ede03b405982b50a3e223c083850309fe3caa059c04301be147430f87770e9e1dbc36989ab056a02cc41b81478016047410a81d502c6422425440b38016047402180df0a3a085430f876f0da639341c082b513860d5c0a38163026a12c425480b309461a8423f868f0cce105c76a8d3302ce24c41a5834700a2456c3a6414781be08540f78ae910fd04d60b184b111dd03e62d1804281db101478840e996ba353c0d08d2881cb270430c40df86da010a06dc87d10f1) (ReplayFast.packedGroup 6 0x4283800706da002c116800d02ea0bdc007c07d0ede1b4c1b6821505be0554151400d800e0db4005804d045a000448c847f056a128c19a82e902f2224a005c00706da168c00085070016003401782a680170db410a87cb056a01f43bb874f0ede1b4c3eb82790456274410d80ed07c2378c7cf400780021f5c2838007049e002c29e814d0fae1f2c01a82af0781002e01e8cec800f000400285a30c2a001c06e88b110ee37a4869813f0bfa2d7c0d0903d0a7a3d8a003c0070b4600043eb8615066a002c2fe82f705f20eb4052836d042a016a005c001066a002c000833506da0854283817500be01f43ba86b90ac200948428257001e004c198400f80fa1de437f876f0e620d940bc890d070a0f745f6400b80020db417480070b460ad443b8fe306623d8c872853d02f238a4449400786da00043eb800505ce121c07980070a0e002c29e8f631fc60bdc0d5400b80021f5c00282e7090e03cc0038215001611bc03e87750d7215840128335001e004e11c817904d9003e00085071fa616bc03e87750ca2158419a81790ba100366f8836c801700043eb85a3000a0b9c24380f3000e021430a802501ba21dc4588ce71b563f8c7b18de9027e14f42fe8f9c800f1f2c283800d01122742000c7cb004a003c06f82b50aea187c3ba87770e2e1d3c0008337000e004c4c1847b09f214b40ea8133006601a40058f2708fe121c85f80c112ca24943b1815a8017128c83c853d03f2018c7b140018b46412401282b50aea187c3bb874f0ede1cc4369877101be08543e58001001600dc05c876300be020c23d90d509f20b245f6887912ba255c0c782f500ad00de00585a301be0004116822b05060e0401282b50aea187c3bb874f0eea1c5c3b786d3042a003c283847f006e0f4c2a0853d00f208fc1218f63032e1ed4738829d0106045c23d83fb09ea13e403581d5036601843228bbd04be2f2a01bc47f001e168c06f803300160004116822b004a0ad42ba861f0eee1d3c3b786d3042a141c309823f048617f401b84a3038e25dc27082db1c9a0cac0878b5f0c8500de58983111b6a38a43578df502c20e8a019c5070b6e33b42318fd2801700041ae85a301be08b4115802703de00cc738829d0016034c66e8e3d04ba01b4316834c8017000406f80331ce207bc1ae80370c26000406f80331ce207bc013822d0456141c11f830103ce002a01bc22d04561f2c26e825d024a06944e88865068100ce0f880270b461f2c7b18f0d11f631cc29d825907b61052000c5a301be009415a85750c3e1dbc39d8033000a042c02f800103de049c26f8e6f045e04dc7b18f0d040a14f41fe81af0916131426384e102ca44dc36f915b027a074c0e884a2800300cc00287cb000207ac0f980d48003037c10a82b50066042c02f804107ae001420b8f67004a15d430f876f0e761b4c007803f1ce239bc02680370a7a33b41fe805502ca1ff449e8ad904be0fd403082e7180e063c00040559eda033a01bc2b5114e06140638036808300942ba861f0ede1b4c06d8884807f168c06f83d70066042c02f8621000a105c7b38025056a15d430f876f0e62085400785291ec63c3429e80bf006e031c6e68185007e010414f88a6808336042cd8872807f035c15a8025016e19340788433094615cc3c8889303a2054412f88a1112222b40e04037856a00942438e2905d6128c0e3857306fa224c0a8825f112209044be88948067037c6f88f67004a0ad42ba861f0ede085400787cb0a0e00dc01f8f6311f614f429d805500b200cc020871f036e1f6a02ccf6709ba0d7c2b889d5040a0772020cf0d08fe0ad430f876f042a168c3e580b100660d5c0d485fd0326128c08089770992055a019c033008101560f581f30fb500fe01b87cb007e07ac0f9879719da104406a404186d20a8a01fc0df1cde0134101875b1ce200dc23f8f67056a08543e580250f8601041f1849301760c041a58345007e0b4408080d509de273201fc5750c3e1dd435c826f007e24f41fa806080830ad424980bb05020d2c453803f86d221e201bc0df042a0ad401980250aea017c310809880670da448f402f8a3a310c6f8816c8053002413b402592160ad4012802f119e01044768393005100960178025004e21a446d402f801224441b682150ac2236c30f876f0da639344734029804a236c02c88de804b002448840218296091a004c565044a00bc0048025139e165c112802f091200842d38c8d06c2009414189990c1e18643b7876d0ef21d4c37286dd0dfe00cc4d982d500524522019c9990c1e04840f0805e805f00dc019802f0ac200940708497136500de0128511002900ce311833a805f00bc01289f6805f00bc01982f700422e742cb807d0ede1cec3a985610b4e03847cb8093024205940bb821500be0ff42f185188067165c03e876f0c0626d2017c0250e1d00b60168723014e08d2012c02500fa1dbc89382150442039401085ad04fa038412d402580fa1dc401080250b2e0a4c02f80670c7e06f2016c27b03f50096070807d0ede0f0c4ae40218b2e01d42b0807d0ede1d4c010851909f6144419987750ca2009402f820d1baa16bc23781c8804b165c14c40218a2201d40048597004201f43b78603072620c448d402389a6017a010c0210b5e01d42b0807d0ede167c3a985110c060ccc2b5851909f6)) (q (ReplayFast.packedGroup 6 0x188400480890106147c2ac87851b4219441fe8ced0b5e198400483fd1e1a09c40378621007a181c1c980830f0a1b1c044804f80ae0a5400e400980be0d6c0f78009075602f4030838f226e013c4434009804e01e40458069072644b43108507011200042cf860509be16947908009007a0ff40b28da08117009c03c850704621df403484df0b4a049c04580090e8e089c1a5858280d301a43458092813b004c0f1805480f3009c1c9825500ea02d411880010112156c2bb8a7f19de085c03c40958a46302a049c57f08fe02d41188d068113009c0074083804e09ca040c35b00de0bdc310859b01020152037c3ab01050026013835b071e323403780c903de013c40b81cb0e8e152c004406fa0b2009c1ad838f010632340c6806f034a013c044915b0126031c04f85230a1a0edc04a834f06a607442c38339044e083c03a80c500d2088c0b58ca0812b0d6c0138c8d00de0694027808922b6024c041809f0a460edc1de80c701d6068c2fb829a81270d6c1c780af01660bfc052408986b6009c041808901d60dcc3a4809481130d6c646806f0346013c1c780890222302c1a2835b009e32340e5823b0a96023630983d881130d6c646806f034a068c027808901e20e3c1a783a30bf60bfc0a1809307b1022664680d50e3e2732041c0bd0106023406180cb019a1d9c072408386b602f40a3808301be0394071846d12a1020e05e806106b60e3c041804f039600d2041c63f00df07a44ef40618182036c071405f804e000a01dc27d06a1009e01380bd007600fe31f82128077009c05e803f094a02ec069805e804f188401f802700020224021859d00760d6c2d3827d1f2e0d44177836501720214005804b042a414c0e1403f811200ec0138173075609f428385a700e21b2c2c8809d0a4623fc0e7403b804e000404480430b3a01d427e803f00c201ec2ad803b0ec21d4c0378ca6807709f404185a70b9a10a42d782d100761b5a044c27d0b4e02a426f81b5102218fc0d8808881a7034c06b876681d3156472e40e5875602f40724097a26a03a40638ce9012e000a07ac28d0bbe1cda079c59b001d03be077800a812338e404840ef823e00a2076c0010442002a075c4c109e103a6260818880bf135402f40e589ae017a071c4d900bd0386207805e81bf104402f40dd82fe017a06dc41300bd0366266805e81af13b402f40d389de017a067c18100bd030624c805e817f126c02f40bd89ba017a05dc49300bd02e67ed82d681670d5c11440b18c0a1542055c7cb06d501c67ed80708147169c64640998b520762041c35b0105024e28481a6811345bc10f40738f961d8a02ec0730b32165c02e81f1000100ce17982f10065021632a800a81070bfc2c4402f92f20d9417b83530c4e369c0b2869d005e0f740cd407f8016010c3d5802900de00f42ce89b880030004513407d800203e203cc001047901de000829680eb0004514407380022302037c001079901b6000853880d70004455406980022292033c001058d018e000885480c3000442e405d800225ca02dc00110cd0166000887080af00044b140558002245a026c0011281012e00089da8087000450340418002272201fc001144100f60008a14806f000449740338002264a017c001112d00b600088e48053000445e40258002233200ec00111d5006600088dc802b000448140138002269a007c001129d002e000898a80130f7c20383c0800f16a4875400585ee04d2000c00500260002002c001000a003c0f8836d042a002c0c680250ac201f43b787750da6194410d80091c9a26cc41680068013003c000807d0ede1b4c005800503e20db410a821b0eee1d3c3ba86510d721cc439085610456093c1418025101225d421f8429195e46042d7911502060b8427081b319da09740ed83fd00be19942158d3517d90006005800911a6001400780010c0601f43b78019002a1aac3ab401586c2137c054849d002a32a411a8053005a436200cc07d0ede1b4c00c86e50da6003c00580050012271c03f89868033002c004817d042a271c7268986802b169c28786b504f63ec2009c07d0ede1b4c1b6800b042a4352007c00b0012003c469807d0ede180c3ab80b50511003e000800b0a02168c007801d11f1003e000836d001e140473788c2801f003c005c00506b600040058043072645d400985a708d209f404983a719521abc44e91291d323c9c0c585c71135004e00580430726000a005c0010845001e0fe8758800b00042be81330051000600080090032001c177807d0ede1b4c00080250026002c00280070002002413b82f9033e18fc09382351a5a0b9c29040138012253484389868017001c17b807d0ede1b4c2b08001001204a446982b9031a002c1c0817d042a004c72689b1104a1d62009c009130d003609a86cb022a42f41ac811504fa06a2003c007001a019c0028507011605d402f819100fa1dbc39880010012004c063812f0052137c05490d9023a2fb45084013800e003400285a50a0e022c0ba819100020354009827d1bda00a426f81ad1bcd004e283808b000a035400080091f8618fc0cf8276801b141c0ba80010012012c4a64007800e141c0ba81870c2a04d400080091fb60af40dd82770a0e169c36789cb0322028c005817d1fca014c0f781988017000400a400780020ccc00140018266) (ReplayFast.packedGroup 5 0x341b9835901ba00ea006c00d0bf6001453786cb0e950036005800506b20e4c13e80ab1dce00041728597013a01c403a4005804e004c17b8f97002e073c002810d00a600aa002c0170d5e09f41ac8013039e08543ce82f71f2e41142d380450002009c006831b1d32302c03280050a0e32a404b80e100fd003600b86af1d86002c0068e5702c5003600b81cf042a1abc00982f71f2e0d6413e90450f3a169c0228001004e044c19491351e4e015c355800d0a0e15dc2ad8abb0619005e00982f71f2e09f41ac90450f3a169c64680450002009c047801f0016008400d8049014e026c89a86ab0f76039c4db87cf01be17e4168858f0046118401c8017005e079455b8aa914d22acc25b8aae8043009c009801f05ee3e5c13e85a7191a00ac08c81130042065444e402b85ee3e5c13e8359208a169c646854b065e22740328020803f004c17b8f9704fa169c6468027003e006c01880cf005602b406480948057169c6468013003e0bdc7cb81190f3a0c6413e80a10f76039c205817b0b1d007e13e802706b2007c01585831239007e17b827d0f3a0c6c2d3800d0a96014412d401380ba007c85f802704fa169c6468359002629bc3e780510b061c4c096401380ba009c02280011c6e002c0438029007a004c0eb804280bb007c85f805c803f009c13e8359063e1bec1a882ff003e0174063913501b218fc122405d85da1aba00fc27d0df60bf417f87b7063e119c1ac83510b4e323402e805f01ba007c05382ae803f02b400f852280bf1edc18f846700e216e202ec27d0df60bfc1ac8351063e031c04d913501b61c4a022c073008a00f42d5802700ba00a405582ef0bee17ec121800b066e206a02ec59900e6010a012c0090049015e06880e10871009602b800f004a002c001806d00aa013c0a240578726009602b800b0c1200942cd86471bb2013c3cf8012804b009402b804f0016051400740578c4a013c005800f007a015410e80f4809f03bc01e40098012168c0084039803a283c35f806b05c5007605e86370022137c02080430016007400080b11bb22b6c02a401d89be010c2cc803d017a18dc008807d0c0e012c26f80430c42021410a8055192e01ec074401180aa02240088013004e03cc03786210072002a008c0890b3600f4303806f0c420bdc1ad8011069e0d94044802720b20d4c138801d02f2369a00ec6210b361e14363804e8023007417b818700210076280800880230024013839302f201bc310808900ba015c00e8947002101760138c8d0012017c1c9817902ca01bc01e808900d2020402e40698c0e18846d08da707fa0d9404c829080bf0594037803d0c0e))) (q (q (ReplayFast.packedGroup 3 0x188c00081688007012c004800b0c1200040018007000a019c31386db0591001e1268231000600f400580090002168c014800f0d360b743108013000e010a001c011067e000a008c0090052002c000800500ce00f408f828c8013004400780090082002c0ef80548023007401f400781c214042c880d10a4a015c2208fe3002202da000c599008603cc2cb80010a02018c2ca8e970a0a007c06880e119da164400d8007006a02fc08b8023026a11b4046401f8b2e00040798073008200f42cb800101e6002c0f8848d005203dc1b340079002001a00dc06101c602fc01a401780b2077c02d40138bc20244181400d800a) (ReplayFast.packedGroup 2 0x1cd424f40118506001400386090002004418a806700ed00461418024800b0014008804d03be0052002c011000e001400b40118672001c02a804f0011001e00380270082015400380010fa603b40f883a1008500260008067000626a46de821501da0bbc019830f0a0a011a003c025001e01540ef8040800b)) (q (ReplayFast.packedGroup 1 0x6003804f0c12000400686270db6000c0128393060a0c24852801905de02ac076400d8022003c01e85e10bbe188400380a3009e003410a83070db2) (ReplayFast.packedGroup 0 0x1600440028001006e001c18a80090059))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26158 : (runProg 6 (evenMask 217) (s26158,get4 s26158 0) p26158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h76 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26158 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4276 u90 90) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5741 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u53 53),Z7063,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2965⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4960,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u87 87),Z6398,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7286,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3422⟩,⟨⟨Z386,(R (R Z5151 u84 84) u106 106),Z386,Z386⟩,⟨(R Z1282 u90 90),(R Z6769 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7529 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩,⟨⟨Z644,(R (R Z5397 u90 90) u112 112),Z644,Z644⟩,⟨Z1606,Z6901,Z1606,Z1606⟩,⟨(R u117 Z2746 117),(R Z7803 u98 98),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4384 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z879,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),Z879,Z879⟩,⟨Z1931,Z7126,Z1931,Z1931⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z289,Z5006,Z289,Z289⟩,⟨Z1105,Z6526,Z1105,Z1105⟩,⟨(R Z2161 u46 46),(R Z7357 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3470⟩,⟨⟨(R Z461 u12 12),(R Z5202 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1378,(R Z6810 u98 98),Z1378,Z1378⟩,⟨Z2608,(R Z7596 u28 28),Z2608,Z2608⟩,Z3672⟩,⟨⟨Z700,(R Z5497 u124 124),Z700,Z700⟩,⟨Z1650,Z6935,Z1650,Z1650⟩,(R u62 Z2792 62),Z4066⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z6026,Z930,Z930⟩,⟨(R Z1975 u98 98),Z7172,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3317⟩,⟨⟨(R u7 Z317 7),(R Z5060 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z6610 u98 98),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,(R (R Z7445 u28 28) u98 98),Z2295,Z2295⟩,Z3522⟩,⟨⟨(R u107 Z538 107),(R (R Z5275 u106 106) u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1472 u30 30),(R Z6843 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2647,(R Z7695 u28 28),Z2647,Z2647⟩,Z3752⟩,⟨⟨(R u71 Z733 71),(R (R Z5570 u112 112) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1706 u98 98),Z6980,(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R u56 Z2885 56),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z6226,Z977,Z977⟩,⟨(R u71 Z2013 71),Z7243,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3357⟩,⟨⟨(R u7 Z339 7),(R Z5102 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1201 56),(R Z6723 u98 98),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2401,Z7481,Z2401,Z2401⟩,Z3579⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5346 u90 90),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1546 126),Z6884,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u56 Z2671 56),(R (R Z7747 u28 28) u98 98),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3827⟩,⟨⟨(R Z781 u12 12),(R (R (R (R Z5671 u63 63) u100 100) u106 106) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u107 Z1805 107),Z7017,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2944 57),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R Z7072 u28 28),Z1899,Z1899⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4968,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z6411 u28 28),Z1082,Z1082⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7296,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3428⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6783 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2547 121),Z7567,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩,⟨⟨Z650,(R (R (R Z5411 u63 63) u90 90) u127 127),Z650,Z650⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6916,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2764 117),Z7825,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R (R Z5868 u63 63) u124 124) u127 127),Z887,Z887⟩,⟨(R Z1945 u46 46),(R Z7135 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u126 Z3200 126)⟩,⟨⟨Z293,(R (R (R Z5020 u63 63) u106 106) u127 127),Z293,Z293⟩,⟨Z1115,(R (R Z6539 u28 28) u98 98),Z1115,Z1115⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7372 u98 98),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3489⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5221 u63 63) u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1386,Z6818,Z1386,Z1386⟩,⟨Z2613,Z7625,Z2613,Z2613⟩,Z3691⟩,⟨⟨Z704,(R Z5511 u106 106),Z704,Z704⟩,⟨Z1656,Z6939,Z1656,Z1656⟩,(R u126 Z2815 126),Z4079⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,Z6050,Z942,Z942⟩,⟨(R u7 Z1984 7),Z7191,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3322⟩,⟨⟨(R u71 Z322 71),(R Z5067 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z6634,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2323,(R Z7453 u98 98),Z2323,Z2323⟩,Z3545⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1487,Z6849,Z1487,Z1487⟩,⟨Z2655,Z7712,Z2655,Z2655⟩,Z3757⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z6985,Z1724,Z1724⟩,(R u56 Z2894 56),(R (R Z4151 u84 84) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4920 u63 63) u84 84) u127 127),Z141,Z141⟩,⟨Z986,(R Z6311 u28 28),Z986,Z986⟩,⟨(R u71 Z2021 71),(R Z7252 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3375⟩,⟨⟨(R u7 Z343 7),(R Z5121 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6733,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2425 u63 63),Z7490,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3596⟩,⟨⟨Z615,(R (R (R Z5356 u90 90) u100 100) u112 112),Z615,Z615⟩,⟨Z1555,Z6888,Z1555,Z1555⟩,⟨(R u56 Z2679 56),(R Z7757 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3835⟩,⟨⟨Z787,(R (R Z5696 u100 100) u124 124),Z787,Z787⟩,⟨Z1821,Z7034,Z1821,Z1821⟩,(R u57 Z2948 57),(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4324 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1911 117),Z7077,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3033 57)⟩,⟨⟨Z267,(R Z4977 u124 124),Z267,Z267⟩,⟨Z1092,Z6450,Z1092,Z1092⟩,⟨(R u57 Z2093 57),Z7300,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3445⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z6793,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2560,Z7586,Z2560,Z2560⟩,Z3647⟩,⟨⟨Z654,Z5425,Z654,Z654⟩,⟨Z1637,Z6921,Z1637,Z1637⟩,(R (R u117 Z2770 117) u125 125),Z3923⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4420 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5974,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R Z7150 u98 98),Z1954,Z1954⟩,(R u126 Z3204 126)⟩,⟨⟨Z298,(R (R Z5040 u112 112) u124 124),Z298,Z298⟩,⟨Z1123,(R Z6550 u28 28),Z1123,Z1123⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7409,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3501⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5234 u63 63) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1392,(R Z6829 u28 28),Z1392,Z1392⟩,⟨Z2632,(R Z7650 u28 28),Z2632,Z2632⟩,Z3708⟩,⟨⟨(R u7 Z713 7),Z5536,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z6947,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u56 Z2831 56),Z4092⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4648 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z6094,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1992 7),(R Z7205 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3335⟩,⟨⟨(R u71 Z329 71),(R (R Z5075 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z6686,Z1182,Z1182⟩,⟨Z2339,(R Z7463 u98 98),Z2339,Z2339⟩,Z3563⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5313 u90 90),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1497 u125 125),(R Z6860 u98 98),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2659,Z7732,Z2659,Z2659⟩,Z3763⟩,⟨⟨(R u71 Z751 71),(R (R Z5615 u106 106) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1736,(R Z6994 u28 28),Z1736,Z1736⟩,(R (R u56 Z2903 56) u64 64),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4935 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1023,Z6342,Z1023,Z1023⟩,⟨Z2035,(R Z7265 u98 98),Z2035,Z2035⟩,Z3382⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z6743,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7501,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3611⟩,⟨⟨Z626,(R Z5367 u90 90),Z626,Z626⟩,⟨Z1580,Z6892,Z1580,Z1580⟩,⟨(R u56 Z2684 56),(R Z7769 u98 98),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3860⟩,⟨⟨Z798,(R (R Z5710 u106 106) u112 112),Z798,Z798⟩,⟨Z1828,Z7051,Z1828,Z1828⟩,(R u121 Z2953 121),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4367 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z868,(R (R Z5827 u63 63) u127 127),Z868,Z868⟩,⟨Z1925,(R Z7097 u28 28),Z1925,Z1925⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨Z271,(R (R Z4990 u63 63) u127 127),Z271,Z271⟩,⟨(R Z1101 u30 30),Z6498,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R Z7322 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3454⟩,⟨⟨(R u65 Z431 65),(R Z5193 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z6804,Z1373,Z1373⟩,⟨Z2582,(R Z7591 u28 28),Z2582,Z2582⟩,Z3661⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5463 u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1641,Z6925,Z1641,Z1641⟩,(R u62 (R u56 Z2786 56) 62),Z4055⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4515 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5998 u98 98),Z917,Z917⟩,⟨(R Z1971 u98 98),Z7158,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z308 7),(R Z5049 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1127,(R Z6562 u28 28),Z1127,Z1127⟩,⟨(R u107 Z2232 107),(R Z7434 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3512⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1447,Z6837,Z1447,Z1447⟩,⟨Z2643,(R (R Z7689 u28 28) u98 98),Z2643,Z2643⟩,Z3733⟩,⟨⟨(R u7 Z720 7),(R (R Z5549 u106 106) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z6957,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,Z6162,Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z7238 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,Z6715,Z1193,Z1193⟩,⟨(R Z2346 u125 125),Z7468,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3569⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5327 u90 90),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u126 Z1535 126),Z6867,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2666,(R (R Z7741 u28 28) u98 98),Z2666,Z2666⟩,Z3782⟩,⟨⟨Z774,(R (R Z5642 u63 63) u127 127),Z774,Z774⟩,⟨(R Z1789 u43 43),(R Z7009 u98 98),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u57 Z2940 57),(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1054,Z6374,Z1054,Z1054⟩,⟨(R u56 Z2044 56),Z7273,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3388⟩,⟨⟨(R u71 Z367 71),(R (R Z5138 u84 84) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z6757,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7512 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3616⟩,⟨⟨Z632,(R (R (R Z5380 u90 90) u106 106) u124 124),Z632,Z632⟩,⟨(R Z1600 u87 87),Z6896,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7798 u98 98),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3864⟩,⟨⟨(R u1 Z814 1),(R (R Z5731 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R Z7058 u28 28),Z1837,Z1837⟩,(R u121 Z2961 121),(R Z4260 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4283 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z5742 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u53 53),Z7069,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4964 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z6406,Z1076,Z1076⟩,⟨(R (R Z2079 u100 100) u120 120),Z7290,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3424⟩,⟨⟨Z387,(R (R (R Z5155 u84 84) u106 106) u124 124),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),Z6772,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),Z7547,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨Z646,(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),Z646,Z646⟩,⟨Z1614,Z6902,Z1614,Z1614⟩,⟨(R u117 Z2755 117),(R Z7809 u98 98),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4391,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z5855 u124 124),Z882,Z882⟩,⟨Z1934,(R (R Z7129 u28 28) u98 98),Z1934,Z1934⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z290,(R Z5010 u124 124),Z290,Z290⟩,⟨Z1107,Z6527,Z1107,Z1107⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7359 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3471⟩,⟨⟨(R Z462 u12 12),(R (R Z5206 u90 90) u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1381,Z6811,Z1381,Z1381⟩,⟨(R Z2610 u98 98),(R Z7605 u98 98),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3677⟩,⟨⟨Z701,(R (R Z5498 u63 63) u127 127),Z701,Z701⟩,⟨Z1653,(R Z6936 u28 28),Z1653,Z1653⟩,(R u126 (R u117 Z2803 117) 126),Z4067⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4559 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,Z6029,Z938,Z938⟩,⟨(R Z1976 u98 98),Z7173,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z3318⟩,⟨⟨(R u71 Z318 71),(R (R Z5061 u84 84) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z6611 u98 98),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2310,(R Z7446 u28 28),Z2310,Z2310⟩,Z3524⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1475,(R Z6845 u28 28),Z1475,Z1475⟩,⟨Z2649,Z7698,Z2649,Z2649⟩,Z3753⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1713,(R Z6982 u28 28),Z1713,Z1713⟩,(R u56 Z2888 56),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4907 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R Z6255 u28 28),Z980,Z980⟩,⟨(R u71 Z2016 71),Z7246,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3359⟩,⟨⟨(R u7 Z340 7),(R (R Z5105 u84 84) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,Z6724,Z1203,Z1203⟩,⟨Z2403,Z7482,Z2403,Z2403⟩,Z3589⟩,⟨⟨(R u76 Z593 76),(R (R Z5350 u90 90) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1547 u90 90),Z6885,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u56 Z2673 56),(R Z7749 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3828⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5686 u63 63) u100 100) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u107 Z1808 107),Z7021,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2945 57),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5768 u106 106) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1900 117),Z7073,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4969 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1083,(R Z6418 u98 98),Z1083,Z1083⟩,⟨Z2083,(R Z7297 u28 28),Z2083,Z2083⟩,Z3430⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R Z6785 u98 98),Z1341,Z1341⟩,⟨(R u121 Z2548 121),(R Z7568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨Z651,(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),Z651,Z651⟩,⟨Z1633,Z6918,Z1633,Z1633⟩,⟨(R (R u117 Z2766 117) u125 125),Z7848,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4416 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5899,Z897,Z897⟩,⟨(R Z1948 u46 46),Z7143,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u126 Z3201 126)⟩,⟨⟨Z294,(R Z5034 u124 124),Z294,Z294⟩,⟨Z1118,(R Z6542 u28 28),Z1118,Z1118⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7378,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3495⟩,⟨⟨Z493,Z5224,Z493,Z493⟩,⟨Z1388,Z6820,Z1388,Z1388⟩,⟨Z2619,(R Z7633 u28 28),Z2619,Z2619⟩,Z3692⟩,⟨⟨Z705,(R Z5519 u124 124),Z705,Z705⟩,⟨Z1657,Z6941,Z1657,Z1657⟩,(R u126 Z2816 126),Z4080⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4627,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z6058,Z943,Z943⟩,⟨(R u7 Z1986 7),Z7195,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326⟩,⟨⟨(R u71 Z324 71),(R Z5068 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z6646,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2325,Z7454,Z2325,Z2325⟩,Z3547⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5301 u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1490,Z6851,Z1490,Z1490⟩,⟨Z2656,Z7713,Z2656,Z2656⟩,Z3759⟩,⟨⟨(R u71 Z745 71),(R Z5598 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z6987,Z1726,Z1726⟩,(R u56 Z2897 56),(R Z4160 u84 84)⟩⟩,⟨⟨⟨Z157,(R Z4921 u90 90),Z157,Z157⟩,⟨Z989,Z6321,Z989,Z989⟩,⟨(R u71 Z2022 71),(R Z7254 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3376⟩,⟨⟨(R u7 Z344 7),(R (R Z5125 u84 84) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z6738 u28 28),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7491 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3606⟩,⟨⟨Z620,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),Z620,Z620⟩,⟨Z1574,Z6889,Z1574,Z1574⟩,⟨Z2680,(R Z7761 u28 28),Z2680,Z2680⟩,Z3854⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,Z7037,Z1822,Z1822⟩,(R u121 Z2949 121),(R Z4216 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4331 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R (R Z5782 u63 63) u106 106) u127 127),Z859,Z859⟩,⟨(R u117 Z1914 117),Z7080,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z268,(R (R Z4978 u63 63) u127 127),Z268,Z268⟩,⟨(R Z1097 u30 30),(R Z6455 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7302,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3446⟩,⟨⟨(R u65 Z424 65),(R (R Z5185 u84 84) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z6794,Z1368,Z1368⟩,⟨Z2576,(R Z7588 u28 28),Z2576,Z2576⟩,Z3649⟩,⟨⟨Z657,(R Z5429 u124 124),Z657,Z657⟩,⟨Z1638,(R Z6922 u28 28),Z1638,Z1638⟩,(R (R u117 Z2771 117) u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4467 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z5978,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1959,(R Z7151 u98 98),Z1959,Z1959⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R Z6551 u28 28),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7413 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3503⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5241,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1393,(R Z6831 u98 98),Z1393,Z1393⟩,⟨Z2635,Z7667,Z2635,Z2635⟩,Z3710⟩,⟨⟨(R u7 Z714 7),(R (R Z5541 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z6948,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2832 56),(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4670 u63 63) u112 112) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),Z6098,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z7213,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3337⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1183,Z6702,Z1183,Z1183⟩,⟨(R Z2342 u125 125),(R Z7465 u98 98),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3564⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5321 u90 90),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1498 u125 125),(R Z6861 u98 98),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2660,(R (R Z7733 u28 28) u98 98),Z2660,Z2660⟩,Z3776⟩,⟨⟨Z754,(R (R (R Z5616 u63 63) u106 106) u127 127),Z754,Z754⟩,⟨Z1765,(R Z6995 u28 28),Z1765,Z1765⟩,(R (R u56 Z2904 56) u64 64),(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z4936 u63 63) u127 127),Z164,Z164⟩,⟨Z1044,Z6350,Z1044,Z1044⟩,⟨(R u56 Z2036 56),(R Z7267 u98 98),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3384⟩,⟨⟨(R u71 Z364 71),(R (R Z5132 u84 84) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),Z6746,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2463,(R Z7502 u28 28),Z2463,Z2463⟩,Z3613⟩,⟨⟨Z628,(R (R Z5371 u90 90) u124 124),Z628,Z628⟩,⟨Z1582,(R Z6893 u98 98),Z1582,Z1582⟩,⟨(R u56 Z2685 56),(R Z7771 u98 98),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3861⟩,⟨⟨(R u76 Z801 76),(R Z5711 u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1830,Z7055,Z1830,Z1830⟩,(R u121 Z2955 121),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4368 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z5831 u63 63) u127 127),Z873,Z873⟩,⟨Z1927,Z7119,Z1927,Z1927⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z285,(R (R Z4992 u100 100) u106 106),Z285,Z285⟩,⟨(R Z1102 u30 30),(R Z6502 u98 98),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),Z7332,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3456⟩,⟨⟨Z436,(R Z5194 u90 90),Z436,Z436⟩,⟨Z1374,Z6806,Z1374,Z1374⟩,⟨Z2586,(R Z7592 u28 28),Z2586,Z2586⟩,Z3663⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5467 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1642,Z6927,Z1642,Z1642⟩,(R u62 (R u56 Z2787 56) 62),Z4056⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4516 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,Z6002,Z919,Z919⟩,⟨(R Z1972 u98 98),Z7165,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z314 7),(R (R Z5050 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,(R Z6563 u28 28),Z1128,Z1128⟩,⟨(R u107 Z2233 107),Z7435,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3517⟩,⟨⟨(R u76 Z525 76),Z5262,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1461,(R Z6839 u28 28),Z1461,Z1461⟩,⟨Z2644,(R Z7690 u28 28),Z2644,Z2644⟩,Z3735⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z6961 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u56 Z2881 56),(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z6190,Z973,Z973⟩,⟨(R u71 Z2007 71),Z7239,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3352⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1195 56),Z6716,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u126 Z2382 126),Z7469,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3570⟩,⟨⟨(R u76 Z589 76),(R Z5334 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1536 126),Z6875,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u56 Z2667 56),(R (R Z7742 u28 28) u98 98),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3789⟩,⟨⟨Z778,(R (R (R Z5652 u63 63) u124 124) u127 127),Z778,Z778⟩,⟨(R Z1790 u43 43),(R Z7011 u98 98),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2941 57),(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4952,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u117 Z1056 117),Z6382,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u56 Z2047 56),Z7277,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3390⟩,⟨⟨(R u71 Z368 71),(R (R Z5141 u84 84) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z6759,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2507,Z7513,Z2507,Z2507⟩,Z3617⟩,⟨⟨Z635,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z635,Z635⟩,⟨(R (R Z1603 u87 87) u127 127),Z6898,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u124 124),(R Z7800 u98 98),(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R (R Z2716 u84 84) u100 100) u124 124)⟩,Z3866⟩,⟨⟨(R u1 Z817 1),(R Z5732 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1843 u44 44),Z7059,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u121 Z2962 121),(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4284 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z5746 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),Z7070,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4965 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z6409 u28 28),Z1077,Z1077⟩,⟨(R (R Z2080 u112 112) u120 120),Z7294,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3425⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6774,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),Z7555,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨Z647,(R (R Z5406 u90 90) u124 124),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6906,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2758 117),(R Z7810 u98 98),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4397,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,(R (R Z5856 u63 63) u127 127),Z884,Z884⟩,⟨Z1936,(R Z7130 u28 28),Z1936,Z1936⟩,(R u62 Z3181 62)⟩,⟨⟨Z291,(R (R Z5011 u63 63) u127 127),Z291,Z291⟩,⟨Z1108,Z6530,Z1108,Z1108⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7360 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3472⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1384,Z6813,Z1384,Z1384⟩,⟨(R Z2611 u98 98),(R Z7607 u98 98),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3689⟩,⟨⟨Z702,(R (R Z5502 u63 63) u127 127),Z702,Z702⟩,⟨Z1654,Z6937,Z1654,Z1654⟩,(R u126 (R u117 Z2806 117) 126),Z4068⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4567 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z6030,Z940,Z940⟩,⟨Z1977,(R Z7178 u28 28),Z1977,Z1977⟩,Z3319⟩,⟨⟨(R u71 Z319 71),(R Z5062 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z6622 u98 98),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2316 u46 46),(R Z7448 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3528⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5291 u63 63) u127 127),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1484,(R Z6846 u28 28),Z1484,Z1484⟩,⟨Z2651,(R Z7705 u98 98),Z2651,Z2651⟩,Z3754⟩,⟨⟨(R u71 Z739 71),(R Z5575 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1714,Z6983,Z1714,Z1714⟩,(R u56 Z2890 56),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z6286,Z982,Z982⟩,⟨(R u71 Z2018 71),(R (R Z7249 u28 28) u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3372⟩,⟨⟨(R u7 Z341 7),(R (R Z5113 u84 84) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,Z6726,Z1222,Z1222⟩,⟨Z2405,Z7486,Z2405,Z2405⟩,Z3591⟩,⟨⟨Z599,(R (R (R Z5351 u63 63) u90 90) u127 127),Z599,Z599⟩,⟨Z1553,Z6886,Z1553,Z1553⟩,⟨(R u56 Z2677 56),(R Z7752 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3829⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5691 u100 100) u112 112) u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1814 u100 100),Z7029,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2946 57),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4315,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1903 117),(R Z7074 u98 98),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4971,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z6430,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3441⟩,⟨⟨(R u65 Z418 65),(R Z5178 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z6786,Z1358,Z1358⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7578 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩,⟨⟨Z652,(R Z5421 u106 106),Z652,Z652⟩,⟨Z1634,Z6919,Z1634,Z1634⟩,(R (R u117 Z2767 117) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4417 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,Z5947,Z909,Z909⟩,⟨(R Z1949 u46 46),(R Z7145 u98 98),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u126 Z3202 126)⟩,⟨⟨Z295,(R (R Z5035 u63 63) u127 127),Z295,Z295⟩,⟨Z1119,(R Z6543 u28 28),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7399,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3498⟩,⟨⟨(R Z514 u12 12),Z5229,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,Z6822,Z1390,Z1390⟩,⟨Z2620,Z7636,Z2620,Z2620⟩,Z3696⟩,⟨⟨(R u7 Z707 7),(R Z5521 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1658,Z6944,Z1658,Z1658⟩,(R u126 Z2818 126),(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4628,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R Z6062 u28 28),Z958,Z958⟩,⟨(R u7 Z1987 7),Z7200,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3328⟩,⟨⟨(R u71 Z326 71),(R (R Z5071 u84 84) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z6666,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2330,Z7456,Z2330,Z2330⟩,Z3548⟩,⟨⟨(R u76 Z580 76),(R (R Z5302 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1495 u125 125),(R Z6856 u98 98),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2657,Z7716,Z2657,Z2657⟩,Z3760⟩,⟨⟨(R u71 Z746 71),(R Z5606 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z6990,Z1729,Z1729⟩,(R (R u56 Z2899 56) u64 64),(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨Z160,(R Z4930 u112 112),Z160,Z160⟩,⟨(R Z992 u28 28),Z6322,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2023 71),(R Z7255 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3378⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z6740 u98 98),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2438 107),Z7494,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3609⟩,⟨⟨Z621,(R Z5365 u90 90),Z621,Z621⟩,⟨(R Z1578 u63 63),Z6890,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2681,(R Z7766 u28 28),Z2681,Z2681⟩,Z3858⟩,⟨⟨(R u76 Z795 76),(R (R Z5700 u100 100) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1824,Z7038,Z1824,Z1824⟩,(R u121 Z2951 121),Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4340,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R (R (R Z5788 u63 63) u106 106) u124 124) u127 127),Z864,Z864⟩,⟨Z1919,Z7081,Z1919,Z1919⟩,(R u121 Z3059 121)⟩,⟨⟨Z269,Z4980,Z269,Z269⟩,⟨(R Z1098 u30 30),Z6486,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7308,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3449⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z6795,Z1369,Z1369⟩,⟨Z2579,(R (R Z7589 u28 28) u98 98),Z2579,Z2579⟩,Z3651⟩,⟨⟨Z663,(R (R Z5430 u63 63) u127 127),Z663,Z663⟩,⟨Z1639,Z6923,Z1639,Z1639⟩,Z2772,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4485 u100 100) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5986,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1960,Z7153,Z1960,Z1960⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z305 7),(R Z5045 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1125,(R Z6558 u28 28),Z1125,Z1125⟩,⟨(R u107 Z2226 107),Z7416,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3505⟩,⟨⟨(R Z519 u43 43),(R Z5245 u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u76 Z1426 76),Z6832,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2640,Z7668,Z2640,Z2640⟩,Z3713⟩,⟨⟨(R u7 Z716 7),(R (R Z5544 u106 106) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z6949 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2851 u53 53) u63 63),(R Z4113 u124 124)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4688 u124 124),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z6130 u28 28),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1995 7),(R Z7217 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3339⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5077 u84 84) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1184,Z6710,Z1184,Z1184⟩,⟨(R Z2344 u125 125),(R Z7466 u98 98),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3566⟩,⟨⟨(R u76 Z586 76),(R (R Z5325 u90 90) u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1499 u125 125),Z6864,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2661,(R Z7734 u28 28),Z2661,Z2661⟩,Z3778⟩,⟨⟨Z758,(R Z5630 u124 124),Z758,Z758⟩,⟨(R Z1787 u43 43),(R Z6996 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2938 57),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4946 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1046 u53 53),Z6358,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2041,(R Z7270 u98 98),Z2041,Z2041⟩,Z3385⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),Z6752,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7503,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3614⟩,⟨⟨Z629,(R (R (R Z5372 u63 63) u90 90) u127 127),Z629,Z629⟩,⟨Z1585,Z6894,Z1585,Z1585⟩,⟨Z2686,Z7776,Z2686,Z2686⟩,Z3862⟩,⟨⟨(R Z808 u112 112),(R (R Z5715 u106 106) u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1831,Z7056,Z1831,Z1831⟩,(R u121 Z2956 121),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4379,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,(R (R (R Z5837 u63 63) u124 124) u127 127),Z875,Z875⟩,⟨Z1928,(R Z7120 u98 98),Z1928,Z1928⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z287,(R (R Z5000 u100 100) u124 124),Z287,Z287⟩,⟨Z1103,Z6506,Z1103,Z1103⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z7354 u28 28) u98 98),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3458⟩,⟨⟨Z440,(R Z5195 u90 90),Z440,Z440⟩,⟨Z1375,Z6807,Z1375,Z1375⟩,⟨Z2590,(R Z7594 u28 28),Z2590,Z2590⟩,Z3665⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5472 u63 63) u106 106) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1643,Z6933,Z1643,Z1643⟩,(R u62 Z2789 62),(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4523,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z6010,Z926,Z926⟩,⟨(R Z1973 u98 98),Z7166,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z6594,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2234 107),(R Z7436 u98 98),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3519⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5266 u124 124),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1469 u30 30),(R (R Z6840 u28 28) u98 98),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2645,(R Z7692 u28 28),Z2645,Z2645⟩,Z3737⟩,⟨⟨(R u7 Z723 7),(R Z5564 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z6966,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u56 Z2882 56),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4732 u63 63) u124 124) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,(R Z6194 u28 28),Z974,Z974⟩,⟨(R u71 Z2010 71),(R Z7240 u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3353⟩,⟨⟨(R u7 Z337 7),(R (R Z5100 u84 84) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),Z6719,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2384 126),Z7472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3572⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u126 Z1541 126),Z6876,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2668,(R (R Z7743 u28 28) u98 98),Z2668,Z2668⟩,Z3818⟩,⟨⟨(R Z779 u12 12),(R (R Z5661 u100 100) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1791 u43 43),(R Z7014 u98 98),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2942 57),Z4195⟩⟩,⟨⟨⟨Z194,Z4953,Z194,Z194⟩,⟨(R u117 Z1058 117),Z6394,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2052,Z7281,Z2052,Z2052⟩,Z3412⟩,⟨⟨(R u71 Z369 71),(R Z5142 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),Z6762,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2509 57),Z7515,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3618⟩,⟨⟨Z638,(R (R Z5390 u90 90) u112 112),Z638,Z638⟩,⟨(R (R Z1604 u87 87) u127 127),Z6899,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z7801 u98 98),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),(R (R Z5736 u112 112) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z7060 u98 98),Z1871,Z1871⟩,(R u121 Z2963 121),(R Z4272 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4291 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,Z7071,Z1898,Z1898⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4966,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z6410 u28 28),Z1079,Z1079⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7295,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3427⟩,⟨⟨(R u1 Z392 1),(R (R Z5170 u84 84) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),Z6781,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7559,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3635⟩,⟨⟨Z649,(R (R (R Z5407 u63 63) u90 90) u127 127),Z649,Z649⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6915,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2761 117),Z7824,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4399,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R (R (R Z5862 u63 63) u124 124) u127 127),Z885,Z885⟩,⟨Z1937,(R Z7132 u28 28),Z1937,Z1937⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z292,(R (R Z5019 u106 106) u124 124),Z292,Z292⟩,⟨Z1114,(R (R Z6538 u28 28) u98 98),Z1114,Z1114⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7370 u98 98),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3475⟩,⟨⟨(R u76 Z477 76),Z5211,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1385,Z6816,Z1385,Z1385⟩,⟨(R Z2612 u98 98),Z7613,(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3690⟩,⟨⟨Z703,(R (R (R Z5508 u63 63) u124 124) u127 127),Z703,Z703⟩,⟨Z1655,(R Z6938 u98 98),Z1655,Z1655⟩,(R u126 (R u117 Z2807 117) 126),(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4585 u63 63) u106 106) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,Z6031,Z941,Z941⟩,⟨(R u7 Z1981 7),Z7186,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3321⟩,⟨⟨(R u71 Z320 71),(R (R Z5063 u84 84) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z6626 u98 98),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2320 u46 46),(R Z7451 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3531⟩,⟨⟨(R u76 Z577 76),(R (R Z5296 u112 112) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1485,(R Z6847 u28 28),Z1485,Z1485⟩,⟨Z2652,(R Z7707 u98 98),Z2652,Z2652⟩,Z3756⟩,⟨⟨(R u71 Z740 71),(R (R Z5576 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z6984 u98 98),Z1723,Z1723⟩,(R u56 Z2891 56),(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4919 u84 84) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z6310 u28 28),Z983,Z983⟩,⟨(R u71 Z2019 71),(R Z7250 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3373⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6732,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2423 u43 43),Z7489,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3593⟩,⟨⟨Z609,(R (R Z5352 u90 90) u100 100),Z609,Z609⟩,⟨Z1554,Z6887,Z1554,Z1554⟩,⟨(R u56 Z2678 56),(R Z7753 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3830⟩,⟨⟨(R u76 Z785 76),(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1819,Z7030,Z1819,Z1819⟩,(R u57 Z2947 57),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5773 u63 63) u106 106) u112 112) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1905 117),Z7075,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3022 57)⟩,⟨⟨Z247,Z4973,Z247,Z247⟩,⟨Z1089,Z6442,Z1089,Z1089⟩,⟨(R u57 Z2091 57),(R Z7299 u98 98),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3443⟩,⟨⟨(R u65 Z421 65),(R (R Z5181 u84 84) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z6788,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7581,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3645⟩,⟨⟨Z653,(R Z5424 u112 112),Z653,Z653⟩,⟨Z1635,Z6920,Z1635,Z1635⟩,(R (R u117 Z2769 117) u125 125),(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4419 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5954,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1952,(R Z7147 u98 98),Z1952,Z1952⟩,(R u126 Z3203 126)⟩,⟨⟨Z296,(R Z5036 u112 112),Z296,Z296⟩,⟨Z1121,(R Z6547 u28 28),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7404,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3500⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5233 u124 124),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1391,Z6824,Z1391,Z1391⟩,⟨Z2623,Z7641,Z2623,Z2623⟩,Z3707⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z6945,Z1659,Z1659⟩,Z2825,Z4091⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4647 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z6074,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1990 7),Z7203,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3333⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z6682,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2336,(R Z7461 u98 98),Z2336,Z2336⟩,Z3550⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1496 u125 125),(R Z6858 u98 98),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2658,Z7725,Z2658,Z2658⟩,Z3762⟩,⟨⟨(R u71 Z748 71),(R (R Z5607 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R (R Z6993 u28 28) u98 98),Z1735,Z1735⟩,(R (R u56 Z2900 56) u64 64),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4931,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z996 u28 28),Z6323,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2030,(R Z7256 u28 28),Z2030,Z2030⟩,Z3380⟩,⟨⟨(R u71 Z362 71),(R (R Z5127 u84 84) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,Z6741,Z1235,Z1235⟩,⟨(R u107 Z2440 107),Z7499,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3610⟩,⟨⟨Z625,(R (R Z5366 u90 90) u112 112),Z625,Z625⟩,⟨(R Z1579 u63 63),(R Z6891 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u56 Z2683 56),(R Z7768 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3859⟩,⟨⟨(R u76 Z796 76),(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1825,Z7042,Z1825,Z1825⟩,(R u121 Z2952 121),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4348,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z866,(R (R Z5821 u112 112) u124 124),Z866,Z866⟩,⟨Z1924,Z7093,Z1924,Z1924⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z270,(R Z4989 u124 124),Z270,Z270⟩,⟨(R Z1100 u30 30),(R Z6494 u28 28),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7309,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3452⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z6796 u28 28),Z1372,Z1372⟩,⟨Z2581,(R Z7590 u28 28),Z2581,Z2581⟩,Z3656⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5433 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1640,(R Z6924 u98 98),Z1640,Z1640⟩,(R u62 (R u56 Z2783 56) 62),(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4510 u63 63) u100 100) u127 127),Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5991 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1965,Z7157,Z1965,Z1965⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z5046 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,(R Z6559 u28 28),Z1126,Z1126⟩,⟨(R u107 Z2228 107),Z7427,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3506⟩,⟨⟨(R u76 Z522 76),(R (R Z5246 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6834,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2642,(R Z7688 u28 28),Z2642,Z2642⟩,Z3715⟩,⟨⟨(R u7 Z719 7),(R Z5545 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z6950,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2863 117),(R Z4114 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4689 u63 63) u127 127),Z88,Z88⟩,⟨(R Z969 u87 87),(R Z6131 u28 28),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1996 7),Z7222,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3341⟩,⟨⟨Z334,(R (R (R Z5081 u84 84) u90 90) u112 112),Z334,Z334⟩,⟨(R u56 Z1191 56),Z6713,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2345 u125 125),(R Z7467 u98 98),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3568⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u126 Z1530 126),Z6866,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2665,(R Z7739 u28 28),Z2665,Z2665⟩,Z3780⟩,⟨⟨Z768,(R (R Z5631 u63 63) u127 127),Z768,Z768⟩,⟨Z1788,(R Z6999 u28 28),Z1788,Z1788⟩,(R u57 Z2939 57),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4950 u90 90) u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1049 u53 53),(R Z6362 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u56 Z2042 56),(R Z7271 u98 98),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3386⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R Z6756 u98 98),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7510,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3615⟩,⟨⟨Z631,(R (R (R Z5375 u90 90) u106 106) u112 112),Z631,Z631⟩,⟨Z1591,Z6895,Z1591,Z1591⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7777,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z3863⟩,⟨⟨Z811,(R (R (R Z5716 u63 63) u106 106) u127 127),Z811,Z811⟩,⟨Z1834,Z7057,Z1834,Z1834⟩,(R u121 Z2957 121),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4383 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,(R (R (R Z5842 u63 63) u112 112) u127 127),Z877,Z877⟩,⟨Z1930,Z7121,Z1930,Z1930⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨Z288,(R (R (R Z5001 u63 63) u100 100) u127 127),Z288,Z288⟩,⟨Z1104,Z6514,Z1104,Z1104⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7355 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3469⟩,⟨⟨Z459,(R Z5197 u90 90),Z459,Z459⟩,⟨Z1376,(R Z6808 u28 28),Z1376,Z1376⟩,⟨(R Z2607 u98 98),(R Z7595 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3670⟩,⟨⟨Z699,(R (R Z5487 u63 63) u127 127),Z699,Z699⟩,⟨Z1649,Z6934,Z1649,Z1649⟩,(R u62 Z2790 62),Z4064⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z6022,Z928,Z928⟩,⟨Z1974,Z7170,Z1974,Z1974⟩,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩,⟨⟨(R u7 Z316 7),(R Z5059 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z6602 u98 98),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2241 107),Z7437,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3521⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5267 u63 63) u127 127),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1470 u30 30),(R Z6841 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2646,(R Z7694 u28 28),Z2646,Z2646⟩,Z3750⟩,⟨⟨(R u7 Z725 7),(R (R Z5565 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z6972 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u56 Z2884 56),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z6195 u28 28),Z976,Z976⟩,⟨(R u71 Z2012 71),Z7241,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3355⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1200 56),(R Z6721 u28 28),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u126 Z2394 126),Z7473,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3575⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5341 u90 90),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u126 Z1542 126),Z6877,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2670,(R (R Z7746 u28 28) u98 98),Z2670,Z2670⟩,Z3823⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u107 Z1802 107),(R Z7015 u98 98),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u57 Z2943 57),Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4959 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),Z6395,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7285,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3413⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),Z6764,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2535 121),Z7520,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩,⟨⟨Z641,(R (R (R Z5396 u63 63) u90 90) u127 127),Z641,Z641⟩,⟨(R (R Z1605 u87 87) u127 127),Z6900,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z7802 u98 98),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,Z3873⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,Z7061,Z1893,Z1893⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4275 u90 90) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26158 ok26158)
