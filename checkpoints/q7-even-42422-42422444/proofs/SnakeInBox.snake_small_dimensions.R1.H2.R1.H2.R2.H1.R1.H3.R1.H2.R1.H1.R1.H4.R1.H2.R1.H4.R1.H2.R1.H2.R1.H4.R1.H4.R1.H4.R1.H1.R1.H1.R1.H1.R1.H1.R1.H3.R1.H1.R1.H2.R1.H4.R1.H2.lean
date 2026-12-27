import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s18841 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9371810782835944980538) (lf 155653) (lf 155653)) (node (lf 12953559213) (lf 134703731900490) (lf 12953559213) (lf 12953559213)) (lf 8121147447) (lf 128649974693912)) (node (node (lf 2214731789) (lf 981901273710936148) (lf 2214731789) (lf 2214731789)) (node (lf 58829174317131) (lf 828759099465662500) (lf 58829174317131) (lf 58829174317131)) (lf 3244303) (lf 14227767336)) (node (node (lf 53330676293657) (lf 1130522262853320712) (lf 53330676293657) (lf 53330676293657)) (lf 15034163412) (lf 3342673) (lf 954857684774584364)) (node (node (lf 11068532859376786243596) (lf 16443179034) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 109412288176133265261609034) (lf 14227767307) (lf 17046683734))) (node (node (node (lf 1089541) (lf 1008908579166224442) (lf 1089541) (lf 1089541)) (node (lf 175926223028256) (lf 1103500669518282826) (lf 175926223028256) (lf 175926223028256)) (lf 1007675) (lf 10469605404)) (node (node (lf 83418980732527781374738436) (lf 128649974825046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 42336231399437) (lf 3277083) (lf 6711509032)) (node (node (lf 11476983971) (lf 1103489670241091596) (lf 11476983971) (lf 11476983971)) (lf 6510321749) (lf 3440993) (lf 123157516910646)) (node (node (lf 7449468971) (lf 134703328296992) (lf 7449468971) (lf 7449468971)) (lf 7315497005) (lf 119853479051275) (lf 15704342630))) (node (node (node (lf 11074183301) (lf 981890278594658368) (lf 11074183301) (lf 11074183301)) (node (lf 1613893) (lf 6124985642184786214924) (lf 1613893) (lf 1613893)) (lf 1941693) (lf 864776898415689756)) (node (node (lf 48929945346069) (lf 128650914381924) (lf 48929945346069) (lf 48929945346069)) (lf 1728595) (lf 3391789) (lf 11543347244)) (node (node (lf 88859811084653856798556166) (lf 134702523645972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 2089179) (lf 3285391) (lf 116561118134336)) (node (node (lf 12550824099) (lf 1103490771363348516) (lf 12550824099) (lf 12550824099)) (lf 1712305) (lf 704536) (lf 864791190724673590))) (node (node (node (lf 352267) (lf 6711590988) (lf 352267) (lf 352267)) (node (lf 1712327) (lf 972858889278324756) (lf 1712327) (lf 1712327)) (lf 3547567) (lf 85769960734748)) (node (node (lf 10404369013426299748362) (lf 1103472077786349576) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 47834326425623) (lf 3375425) (lf 8043618180232095678508)) (node (node (lf 90068884478223274941366282) (lf 138000118136854) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13134604257418382426180) (lf 3391869) (lf 983116)) (node (node (lf 1515702) (lf 1130517866820010022) (lf 1515702) (lf 1515702)) (lf 2023635) (lf 116553870311448) (lf 9371927874227233570870)))) (node (node (node (node (lf 548875) (lf 102261427109946) (lf 548875) (lf 548875)) (node (lf 35738356244535) (lf 138001863180350) (lf 35738356244535) (lf 35738356244535)) (lf 7986798679) (lf 128649974808600)) (node (node (lf 5435957257) (lf 9371954912317672259668) (lf 5435957257) (lf 5435957257)) (node (lf 58829979607107) (lf 828759099599880230) (lf 58829979607107) (lf 58829979607107)) (lf 3195157) (lf 819240)) (node (node (lf 10625756967207516176400) (lf 137998104707084) (lf 10625756967207516176400) (lf 10625756967207516176400)) (lf 12765696388745191374922) (lf 3490133) (lf 981879284820557868)) (node (node (lf 95119232770189) (lf 138002265882650) (lf 95119232770189) (lf 95119232770189)) (lf 109412288176132714901618730) (lf 819211) (lf 128657491050586))) (node (node (node (lf 4630585349) (lf 1144016568390041658) (lf 4630585349) (lf 4630585349)) (node (lf 12953551032) (lf 5460866824533992112136) (lf 12953551032) (lf 12953551032)) (lf 2056379) (lf 123155772080156)) (node (node (lf 116558702747794) (lf 8634085152666482901082) (lf 116558702747794) (lf 116558702747794)) (lf 100344827939107644646129676) (lf 3244321) (lf 116556286296104)) (node (node (lf 15235113123) (lf 1103496267310956556) (lf 15235113123) (lf 15235113123)) (lf 6241820701) (lf 3391845) (lf 105565599039546)) (node (node (lf 1450033) (lf 138003205521440) (lf 1450033) (lf 1450033)) (lf 1957999) (lf 11543085080) (lf 17046683768))) (node (node (node (lf 188423) (lf 1008911877701107776) (lf 188423) (lf 188423)) (node (lf 14295801989) (lf 666609714825691148) (lf 14295801989) (lf 14295801989)) (lf 69826975227967) (lf 981870486714155036)) (node (node (lf 18143619751945) (lf 137999716098084) (lf 18143619751945) (lf 18143619751945)) (lf 14698586323) (lf 3244337) (lf 123156845821996)) (node (node (lf 12215181474) (lf 1130512368053829652) (lf 12215181474) (lf 12215181474)) (lf 1585320401323098192) (lf 3424627) (lf 12885721152)) (node (node (lf 34638307581975) (lf 1103500666968145956) (lf 34638307581975) (lf 34638307581975)) (lf 974931) (lf 835608) (lf 9371810780636921724982))) (node (node (node (lf 80999653353768227677749252) (lf 123152013983820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1630345) (lf 12348293142) (lf 1630345) (lf 1630345)) (lf 3227913) (lf 1008892085149630492)) (node (node (lf 51129505521691) (lf 1130496974085505032) (lf 51129505521691) (lf 51129505521691)) (lf 53332287348821) (lf 3547567) (lf 864785691555921964)) (node (node (lf 129204227498147) (lf 16845832214) (lf 129204227498147) (lf 129204227498147)) (lf 13134604257418382180388) (lf 3506557) (lf 123159530176596)) (node (node (lf 34638576050203) (lf 1130512369530224682) (lf 34638576050203) (lf 34638576050203)) (lf 1859795) (lf 8053686296) (lf 1053942375477198902)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954865382295502906) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638576148527) (lf 134704670638142) (lf 34638576148527) (lf 34638576148527)) (lf 1693419988264583256) (lf 1008892084880736284)) (node (node (lf 1543675923) (lf 119853479051350) (lf 1543675923) (lf 1543675923)) (node (lf 14631395522) (lf 909828290939273254) (lf 14631395522) (lf 14631395522)) (lf 3227927) (lf 17046683688)) (node (node (lf 3422855203) (lf 137998104789004) (lf 3422855203) (lf 3422855203)) (lf 14832853195) (lf 3359067) (lf 1144008871808630828)) (node (node (lf 8707709974640019669132) (lf 134701180551200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9224444023324234301610) (lf 983051) (lf 15033221216))) (node (node (node (lf 4630683653) (lf 1008911876090331200) (lf 4630683653) (lf 4630683653)) (node (lf 5033730115) (lf 828752500516749320) (lf 5033730115) (lf 5033730115)) (lf 1711434936395595868) (lf 10469965852)) (node (node (lf 47830433718291) (lf 1053962166686498906) (lf 47830433718291) (lf 47830433718291)) (lf 5302214727) (lf 3260711) (lf 119853479051304)) (node (node (lf 94569074278532) (lf 137998641610772) (lf 94569074278532) (lf 94569074278532)) (lf 14832853205) (lf 3539301) (lf 119859250413626)) (node (node (lf 11215841098488869093392) (lf 1103475378200330276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 69826438291535) (lf 94563771711512) (lf 837769592960401462))) (node (node (node (lf 22541666230281) (lf 116554004594764) (lf 22541666230281) (lf 22541666230281)) (node (lf 12027664488512300269574) (lf 7674512144379207122956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1720444884832075838) (lf 85769960652828)) (node (node (lf 10330573015638421454868) (lf 138002266234954) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 102762974726248130400632900) (lf 3408183) (lf 11543707692)) (node (node (lf 22542605918217) (lf 972858891627593748) (lf 22542605918217) (lf 22542605918217)) (lf 15101272273) (lf 3424633) (lf 139650862661696)) (node (node (lf 101717107957927) (lf 1130500274633703462) (lf 101717107957927) (lf 101717107957927)) (lf 679987) (lf 100061329932312) (lf 1144014369366573110))) (node (node (node (lf 94568470126724) (lf 139646433263692) (lf 94568470126724) (lf 94568470126724)) (node (lf 14564237449) (lf 101166210138138) (lf 14564237449) (lf 14564237449)) (lf 3178765) (lf 1053928082765594652)) (node (node (lf 120958896808084) (lf 138001058430984) (lf 120958896808084) (lf 120958896808084)) (lf 53332287348761) (lf 3162439) (lf 8633941012189639344172)) (node (node (lf 128655344107691) (lf 138002668584982) (lf 128655344107691) (lf 128655344107691)) (lf 1925227) (lf 3441023) (lf 14228062292)) (node (node (lf 11585104749883086422042) (lf 138000520953904) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 991349) (lf 116555078336536) (lf 1144014369366933558)))) (node (node (node (node (lf 1335443) (lf 8634058113476532584506) (lf 1335443) (lf 1335443)) (node (lf 11732696719070832541742) (lf 1130514570432561222) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 2056315) (lf 774704905868115996)) (node (node (lf 14161191059) (lf 6845923414) (lf 14161191059) (lf 14161191059)) (node (lf 44535388921925) (lf 972878686393663536) (lf 44535388921925) (lf 44535388921925)) (lf 3490073) (lf 1144016568389681192)) (node (node (lf 11208532131) (lf 1130496974353940492) (lf 11208532131) (lf 11208532131)) (lf 6510321755) (lf 3490139) (lf 12214435894)) (node (node (lf 4228259887) (lf 138000520839200) (lf 4228259887) (lf 4228259887)) (lf 7315742797) (lf 102261292744711) (lf 835684))) (node (node (node (lf 11074084997) (lf 8265096213702441074752) (lf 11074084997) (lf 11074084997)) (node (lf 13624729795) (lf 666609712141336588) (lf 13624729795) (lf 13624729795)) (lf 2007277) (lf 8633895967397272535068)) (node (node (lf 10256777044238889312262) (lf 123153356193888) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 12396644407632502292496) (lf 3195179) (lf 128650914381864)) (node (node (lf 1368103) (lf 1130493676355878932) (lf 1368103) (lf 1368103)) (lf 14832803997) (lf 3359083) (lf 128655343566906)) (node (node (lf 12886352044) (lf 134702523777060) (lf 12886352044) (lf 12886352044)) (lf 1958097) (lf 12482723864) (lf 9371783759039157452854))) (node (node (node (lf 9740061028098951421958) (lf 116556286296140) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 14564253893) (lf 882806691430170636) (lf 14564253893) (lf 14564253893)) (lf 3195139) (lf 954848889621086236)) (node (node (lf 50031738724379) (lf 137997836271624) (lf 50031738724379) (lf 50031738724379)) (lf 9003002018649834406036) (lf 3506491) (lf 819749697026965548)) (node (node (lf 1333091880732508168) (lf 16844587030) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 7181475939) (lf 3539321) (lf 15033172044)) (node (node (lf 1107986675685277862) (lf 138001058676774) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2007251) (lf 105558888153112) (lf 100062269718582))) (node (node (node (lf 385041) (lf 116554944135252) (lf 385041) (lf 385041)) (node (lf 1777801) (lf 118759604551712) (lf 1777801) (lf 1777801)) (lf 3293453) (lf 12214255656)) (node (node (lf 35736342732825) (lf 1130514566271811592) (lf 35736342732825) (lf 35736342732825)) (lf 66526426865689) (lf 3391821) (lf 981879282807177260)) (node (node (lf 26941055131685) (lf 137999715434522) (lf 26941055131685) (lf 26941055131685)) (lf 61030076801099) (lf 12214255627) (lf 819286)) (node (node (lf 137451504287914) (lf 1130534360165761072) (lf 137451504287914) (lf 137451504287914)) (lf 2023543) (lf 119852807929880) (lf 864793389747929146))))) (node (node (node (node (node (lf 286725) (lf 102260353368122) (lf 286725) (lf 286725)) (node (lf 12953559197) (lf 134704134553680) (lf 12953559197) (lf 12953559197)) (lf 8523800679) (lf 8053768216)) (node (node (lf 5435957261) (lf 981901275053113428) (lf 5435957261) (lf 5435957261)) (node (lf 50032947060803) (lf 7674638258362913259556) (lf 50032947060803) (lf 50032947060803)) (lf 3260687) (lf 704552)) (node (node (lf 53330676293649) (lf 1130534357481406472) (lf 53330676293649) (lf 53330676293649)) (lf 1794139) (lf 3391829) (lf 954857685714108460)) (node (node (lf 97318390292645) (lf 16844832794) (lf 97318390292645) (lf 97318390292645)) (lf 109412288176133265261609002) (lf 704523) (lf 123159932829786))) (node (node (node (lf 872488965) (lf 1053944574500438074) (lf 872488965) (lf 872488965)) (node (lf 175926222913568) (lf 1130534361910591562) (lf 175926222913568) (lf 175926222913568)) (lf 2089211) (lf 116558702215196)) (node (node (lf 117108525670547) (lf 8053899350) (lf 117108525670547) (lf 117108525670547)) (lf 51132727140421) (lf 3391773) (lf 116554004594728)) (node (node (lf 12013854883) (lf 1130512367516958732) (lf 12013854883) (lf 12013854883)) (lf 6510321741) (lf 3490145) (lf 12214632502)) (node (node (lf 4228243495) (lf 138001997414432) (lf 4228243495) (lf 4228243495)) (lf 1941739) (lf 128649974808587) (lf 983142))) (node (node (node (lf 13221666949) (lf 981890278728876096) (lf 13221666949) (lf 13221666949)) (node (lf 55531042086981) (lf 6272559594774731063308) (lf 55531042086981) (lf 55531042086981)) (lf 1810621) (lf 9371810766343270563868)) (node (node (lf 18143619768329) (lf 1144042956669141092) (lf 18143619768329) (lf 18143619768329)) (lf 5839167571) (lf 3457325) (lf 116559775957036)) (node (node (lf 88859811120685952352403462) (lf 138001058529300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17047486682) (lf 3482023) (lf 12885606464)) (node (node (lf 12550824083) (lf 1130512369127571492) (lf 12550824083) (lf 12550824083)) (lf 130857723101360) (lf 14630469656) (lf 864791190858891318))) (node (node (node (lf 614411) (lf 128649974693964) (lf 614411) (lf 614411)) (node (lf 14027382921) (lf 7231862348601457147924) (lf 14027382921) (lf 14027382921)) (lf 3383707) (lf 981870487385358364)) (node (node (lf 1286173) (lf 1130493675550572552) (lf 1286173) (lf 1286173)) (lf 12618104419557713788998) (lf 3408193) (lf 837764095402262572)) (node (node (lf 90068884532267570048622602) (lf 138000520839190) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 13134604257418382426148) (lf 3416479) (lf 17046683724)) (node (node (lf 12886417590) (lf 1130534359494672422) (lf 12886417590) (lf 12886417590)) (lf 2023603) (lf 5771984920) (lf 1008906378800791606)))) (node (node (node (node (lf 286739) (lf 1053944574500241466) (lf 286739) (lf 286739)) (node (lf 35738356244527) (lf 138001997414462) (lf 35738356244527) (lf 35738356244527)) (lf 7986798647) (lf 10469310492)) (node (node (lf 3288604689) (lf 116556286427220) (lf 3288604689) (lf 3288604689)) (node (lf 99740291179273090748661770) (lf 101166210334758) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227925) (lf 835624)) (node (node (lf 1335331) (lf 134699569856524) (lf 1335331) (lf 1335331)) (lf 12765696388745191374874) (lf 3359063) (lf 1008900881242652716)) (node (node (lf 97318390243469) (lf 138002668584986) (lf 97318390243469) (lf 97318390243469)) (lf 131407411765419) (lf 835595) (lf 14630715482))) (node (node (node (lf 1409392645) (lf 9371999934020294885434) (lf 1409392645) (lf 1409392645)) (node (lf 12953551024) (lf 6051198663690790535176) (lf 12953551024) (lf 12953551024)) (lf 1007725) (lf 10469802012)) (node (node (lf 116558232961156) (lf 1008926171352268890) (lf 116558232961156) (lf 116558232961156)) (lf 5436465227) (lf 3277089) (lf 123151745466408)) (node (node (lf 1351717) (lf 1130534357749841932) (lf 1351717) (lf 1351717)) (lf 6241755165) (lf 3424613) (lf 12482871354)) (node (node (lf 35737416622121) (lf 138004682096672) (lf 35737416622121) (lf 35737416622121)) (lf 69826438324327) (lf 864785690750451736) (lf 7084387493895012302902))) (node (node (node (lf 319495) (lf 1144019866924908608) (lf 319495) (lf 319495)) (node (lf 116561454579844) (lf 7231790286609372577804) (lf 116561454579844) (lf 116561454579844)) (lf 1720444884832141422) (lf 1008892084881031196)) (node (node (lf 48930482233365) (lf 137999850315814) (lf 48930482233365) (lf 48930482233365)) (lf 14698569923) (lf 3260721) (lf 11543543852)) (node (node (lf 1491111) (lf 1130514567077117972) (lf 1491111) (lf 1491111)) (lf 1585320401323098144) (lf 3252619) (lf 12885737536)) (node (node (lf 65425170161687) (lf 1130534359360454692) (lf 65425170161687) (lf 65425170161687)) (lf 1007715) (lf 15704342552) (lf 100061330112566))) (node (node (node (lf 81000833945388945089052676) (lf 123152148201548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1712325) (lf 882795691481792534) (lf 1712325) (lf 1712325)) (lf 3260681) (lf 1008892086491807772)) (node (node (lf 18143888187405) (lf 1103478674856214536) (lf 18143888187405) (lf 18143888187405)) (lf 66526426882133) (lf 3195205) (lf 864785692227010604)) (node (node (lf 129205167038635) (lf 16844832790) (lf 129205167038635) (lf 129205167038635)) (lf 61029808365639) (lf 3359103) (lf 14227898452)) (node (node (lf 11585104751532957909034) (lf 1130514568553513002) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1859763) (lf 116554004594712) (lf 100063612026934)))) (node (node (node (node (lf 1204357) (lf 102261292974138) (lf 1204357) (lf 1204357)) (node (lf 69823216705591) (lf 138003205521470) (lf 69823216705591) (lf 69823216705591)) (lf 206716307161204) (lf 94568469331996)) (node (node (lf 1812111379) (lf 119854821228630) (lf 1812111379) (lf 1812111379)) (node (lf 15705137346) (lf 936849888703545382) (lf 15705137346) (lf 15705137346)) (lf 3277079) (lf 837769590141796392)) (node (node (lf 2886000675) (lf 1103472078054785036) (lf 2886000675) (lf 2886000675)) (lf 14698569931) (lf 3391835) (lf 9371999926323713490988)) (node (node (lf 8707709976289488437388) (lf 137999715434528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9224435015574619766954) (lf 17046683659) (lf 128657893703776))) (node (node (node (lf 4630814725) (lf 105559827775552) (lf 4630814725) (lf 4630814725)) (node (lf 5033746499) (lf 7231862342004387381256) (lf 5033746499) (lf 5033746499)) (lf 2056429) (lf 139648446742556)) (node (node (lf 47832447000599) (lf 9371999951612480929882) (lf 47832447000599) (lf 47832447000599)) (lf 7449731147) (lf 3309863) (lf 123152013983784)) (node (node (lf 11074289796) (lf 134700106776596) (lf 11074289796) (lf 11074289796)) (lf 14832853149) (lf 3359079) (lf 123157785346106)) (node (node (lf 11215908654132681342992) (lf 1130496975964553252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 17114718443) (lf 94564711235608) (lf 837769593094619190))) (node (node (node (lf 79790579942186610048679940) (lf 981901273039798348) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12027736546106338197510) (lf 7969660049559096819724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17114783983) (lf 1144000075715411996)) (node (node (lf 10330573015638421454856) (lf 138004682154094) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 102762974726248130400632852) (lf 3522871) (lf 139649520484396)) (node (node (lf 26940786663433) (lf 1130534358286712852) (lf 26940786663433) (lf 26940786663433)) (lf 123709823844560) (lf 3449251) (lf 14227767372)) (node (node (lf 135802102669479) (lf 101166210785318) (lf 135802102669479) (lf 135802102669479)) (lf 111830139851395718072385586) (lf 864793387331960856) (lf 954863182332723254))) (node (node (node (lf 10470137988) (lf 139646433280076) (lf 10470137988) (lf 10470137988)) (node (lf 1613961) (lf 882795691481792544) (lf 1613961) (lf 1613961)) (lf 3195149) (lf 9371999917527620468764)) (node (node (lf 120958896808076) (lf 134699301715976) (lf 120958896808076) (lf 120958896808076)) (lf 66526426882073) (lf 3227975) (lf 9371810775139363586092)) (node (node (lf 1053944578930204834) (lf 138003205521430) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 61030211084363) (lf 10469212171) (lf 139652204838996)) (node (node (lf 137451571470514) (lf 1130512369932877872) (lf 137451571470514) (lf 137451571470514)) (lf 958565) (lf 1053958868151468056) (lf 864793388137316410)))) (node (node (node (node (lf 1597587) (lf 981886981401952314) (lf 1597587) (lf 1597587)) (node (lf 1581121) (lf 1130517868967493702) (lf 1581121) (lf 1581121)) (lf 1040507) (lf 100066027552796)) (node (node (lf 1220629) (lf 128649974808662) (lf 1220629) (lf 1220629)) (node (lf 44535388921869) (lf 909834889216999492) (lf 44535388921869) (lf 44535388921869)) (lf 3162395) (lf 116553870311464)) (node (node (lf 11476967587) (lf 1130500272888872972) (lf 11476967587) (lf 11476967587)) (lf 6241869909) (lf 3178845) (lf 116560447045686)) (node (node (lf 7449485359) (lf 16443179040) (lf 7449485359) (lf 7449485359)) (lf 7315742765) (lf 1053944574500093959) (lf 15704342628))) (node (node (node (lf 10000375941) (lf 954868682172563520) (lf 10000375941) (lf 10000375941)) (node (lf 14161600707) (lf 666609712409772044) (lf 14161600707) (lf 14161600707)) (lf 2007261) (lf 819740902141902876)) (node (node (lf 10256777044238822162438) (lf 1144037459110953056) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1513254010252525584) (lf 3244331) (lf 100067101294636)) (node (node (lf 56628540153895) (lf 1130494775867523092) (lf 56628540153895) (lf 56628540153895)) (lf 17114603739) (lf 3391851) (lf 12483231802)) (node (node (lf 1466419) (lf 101166076616740) (lf 1466419) (lf 1466419)) (lf 1958065) (lf 12885426200) (lf 864791189114060854))) (node (node (node (lf 1122436) (lf 1144030862041055308) (lf 1122436) (lf 1122436)) (node (lf 1630405) (lf 909828289194442764) (lf 1630405) (lf 1630405)) (lf 3293443) (lf 954848890963263516)) (node (node (lf 10404224881745549475850) (lf 137997836304392) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 9003002017000365523092) (lf 3244351) (lf 7084387488397454164012)) (node (node (lf 1400875) (lf 134701180551190) (lf 1400875) (lf 1400875)) (lf 7181492323) (lf 3187075) (lf 819276)) (node (node (lf 135252212596902) (lf 137999849865254) (lf 135252212596902) (lf 135252212596902)) (lf 2007219) (lf 981890277923356696) (lf 100063611895862))) (node (node (node (lf 647215) (lf 116555078352980) (lf 647215) (lf 647215)) (node (lf 972891882010476680) (lf 972891874627551264) (lf 972891882010476680) (lf 972891882010476680)) (lf 3326221) (lf 12482723880)) (node (node (lf 53328528777241) (lf 1103496267042521096) (lf 53328528777241) (lf 53328528777241)) (lf 66526963769369) (lf 3457357) (lf 1008900880974053420)) (node (node (lf 26941055131661) (lf 137999849668634) (lf 26941055131661) (lf 26941055131661)) (lf 61030076801067) (lf 12482723851) (lf 835670)) (node (node (lf 12953559227) (lf 16443179070) (lf 12953559227) (lf 12953559227)) (lf 8523817079) (lf 123151745466392) (lf 864793389882146874))))) (node (node (node (node (node (lf 548869) (lf 981886979388571706) (lf 548869) (lf 548869)) (node (lf 12684992669) (lf 134704671424600) (lf 12684992669) (lf 12684992669)) (lf 8523800663) (lf 123152013983768)) (node (node (lf 2214731785) (lf 1008922871475208276) (lf 2214731785) (lf 2214731785)) (node (lf 58829979623499) (lf 972878685588357156) (lf 58829979623499) (lf 58829979623499)) (lf 3293455) (lf 14630469672)) (node (node (lf 10625612834976674545680) (lf 1103463281961631756) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 51133398212635) (lf 3424597) (lf 954857687056285740)) (node (node (lf 97318390292621) (lf 138001863180314) (lf 97318390292621) (lf 97318390292621)) (lf 109412288176133265261412394) (lf 14630469643) (lf 14630551642))) (node (node (node (lf 1409359877) (lf 1144016568390025274) (lf 1409359877) (lf 1409359877)) (node (lf 106115557171377) (lf 1103500669920936016) (lf 106115557171377) (lf 106115557171377)) (lf 2056427) (lf 10469687324)) (node (node (lf 117108525670533) (lf 139646433280086) (lf 117108525670533) (lf 117108525670533)) (lf 59928820162629) (lf 3178785) (lf 1008922871206674472)) (node (node (lf 15235080355) (lf 1103492968776024076) (lf 15235080355) (lf 15235080355)) (lf 6510321693) (lf 3514795) (lf 12214796342)) (node (node (lf 7449468967) (lf 138002265882656) (lf 7449468967) (lf 7449468967)) (lf 15906726061) (lf 10469212184) (lf 15704457322))) (node (node (node (lf 13221798021) (lf 8634058116775067467840) (lf 13221798021) (lf 13221798021)) (node (lf 11953868503918561476612) (lf 6493920523659648335884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1126034063100707004) (lf 954848888547278876)) (node (node (lf 48930482233367) (lf 137998105485324) (lf 48930482233367) (lf 48930482233367)) (lf 6107603027) (lf 3178801) (lf 11543429164)) (node (node (lf 12215181474) (lf 137998641905684) (lf 12215181474) (lf 12215181474)) (lf 1843297) (lf 3359091) (lf 119859653066816)) (node (node (lf 1499191) (lf 1130514568150859812) (lf 1499191) (lf 1499191)) (lf 1007735) (lf 15033171992) (lf 8633941017687197483062))) (node (node (node (lf 1155085) (lf 119853479051340) (lf 1155085) (lf 1155085)) (node (lf 1777863) (lf 7969732111551181389844) (lf 1777863) (lf 1777863)) (lf 3178761) (lf 8634058096983858167836)) (node (node (lf 18143888236565) (lf 1103473177297993736) (lf 18143888236565) (lf 18143888236565)) (lf 12618104419557713788950) (lf 3440961) (lf 8633913990591875072044)) (node (node (lf 90068884532267569981440010) (lf 16443179030) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 13134604253569890156580) (lf 3441021) (lf 14227783764)) (node (node (lf 1573049) (lf 1130500274902138922) (lf 1573049) (lf 1573049)) (lf 2056403) (lf 123151745384472) (lf 100062404050998)))) (node (node (node (node (lf 548883) (lf 102262635069498) (lf 548883) (lf 548883)) (node (lf 69823350956091) (lf 138002265882686) (lf 69823350956091) (lf 69823350956091)) (lf 7986667575) (lf 85767007567900)) (node (node (lf 5436088337) (lf 1144030862041186388) (lf 5436088337) (lf 5436088337)) (node (lf 99740291233317385788735498) (lf 882806693175001126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162391) (lf 15704342568)) (node (node (lf 2617548835) (lf 137998104739852) (lf 2617548835) (lf 2617548835)) (lf 12765696388745191309338) (lf 3408215) (lf 1008900882584829996)) (node (node (lf 8707709976289488486564) (lf 138003205521434) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9224444023324234498250) (lf 15704342535) (lf 139652607492186))) (node (node (node (lf 2483134469) (lf 1144016568390189114) (lf 2483134469) (lf 2483134469)) (node (lf 1597507) (lf 738665108095631368) (lf 1597507) (lf 1597507)) (lf 1007709) (lf 10469818396)) (node (node (lf 954848892909928580) (lf 119853613351002) (lf 954848892909928580) (lf 954848892909928580)) (lf 5436465223) (lf 3162407) (lf 8053768232)) (node (node (lf 55528357437477) (lf 134700106694676) (lf 55528357437477) (lf 55528357437477)) (lf 105180088500219139439820828) (lf 3457381) (lf 116560715481146)) (node (node (lf 35737416605737) (lf 1103473179177041956) (lf 35737416605737) (lf 35737416605737)) (lf 61030076833871) (lf 94563100622872) (lf 837769591349788726))) (node (node (node (lf 581639) (lf 9371999937318829768768) (lf 581639) (lf 581639)) (node (lf 1630279) (lf 7305577262904345001996) (lf 1630279) (lf 1630279)) (lf 14093884496544902529086) (lf 85768618475548)) (node (node (lf 48929945329673) (lf 138000118751274) (lf 48929945329673) (lf 48929945329673)) (lf 1744981) (lf 3309873) (lf 11543560236)) (node (node (lf 12215181474) (lf 1103496267847827476) (lf 12215181474) (lf 12215181474)) (lf 12986944727638820388896) (lf 3375481) (lf 128655746220096)) (node (node (lf 11437512784544503578662) (lf 1130496976098770982) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 811091) (lf 983064) (lf 100062403854390))) (node (node (node (lf 81000834017446539126980612) (lf 1053965465221333068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14027366537) (lf 101166210138134) (lf 14027366537) (lf 14027366537)) (lf 3293449) (lf 1053928081826021404)) (node (node (lf 10478164982626875817996) (lf 1130500272620437512) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 48934106603545) (lf 3227973) (lf 8043645201829859950636)) (node (node (lf 102266125508770) (lf 138001997414422) (lf 102266125508770) (lf 102266125508770)) (lf 61029808136231) (lf 3383707) (lf 14227914836)) (node (node (lf 11585104751532957909018) (lf 1130534359763107882) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1728691) (lf 1008922871206674456) (lf 1144014369366786102)))) (node (node (node (node (lf 1335429) (lf 102262635151418) (lf 1335429) (lf 1335429)) (node (lf 11732417495893935570990) (lf 138004682096702) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 1693419988264583256) (lf 774704902915325980)) (node (node (lf 1812127763) (lf 123152013983830) (lf 1812127763) (lf 1812127763)) (node (lf 15705260235) (lf 972878685722574886) (lf 15705260235) (lf 15705260235)) (lf 3293463) (lf 1144014369366392872)) (node (node (lf 3422904355) (lf 1130493675819008012) (lf 3422904355) (lf 3422904355)) (lf 1126020867820241098) (lf 3440987) (lf 102266795671606)) (node (node (lf 3288719403) (lf 137999849668640) (lf 3288719403) (lf 3288719403)) (lf 1941613) (lf 100062269456395) (lf 15033368672))) (node (node (node (lf 9463472261) (lf 1053947873035124800) (lf 9463472261) (lf 9463472261)) (node (lf 13356277955) (lf 828753600028393480) (lf 13356277955) (lf 13356277955)) (lf 2056413) (lf 819740899189112860)) (node (node (lf 10256632912558071889926) (lf 123152148234336) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 7449731143) (lf 3457321) (lf 123153356161064)) (node (node (lf 94569074278532) (lf 137998641659924) (lf 94569074278532) (lf 94569074278532)) (lf 15101305045) (lf 3408231) (lf 12483067962)) (node (node (lf 11215908654132681310224) (lf 1103478676735262756) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 17047609578) (lf 94566053412888) (lf 8633913996089433210934))) (node (node (node (lf 9739988966106397196292) (lf 1008922871206674508) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1630402) (lf 8781316788803793485836) (lf 1630402) (lf 1630402)) (lf 140204511772910) (lf 8043735265026314502172)) (node (node (lf 32437539397651) (lf 1130480481410842632) (lf 32437539397651) (lf 32437539397651)) (lf 119311307415701) (lf 3359035) (lf 7084369473998944649260)) (node (node (lf 26940786647049) (lf 16844537878) (lf 26940786647049) (lf 26940786647049)) (lf 1859683) (lf 3473785) (lf 704588)) (node (node (lf 1107986675685277862) (lf 134702523793446) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2023669) (lf 102261292744728) (lf 8265096208204882935862))) (node (node (node (lf 11543879812) (lf 1144042956669141068) (lf 11543879812) (lf 11543879812)) (node (lf 1777873) (lf 972867685371379744) (lf 1777873) (lf 1777873)) (lf 3244301) (lf 94563100622888)) (node (node (lf 990895282651824268) (lf 137997836599304) (lf 990895282651824268) (lf 990895282651824268)) (lf 66526963769429) (lf 3260743) (lf 954857684640301100)) (node (node (lf 128655344099490) (lf 138004682096662) (lf 128655344099490) (lf 128655344099490)) (lf 61030211084331) (lf 327691) (lf 14630469718)) (node (node (lf 137451571470506) (lf 1130514568956166192) (lf 137451571470506) (lf 137451571470506)) (lf 958549) (lf 116556286296088) (lf 864793388808405050)))) (node (node (node (node (lf 1597603) (lf 9371927876426256826426) (lf 1597603) (lf 1597603)) (node (lf 35738356162593) (lf 1130534361642156102) (lf 35738356162593) (lf 35738356162593)) (lf 1007723) (lf 102265050841116)) (node (node (lf 46731190542357) (lf 8053882966) (lf 46731190542357) (lf 46731190542357)) (node (lf 51132458688581) (lf 936856486981271620) (lf 51132458688581) (lf 51132458688581)) (lf 3195163) (lf 119852807847976)) (node (node (lf 12013838499) (lf 134702523580428) (lf 12013838499) (lf 12013838499)) (lf 6241869901) (lf 3318163) (lf 12214517814)) (node (node (lf 3154468903) (lf 12349038624) (lf 3154468903) (lf 3154468903)) (lf 7315693645) (lf 6711509003) (lf 983140))) (node (node (node (lf 11074117765) (lf 981890277923536960) (lf 11074117765) (lf 11074117765)) (node (lf 15235342531) (lf 666609712812425228) (lf 15235342531) (lf 15235342531)) (lf 2007229) (lf 864776895462899740)) (node (node (lf 18143619768341) (lf 1144037459110969440) (lf 18143619768341) (lf 18143619768341)) (lf 1513262256791076880) (lf 3260715) (lf 102266124582956)) (node (node (lf 56628540137507) (lf 1130496974890811412) (lf 56628540137507) (lf 56628540137507)) (lf 1843419) (lf 3441003) (lf 139650460008506)) (node (node (lf 3959873587) (lf 137999715647524) (lf 3959873587) (lf 3959873587)) (lf 16040730801) (lf 622616) (lf 864791189785149494))) (node (node (node (lf 106507) (lf 119852807929932) (lf 106507) (lf 106507)) (node (lf 13356277897) (lf 936849886958714892) (lf 13356277897) (lf 13356277897)) (lf 3318163) (lf 9371900838335818137628)) (node (node (lf 10404368996933625331722) (lf 134699301470216) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 9003002018649834291348) (lf 3277119) (lf 837764093791649836)) (node (node (lf 58827831877675) (lf 137999715434518) (lf 58827831877675) (lf 58827831877675)) (lf 15772442819) (lf 3219847) (lf 835660)) (node (node (lf 12886417590) (lf 1130512369261789222) (lf 12886417590) (lf 12886417590)) (lf 2056439) (lf 1008911876090232856) (lf 981884781036519478))) (node (node (node (lf 9961593105863934033926) (lf 1053958868151484500) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1663051) (lf 828753601907441700) (lf 1663051) (lf 1663051)) (lf 3162383) (lf 12885426216)) (node (node (lf 35736342732817) (lf 1130517864806744072) (lf 35736342732817) (lf 35736342732817)) (lf 12691792317210438565912) (lf 3178833) (lf 1053936877918847020)) (node (node (lf 24741897609229) (lf 138000118136858) (lf 24741897609229) (lf 24741897609229)) (lf 61030076604459) (lf 12885426187) (lf 15704342614)) (node (node (lf 12685107373) (lf 134703329247300) (lf 12685107373) (lf 12685107373)) (lf 8121147495) (lf 6711590936) (lf 8633941019886220738618))))) (node (node (node (node (node (lf 155659) (lf 102261292892218) (lf 155659) (lf 155659)) (node (lf 864795044787617948) (lf 138003206307928) (lf 864795044787617948) (lf 864795044787617948)) (lf 8523800631) (lf 123153356161048)) (node (node (lf 3288473609) (lf 1008922872817385556) (lf 3288473609) (lf 3288473609)) (node (lf 58829979639883) (lf 828755801064947750) (lf 58829979639883) (lf 58829979639883)) (lf 3178773) (lf 15033172008)) (node (node (lf 10625756950164750401552) (lf 1130484879725854732) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 50033349713947) (lf 3473749) (lf 981879283478380588)) (node (node (lf 103915460059301) (lf 138001997414426) (lf 103915460059301) (lf 103915460059301)) (lf 109412288167125515646877738) (lf 15033171979) (lf 14630568026))) (node (node (node (lf 2483101701) (lf 1053944574500454458) (lf 2483101701) (lf 2483101701)) (node (lf 106115490054320) (lf 1130534362313244752) (lf 106115490054320) (lf 106115490054320)) (lf 2056411) (lf 119857237147676)) (node (node (lf 85771907383428) (lf 1008926170010091610) (lf 85771907383428) (lf 85771907383428)) (lf 44535388872717) (lf 3211553) (lf 116554944118824)) (node (node (lf 12013887651) (lf 1130514566540247052) (lf 12013887651) (lf 12013887651)) (lf 6241820749) (lf 3375461) (lf 139650191573046)) (node (node (lf 7449600047) (lf 138002668584992) (lf 7449600047) (lf 7449600047)) (lf 1941677) (lf 327704) (lf 139653681234026))) (node (node (node (lf 73735) (lf 9371927879724791709760) (lf 73735) (lf 73735)) (node (lf 14295802051) (lf 828743704692031500) (lf 14295802051) (lf 14295802051)) (lf 2089087) (lf 85767678951452)) (node (node (lf 48929945346057) (lf 16845283360) (lf 48929945346057) (lf 48929945346057)) (lf 6107619411) (lf 3211569) (lf 119858310889516)) (node (node (lf 1368226) (lf 1103489670777962516) (lf 1368226) (lf 1368226)) (lf 53332287299617) (lf 3391859) (lf 123158187999296)) (node (node (lf 34638307680279) (lf 1103496268921569316) (lf 34638307680279) (lf 34638307680279)) (lf 974947) (lf 819224) (lf 864791192066850870))) (node (node (node (lf 42334217805837) (lf 1053962166686400588) (lf 42334217805837) (lf 42334217805837)) (node (lf 14564253833) (lf 828753600833699860) (lf 14564253833) (lf 14564253833)) (lf 3211529) (lf 981870488727535644)) (node (node (lf 18143888236557) (lf 1130494775062216712) (lf 18143888236557) (lf 18143888236557)) (lf 1777753) (lf 3522881) (lf 9371783753541599313964)) (node (node (lf 102815948431523) (lf 12349038614) (lf 102815948431523) (lf 102815948431523)) (lf 107598678076771388835266596) (lf 3473789) (lf 119860995244116)) (node (node (lf 34638576115739) (lf 138000118300714) (lf 34638576115739) (lf 34638576115739)) (lf 2056371) (lf 6711509016) (lf 1144014369366769718)))) (node (node (node (node (lf 548899) (lf 1144016568389828666) (lf 548899) (lf 548899)) (node (lf 69823350956087) (lf 138002668585022) (lf 69823350956087) (lf 69823350956087)) (lf 17114783927) (lf 954848888546983964)) (node (node (lf 5436219409) (lf 1144030862041350228) (lf 5436219409) (lf 5436219409)) (node (lf 129207314768067) (lf 891813892429758502) (lf 129207314768067) (lf 129207314768067)) (lf 3211543) (lf 983080)) (node (node (lf 2885984291) (lf 134699569905676) (lf 2885984291) (lf 2885984291)) (lf 104576584816600607743361050) (lf 3277145) (lf 1053936877919043628)) (node (node (lf 8707709976289488486540) (lf 138004682096666) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9224444023324234498218) (lf 15704342539) (lf 15033204832))) (node (node (node (lf 4630618117) (lf 105558888251456) (lf 4630618117) (lf 4630618117)) (node (lf 4765294659) (lf 101164196823048) (lf 4765294659) (lf 4765294659)) (lf 893021) (lf 128653330300956)) (node (node (lf 116558702747780) (lf 1053962166686482522) (lf 116558702747780) (lf 116558702747780)) (lf 7449747535) (lf 3227943) (lf 1008926169741606952)) (node (node (lf 11544076450) (lf 137998641578004) (lf 11544076450) (lf 11544076450)) (lf 15101305051) (lf 3506533) (lf 12482953274)) (node (node (lf 91880723694654925561987088) (lf 1130494776941264932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 69826438324303) (lf 954857684640038936) (lf 8043618185729653817398))) (node (node (node (lf 1122313) (lf 1144019866925072448) (lf 1122313) (lf 1122313)) (node (lf 56630687883331) (lf 7453151215494289850380) (lf 56630687883331) (lf 56630687883331)) (lf 1720444884832141374) (lf 1053928081825824796)) (node (node (lf 48930482233353) (lf 138000521404464) (lf 48930482233353) (lf 48930482233353)) (lf 48933972254741) (lf 3359031) (lf 128654404042796)) (node (node (lf 26940786663461) (lf 1103500665894404116) (lf 26940786663461) (lf 26940786663461)) (lf 15101305049) (lf 3408249) (lf 12885884992)) (node (node (lf 11437512784544503578646) (lf 1103478676869480486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 811059) (lf 17046683672) (lf 1053942375476985910))) (node (node (node (lf 95118293049477) (lf 128649974808652) (lf 95118293049477) (lf 95118293049477)) (node (lf 1777861) (lf 118759604551702) (lf 1777861) (lf 1777861)) (lf 3326217) (lf 1053928081826037788)) (node (node (lf 121506572181645) (lf 134702523547656) (lf 121506572181645) (lf 121506572181645)) (lf 66526963769431) (lf 3342661) (lf 8265006130714777223212)) (node (node (lf 128654404575394) (lf 138002265882646) (lf 128654404575394) (lf 128654404575394)) (lf 13208400242012121219110) (lf 3408255) (lf 128657088397396)) (node (node (lf 11585104751532957843482) (lf 134702523875376) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9224480056518695862450) (lf 116554944118808) (lf 9371999931821271629878)))) (node (node (node (node (lf 1597573) (lf 981886980059775034) (lf 1597573) (lf 1597573)) (node (lf 11732696719620923932718) (lf 1103500669115629636) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 206716307144792) (lf 7822194192156302082076)) (node (node (lf 3422740499) (lf 123153356161110) (lf 3422740499) (lf 3422740499)) (node (lf 128657491845314) (lf 1071957877524906022) (lf 128657491845314) (lf 128657491845314)) (lf 3326231) (lf 1053944574500093992)) (node (node (lf 6644129827) (lf 1130494775330652172) (lf 6644129827) (lf 6644129827)) (lf 1810525) (lf 3473755) (lf 105565330604086)) (node (node (lf 3288719399) (lf 138000118136864) (lf 3288719399) (lf 3288719399)) (lf 7315742821) (lf 981886979388424203) (lf 139653010145376))) (node (node (node (lf 10000343173) (lf 1144019866924712000) (lf 10000343173) (lf 10000343173)) (node (lf 13624713411) (lf 828759097586614280) (lf 13624713411) (lf 13624713411)) (lf 2056381) (lf 8043600157037493141532)) (node (node (lf 10256777027746147745798) (lf 1053965465221365856) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1712209) (lf 3522857) (lf 8053882920)) (node (node (lf 11544076420) (lf 1103472078591655956) (lf 11544076420) (lf 11544076420)) (lf 15101304989) (lf 3457383) (lf 12483084346)) (node (node (lf 12953460909) (lf 1130500274499485732) (lf 12953460909) (lf 12953460909)) (lf 1958125) (lf 12214255640) (lf 837769594302578742))) (node (node (node (lf 9740061023700435124228) (lf 116554944118860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 14027382981) (lf 828753600296828940) (lf 14027382981) (lf 14027382981)) (lf 3187075) (lf 8265096193911231774748)) (node (node (lf 50029725442067) (lf 1103463281693196296) (lf 50029725442067) (lf 50029725442067)) (lf 9003002018649834406084) (lf 3391803) (lf 819749695282135084)) (node (node (lf 1333091880732508196) (lf 16441933846) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 6913040483) (lf 3506553) (lf 14630469708)) (node (node (lf 135252279746738) (lf 101166210834470) (lf 135252279746738) (lf 135252279746738)) (lf 2007267) (lf 1144016568389681176) (lf 1008906378532274230))) (node (node (node (lf 11544002701) (lf 1008922871206690900) (lf 11544002701) (lf 11544002701)) (node (lf 1712265) (lf 101166210138144) (lf 1712265) (lf 1712265)) (lf 3260685) (lf 94564711235624)) (node (node (lf 990895282651824268) (lf 1103489669972656136) (lf 990895282651824268) (lf 990895282651824268)) (lf 53332287332377) (lf 3195211) (lf 94563771973676)) (node (node (lf 1417261) (lf 16844587034) (lf 1417261) (lf 1417261)) (lf 59930564976683) (lf 11543085067) (lf 15033172054)) (node (node (lf 1126003273486450858) (lf 1103496269726875696) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 2007253) (lf 1144030862041055256) (lf 8043645209526441345082)))) (node (node (node (node (lf 106663500726404) (lf 1008908577824047162) (lf 106663500726404) (lf 106663500726404)) (node (lf 175926223028272) (lf 1130517869235929162) (lf 175926223028272) (lf 175926223028272)) (lf 1007707) (lf 105563585773596)) (node (node (lf 10182728842672787832836) (lf 139646433263702) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 59928551710789) (lf 936859785516154954) (lf 59928551710789) (lf 59928551710789)) (lf 3244315) (lf 123151745384488)) (node (node (lf 15235063971) (lf 137998105034764) (lf 15235063971) (lf 15235063971)) (lf 6241869853) (lf 3408225) (lf 119858981978166)) (node (node (lf 4228243499) (lf 16844832800) (lf 4228243499) (lf 4228243499)) (lf 7315693613) (lf 139646433067019) (lf 17046683748))) (node (node (node (lf 13221601413) (lf 1008911876090413120) (lf 13221601413) (lf 13221601413)) (node (lf 14161633475) (lf 6051198665889813790732) (lf 14161633475) (lf 14161633475)) (lf 1941725) (lf 8265006121918684200988)) (node (node (lf 13745439023113) (lf 1053965466160939104) (lf 13745439023113) (lf 13745439023113)) (lf 1843409) (lf 3309867) (lf 105564659515436)) (node (node (lf 88858040197222780681601030) (lf 1130500273425743892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 2089185) (lf 3457387) (lf 12885524544)) (node (node (lf 12550856883) (lf 1103489671851704356) (lf 12550856883) (lf 12550856883)) (lf 1941713) (lf 14227767320) (lf 8043645207327418089526))) (node (node (node (lf 221195) (lf 123151745466444) (lf 221195) (lf 221195)) (node (lf 14564335815) (lf 738671705165398036) (lf 14564335815) (lf 14564335815)) (lf 3514795) (lf 85768618557468)) (node (node (lf 10404369013426366930954) (lf 137997836353544) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 48934106488855) (lf 3350935) (lf 837764094462738476)) (node (node (lf 90067113590792198824411146) (lf 137999849668630) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15772442787) (lf 3375485) (lf 15704342604)) (node (node (lf 12886417590) (lf 1130514568285077542) (lf 12886417590) (lf 12886417590)) (lf 2023651) (lf 105561169854488) (lf 981884781170737206))) (node (node (node (lf 1140957193) (lf 116556286312532) (lf 1140957193) (lf 1140957193)) (node (lf 50033081294923) (lf 7453250307880231714852) (lf 50033081294923) (lf 50033081294923)) (lf 3211535) (lf 622632)) (node (node (lf 53330676293661) (lf 1103500665089097736) (lf 53330676293661) (lf 53330676293661)) (lf 15101272277) (lf 3260753) (lf 1144008871808434220)) (node (node (lf 11068532857727317475340) (lf 138000520839194) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 58830516477995) (lf 622603) (lf 983126)) (node (node (lf 12685107357) (lf 134703463465030) (lf 12685107357) (lf 12685107357)) (lf 8121147479) (lf 6845808664) (lf 864793391090106426))))))
set_option maxRecDepth 524288 in
private def p18841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f40a181b9076a05dc0b0815f075a07a450a49b7818602140238b5300be2da424684930ab615042328483096212f45c9815302a225cc5bc81b916a205dc4d98113033a0eec0b0807d02860eb44e54973884610944db819d00fa27cc1da89f88417086c21b843501e6082c5a9805f086e10d4079804701862d4c5b4848d0ab611945c9815102a612442a5849f012a038c06d8b7d12e626da5becb7916a226cc5be89bc9727030c0428047084610940008053032e06740d28027136e2de41da89ec96a7030c0428b530002065c0ce897f16f225f25a9c15302a22d4a5c8cb33020d2d4e5a9897e8417038c0618085008e109c212897b00be02545b48493092215042a58483093e036c06e820b052a277a105c05f07ce0f740ed89db0fde082c143807c971f067c0ca89f0963b069c4f64af9843a06d2578c42508522bc409f8b1d12c11256212842915e204fc58e89968003011c000851d096604fc005800315f10006023846d092a00023f0c427084610a43f0820d0f5d2e364d28acb13452e2e4cb817313252e2604280890782269a5c3c07d08fa156c26281b4970b25c41de89749707086c5c0c17703712dfe4f881c912c52df604a806103d2072406d8b69162e127a581c7ef0ff92bfe008807d15fe11624dbc425085226dc58189e496f72dec4c74173823605ca5bdc1e913d913b62a584ec96ef2de44e681a116ed2de62128429030a05c24eec9dd16ef0eec4f14b29965201f25bac55d16e711fc03e4b0183d201f458080da813f0094023808501ca0154244809e96e327944b9c1e913e105ce2128429030605ca480c97312012dbe0f480da96db011c03f8b6c9273008c0128939120e263449f4b6d80d201545b5cb3508e92da604a80b496cf07a40af4b6586320b1c1854b63968e055c25a8554968f0fc45a34b61835a088a5afc20d043d2d3e2128429169d2d761dd89aa96b70eec4ba44d78ac6135a5abc047010a041405a8b17095124c62a084bc897f12fc4988b1916ae236a5acc4f304a52d5e212895512ee030c2e54b558a02137c23d4b5392f22d460c581b8931b062c59744e58aa2139225fc425097e236c2e58955018209e44c64b4f824205d225fc4250b9602fc4aa445b897e004428e845a969b062c03a4b4b882626a6218854f0ac6158225ac543096925ce4b98959019e23624b9c0c7018a237a480c9731352030c480445f88be14225a4c52106952d1e1fd84128a27158c28945518aa615425a2c2bf06a5140e2b18502958b0a5c506484d82ea279a3f7c21b084a10a43f78b4515891c4e212842910991bc6211842508521b94389820d0de121363fe87ef884610943f78209042621323f7c423084a1fbc10687c4968b083c3da444f880a113a5a1ca0d056628522b5c56d0ad62b62244c4890aba119a5a0c97d06fa262201cc03900b52cfe0ca819713992cf6211842507690ec60258483096201f41d88142967710cc13b83c29673109c21289eb159627a259bc54b095d2cd62a5846896670d141a149dd884e109415982b513be2b2c4ee40bb809201f458a80ba898f12e426381b09433277c1b68a1888e715742394b31884e10944bd898906da2b2c4c34abb87a610c455d854488c7118c2274af387a62bcc2934b2f807a01c2596c55d09712cae073807d00d62ca623e855b08e12c9e21b8435006a00dc07a4b2585660ad450c4b23890201f2590c54b09e52c7e025804d13b92c7608581749637109c212829493e7109c21282b3056a27d456589f28003014c00080b4898f15742634b19806e016a589cb1300f92c5e2a58490962b12442a584809627120c56380b4899b04640a341b380fa12140d9845d88ba1332588c37d12dd2c3e02f806112f92c3608c81309617156c2464b0981c60394038803b12712bb603e8aed08c92c1e2ae849c960b064c581c11b02e913c62ad84f09603127457fc55d08fd2bf6252810695f7124c2a084b095f302d40298af7891a156c2324af5894e15742444af38ada151229dc56f026f158c29d412f825e005409b4af1822604fa577c1af00fa1314576c55b08f9254e07180e501ce254c4958aeb807601c2574ca1d1596288a0a2c11902892abe557841095631134231c56b08c6157e2af843089a70fec558446188c2134a573c123024a0fba22fc45f0aad2b9619280fb06952b8e1fe841095b30fec56e44d595b2135222bc45709fa0aea098c03d02612b86203844e89c31384267c56d099d2b7e1d1844495bb106c2274adb8166073a2a4c54907a514162a985048933117c24c44d98a32149426c45118ada144256cc56d0a99142e2b6850a95af10a40f981f5038205ba1dbc3b708892b5620682f115a702cc1724ad184061112567c411069214862a885530a412b3611c8290959708e414b41f7885207f40fb4ac9885207da563c5410925047e218852b0aa6159208ec11d023e0fba562c423084a10a44154ac3846e0a42560c431043e15842b184e2957f0c7420f828507322af618484310a222aee2b6855e870b107c1cc828507092ae61f8841306c62ade2a785298ac614a255ac4310986150c2b34ab3883e0c74142830e9563104c2268aaf8a9a2ab62b6856a882b0fc41ff82f308292aae1f8840108292aa621081bd041207aa553c12102992a9618c8aa3883e0b1c1844aa18276055a208c3f10821) (ReplayFast.packedGroup 6 0x279a10bc087011226641de89a6836b0eec4bf4141828206940d389da8283278c0d18a14804300841f383dd0846109421481db12d625544af814102a605444b1895d02e625840f483bb12ea06d409d87b907561ed20dac02112be05040a9896312aa25ac0a8895d02e625840f484230852082c0da8828841710942148826836b00844af814102a6258c1dd897512aa25ac0a8895d02e6258402f81a312b202140238427084a0df41d7896f00fa2b2c14b848112da08b42a58b58828300844af896b12b20f9c1ee81db02821fbc0cb820b12aa017c0d18085008e06d4259851d090a01f41438b1b12dd06d60d18423085204fc104820f0d310506010895f0416255402f896b0346256404283e707ba076c0238427084610940da8141042e0ed44b1897506da25b4565896f056601f423e847f0ab6157423884b906a225840f4837d02c9085e4aa805f12d610dc0d4822b0e262cf44ba83ad0995082e21284290216044c0ba8960836b011c010896b12aa257c4ac80850416068c256855b098a085c0da8b7e842f00844ac808512aa017c4af896b0346011c259851d090a01f4257854b09b612ec23c835112c2044c0f4821702ca0ebc5ad435192aa017c4ac8085084a10a40b88b7902ee26dc484420b80be068c213842508522bc425984ad095e14742ad854b090a131426d807d042a07a44b0817502e200740bb8297035e25bc4b182b305562e12010c04707ce0f74010820b096213f40d181c903b60ec44bb85d700fe0d4424a8911095e2de42a5899709b6046a2ebc1c903460ec44bb805f008e0d4424a84b30a3a121403e8b5d0ba7109c21282b3056a2e321a8c1c912ee10dc212822b02860d443e2454782ee05c21d8c97702a2054c0e481a308461094214805f13322e245c5811303d21ee410a84dd0a820ec41da89aa89fb00844cf44cb834a011c0438b8689630084258899e897b158c2a383d28963086c105802107ce0f740e481db0fc21fbc1a889768927108c2148695041a1a4a1a8c05f0392068c023804f06a224045b484930a8212c425e849502a605444cc8b8b0372044c0f4848d82ee057a1a8c05f084e108c1a889a3091a22cc4d3448d808e109c2118089055a01f423e855b068613f41a282bc86a3017c02384270846109456589a506860a1c142834506a2269c044807d08fa156c27e82b8841700844ca4197884e108c21487e10412083c40e4143884e108c21487bf108e084c3fb407182ee2baa010c0710186021402380210416065c0a1898313e202545b48b57091a038c073855b123e119402a898d004e26f20a1c0210416065c03880c3010a011c21b84250852068c0008151099605c40a1809516d22d5c24880e301ce152c33984db045608540f48919131a26ca0a1c425085205c45878047097e25fc4be811307820eec4c5898f055e0df403e8b3109022cdc0a144cb8416030c0108085034600040a8819700e210dc21a84cb12fe25e40c580f3036e19ca265c0c3086e02545ab80e30ce608460db822a8417008403880c3010a011c4bd89db012a2da42eb8b570922245c07180e50a9624ec26d8aeb042227340cf811b83d20852010c07101860214214802112f6276c2eb89170236038c072893b15d608444e681e90996082c2e944cb92f6276c4e681e9086e10a41158728842305dc0238b79031227444d7819902aa009c0d78053166a132208dc5d7122e25ec03880c3010a1094214810500b212ac10881e90a822734265817502e22de408d817713a226bc0aa81ae8baf25ec02f807101860214212842901ce041402c84ab03d215044e6847702e205dc011806884172de44e681e900b2039449d81b715d5016604a805f094e036a010c0c3010a011c21b84350392008407180f101e60164082803b045612a42a5846900aa009c5a689bc804307240104071843601c410581c900b200860618427084600841a183450bad0086010802300e6247a2ebc983010a011c02a84690a9612a42eb8106909b1094214810b02262132459c3510685175e07280e7128a06ac48f40598186021407185d7020e12a42a5846900b1175e21184271665016621b843501e6038c0e4898301860214023805500b2009c0a98b7d16fd129e2138423093a15742538b90841710a421180710186276c104820f0bad06ae01d807280e3086c0618085008e082c339897b00be2da424684930ab615042388465090625cc03e8071135e009c029815513a206e45bb81771166245a038c085008e06ac02980210046245c4c6807113a2062459f41ab92f6017c10d8085035627444c681b9122e05dc4dbc023116525ce4ed821d13ba2742339c427084a065c339897f097e25cc4bc81730776263c14a8b4092e7030c0428423084a054400081a5076a263a339c197136e030c042804700be2da424684930ab6150423284830ce6246c4b9802302a2014a0cbc0c3010a054c0cb80008ce7011c0618b6909261504246855b08ca11c44db8085084610945a986730002014c0d28027076a2e4a339c085008e05440dc8177172a19cc0d283bb17252e5602f84250852042c0018175123222ce07380688ce7120c02f807d0962109c21184250852050c1da8b93075a0ec4459882b01b219ca5c9c9ed02e6272a5a9c04701862da42498541097a12c4241805f010a108c2128113033a)) (q (ReplayFast.packedGroup 6 0x1f2002cb3d000601c42138423084a10a4116800504322b2c5a181e9103a20641d780d505022012002c22d167a00840388253000605145a78b0f008e109c212807d08fa11fc2ad855d08ca127425c84f702be09345658375012a03840f4899f141a030c146800500a90dd64b5896f001e0a32126ca0b03d20932116cb3d004201c41298b4f021208b20afc9ab142a254c0f4817701c2002c0af400380e2008421384250006094c1bb837b00f62b2c59e8b4303d20dfc0bd837486ff25d4159896e80f701c40108b4f161e268c4b6807b0186129a1bdcb4f167a0422129c253033e068459e8a1484a72d3c4f38b3d04a50dde001807100422d3c5878047084e109403e847f0aba127425c807b15962cf402c837701b6002c04a8165162225d21bbc00300b211f42ad84a5084e108c0f4848480b312042a5849108fa156c2528021169e01644f3407b92da27a4505809516dd000e0018b3d00f60dd62e989aa80f700845a78071021201ec06c80e3028a2c3c02380e501ce0dd41598b1b12de252c49380c3131a2bac4e28177004e043c0af84bb0a9611a402a437581b2109421480d5050e09fc405410996720acc4f6400380422d3c59e800301af094c2564003967a03640718071028a00845a78b0f008e109c212807d08fa11fc240855b0aba152c23284a5093a12e427b8491045a093456580031356267c4d2800f06fa0a2c0b1806702ee01dc488400381ae0c7c06c80e300e205140108b4f161e011c21384190846039407383ad018612c45b482c706860d14084837700060dd41bd837d141a23440e54003818600845a78b0f008e0594001805486ef071420c88d3142a03543f7837f06ee072a1d6c92f12122634259424d81c6268c07280e71292248c4c68aeb091a270a116c021169e2c3c023807d0902152c248899712c2030c5b4817d838a052a06ac427084a2ba2038c24d00e22cf40108b4f084e109421480d5045a20644f38a1502fa0df4506422d81aa01c4116899f02f625aa116c0d70759035606a8071045a2cf40108b4f161e011c24a807d095b279c0d08a14892b01c4213842308fa156c2528485933e25ac0618b9082fb0084213842502f9035606a83ad81c601c41168b3d028a00845a78b0f008e279c50a899f03420394073807d128a247c23f898d15d615744de817708b212e41d6407180e2093659e8021084e10941d8817d849a0a5a038c021169e2c3c1168047167a094c03e84810a96124423e855b094a01c402c807100422d3c587822d008e2cf4129807d08fe157425c849d03d2121406d405980b2265a038c021169e2c3c1168b3d04a60514038817d03d212520bec99701ca24f2038c07100422d3c587822d008e2cf4129807d08fe157425c849d02fa07a407084858016057c0bb84ac82fb038c0108b4f132e039c0d5891880e3038c0108b4f161e08b40238b3d04a601f423f855d097205140d480d9090a05f42578003004e24e44d9891500e2057a257c021169e2c3c1168047167a094c03e847d0ab6119425784bf12b224d405f8054897f039425f892e895f00845a78b0f167a094c116804700fa11fc2ae84b901b212140be80e3095e12cc25f8073122112fe0108b4f161e08b40238b3d04a601f423e855b08ca030c02a44b392c224244ae8aeb091b043c24644b1808e030c05b417d81ce265c4c9810f02fa057a257c021169e2cf4129822d028a2c3c01d8495123112b60108b4f161e08b40238b3d04a601f4241854109ba051410ac14b0372071410d8214892b011c03e84830a82137423f855d0972051c0a5810b038a057c5c18214876300845a78351897e2d044c7428d86fa0a32144c1e7157501660108b4f12fa011c4b080c316d20164104810484a7067c58e424d803a051a116cb3d049a086658d81b082f7030c02c414582f627c40bd814513e62cf44fc400f833e07a4006800f01c20a240b2414580422d3c587817b13ca067c023807d0902152c248817b12fe00845a789e503d2011c21b84331332258c0618095016a01640e280e301ca039c49f891b028a0634575417b967a05ec4cf821900422d3c1a8817b161e011c21b8423084a10a44d585d300fa12044bb89970456152c0f488010ffa13cc1be822c843305ec4d58047004205ec5a78351133e2c3c1d8899706fa174c03e84810a9613cc116821912ed08b62e98047084e10941d589a515960a5c4d1822d04a508660f4817b00422d3c587804700fa120c2a084dd043207145a78437084610cc2148145132606340bc86e68397072c0e38aba87632c3c25f899703d20ec425c855d08fe174c03e43b1884a10a40b181ad0d2d0eb60108b4f13ce2c3c0238427084a009c087801102c208b41be8ac482f700845a7843708662cf4115835102f613340c641b1964a28741588a2282f700845a78b0f008e06c4061896b12c20eb40bd8179076105ee0bd83ac836300845a78b0f008e06c424a8023095a05ec1d6898301ce2db21d6c423085208741d686f103661bcc1d7898e895b10dc21a806501e600845a7842312fa279c4b080e7043a025402c8b570426190a0d8c047004e055402984690a9613240d88af902f2279a24ac021169e12144ae89bd12f2245458489b303d20162242c4cd004111e623e807c876300840618909161a25721d6c21d03d21b6a1a8cb8f0332) (ReplayFast.packedGroup 6 0x59620d844e82c710941c7415f884611520a2c42903e5050e1fb82d8828310941c94131884e0c5208dc3f705b9045e1fb82d6821f0fdc16d4109884a0e42070c4250719037e21481f881b710a40fa40d786ba007a05dc543098501f6100818c80f70664045821d035d01e602581c916d1016601d80a6805b24c425040218ab6126a007c091017a02d2001c00311e100160108b4f000a2cf41a84005801e0014001827711e9003e21b800f045600845a78423084a10a401689f5134a27ac10e81e910021ff459e8a2307561fea016c021001e10dc115800504ee00b2002c00f167a0012016cb4f0006109c212842911d223b403d88de801f0f040078a0d00422d3c4f383bb142a0df400188f5133e10d42128a0f04f209cc509835314120d1c14c886c801f0f04007807900420eec5118b4f13d6035c5878a1f02be0abc03e8059005901e6024896e805b11fc241855d0a8212e426e8b67005a2e02007c3bb00422d3c587800f078210d4213842304f202ea02cc10b028d00b60f481b70429003e5a780d70006109c2128429120623a4159837d03d220642cd800f0aba11fc03e83c102890086010802d167a0014001827711b50086010802d167a000c59d88f480432cf4016805900be10dc1f383dd08461094214822b0042277c4fa8a23134a012c10e808b03b625bc38981c90f561f240f483af13d6151c0d94021886e00b41158b3d07ce0f74212842903b600840b880db0312037c4ca88c7133226ac4ac89930392053c249807881bf05dc1f383dd03b60424182830700b2017c20c80df043a022c389828701c20de41b9810f1196257c0e58078821f012c0d940e193c6272c025814f15dd037e1f383dd03b60424183842913a2233c4fc8b7f00f21fbc55f87ad084608343e8407982120c141838419084610a406f871280430f9c1ee81db086e08ac02c8425085203840108995132e26ac4ac81c900f100860848305060e017c20c8423085208740458713050e04c4024807d0906150426e810f06fa0de41b988cd139a072401087ab0f921014144410f93c627b40e4811a81c31094214814316e22c0a06fc37906e61eac0f387c881b710dc219842508522c140b8407b83d208743fe87f7050a1fca032c03500b500b6212842900ca260c4c4897b00c6012c0d1807b06a2263c0b98b7902e20acc4bc890d02ee00b406d8197010225da06dc00311b60a8414d898504da262a03dc1a903690196001806500f609a447a407b80ca000c03d826911f101ee1dd814100ca10dc21a83e707ba076c03d817316f203cc134805f0006109c21288e711b2240c46f88e311aa012c0e482b3005a039c040863916560a1431b407b87ce0f740ed83bb00ca09a403d40bb86a60d0a032c05f163e0eec0d8814100ca28344ed8a1514162134119896b012a02ec1be89e701b605cc4de802d002211642ae847f00fa02044cf40bb93b60eec50a8a0b06da000c47a8437086a1094214810f104e03643378071963203c2032c3c107ba0eec1f38423084a10a403289df144628640ed896f03921ecc3f681e9041a27ac07087c280cb0eec0a083dd03622c7c02f842707ce109421481db00e201945bc80bb022e059406f89e1132a07a41be808d02c620620b2c1c902f607a44b04117884a10a408b807983d201e203dc00311d207a403d40bb884e109421489e312ea2dec0e487b502ca1eba038c1b1163e10dc21a842301e601c410b89e1122e265414d80bb01ce18d41098652842f08b410c821680e310a44f18975144e24ac03881c9053607a43d6407180be289c0388b9313560a6c041802d165508b621181c912e224244b6829b01760db41098872842f109c21282170fbd0866211842506da286c491829b0f9e0eac3e842178fd20a143e641e783ce112455d420b802a016a0cbcb2900d905ee0e4896d12ea04c41b6820a80f7000c212842911ce236403d8902822f27b446684270832108c212842913d2045c3d987df0fda1fa40f38307060a11241bc83731575059614287ac82c72dd4007415f943e02344d241458006237c04688fc820b08740824131826225d20a1c9f513ca0df44fc413186fa258208bc9ed06da273208ac07d08ae11f2087c9db142a109c2128a0b06da22c2084c197028503860db817081bf27345bc891681b7247c5bc89e681ab01f458a80b681770a6c21184250852202c40783ab101101ee0e4807986fa1ed2038c9ed16f224aa007c49d097213dc007402180be0082007c1e9033e017c20c8423084a10a41838305001e0df4145816502c620ac1d0800b021e045c08a81770892036c07180671576231459788c88003072400040598332068c4e84021812a072405d400588660f0a001c003010e0224002897f13162c6c1de83b0800b000c0428b1b134a00845a78997000a26ac1be8427084a10a44cf805903d22064141880a80b3000c042807f12222c6c4d28021169e265c00289ab06fa021c4cc8079161e267c0f48959012a01644c98119031604c202cc047004e043c22d8164800b000c04282168007109c21280710006261c5658b3d0761000e0018021169e2c3c0238427084610942148253167a001403d8acb00b2035424e855d08fe01f41bf8b4303d2207440c817b075e26aa06ac0dd01be02540f4896a80b300840388253169e2c3c023810900b2))) (q (q (ReplayFast.packedGroup 6 0x15c23f4c41b0fd1202e175877c9003005c09945218a420d8a263c4c708211ff61ad83ab06f50c16182853d06f11fee1ff87808fef0fec202877e8903120455547ef8aa22d1a3f6c3f107ea1dc23f4c1b50a9e2d1a3f0c3fb15711f7e08085a48bd70bbc2f547d188360fec22c47cf93520d8a3e4c3fb08021c9a3e2c79d072e1e9239cc421083a1ce23e1c1dd14091ee620d841d0f4d1ed617784588f670bd417b85cc8a870bec2a144f3887213ca03cc1a300f10d9e1cb83668d270e9434943d381060f4a226c02b0899143e18c830c8867020c219438781160e1a04fc0c9013d0e0e011838287030fc41c041d1866a143a091c12303a11ebe107837e8b0f07ec0a240ef807603ba231c41b0361117e22f841483ab06fc0ea4455872a0e8c2c7858908aa14f416e83590afe19bc12082430b02118c191831d0b0e1614057c2ff015d118e2c483950746163c22a821708c515d60968574815f0b2405747ad825a0e7c25947138032004c09941d183a2052203dc17900f51bce02080ac8c930c6c324436784860d9a324c329064e1922378c33502850af61a382bc8c730fec31c46db824205ba34cc60b0c2604b431544ab866e12aa34ac69510720bac424469585d20bbc41d469382d60632339c2ed05e20bcc443466f873a0c5229cc3fd06ae14e41b94643873a2ae231ccaaf06d118de107859a8c6b08342cd45d782ba2aa22e9c3ff0821166e2638b468adb06fc0a241978822065c2a6400789ea2c845638b23000e02da2b5c359072e0c1a000c1a3000115a61fd83688acf083456c4525873e14922b2c2c305a1158e0f382448ac307ec115455d866611122adc15302a22a02279c43d09e5154e02d80150299138627082208a9706fc2a4c1fd0289151e19c81168a8b103c0af4543820212041b14517849a145a2a0c1fb096d14fe2e3862b013a1daa29cc54f0a520c5229bc42903f61112299c359062914b6220843f01e6106620c80f08a570e7c09681ad03011496096832c8a470d5c1f98aba897f12fc1a5447f87fe11fa28ec54f0821146e12982d08a330ea41b045158752057a287c2ff022d14261ac83068a0b0a141844501881a2b6a27ec2c305da0b4a27dc323035d13e61428a7e89ef0a141bc44f382660642277c1b104320c5223ec47d06ed073e0e7846106e513ae21081b489d310040e7841108c311842ac44e7860a15c2245c48b035d129e25382d089bf0ecc1e144dd8a5206d41e5830689b704840a343ef824e04a41f744d38a26147c1a544cb810e022454144c9830a01d2263c56b0a99130e55b837286cf0d641b340c794a6031c51c44c1808202aa25fc283039508d6018823489130b3c24480548977024404a8a3a8913122405040d58092035225cc37702b62b2225bc1bf159112ce1ab830689630cd422240af866a045a054c0af002602a2257c2c9022d12b616e853c895708141d38444894f094c0e544a386320d2a250c5030a520c541e682d0893b0c9c12182a889370b2408741ef841a07ba24ac2ef0695124e0b581f689230f6c222448d8a421042245c50505a512161fd841081db0c94076448383fa1112228c31b08a11206272822088ff0bac22c447d849a06c223cc16b02c511c60db83c288d30ecc0af446387e610742af445580c6018422a445b8aa214f222cc9a9082103b602f805d01fe03b222bc551082111561ac837888a30b1418742b380c60acc145444f807e01ca007c02b00920204226800f161611c2226c0eb00d103de19b80f680db020c01782a700d9112e01f807481af0d7c06b44498036095221bc339088908f611e823b07dd04fe030819f160101e60e4807915f604fa21ac3050a2a0c22219c023054e0154218cb6b00d5106601d8074882f0a9c15d441387460ecc08442af863206ba08ac2af02290f9e117825087bb2cd402a43d3854e01aa1d8c347020d03be0778072875f0a2c57e4235859e028209ac23504a9047608e8134875b00d40394393823e0d9a1c8c01902690e360ca838c807b00f4039438f8a220c220bdc05315ee05ea1c6c4c702c10d260e5828306910e2620d84628573022415c438783322be204fc093013d0e0e02e8b6c8703106c269437f88362b8202bc04700ad014e023805280ab011c02a437b883a0e221bcc41d070d0dde20e838286eb10741c0430d883e0c32184c41f06110d961f9836486cf0fcc1b3413f809604fa036c05d00d90586030816081bb017c06e406980ba01a2128c04d04a102de02480b68173012405c406b80ba01aa169c3f505a50dce1f8841286d3106c22541eb884207aa187c41f061d0c2e20f830a83e310840f841ef884207ba0f6c42103d90d8e1f8841685a30fd41684361883611321a8c41b08a10cb61f98368862b0fcc1b0430787e60d8a182c5530a910b762a9852a836b158c0da42db8ac613e216cc56309810b5e2b184a2851b152c245428b8ab611e2144c4e909cd0a1e27484b68507149429142818a4a1462129c5250a1109362a1853e8467150c29b422d8a8613ea10cc5430a59065e2b68196842f15b429c42158ada14ca0fcc4df0a0107d626f84ee83e7150428741e98a8212aa008c55d0021079e2ae84ea839715a421841b58ac210c20d8c567086106be2b28430832f15141e941898a360cb2008c459002105ee04a80b5809202d20b9c41f16c9) (ReplayFast.packedGroup 6 0x35606a8007001a094246cc8d90c650c461888ac285a70b0c17582d289ab2aac26a8aa893e70bfc5a246f185fe1bc249fc285073224fc18449f1858e0c2a073c0e7020d27b620e8399065606d24f5c16b03fa27a6039819093cf090c299495992b21dc23bbc3f70eee1d923d9c089010e27da3bbc7b30eed2796343878f025a1b224f1c18b025d27861fb876893bf2bcc18a49dd87ee17043bf89db85f21d9240ec35709dd17f60448982870b0be42fe430d861a0a141c283cd10390c361cc8285063a0c321b7c40b06dd10de1fb8205086d1286096856a88c3128428e41cd842610040e68461168d073609d81cc925f007400a81ff125d27461fb8427066211124e6c03500e90e3e18d82c506b2090c3378285071d14161638504821f0ce4087409185be02424e5c40b027626324e2c12d0f39270e391812d0d7526f60138054936f025405b49b3812a03724d7c20301e50fbe1f7816c8047008c02a41ed837a07b20fac1f508f50ec604683b0815700dc05542398472095203ec3a700f926ae15582ba88af0bbc22b44e789ce2b724d4c31f0369269e1f8832b0fd126261ac8219049a26241834211840208424c3c2eb130e12124bccae70291074e012809301ca021406e897900a9048e0918255047a00740e98148934b024c06e412982e205b409480e08913009424449a38766058a4cfc3ed028926661f18918932f0c8c0da408f811e088a4cac4210f6907360de81cc93270ce4568498f84de043a4c6c1bd041207324c5c3970a5204dc2598989901e04ac0ad818c930f153c281856488f30e9423c4091817a02424b7c39712dd254e1998130901f0e5c4a946938716203a299c3970a6512be0fe8692889b020422643dd866212ba060c0c107b926160248b12800f0124003498380520152473c3f311cd13761f984dc92ff0c740d7497d81ca0a6453d491181fe0c941a541c3838624424bdc20d0711129e18d84a692f32c1c23340f7840603da427c3230f691fc63f8884e92c70c8c33f485585f62152201c40312c61d9a4bbc42903fe1c02263c20d098d25d60bc821e92e71b0c19386c091270c8c3cb4883841a24c21a6c3210699210e09d884287a700bc1e94091812202da43ec9730da10df61be8160847f08fc14847f1905a08243f847ff841a088229dc53b1126220a3e3c87d0f8d156e3ff8a310ab629f24b9c73b02ba1e923ffc97512e51f1e3ff82130f8d25d60aa814f146907ae10681ea92e72a242ad8a3692e3010c055487d841e08343db480b86e62d1c3fd4381841a0e023f7c3a5040a1094380c337088917ce3f785688b63202c2f945af8b5e0bac17c85b08b5f1c0417985ae8be721f417985f292df0d641ba496d816629ba4b5c20f043d258e18e8752927324e42af453b858a14ea44ac60505e6225228bc5171565258617782fb0bf91ed61f887b492bf0c8c3ad48db8166259a186c3750a2e0c32284c397025a14222b8c359072e236a263c3fb098d115e0b284570ae12576193875892b3090c3b0450988222adc284438f871e149a357c69f063a1aba269c31905e2134c5524955813603424a9c35906ed252e0ff8ad69293107c20e88ae86df04ec1b74945863212fa49fc51706e908f611e8254909b0fcc426493d807602aa49dc3f10fa124e6288830a926b040425f40f5807e03d2464c32306421d4a1a8c1b50ade0d42444c1010445195e46486568bef222417d85f6926306b410f492f803e2b22495c2c715a9249e20f841d0f11248e20083ff0e39247e48f85c505e61dda48fc2fb05de17023e7c3f10f9d070e19183190ead07060ff856c803f07040e1801e923710443dec40107fe1ef2300c601050a178a11bc237052512e61ad83ab097124660ff8144894f107c2534917874e120a48ac39f0a7122ae191831910c9199e33388ab063e19aa333c319064a199a488c759063a1e0a486c79106321e1a484c78506321e3a481c9030c520c7c3c1490386320c94313445987e211621bfcaad06fd18fe4818323064a193231ec63d10620cac31f463d86460c9431e461186561842481c869065619a2480c8bb064621c247ec8fd0eb20cac31448fd86460c9431048f98eb60cac31548f586620b240228041021d23c60d68ac088e30e9c23848ed875206a41e148e9837e037a261c397098614ca29dc2c710fd0da6465853b06d1239e1cf81b48a37146c29748938586224a471c31b064e2192201c31b064e1d5a1b4c3ab08060da2253c2c5094d237e12184a091b704b455c48d9813a173a22dc45b06e923561ab83fd1571129e1fa84a691a703fc07c85c491a30ff41b948cf864e0ca431042b7856e23361d483c291970d6c1d5837491930e6c1cc86c08553019c154486f848619ba16ec1af05ba19ba387c32b0ea51bf60fd856c8caf195c1cf839d0df9195e38783a110dd192e32588c90c8a0c8c32b48c9864a0cac42a464b864e0c84194864a8d2b1a5441f48c785d61dda462c399072e21a2459c399072e1932458c39d0a7120e641c88b8913b0e5c0da484d883a0d641cb811f823e0c1a241c4290905211e2028388891b12341a5445787f6115a26cc3f107e61e72240c209090107c626c81f08f6b0ffc3da483b8036005c055483985d22272415c1e513710d86203820f06c1209e129852e903b145c187480f82ea007414b47ef8fde)) (q (ReplayFast.packedGroup 6 0xdb63be87a5082a0efc1b644158682249a1dfc39d0ebd0db60088793069e1ed21b5cb490ba50d3e008879306461d7a185c1bd0a010b9618f80d912710b8e19388de849f0fc43f440b181622bfa0e3c35706dd0446179896c816b0ca404e845f05a5025e1fb84b080230afc0088051882a1df2008c34f0f4a0efc18585ed0a9a142c5568555096a153c1e181a907e21a3419e833f124e1e243d3877d058e0fec56c82e305ca0ad40d3858d0b1e1e841b5836d049e12f40ac8157012e071c013811115fe0044028848f01690d3e1a787a486171e941d4830b06a60b9c1a7c33f087d0c2e3d28317066a0cdc197834f0ede18bc3af8789058a1df417585ed0a9e140c289856505a62a8c4be830a887f18e43d344158f4a0bcc2e543bf882a1e943be87a70ebe1e6c1df82ff0ede090c1938986877f10fc1df44158ebe0cec3c4831d0efa249c3cd83f3072a1e940da854f082a172a1dfc3bf06a517b62e9877c823b23d408e44fd8a52140c183842f09f90606033832b156a06022f5c2bf0601154e53b8a6d018628d228bc2850a2e0dd22a4c35710dd122e1fa848a8a5b100428cc3f1169513ce21081bd09790aee15682ba83eb00bc12281f500d50d561aa83c70a32058a25dc2fb0909125e17785d2891308340b241d38192074a1a4c3b30a890a7e14c829f0691032e06583b115ea08d223dc09309110f2e0d783cb062911b61ce83991185031e10080c688bb0e841ce870686fb0bd422c42f7874e14b20c8c3a502d607f40c842d18f0a1a1436387ad0f0d082e2128ade83930f2c55c41a187fe1dd20bec20501e103461b180d10932155a0bdc01b002e029a0b7c67302de0be417d887682df19cc44b867305ee21fa09ac1350c0e17d41748602826b04d446385ec826b0bd42f541238bc2179417a85e881430a34050412185d6037a08cc3a5086d037e1618243064e0b42063c3a713a102e61d2816b0281021e101822a80f705d42a4816e80ab152436d80de80a702140678054809706841be4007800e0942000c00114a2012c03d84f280970004528804b011a28f2025c07b149a012c1348a288097012c0298a4103462922025c07b149a021c02581351495012e06380531482012c4c1846502320a2a043c07b04ca293203dca39000229441568053148201ec5298a3d011a292451d84bb0346072402f8985018609e4514407b947a0004528808d092e03140298a4100f602e2000c00104ee28a2000ca4914721ec40298a410002054c091400180a6290400080870245046602f8a3a80f70724524405380f628e451e820b0aa6014c52a8a3904d20484526407b947201ec51e4053828e005402d8a3d145228e4061805280f728a403d8027099a28fa03dc7b100f602140be817b147501ee51c8119145201ec0618a3c8417031423d4121838a28f40908a5114921bfc045812387822912090c08d0dfe292208cc20b028d01ee51c81231479014e5248a3d0242290c51481190f8228fc013808500a611b422e807b0de51f0651f81550de51ec651e80c31471048e0be8a29010a29244838905099a28fc0aa8a45148e0eec52a86ff0246293237fc1a7056a28ec25d805f1309125e03481f9092d1bce1dd8a448b67066414544f38556293411c8a4e88f709e45294013883a004a226c5b3082f0e842f34383873e0e7437f42bd873a16b20ecc2f905f622120c5c7e7109608244124183829a1f0410987f8829b083c10687b081571f1c3f8406d95561f9a00cc8eb043a23ca009c41f08422062007c1b703ca266c00c801307ee06dc00781c5141e02ac1e081b7001e07140ee894102ee01b448e8019141e280c4b2844d08f607e423b81e901d602040ee80bd07621f0c133827113fe27f4156841680db06dc00781c5003201b2007c00f036e00645068015028d04360a3801d04a902e616f80b880d30ab415e400f80d206dc0f2801900260f541ed83f7036e05dc0ec8a0f123a259400780ab128101a600c83d507b606dc03481d900db01945074069836e079200cc1b703ca0fdc0098069127a06dc4cd89e1003202241a28185074e032404289bd08d611bc0f481f9020e038c03640898eee28141fb830080db0f5c227807313fa005c1e083bb1406058c1498473140101a60868089074e10f400c8027036e05dc0f2806d029a01a423a8b3500ae05444fc89d4829b07941fb80e3015205344f0410d836e0794086414d81d6266a036c1e5123901160f28a00803306dc00c808500fe26445a8890e8033006400983f7036e05dc036882b008a2684490814d0706038c07586f3128d01160c184f307ee01141254019803201b60db818b105500660db83c1003200a4009843b087a0fdc03689291226060c0a684f300aa11bc0fc8473124a0a44181890b01e6074c379890488e70a644d5406d802606dc0bb882b00520fdc0a680550706119c07180eb08e61bcc036894c829b0fdc06484c113c100660f2899a802706dc0f2801312ca006403cc0c3133500664c087131372004c00c8078821b0f04501407992ca0f541ed81d713f605344ea8151021a01e24f0c1e512811dde4f087768027004c0db8a0c93c30fdc4f082e905de1dc24f0ca0b13c1283e0ee88ee941b016c4fb4a0b85d61e52504cb55057527e626d84cd032127de0f288ee89e7007400b84f293eb02244de8983137d) (q (ReplayFast.packedGroup 6 0x10442a7863d072e107418081110b8a0df42df463d90b61d92088c1e30221175e20084110a9e14a42998241095a153426784d70c7a1f4c4a5869f06db175c1b686bd0a1219ea3e9c205074e0f9231ec4ad080210442a785290ad61564144854d099e135c31e894b0d3e27942eb836d02021af45b0867a8c7b0e5c20e87cf080210440f188510fa618f42e283230b791f4e2a68aad0f5e1e0231ec0b312d20efa256c749080210442a7888d0e86140c31e861f0b7612b43a0463d8c7a1f4c3a1463d911a18f41cb841d0f9d223620084110a9e14a444688928f871f0c50384aa91271d242b5867d025a1afa446c401111a1d241d382050822153c28185290a6609041f287430e7e04843a043e5812e0f940e8488d8e92100420e839711031dec28c487990f21e5a43bc62b13da1d6a42dc2e30ea91f7e46987de8fa7077c3e985ba90a7171c1b687348d3f252c34f485188460efa28bc6250c3e16941b6861c86130bd418441c9878a0722058c04901610b9621082e488fb107423e43cb87e60f2a273c41b09cd0df6190837c81830094060442b8732145a0e4c42b039111ee066847a8b67022c2d94819874a27aa186c31d0619175e2d485d70b711f7e3ef862890230c7c3ab4807874e025a3f2c29310ed010e021824a8fab0c7c296417982f2203a332c7d50cca0c7432747d5863e0cac43347d385fe04423afc96111291a8e4b186868bc3178417988508cc71d74193876c8cab0bfc123c3dd10ee091c14946498cc60cac46346458c8a1a8c3ea464585ea0bbc3e9442d8c9210b4195831f10a510b621686490caa191208dc4290ebd0106124804102351c3e20083fd0fc91a8e17587d685a714fc16945f7903217da34fc0110e861cbc36285d70e391a5e210841d0d2d19664718857063a2202326c811064e201a2f7c64d112619620ecc1d90bdd1976464895d0ed1194e43883271119089e0f082268c23184432e83270ca51846194832b10b51836308869f064a1832326c329064e1932311c8cf0e1e188a307c60f06521a8a46fc5c705e61de2182c1bd060900f601e818c8cc7198c18e864c918f0c7c432481f903e0c8c403487b865e04c23bdc74706461cfa372c421083a1b9234dc3ff07fa1dea307c69b0656183a351c3270c1919ce33986a290f31ccc106874690330bd446345ff8732004201ec03d031d0e1640c838510f117c62ff887b05e617c22ffc2f905d617fa302c3a90a8917be30282f50bdd23661ce899691870cbc22248938656215a442c3a10d951fa621087e88833080c1998418825304a40844419883226ba43bc2c9066204c232ac31d0ca921560e1893a8d4b224c3b146a38d460bbc352484b8cae06d2416c3fb06322b3a415c82b0b7e0bcc3b2482b85d60be42e0411d85920472413c42111cd06061d0818090330bcc17585ee823b0fdc213811c8fff106c55847f18836107446147e9883a208a3e8c36111da25aa3e3c39713110dfe0ad807c8427084c1bf44eb89d6153a21ac2c7086901560df805503b51f0623483e302890c160ae8304861f0fdc4c941f1850a0b1c06c81f1061d1d7e1df83f7067207fc3af47b182ba203a3d3c527042e203a3d2c3250f69138627087a505360a6452c47a595360a9c52d44e194ba2a7c1508a9c8617082408084e1061519be1ff85188a6b0ecc28dc47909d305ac1f581f686df14d41b743c982d61e6a0c4c0f9044503a6101833304160f542344095837a07b410484e90442025407480dd00420622184c32704860c241e383c90a3619ba28ec2e30a391e860ad843e8f37104c1ae843e8f270c7449f4313850a0c4a3c4c3fd0a3112460fe84908efb07fc4cf895281bf21bc41380de86bb0d74148448b883e2af2068c2f301a10b0e161848a8edf0e74379414f829e23923afc20b12951d36255807485db0bb42b24707865e082a24dc33109351bfe104897515511bce20f897e86d70bbc1b54309873a0c2216ec39d06ae0b7236dc39d0a311b3e1618ad28d570b544b8468d857e0f0a0cbc2c3032d194619a89f281eb010c07a449188520e9424884928c8f06f439041d589b60752256c329013a0b4a189c53301ab12b44b74009916e057440f400781aa0024003421d862608fa0b7c2ff066a046a09ac16f026906ce10e81b28c8b191432886470c9210da339c2eb05ea1aaa308c3230c21067620d842110590586089819d02c118e6348862f825a1b4a303c78105d61dca2f6c061032a2c8a2e9c39f073a1b022e5c2c701b2145a2c7c2050c61163620f84210e61141606c81ec8a030a0c48844bb841a12ea272ca851532053c54a44bb844213945a340ad91b21dca00dc01b002e02b2258c4a9162e26da253c5cd0c6202743b841ed841207b2247c0ff0ffd075e1f581d683470be442a419f8f1e18ac07f87488317068c0cf8a868307060c0c5416584260592171c39d05c50146080805080d30234034447f863a1412230c2ad07cd008e03f802280fb06dc03e445f81ca269221fc3a3134510de1fa847e882b07ec56b40e78102039a1a7c1ff040a05b2184c32304860bd4230429f8396129c140829f061101463ff84e5097500461a787a50efa0ffc008879305de1234028874d00221e4c08085ca877f0e9c21b436d84120c2a068c0b301a101463cd805107e60d3c3d2836d0f4e0844367839f0fa1) (ReplayFast.packedGroup 6 0x195c38780d2832f1c3c4a4851880ef01dc0908225032e151419d83a903e108a6163879283e31b2c3ad862b00221cd41868784832f01dc11286cb0eb623e431580110e461cd40ae81bd032e1de40f886550f09065e03b82250e6a1c8c0de80110f320d6c38787e90ed61de41f882eb032d08960fd86fd03c208a203bc121074601dc21186cb0eb618ac03382d3012e0d243918689076604943cc86450276089452b42d382420d24491877911f21dac17584110a9e140c169449b8cb2146201fc819007e189400b849b09d214be14880b889f7090c3b944a18ff6146215bc569056e20b2226c1b7010d0486108844d09420e0c34887630c5e04843cb832304a7072431385188243128422686510d221dcc369876304861494297825302421e02250c60f089a13ec343839f168e153c20d83f10cee19cc19c8203094119ce5a3854f083619ca343c6510c1d12861fb8b470a9e14a425086ac89f72d1c2a8841b07e21b041ce865109f61b22307c44d0d0e183c331cb470a9e197420d88e68c1f1a1c331860e8ceb1d74121876c8cc72d1c2a785290f5a106c33188e6889b1e7c36586b507ee113410183390d1a19443ad86750f1d113636583fb0836113447c85188d430ce4105467391fa239a184c7730ec60c243cb460f968e153c29485030c1e080c19b86730d0219fc171812113ce00444ee820a8ce71a8435383270ce5183e30786728d9f02bc0c446b58eb60e84127875b064e1daa343c5d30d0d1abe121832c8d0f25cc12746778cee1a1a356c20b00211a361058656889b0e843ad42278406089a20bc68d0eb60e7c36042bd889a105c15e469f8406157234ec5e70d1a0bd42d388688d1b0e744424435850a10d2327c557050621b441a89110c9d12de47e824e83ab103c0fe81d5096d0b0619d82c08bc30874070417b82f6126a17cc5e105f20bac2f14677932e19fa33ac323049d05260a4851881a7034c008437d924614620c8c2f506f905ee0bd87e4807f206401f819085530cac154466b8ba619aa339c3fb08362d1c28c854f0cd6239c1ce867485e30bc4572466b8cee0e84350430d82ba0c32330c80d050a206a322c4410d1919063d3856a8293052435744d1836a13444e5430d81b20c3226fc3a309bd073e20081bd039d10ae1e383fd0e1e047c09686d8881b0364163842a86df0d644c5836e881720e444542dd84860b72204c40b0fb610243f5440b88161034451414986320c8c34e412582922a9c092843e85d319cc35a86ad05d21aa2209c3b30746104c07083df07250c161cd8304872711a40b8435d87e60e4a084c16306ba0422312c81900760642229c453052203821c1c3830c4918f61ff83fd1131189e1e3811e8b4f0e741cf86fa8597169c16581010cd5189643883a10e21185e22e88648c070e741cf86e88bbf0fcc40e42cb8bbe169c320428f86660b2c14781308abb109c2ae45e78bce0e741cf86f48bcf1c0c1d088568baf14b43f34417873e105a2d3c0fb01f221222d2c4271185047e1f9811e8a3b107c210881a85f30be42f04517884220920b6c01d02d9035e06b816281ab03542b545098c06225c07d8660897b16f418e85c2895b185c19586f483130624195881089330fec3c0448d8c8a1f3a1e5c3730a9e154429483ca885b108429643e5884214621e8c2eb0a390c4e1918518858310bc21641898c420c7431340d1883a0fc444e40958022025406885b6812b025406882f30e39034e20e851881a30344415809481a3034406980950cae171c20083730aa20b9c1f884c30b7a090437983dd0b85034604a82e703120bcc160840106e61534556854f01a610741f886570f5e0344430889f036a0c7419d889081a310041f884c301a209041e883dd0eaa2afc3ba42c1812a0bcc3a1411184860c4a069c111058210041f8837301a6153a1b6c3970732179a160c09505820bcc4ed42c1812a0bcc08882e7080210743bc8397098609041ee86250faa1dd20c4c91f0129044604a882b012a247c1fb84ab084e0a5400240d186e6153c20e83f106b2130c25e82410221025600880950b6e034404a83630a9e14a433c89c30ad61c8a068c09501a20d8c2a783f10c3627b438c40d1812a034439183630a9e1c6c171871881a3078c04a8189074e081406888510e421c9c08083fb0e320c8c2464189812a1c5a088c2c103a1034e2d289ed0b79034604b83e501a2281a04ac40107e210442a7809510ee0254069876b080210442a6850b0ef21b3c2e340d3812a12b420084110a9a133c3bc811b10a503461388002812b12b40888095072e107431187ce812b1004208854f0a5214cc120856b072e10741fb8189068a0cd404a89170d321f3c18f80d301a2088e2d3812d0b51034620084110ab20a2407c80d10445034e36285090d05034620084110aae126405980d101a6026c0aa849b0d09025620084110a9e14a4299841d072e0b3412085590512155c24c854d099e135c1f885170f9e27b418f80950e621cbc2dc849b016603e44aa4189880210442ac828903c61f7c53c8279145e06241b6437d864a1f3a1b6c5c10b8a1e942d241898fbe0db4312868302aa06221b6c0b314d10446256840108221534267854f09ae175c31e811106fa252c1b6437d882215540f18205074e1f0c2f5837d0956003c46687c686fb09e400141118802))))) (q (q (q (ReplayFast.packedGroup 6 0x2002091c1a302450df629482d38ad60042069c14901a608ce097800884430e4c21f414d85de178a0a4c149029a08841694149829a088439f871908020dcc2ac82890a9a2ab42aa84b5012a00fc095875d02920e5415f87d10cfe1d8c55081a909bd08860a6822111fa00fc09581c90e3210041b9854f11ce084436042218442053401f812b11aa1d72110c14d0e321d7446885d30aaa08cc15f867f08e20ea40e34149807e04ac46a814904a507c61c880a6829b0534195839d032300fc0958252829b0534319861b08020e7401f812b039206440cbc8fd0a31064601f812b03e2094a0a6c03f02560e745a3854f0a520cb4120844709ba065c36788fc807f00fc3ad80f9829a002401f80f90c7e1e3c0cf836a829b00fc3bc40f9807e23e401f80f9049e1de41ff8519083e1e7c19d878481fb0fa42f040f9807e03e40048749007e18ac0a6819081f300fc0b880fd01f20df20bac2ef090103f61be80fd007e1c3c315814d02e906463bc84970f1d05d63af8410829b155c14187790f1e044e177891081fb0e841be8399078a05d4004803f012a05343cf80fd0676064207ec70f06e61564144854d099e153c26b87230e6a0824554898d0442087c08980fd071a04ec3cc414d801205d404a814d03fa077a0a6c03f029a166a1e2c03f0c550df6004803f0e910b0612785d68427106c28b41df895e064400787068323124c40c83eb002e14ba07cc03f0c560e840ba842d0e6a171c19f80f909761e7a0bac6cb007f00fc0ef821302ea23f43ac824f0ec6103c2348011083a0f1201fc21303be00241cb837d03220b041cf842f0012077c109803f0c42180c2d380ff06d61bda160c1df04260b0439588fd0eb210841e2c7b50ea90b0610981df00120e5c160837d90c621b424b82ef0c9d0b061be81df02ea0d243b1421383be10640c882c1086a093c1fd818900220b2410984c2858306440ef80090c420df401f873f0d822d1c2ac82890b7a03e45b0867e8323077c16083c50c421d4c0088759083a0e5c0c843c5878a0b040ba834906110f16160864b03be05d4004824f073e0f145a385590512188439f8759091e1caa160c43707960b0430843cb8796077c3a98011083a0e5c21544378796188c1278435872e00421e5c623079510b60df84928797077c1e58418885710dc3aa4419867e1d8a1e5c1df02ea093c1cf837d078b06fc24986c086fb077c00486210e7e1cac2de80f909750ca6033852a83bf05d40ef83c5065223f418e839d067606842a2866506fa0dcc1d48359053a116a1e2c39d078a004420e81c2878b077c194c34902e9077e0ef83290c450df633281a109850ca61ce88fd03120b2410985390291084e12081d083bf00240cb839d049e18cc3a882250482128420f83c50f1a0dcc16483dd0aae0744173828312221e5a0e1c69b0a31065e1ce8623049e13ec112417583be065c0e181750012025431188fd03121c6420083730a9a1564144821306761d8a109c213041e1cac498803f0d81065e0ba81df00120254194871908020dcc2a7819706fa12bc1dd851a86fb1b042e9842a832f135c004819706760b4a194c1750ec6070c0ba8b47061b153455687af0e31070e0ba80090e7d05d60ba81c303e223f20e1c1750656077c1868009012a188c30d8633168e083c2a6855904260a2430e8931007e184a0bac39d03be08941218253025a093c004809503ba0ca42968175084204944eb813b0cea070c3664175873a002404a81750c5e00fc3b94329801202544e1871b007e1c54210837c861b0024186832b0c3d0c36186840103be002404a839d0012094c1128519025a090c21086bf0e8200fc394430d80121c5a0f5c15b03d5077e33f800903be0cac30541df873a19f41128241048619e4340852d083e1a1416481d103be1f7c4ce42d38e7e1c643ac862108020dcc2ab828312220bbc3aa422587e20f2c1e383c509dd070e01f8736832f1cfc38c86210e5614143ab417587e21cf43e48633061a0dca09ec13d071905c62ff875a82db108408f41498eba0cac3164127895a0c9c19486148243049c0ba40e988460c3a043c3f313bd01de19b80f08013048403b80090a8a0eec043400980ee0024069c1b7044d0026169812100ee03a41d980090832252c00986570386034a004c12101d20ecc03b82d3129605c432b87e90e1e106414a800911561462004c9e50e1621a445388b7001213e2074c12100ee0b4c074814881a7034c35184ea8293252c32b815f07f21064009816d0292070c00983f100220d642b886bd0d761b0436286c7037a10d20b6c6571212065a074c12100ee0e8c074820302be1f041ef845302da1e6a03bc211024201dc21682250692195c37e84e90c1a1a5c275c7890d1513a61a4865711fa1ce421587890d990896090842d067615141d480770692089432b801106b213a42758699025a19fc34186850b9619ea275c64101aa057439582850e6113a636086130d8a1b1c2e586bc885b0484169841511fa13a4335867b085a19e2274c2d3024223f403b84150ba6034a215c12d04a510560fd87c108290c3619584ea81a7034c1e2840108550b4e19f812083e30cec0c440d38a32094c210812d0d7901de090807703e20d2431f86570c7a034a0f8c077024207c431f86cb0eb61c8c39a83a1085907c60fd863f0f82) (ReplayFast.packedGroup 6 0x74c538400d80422a4400582b1151e0aac018400b80162a5c545802f152a00845488063000e299c00d8a35004a0214029804908d606640c581e91512003452b8a71030a039423d844b1519006e0058a97151600ac01a801b03322a241e0800714ce002c54b802b14e203940498a6d005e2a540278a93068e032c05b84ad151900ae046808b0055006e0058a97151600bc54a800714ce006c0728a7080370084548806305161294027801b076200ae54483bd152500360038a67009e03ac006801b09d1002e545802f152a00845488063000e299c0d3800b151a00ec52b802b010200340838049808e012201dca8b034e00bc54a80211522018c0038a67007628d40238025010a012657680528077002c5468a8b034e00bc54a825d151e013403f80211522018c027808d068e0ebc071844e8017002c01ac04914d900c61318a92801700845488063005e2a5454581a7007628d4005808d09b9002e0108a9100c6069c01d8a350462001c53382cf0062013c5918b7305660a342768b2d094a09141508a57006a0eb44e680e302ee006c11a8a89001613240258a868077011c0428aed047d00de1c385b3098900360038a6701d60032017c26f04ea2a340108a91005e2a3c0278a93011a0a6413c8a350bfa0aec237402f80422a440278259151a097c549808d04ce28d42fe846f03f211ca011c131068500860108a5714ee001c53380eb00460032010ca770042001c533802f151e2b34181826714e2074c51a402f805e28d44e68177075a038c01a802315260ab40268a77011a001c5338a7102fa017c0498333052a2a2c09f8a870716132454b8a89034e06ca017ca77000e299c04f8a70804709d4010c00714ce29c40108a570046005c01a8291146a0c0c0e98a768047008c546802114ae01cc0718a77000e299c54a8a710126032c0178a928047008452b89d508960c4411b84a1089d00865388a77000e299c075800d005e2a52006ca930106001c533802b009e008454a8023151a0b3c1e981f508ea003405040238046008454a8a9314ee0d1c0f9806a8047008454a8a93151e29dc027834700d203bc27f4021804212ec549800714ce00ac1568023151a0a9c05e402384e20086549800714ce00ac0278a3508662a34011807508ca0a6c0108a91158629c4181845f14ed00be0038a67012629b40178a35010a030423d849f151a03741818ac2805f001c5368a670126013c1368a8d046a121c585809104c62a3a00dc08b0209001e00381ab08922a3a003c02f14e2001c51a8037014d001e53b801b151a00ec54a802f000e0d14027823f08d607a4073805914ad08fe0148052835700bc0d58a5700762a540038345009e29b416f8a7714e212c4073401b8076006c549826d146a00bc2278a5704b62a3c54a804f004611945858a6d14e20b7c4db401b84b608fc021802f003508fe1668a8f04e628d401d8a95047e09ac52b423f805e06aa01dc007005e0bfc054402f93b22754003802f14ae00ec3a6410784da28d2035c25d146900be5388a77005e28d40038345009e01ac073402f94ee09445498007005e2a3411f8271152a038c1a2804f04ba2a3c1568a6d016f041c16f80b709490946017826d151908fe041807f84da2a4a017c02f010229da035c4a9166a008a017c007005e038c1a2804f00fe01ac23b81e9020e29da03fc2a7057e2a4a03ac02300fe10c2003c075152a001c09a40b789e22c2c128800d016d07ce027802308d603be0f480e714e101d6180800780ea2a540038a9305462a341ee80ef151e0ad40f940ef809e09a451a85fd08de07e407782b9159a2a420f9c07505462a3454a800715260b3402781f3151e09a451a823f0bf907ce1518a8d00ea2a540038a93059a013c23081f309e90a8e03a8a95000e2a4c027825b151e29dc1a382b50bf509ae15a804f004608fe23581f383e60bf4077c34714ed01d603a804f0b8101d616a8a8d000e2a4c166804f04ca2a3c11780ef163228d401480750bf903be16a8a8d04ca2a3c15182a705320a9452b803b0356038c53880ef00b628d2077c04f13a617f4232802114da0b8424589b280eb158c233400784d603bc548827507ba2a54546804f000e08fc03a8a570542179417785e880eb09ac13a83dd068600ec0d5885100e908fe30085f8800f2a54548804f068609dc1308a35151e0ac453b83c114da0ecc0428a8905be2a5c0cd800681df03bc13a8a9481df09ac17383dd047e2b3408b8a8f01de0ad616f8a6c81df03bc52b8a8f151a013c13b83b9146a2a5c01182b508ca13c41f3404f809e29da274c3bd1511137613b8a92813302a40538099022d02f60418a0900d5013e0278a3514da02f458c8a6683eb0a9c0fa404f809e154a25dc267151d12b612e8a8e894308141054481885a1cd222dc68f138a1b42229c12b001110de0df81f688570e6446542bb83f20aea1f4c0d301290f3e0ff86a081eb03d438684a30e110d560ff87c08173124c1f580b883d70f3c0f5835485730aac14c82b88287263c0a143e187160ed20c0c1ad03010f2e1ad8792878b0fcc46c43958836108437343938d0a04b43634391883612fa07dc5f5110e03ec32d438d95ca19c207ac70d0b6a03ec30c40a58672029407a810e84930294124810e85bb0fcc19382dc82cf059c497422187c20fa411041a3803a)) (q (ReplayFast.packedGroup 6 0xfdc10583e8805b01241f48425029201d4059802d02321b7a016c0b3005a108406087d7078a17442a782fb06c50306210802d073a1004189808a816700b41ce80b30842213c04540b38e2a1ccc0168323073a034c39981e3004a02cc4b387b4805b012406080ef0e5623442a684cf0a9e0d5c1fe83e9084a0dc40a480e300ea00b408c86d6805b135c1f88209155207b44c684f3039e0584163802d1365030606080ef90be1f2c40182090a86178a060c8090f9a21ac185802481730ffc1e840498cba0fa40a4807500920e7411282430182107c05c86c3001a1d9a05cc39d044a090c05c40c18cba14b424640b992460f94396404987d20dc403a812306c6153c2a685570ab2133c14182890172022c49187530e321cac024875c817302e403a86c10a6a0fa205cc76302460c341b140a584fa02e2024c4d7041226344e58aa9009204f410f4075814a01d40778633014a03d403a80c101f221cc19181030a9e209c08d88288207125c45240f98182029403a88bc8183029407a8075073e05dc1f880c10ec623442a78551104e1cf44a5801f0de61e32060c0a500ea1a92052c0a5001205dc09740a5814a0fec20d839f110102961fd83730a9a2ab41cf841b0a32029404583230ace1caa052c3fb08360e7c0cb8177073e03d404580a51296007c42a40a58182093a00fc1ff05920a3c48c80a5003d03d603a8663061101d6045839f123e0d8c2a785590a52135c09b828901f2040c32e832300ea046c395875d09661bfc38c8025081e22242a28469075203d203ac0750ef5040e1cf891f06c603e42a788270f9e10740088253025a0d5433d40f9873e23f40c840f5802205e4169407581a615141d480ef0692004420e80f506c6153c09b880f0f62056c2a088e70c3a01d432e40f586920082077c0ef0256038c01f40ef873e094c192808a81db03b42b940e981d204ca075c12b06b903a600e83a506be05a4073c291028103960b3894a81bb25044a18444819b01c405440cb8e261302010c0cd0196039420e802101b903961b6839905e6218206ec63d0a31032e06580cd80220e5c20e80210385032e44d82f30c11008601082f9070a032c066833b0c0e2d1c2a7813707f616c4261829d085617c2010c8df05ce03341ee824101960cec21785390042228424c84c280430bcc01040cd81ba0c74066875481bb1dd4066c2f30049032e04580c185f60c8c0a640bd94ea28b40668a5e816f19740d840af86320d42053c681013a182a050c425077d006e102801a813f0f7c0eb409387420aa2048c41d0609021e1ab8243010d022e04187950056034c3c7402b810600ac3c740838f2202063a380830f2e1e54405854d155a02043d7872081030204045808f918a0042045c0830f2a202c2a68aad01161e5a040c08101061e54405854d155a153c09b87970e8e023c008808b81162b62047c35b07560ddc1c0815b086e1cca045c081085a21e2041c79507fa020c3b483730a9e14a43ac85490f1d02161cc84f681071e541fe808110a21e3c1ab8759007e04ac32140818f2a1b24040879101061e3a040c3a10eb100ae3ac8795010a0044015854507521e44040824104861da403a80f902560354142817b0f0500ae3ac808500220d641ce879500561e5a042c39d0f2a10941a483a30f2e1e444d380810c52090c18787688107279446a408181020e743ac40818a721e5203fc14b000d01f628a87b080e7129c0a4853e80d71e2c035877e80df009417f806f00e61e54080874f00eb0bdc074407380de1e2c17f811b0a3a0b9c4a2879480df1e2c17f802500de01cc17387950efe18c426982c709460b9413e851f0e7602e4289806b80d61d82039c211059501be3c582ff004a01bc16587950cce0b9c20f84be80df105417f8667004a0b9c28e81b50abe143428f8511042e03d43d1806f00e60d24204878b0efe01d416388210c8e148c45c406f804a0bfc03783a90a8a1e2c3bf879500eb24ac0b9863b01b21eda039c38d117d01be1ad837706ea0574330403b883600be1e2854e804b17342e38021804a0082015c4530fc10096012806f0b9e16a41cf802b009a094a012c025005e173c19d85c50b7a00ac2e08535073a26542dc40258b86107c2de84bd073a0092017c211005d009633785c0804317240088359072e17341f480730b7623442a78137004a173c03783ab004100960088359072e0ff455c812b007600942de803f048621442df40738b9a0ff40088359072e0fa455c88d10256153c09b80730b9e15141d4837702b615042dc87b100fa16a2039c5cd11a2153c09b801106b20e5c1fe8ab9025601bc1d5837f06ed01be2e485cd168e153c1fd85a9073e106c28c8915048216f41e28327097a171405785be805f16ec017859a80d711fc008406980220eac3d440598656014e1d081ae809f18e43cf404d8446171a025c9cd01e50126081808f069900ee2618010806b0d8c2808556806304ec003402f841e08342db842d0b7100ae2de84bd06460cec2e2402586e6153c09b801109860254207841d0b52239c28a8359072e0dd414e85bc80430e041bb85b902b610da00dc06f031d0036199849080170cdc01f400794ee0084548800b05620aac5478a93000e095c5464007805e0084548800b152a001c533800d146a0094029846703ce0b3c118824504fe) (q (ReplayFast.packedGroup 6 0x63400a801d0216013c47089c7136a270426589b1008e0ab40ca895b0bda2c8459a824b004e26fc4fa8461045e019a027c3f708b6004c027401980ae099447f826111f6003c21d843d07ee23741a983470456006434a405784c2015a027c5f3009d015e007825b04ca1ecc1fb8255021a08e40d180270066015c23781f9014e0ba421d8b44814f285c5128473144101e61fb80a8806700cc03c88e102a626b203cc155029d00ce00788eb136a05444e74027804e23dc01988e08053079427040278052009c4df404d83b2102a007c43b087a029c03880a7017e003c47080cb0049003e0538123017e003c00481e4801f01e44dc800f009902fe21d843d13c603ca053c0bf014e0f541ed81db00e5029e1fb80a9014e0094253893311ae24b413c80c5129d029e09c83f7015206a40528555096a056401280a711ae00e401f407383c201ca05fc02507ee02a405f8933018624b205fc0bf0192255a065c0cb1321048e007845a823b0f6c21e89fb028a02aa065c3f70192030c49680cb12b501e603c896480e710ec21e83f7087202a403940ab815600b40c1407980f223ba06ec45b126d01ce03980dc81a30e0c0da405d825a017201ac3f5058a139a009c11d00220cfc00980a50a9e19740684013823a02942a78013067e19741f88125023a004c19f803501160bd4091403580c6047419f87690e82008401a41258cda107445981b48247018c082802b00ff18ac01a87488027004c03f411d801611a208cc00d0791004e00584690025041e3f481b48027041c052854f067e19741f8854b0682004c08ac11502e206d208ac0a50a9e0fc421a81b4820f0fc419f865d014a153c4a5884b02071b9403a87e881bf0fc42c681b481270b4c3a44091807e04ac052854f0a520b4c0b8407f801611a4082400b87aa0f7c20780df0206024403f800b01f21fbc0a480630e921c8c3bc873505d61e8426a400b80fe024406f833b07be0f541d9843f07460384097800b007e0a44105801d069d021e3a4872309aa1cd203fc10301be0cec20783f90f4614ec03f82110ec21e741ce833b0f16107c3928549010e14c40de82870e7615840d4805f0d1e116c0ab407f881e01fa048c107081e04143d180f501be0cec29d81030fda0fe41f187250f3a1e2c00882bf12b21d840498091040211c40db83a906de1a3a048c761050a1b4404885870e75024e00882850efe0c6c39280f5074e024a083c40f020a01fa049c6d101221cec01282ed0a0e252c11680930c6101fe3d181dd00be01fa082c0630129040e3b8876b01be103c031809502920cdc1ea84a10bce0cec1fc84470062107c201851881bf103c06f802d026a103c031809507f20f7c045843f02b61c8c3a4841109aa155c39a82831332244431540f987c6124a07ac35706b6230206fc1350ee21dfc3d187610f3a0d5c06f40ef883e26a2076c5210695034e08e803e813b0094310809d0ea5017e02f868e818f107c15740b1814a153c1f881b5049e107c3c640a58d360dca04bc12f007d01260248114806f012401b4067809202c2018c78d0f1600c419f8785042201d4363406380120844097403180621e1439884210eae0e740d083730a32153c20181890a522144168403180c6019c04a83a3025e0774092803f00620e4c01689b912ed00c63ee88ad00621ac2033c40f06920152031c06303ca0752031c3c90129018645a86b302761f8a02fc13b0e49017620d818080b31d8431880670da101262c880490a9e0dcc1ff85828093017402f80ef0a260b5c02480590436018404180ed001a160c052858480c307f402483a5084a025a02fc4d70092016402f80610af607bc0f68593069215e2024c0110b22012429e855101e90126063858b00c601841ad87fd00920de2063c58b01f2153c09b859100b2086c04a80110c0a018c030810480b301642c880c7168e040c2c940c78b22034c20080c681a7016406941038b2201641a4802115c6162a069c3730b21031e2be859101a6165202cc57d0a9e016407780c700bb162416c805d00c215dc1cf857502fd03be2c4858105b615fc031805d073a127202cc54f0206153c289813700b203bc02f80610b42168c2ce8ab3079a0212077c10702560df202cc3f70a9e144c02f8063084a0e8c18781190dfa0d242c480ef012e01642cb850f0e6504662c880d30b11040e289810281df16441008577073e164c077824e820f00242c8410586b60dea02cc5910a9e00ac22a84210a2615441f8805f00c6143c2c2869f0ae608442bb80590afd040e02f80630b0211442c240f98b2203d6010836281df161418f857281830cec04540498732167a016c02d01820124069873f01a602e43a040c1809200b406980c105de0bcc2ee40c181a600b448d854d155a01240a48075018220c437487bb01de1fcc0b28851106d0306069802d1236022c2a6850b0292012401683e901a601d4060801f01de1b54376892b0b5503be0a480d307d2007c2a785130a9a012401680a50f7e03bc2ed40a5814a2a92077c14901a60fa400f850b009200b4495874481830e74024802d01a6213c21087ab004a078c46d404981a600b43de83e9029201d4375883f105e0e7419180c1107a00343fa84210091030620f802d01a620fc4178323073a1ef4024c5d905f61162016c02d009202ce0a481ff0672) (ReplayFast.packedGroup 6 0x153c294812b01ce01f404582f5098e1caa03ec0a1003d016e052854f000604ac03e4003803e00fc03a809d00e607940018b2700b502c62448754813b027400980a50aa20fc4011876f01621d8c1f880a50aa21dbc39580750ea600ac39f82f5098d02c600f803f014308142b6409d803e00fc10280c480eb002400f8201074e01d43a9839d013a01e4058409d814a153c095807500fb1d4c0e483c50ed101d6095801f014a153c03a82430eba11341ab8025013a13f43aa40758a520d941968357073a1d72020c0a50ab20a245af88ed070100be050801f846603bc00f80a50a9a2ab405c8041005e042403a40418082007e07780a50aa202e41f88657003e108403e83c50de60304011407d803e03bc076840f017204dc360807d0021007e07780a50aa202e400f872b0cae0fc403a86f3015501d600f807502060432077c0f301de01d405c801f072a042c086c733078a1b72085c0ef005e02942a68aad021301d42b386d281e70d2407640ef81da0d2402040ed803e0fa401680b5008102e62a780a4816b004c19d84130442026656181d0805f007c03a86ef014a0e5401786e8808319442e9801f00821cfc3958763041a03cc33f4041813201043a0824311621d2a04cc77301721e02020c01f014a093c2a68327155a159c396401f808201d404c80b5011619741918319064a008c00f8614816b02d41ce804100ea1bec05a82bd016a180c17d810101d902d6020802d04a604ac0e0803e8133252c04b4041808207fc19b80711295010605a8041059200fc47a81f10de101060118041014a153c1f886130ba603ba020c0b5014a153c1cf8529007e04ac1968241066a0bfc020809902dd02d605a839f007e04ac052854f03920fc407b40b5807e04ac0e480a50a9e16bc093810905c616b430a80b50ded04262f387ce81ef188c0da40f3968e156414489310d81039e1ce86ae81bb008c20f849a8163004c20180b0800b2c6c00240d5858a0c8414f40cd840601c2065c15f0f460ea41e540c98b1e03161d38076817f0e8c03240ad833606940ab40ab8676008a007c00f0fdd029e00783b6813f003c11e4089801e1a7a040c00f0e0d01e600785a480ef003c2ae4073801e12aa038c00f041501b600783ee80cf003c4bc4065801e25da02bc00f0e01013e0078482808f003c29b404582c6079404f403b8106115c3bc4037890a01b2019c3f10eb605c43794031801e080c0db83a7056e1574011c0310f16008c01987dd006e205c45681cd0d6100de0078047006601143c58023012a21043ee820f074625dc4538457112100ce007878b008e008c04a8425008a00b425586c70f16011c011871f0e8a1a140d6812d006d008e3c58045014a153c09b802300660e6c027873103fe06fc25c8786806700cc01d8817009f1e2c052854d155a011c2b387448077008c3c580a50a9e14a4023802500761d5c3a289e700a21d9c328808280771cc4019c03b00461e2c027842f072e00ca027c00f037e1e2c052854f026e0114102802309720e9c4bb8447121a02c201dc02306e2011401d894b0dc100ee02386ed0c6a1e2a011c78b014a153455680470076008c02786ed0ace1b82027c78b014a1e14027854f0836100c4734023807601144a5800f008a013c01d878b014a153c20d83f1074625dc32e80230369013e01d8057009e252c0224057808e1d143c580a50a9a2ab42b38730809f003c1e780448077003c0228205009e0ce401d820b115d00ee0078045074e1e2c052803b12ee10b42a7841b10ce0f14454403b809e194402b878b0076011c041403b814a1534556803b100a122442e403b8076029202bc00f009e011419c8205008e082c422404f809e1cc402ac42d0021013e1d3878b014a1534556854f09ae14a402387850e8a00443b3820d03d621bc3ab404780c61e2a022c7850f1600c40d0841b03121b6c3ab4039801e245a01bcb470ab20a245b1896b108500ce127839910c9009e23688710ad621d2011c61708ba0e7c37c401d881e015200ac1c502921d2400e8013012e071404a803f004614d400a814901021de40cf81750e69008e1d983a5084a0cec40381870211007631b81c502921e7a00ac1c502921e62007c01504ee007400784390785007600a8039002a09e401180330136009c00e83f7094e04d400a806501ee0792019c027002a003c21e84391392116c03281928047005421d843d07ee033421c800f087a008c0c980dd004f0fdc00983a9006617cc01380ac806700cc0138079129e0fdc00983a9002a10ec2f9827706a617da019c2790029009e00a843b087a01c2011c0650029007604483b9002a09e421d8352802b0f5400e801500330ee40af401587b6007400a83d503b6006200ec01d001e10f41158015008a27dc0f28047140627bc4fd800713360aac0a98036803b00741a08023001e00541ea83db087a08ac0ed81dd0239008e19e801d801e10e41e183d707aa00541ed843d07ee00741a183e1076a076c0738073107601da00ec27d001e10e41e183a9002a0f6c21e83f70026137c14b814503461a4c019818d0d6e1ae422d80d480330afc00783db087a0fdc0a2822b01561ddc2f58a10802b0f5c1ea84390032136c0b1815f002a0afc21d83d9028e0074149802280330ee400ac019001e10f41fb8439078613341d4814709b6)))) (q (q (ReplayFast.packedGroup 6 0x17c0458031064605b2041c05f084619741df88fc80bf00dc02f833b004600443288003071e00b202fc3b300be002c0af405f8766057c1d1833b076603f41ef809901c1001e0ee805f000d01fe1ce803680d7086c041801109b2000c1cb8005083a23f403f824700d501fe1738935004901ae008841d11fa072c140806a80fb00fc00f808b006200dc202832312f5000e001879c80eb000c065407180060322037c00301e9017e001805e80b3000c02c406b800601aa036c00300dd01a6001806880cf000c3d140638006116a030c00310f9016e00180fa80ab000c4ac4053800614ea028c0030a110136001819c8093000c2534045800621fa020c003102900fe001877e8077000c42c403780061d82019c0030e9d00c6001873a805f000c392402d80061dc2015c0030e09009e001888e8043000c406401f80061ea200dc0030da1005600186308027000c347400f80061aa2006c0030cb500263e28003802a003c226800300261e7c00a800f00121094039800d0006006c40f800d00061fe40078009084a0054039800d0e66000c409836b0202175200dc015001e0024212807300061d24001820d0075003e009800d0006084c00d80a50aa20fc43ad800f0dc61934029400f802602942a7801b001a000c1098233003e003c016401f80060fc432980d0801f02942ac8289001e000c017401b802a0ce400480cd0026000c0068213014a1564144854d155a153c00783f10ca2022c01381b5057a00dc020802c8027003400480630036004c207842507460ecc094821d00da0112009c01b0026003400a8009003e0884124401f8026018c006801b002a0ce40048003003e11041d98221016a050c05180d702b61d7c043401f8026005419c80710011006e00a8851002500360068021002a07fc0048425001e000c1d18057003608cc09781dd003e136c003855b00c209e427282ef0f3204ec3ec401f801a006c1198021001200540ee812f000607fc21283a300ae1c3c007801f07da0f8c1f5806702c6156c13c8273014e151c27283330d3a037200dc00d046606e4006c01503fe00240b5800d15920fac1dd8478801b05ac1d284af0036003407440218382005200fc1ff1591005600187790006002404b80150c5623e4052855705060084011802b065e00e4001809700120054315801f0f3e008401180a50aae0a0c47c802b010208043a486350e6900ae001808b092a08440cf4021814a153c2898003063e27c406c8480803f018c05285570506000c31587490ef20cfc089808a802b000c39180630029002600f8009012d007e00f802100061e7a010c01100620084004801f00061fc401f802b034600cc14982c910f500ae5a3854f000600ac2f780910cdd00ce5a3854f0006192402480de806300841d38b470aa2000c0fe80790066008a015c0030062197a010c003001200843348b470a9e0fc44f68868804300ac010403180060fc44f6886080572d1c2ab82830006009417887788043002445984b70013000c00481710006008c052855100550026004842700e602942ac82890042007c0078003046600dc018879e806f000c39a4031800600b4017c8830d9500b6001874880570fc4379875a8043002419b8039129500260178009012a06dc1138094801307040458021003e0024052854d155a009c052854f00061fc41f88114804f000c0164021805e007c018802b003e00bc0078031006e0e9c0108027004501260018170804f081403b4021814a155c141854d155a155425a854f02560c64294800307e2041c0108003004e15a4251882d015a023402688230b320e64024404d898e024a01bc0a50a9a2ab41d38003000a06dc044802b0046076415b879e8063000c002804d012a001432e812b00061fc401b854f0a9a14a455682c1004e00c404740418006010445d88830e150106001805102022d84388402f929608cc052854f01161534556801f00061fc41f88657036a00b61918901103e159c419401f8026194400f802b0209007e009801f0042018c001885100fd007e00f894b014a153c00183f10cae257c083401f820a02942a8840f07e2007c0118657018d007e0698012801f1a24001c3f1005a02942a88003001e0b2403a400f803e003c052854f0a52000c02a803f005e010402d85468083015401f81c1008101d63b780228083000c02a803f00ea028c355802f014a153c0168739008101d6017800300aa00fc052854f0a52043c02dc2410a660042017c055007e00bc0014055814a153c294802d073a0154001404183a2010202ac12b065a09040e881c900830f140454005800a0efa016c02d00c61cfa016c02d083200b4001801f014a155c141876301161d5408988510c4100b65a3854d155a02c4395802d003e086c2a58094805b000c00f842d0165000e00f8003001f0fa4016800f0291000e052854f0a52000c095801f00aa010400782d280830104001812b0ea60724052854f07e20e7407b4041814a153c29480030256004c0738763014a153c03a8003025614a42b5805501ce1cfc00f83a70022016c39582bf0081016e216801e80ab02942a78529000604ac03a805b01ce1cfc001812b014a153c294805b01ce004c3b1800300b601f4001812b014a153c294805b01ce15ac00f8055014a1564144808b0e56123c310407d814a) (ReplayFast.packedGroup 5 0x1c00bc0170752001428d8018800b00c4002801d003e084426c8033041a211c01f4005800a109c01c8022802f084401984d9003e007400b80230052022c01a8031004200e618e8036804308340104035874e000c00f841b003a10a40fe8019009e01944038067062e077c02a835701d500a600b8023042200cc26c801f08360074057820f041a00bc2a58030802f00a40458017006d00a60148011006a109c108803309b2007c00e808100e607f40048031041a1ffa00bc3230052004401a821100661364001801f083600741e28016806b1fdc00f4029884e084401984d9003e00741b880190062083400280218fee1ffa002c177001201cc002865c802f005c3ff401d80fe000a002c0050035005e2b780168033004420e800309b20e5c1ac8019001206c4126801d02b600840118085006d008610880190012000c00884d9072e10740d8821900660e9c0fe8079006e01ac4f3802c803b001c10884d9083a000c1cb8009036a15bc019801f03fa2b240df87af005d00660fe80db00321df40118007042200cc0fe8429074e015c035802d01ca00440018359003e152c0178407041e00d40dd807a803300440018397000e007c13e836900cd005e1068361006210b40174009806e0cac00a40078012001c20b8037002e10840184017800e019c02f800b80060d5c031811f0646022a003c00710a200b4004800701c601c42c6800300ce0b7401b4009800e038c02f81ff0236002c00b83a700e20464001892702be004400483a907761f1c3f680b6802f001c08d81ff00ce252c1d1800300ee00dc0168023083e0b72003c017000e006402f8417025e019c47e800300c607741ab89bb023d006600b8083000e105200bc545000e018c00183490022005c21183a9014e19040ad801911d2081a00cc3490022001c00180630752190400b8423014e07ec03040178692001c18b8011010e000a003c00708d2103c07c8082800f005c1f1840f0106019c10881f7154e001a00bc3a7002e020c0fe8039062e057c1dd808902b600f200bc05f002210740338003072e005c47e801902f601542ef40198482177a00bc05f00060044033801d0482006400b401d92060e5c20e85de802f008c0088003072e13640148037002e09ec036805300e9005e00e80670006004402f8423074e00dc481884d002a04ac011806f04aa027c1328017047604842a289e90752110c010840d0222045c0224029852a08441d68029006d00860208229004102261d4806700221364037800908f9021e031884c810700dc033800309b20e7404380630422020c009802f006200cc21084d0810f000c1ce806706ae)) (q (ReplayFast.packedGroup 4 0x22c09a800501aa00da002c0050002003432e87ed000e007c00e8463043200b41088023019a0044001806306ce00da006c0a90002012432e801d060204d4530895100b60b0c02840018002001419b820301e200040028337040608440978063004a20ec0258043007a014a000c0a9001a0014020821100c604bc012800114ca273451580cf0179003600280410422018c097826f007a298a002c007006600140068045000e005c00d801f0fda007432e841b036a138c00c8030801b022c32e87ed003a005407f804e800b00b401980050fda001c00e801f001a00c4106800f006d00664418012801f00e4003801f064e0152006c007002e006c01c8003008a002400a81b1017600d401b4005806600b4003800d008a01343f6801d0062007c002820d003600dc19388f1002500360068003048600da006c019001e001c01380030fda00ec015874100ba0032010c41f009a00840234055800600740d8821907120f1c18a404f803e022c09a8390808b046c0278003008a197409a803f00aa00b42b2850704321494009405394e628cc0618a6a809f02fc00c894a808b006400d404180821944024404181360cdc10180f080030164000403d8006194402a40398836107c055801e806b0ca40094029800e007a011c3330045008619880228033) (q (ReplayFast.packedGroup 2 0x41088063000e019c0018357001a10941d1830f00420012006c00306ae0c1c2938215002601a40e3802e8017019c005821100c6000c1ab80010422105c21283a3061e002400386fd009a047c001400b8002001c3dc82110cae019c328800b006d0016004811e8003001c000800d008a01343f6801d005a) (ReplayFast.packedGroup 1 0x7400080090ca20114002800700060fcc03e400980021944014800307e6106c00481b50a3e0054045803f05e20092002c033000a084420b40058016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18841 : (runProg 6 (evenMask 217) (s18841,get4 s18841 0) p18841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h79 h84 h90 h100 h102 h107 h111 h116 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u111 (R u79 (R u71 Z740 71) 79) 111)
  have u77 := (R u111 (R u79 (R u71 Z746 71) 79) 111)
  have u75 := (R u111 (R u79 (R u71 Z749 71) 79) 111)
  have u95 := (R u111 (R u79 (R u71 Z751 71) 79) 111)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s18841 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5520,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u126 Z1541 126),(R Z6546 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z3022 57),(R (R Z4872 u76 76) u107 107)⟩,⟨⟨(R u7 Z336 7),(R Z5762 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1874,(R Z7512 u28 28),Z1874,Z1874⟩,Z3385,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨Z777,Z6016,Z777,Z777⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),Z3696,(R Z5268 u107 107)⟩,⟨⟨(R Z1102 u30 30),(R (R Z6254 u28 28) u77 77),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2740,(R (R Z4275 u26 26) u90 90),(R (R (R Z5389 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5570 u124 124),Z35,Z35⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6658,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4941 u26 26) u90 90) u102 102)⟩,⟨⟨Z462,(R (R Z5807 u107 107) u115 115),Z462,Z462⟩,Z1931,Z3446,(R (R (R Z5142 u84 84) u102 102) u114 114)⟩,⟨⟨(R u65 Z849 65),Z6070,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 Z2360 62),Z3760,(R (R Z5320 u26 26) u90 90)⟩,⟨⟨(R u7 Z1145 7),(R Z6318 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2792 62),(R Z4627 u114 114),(R (R (R Z5408 u26 26) u90 90) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5626 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1712,Z6888,Z1712,Z1712⟩,(R u126 Z3208 126),(R Z4989 u124 124)⟩,⟨⟨Z550,(R (R Z5858 u114 114) u124 124),Z550,Z550⟩,Z2083,Z3528,(R (R (R Z5197 u26 26) u90 90) u102 102)⟩,⟨⟨Z940,(R Z6130 u28 28),Z940,Z940⟩,(R u111 (R u79 Z2443 79) 111),Z3823,(R (R Z5342 u26 26) u90 90)⟩,⟨⟨(R u121 Z1279 121),Z6374,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u120 (R u116 Z2923 116) 120),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z7078 u80 80),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z3339,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R Z625 u15 15),Z5974,(R Z625 u15 15),(R Z625 u15 15)⟩,Z2204,Z3614,Z5227⟩,⟨⟨Z1046,(R Z6188 u75 75),Z1046,Z1046⟩,(R Z2581 u52 52),Z3874,(R (R (R (R Z5371 u26 26) u90 90) u102 102) u124 124)⟩,⟨⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z6432,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,(R u121 Z2956 121),(R (R Z4849 u76 76) u102 102),Z5487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5537 u102 102) u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1554,(R Z6572 u95 95),Z1554,Z1554⟩,(R u57 Z3032 57),(R (R Z4890 u76 76) u114 114)⟩,⟨⟨(R u7 Z341 7),Z5773,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1888,(R Z7578 u28 28),Z1888,Z1888⟩,Z3413,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114)⟩,⟨⟨(R Z783 u15 15),(R Z6036 u75 75),(R Z783 u15 15),(R Z783 u15 15)⟩,(R Z2316 u47 47),Z3713,(R Z5290 u124 124)⟩,⟨⟨Z1108,(R Z6272 u77 77),Z1108,Z1108⟩,Z2745,(R (R (R Z4291 u26 26) u90 90) u114 114),(R (R Z5393 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5580 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z6713,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5819,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1949,Z3471,(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R u65 Z856 65),Z6082,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u62 Z2367 62),Z3776,(R (R Z5327 u26 26) u90 90)⟩,⟨⟨Z1182,(R Z6336 u80 80),Z1182,Z1182⟩,Z2825,(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R (R Z5417 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5636 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u100 Z1753 100),(R Z6892 u95 95),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z3229,(R Z5004 u102 102)⟩,⟨⟨Z557,Z5898,Z557,Z557⟩,(R u121 Z2115 121),Z3547,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u115 115),Z6144,(R (R (R Z967 u67 67) u84 84) u115 115),(R (R (R Z967 u67 67) u84 84) u115 115)⟩,(R (R Z2475 u47 47) u64 64),Z3837,(R (R (R Z5346 u26 26) u90 90) u114 114)⟩,⟨⟨Z1358,Z6386,Z1358,Z1358⟩,(R u57 Z2940 57),(R (R (R (R Z4794 u26 26) u76 76) u90 90) u115 115),Z5442⟩⟩,⟨⟨⟨Z268,(R (R Z5732 u102 102) u114 114),Z268,Z268⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R Z7192 u28 28) u75 75) u80 80),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z3353,(R Z5036 u114 114)⟩,⟨⟨Z656,Z5984,Z656,Z656⟩,Z2243,Z3620,(R Z5236 u102 102)⟩,⟨⟨Z1056,(R (R Z6196 u28 28) u75 75),Z1056,Z1056⟩,(R Z2586 u52 52),Z3878,(R (R Z5375 u26 26) u90 90)⟩,⟨⟨Z1461,Z6468,Z1461,Z1461⟩,(R u121 Z2961 121),(R (R (R Z4857 u76 76) u102 102) u124 124),(R Z5499 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5545 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1564,(R Z6586 u95 95),Z1564,Z1564⟩,(R (R Z3092 u52 52) u64 64),(R Z4914 u84 84)⟩,⟨⟨(R u1 Z389 1),(R (R Z5790 u107 107) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z7591 u28 28),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,Z3425,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z819 1),(R Z6044 u80 80),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u111 Z2323 111),Z3733,(R Z5302 u114 114)⟩,⟨⟨Z1127,(R Z6294 u80 80),Z1127,Z1127⟩,Z2769,(R (R (R Z4307 u26 26) u90 90) u124 124),(R (R (R Z5398 u26 26) u90 90) u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5601 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z1666 1),(R Z6796 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4950 u26 26) u90 90) u124 124)⟩,⟨⟨Z497,(R Z5828 u115 115),Z497,Z497⟩,(R u7 Z1990 7),Z3503,(R (R Z5166 u84 84) u114 114)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z6108 u77 77),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u126 Z2380 126),Z3783,(R (R Z5332 u26 26) u90 90)⟩,⟨⟨(R Z1205 u56 56),Z6354,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2842,(R (R Z4775 u76 76) u107 107),(R Z5425 u114 114)⟩⟩,⟨⟨⟨Z158,(R (R Z5708 u102 102) u107 107),Z158,Z158⟩,⟨(R Z1787 u36 36),Z6896,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3235 u47 47) u64 64),(R (R Z5010 u102 102) u124 124)⟩,⟨⟨(R Z569 u28 28),Z5930,(R Z569 u28 28),(R Z569 u28 28)⟩,Z2157,Z3574,(R (R (R Z5206 u26 26) u90 90) u124 124)⟩,⟨⟨Z973,Z6155,Z973,Z973⟩,(R u111 Z2485 111),Z3860,(R (R Z5351 u26 26) u90 90)⟩,⟨⟨Z1369,Z6408,Z1369,Z1369⟩,(R u57 Z2947 57),(R (R Z4804 u76 76) u107 107),(R Z5463 u102 102)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5742 u102 102) u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u100 Z1859 100),(R (R Z7322 u28 28) u77 77),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3372,(R Z5052 u124 124)⟩,⟨⟨(R (R Z701 u77 77) u80 80),(R Z5992 u28 28),(R (R Z701 u77 77) u80 80),(R (R Z701 u77 77) u80 80)⟩,Z2249,Z3642,Z5243⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z6216 u75 75),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2719,Z3883,(R (R (R Z5380 u26 26) u90 90) u124 124)⟩,⟨⟨(R Z1472 u30 30),(R Z6500 u95 95),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4863 u76 76) u115 115),(R Z5508 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5562,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1579 u15 15),Z6632,(R Z1579 u15 15),(R Z1579 u15 15)⟩,Z3124,(R Z4935 u124 124)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1925,(R Z7693 u28 28),Z1925,Z1925⟩,Z3437,(R Z5114 u84 84)⟩,⟨⟨(R u65 Z840 65),Z6056,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u62 Z2351 62),Z3739,(R (R (R Z5316 u26 26) u90 90) u102 102)⟩,⟨⟨(R u7 Z1137 7),(R Z6308 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2780 62),(R Z4397 u114 114),(R (R (R (R Z5403 u26 26) u90 90) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z1698 65),(R Z6884 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z3204 126),Z4962⟩,⟨⟨(R Z518 u15 15),(R (R Z5841 u114 114) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,(R Z2052 u36 36),Z3519,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z917,Z6116,Z917,Z917⟩,(R u126 Z2393 126),Z3801,(R (R Z5336 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z6362 u28 28),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u120 (R u116 Z2910 116) 120),(R (R (R Z4785 u26 26) u76 76) u90 90),Z5430⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5715 u102 102) u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u100 Z1846 100),(R Z6993 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z3319,(R Z5015 u114 114)⟩,⟨⟨Z609,(R Z5964 u75 75),Z609,Z609⟩,Z2185,Z3595,(R Z5217 u115 115)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z6176 u75 75) u80 80),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u57 Z2512 57),Z3864,(R (R (R Z5366 u26 26) u90 90) u102 102)⟩,⟨⟨(R Z1391 u75 75),(R Z6412 u28 28),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u121 Z2952 121),(R (R Z4829 u76 76) u107 107),(R (R Z5475 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5755 u107 107) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z7449 u28 28) u80 80),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z3378,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨Z770,Z6008,Z770,Z770⟩,Z2258,Z3672,(R Z5260 u102 102)⟩,⟨⟨Z1077,(R Z6240 u77 77),Z1077,Z1077⟩,Z2731,(R (R Z4255 u26 26) u90 90),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114)⟩,⟨⟨(R (R Z1499 u77 77) u95 95),Z6532,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,Z3018,(R (R Z4868 u76 76) u107 107),(R Z5515 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5533 u102 102) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u126 Z1542 126),(R Z6550 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z3029 57),(R (R (R Z4874 u76 76) u107 107) u124 124)⟩,⟨⟨(R u7 Z338 7),(R Z5766 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1876,Z7517,Z1876,Z1876⟩,Z3386,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩,⟨⟨Z778,Z6028,Z778,Z778⟩,Z2295,Z3708,(R Z5271 u114 114)⟩,⟨⟨Z1103,(R (R Z6260 u77 77) u95 95),Z1103,Z1103⟩,Z2741,(R (R (R Z4279 u26 26) u90 90) u107 107),(R (R Z5390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5573 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6672,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z473,(R (R (R Z5809 u107 107) u115 115) u124 124),Z473,Z473⟩,Z1935,Z3452,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R u65 Z851 65),Z6076,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u62 Z2362 62),Z3762,(R (R (R Z5321 u26 26) u90 90) u114 114)⟩,⟨⟨(R u7 Z1146 7),(R Z6324 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 (R u120 Z2800 120) 126),(R Z4679 u114 114),(R (R (R (R Z5410 u26 26) u90 90) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5627 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1729,Z6889,Z1729,Z1729⟩,(R u126 Z3209 126),Z4990⟩,⟨⟨Z551,(R Z5859 u114 114),Z551,Z551⟩,(R u57 Z2086 57),Z3531,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z943,(R Z6132 u28 28),Z943,Z943⟩,(R u111 (R (R Z2448 u103 103) u107 107) 111),Z3830,(R (R (R Z5343 u26 26) u90 90) u107 107)⟩,⟨⟨(R u121 Z1280 121),Z6376,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R u120 Z2928 120) u128 128),(R (R (R Z4791 u26 26) u76 76) u90 90),(R Z5438 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5721 u102 102) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u100 Z1851 100),Z7087,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3341,(R Z5030 u114 114)⟩,⟨⟨Z652,Z5976,Z652,Z652⟩,(R Z2210 u47 47),Z3615,(R Z5229 u114 114)⟩,⟨⟨Z1047,(R Z6192 u75 75),Z1047,Z1047⟩,(R Z2582 u52 52),Z3875,(R (R (R Z5372 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6448,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R u121 Z2957 121),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z5488 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5538 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1555,(R Z6576 u95 95),Z1555,Z1555⟩,(R u57 Z3033 57),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z342 7),(R (R Z5777 u114 114) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1894,(R (R Z7588 u28 28) u95 95),Z1894,Z1894⟩,Z3415,(R (R (R (R Z5083 u26 26) u84 84) u90 90) u115 115)⟩,⟨⟨Z811,(R Z6038 u77 77),Z811,Z811⟩,(R Z2318 u47 47),Z3716,(R Z5292 u114 114)⟩,⟨⟨Z1114,(R Z6276 u77 77),Z1114,Z1114⟩,Z2761,(R (R (R Z4295 u26 26) u90 90) u115 115),(R (R (R Z5395 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5583,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z6734,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,(R u62 Z3181 62),(R (R (R Z4946 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5821 u124 124),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u7 Z1981 7),Z3472,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨Z864,Z6100,Z864,Z864⟩,(R u62 Z2368 62),Z3778,(R (R (R Z5329 u26 26) u90 90) u102 102)⟩,⟨⟨Z1187,(R Z6348 u80 80),Z1187,Z1187⟩,Z2836,(R Z4771 u76 76),Z5418⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5642 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6893,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R (R Z3232 u47 47) u64 64),(R Z5005 u102 102)⟩,⟨⟨Z559,Z5902,Z559,Z559⟩,(R u121 Z2126 121),Z3548,(R (R (R Z5202 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u115 115),Z6148,(R (R (R (R Z968 u67 67) u84 84) u87 87) u115 115),(R (R (R (R Z968 u67 67) u84 84) u87 87) u115 115)⟩,(R (R Z2477 u47 47) u64 64),Z3854,(R (R (R Z5347 u26 26) u90 90) u115 115)⟩,⟨⟨Z1360,Z6400,Z1360,Z1360⟩,(R u57 Z2942 57),(R (R (R Z4795 u26 26) u76 76) u90 90),(R (R Z5455 u102 102) u107 107)⟩⟩,⟨⟨⟨Z269,(R (R Z5733 u102 102) u115 115),Z269,Z269⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z7207 u75 75),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z3355,(R Z5040 u124 124)⟩,⟨⟨Z663,Z5986,Z663,Z663⟩,Z2245,Z3633,(R Z5238 u107 107)⟩,⟨⟨Z1058,(R (R Z6200 u75 75) u95 95),Z1058,Z1058⟩,Z2625,Z3880,(R (R (R Z5376 u26 26) u90 90) u114 114)⟩,⟨⟨(R Z1469 u30 30),Z6472,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 Z2962 121),(R (R Z4859 u76 76) u107 107),(R (R Z5501 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5553 u107 107) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1566,(R Z6588 u95 95),Z1566,Z1566⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u1 Z392 1),(R (R Z5794 u107 107) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R Z7592 u28 28),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,Z3427,(R Z5088 u84 84)⟩,⟨⟨(R u1 Z823 1),Z6046,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u111 Z2332 111),Z3735,Z5309⟩,⟨⟨Z1128,(R Z6296 u80 80),Z1128,Z1128⟩,Z2770,(R (R Z4311 u26 26) u90 90),(R (R Z5399 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5602 u102 102) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z1672 1),Z6798,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3197 126),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z503,Z5834,Z503,Z503⟩,(R u7 Z1993 7),Z3505,(R (R Z5172 u84 84) u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z6110 u80 80),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u126 Z2384 126),Z3784,(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R Z1206 u56 56),Z6356,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u120 Z2853 120),(R (R Z4778 u76 76) u114 114),(R Z5426 u115 115)⟩⟩,⟨⟨⟨Z162,(R Z5709 u102 102),Z162,Z162⟩,⟨(R Z1788 u36 36),Z6897,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u111 Z3254 111),(R Z5011 u102 102)⟩,⟨⟨(R Z571 u28 28),Z5950,(R Z571 u28 28),(R Z571 u28 28)⟩,Z2159,Z3579,(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z976,Z6168,Z976,Z976⟩,(R (R Z2506 u80 80) u128 128),Z3861,(R (R (R Z5363 u26 26) u90 90) u102 102)⟩,⟨⟨Z1376,(R Z6409 u28 28),Z1376,Z1376⟩,(R u57 Z2948 57),(R Z4813 u76 76),(R Z5464 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5746 u102 102) u115 115),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z7403 u80 80),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z3373,Z5053⟩,⟨⟨(R (R Z702 u77 77) u80 80),(R Z5994 u95 95),(R (R Z702 u77 77) u80 80),(R (R Z702 u77 77) u80 80)⟩,Z2252,Z3645,Z5246⟩,⟨⟨(R Z1074 u69 69),(R Z6220 u75 75),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2722,(R (R Z4059 u26 26) u90 90),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨(R (R Z1496 u77 77) u95 95),Z6508,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4864 u76 76),(R Z5510 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5564 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1606,Z6636,Z1606,Z1606⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z440,(R (R Z5803 u107 107) u114 114),Z440,Z440⟩,⟨Z1928,(R Z7742 u28 28),Z1928,Z1928⟩,Z3441,(R (R Z5138 u84 84) u102 102)⟩,⟨⟨(R u65 Z843 65),Z6060,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u62 Z2354 62),Z3742,(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2781 62),Z4405,(R (R (R Z5404 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5615 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z1700 65),(R Z6885 u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z3205 126),(R Z4964 u124 124)⟩,⟨⟨(R Z519 u15 15),(R Z5842 u114 114),(R Z519 u15 15),(R Z519 u15 15)⟩,(R (R Z2053 u36 36) u56 56),Z3521,(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z926,Z6120,Z926,Z926⟩,(R u111 Z2430 111),Z3803,(R (R (R Z5338 u26 26) u90 90) u124 124)⟩,⟨⟨Z1235,(R Z6363 u28 28),Z1235,Z1235⟩,(R u120 (R u116 Z2911 116) 120),(R (R (R Z4786 u26 26) u76 76) u90 90),(R Z5432 u102 102)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5716 u102 102),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6995 u28 28),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z3325,(R Z5019 u124 124)⟩,⟨⟨(R Z620 u15 15),(R Z5968 u77 77),(R Z620 u15 15),(R Z620 u15 15)⟩,Z2187,Z3609,Z5222⟩,⟨⟨Z1023,(R Z6178 u75 75),Z1023,Z1023⟩,(R u57 Z2518 57),Z3866,(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),(R Z6416 u95 95),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,(R u121 Z2953 121),(R Z4830 u76 76),(R (R Z5479 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5756 u107 107) u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u100 Z1866 100),(R Z7479 u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z3380,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩,⟨⟨Z771,Z6010,Z771,Z771⟩,Z2261,Z3675,(R Z5261 u102 102)⟩,⟨⟨Z1079,(R Z6244 u77 77),Z1079,Z1079⟩,Z2732,(R (R Z4259 u26 26) u90 90),(R (R (R (R Z5385 u26 26) u90 90) u107 107) u115 115)⟩,⟨⟨(R u126 Z1530 126),(R (R Z6534 u28 28) u95 95),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z3019 57),(R (R Z4869 u76 76) u107 107),(R Z5516 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5534 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u126 Z1546 126),(R Z6554 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z3030 57),(R (R Z4883 u76 76) u114 114)⟩,⟨⟨(R u7 Z339 7),(R Z5768 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1879,(R Z7527 u28 28),Z1879,Z1879⟩,Z3388,(R (R (R Z5080 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z779 u15 15),Z6030,(R Z779 u15 15),(R Z779 u15 15)⟩,Z2304,Z3710,(R Z5275 u124 124)⟩,⟨⟨Z1105,(R Z6264 u77 77),Z1105,Z1105⟩,Z2743,(R (R Z4283 u26 26) u90 90),(R (R (R Z5391 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5576 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1643,Z6674,Z1643,Z1643⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨Z484,(R (R Z5810 u107 107) u115 115),Z484,Z484⟩,Z1936,Z3469,(R Z5150 u84 84)⟩,⟨⟨(R u65 Z853 65),Z6078,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u62 Z2364 62),Z3763,(R (R (R Z5325 u26 26) u90 90) u124 124)⟩,⟨⟨(R u7 Z1148 7),(R Z6328 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2807 126),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R (R Z5413 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5628,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1734 u36 36),Z6890,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R u126 Z3210 126) u128 128),(R Z5002 u102 102)⟩,⟨⟨Z553,Z5878,Z553,Z553⟩,(R u57 Z2089 57),Z3545,(R (R (R Z5199 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6136 u95 95),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z2454,Z3833,(R (R Z5344 u26 26) u90 90)⟩,⟨⟨Z1341,Z6380,Z1341,Z1341⟩,(R u57 Z2938 57),(R (R (R Z4792 u26 26) u76 76) u90 90),Z5439⟩⟩,⟨⟨⟨Z247,(R (R Z5726 u102 102) u114 114),Z247,Z247⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7091,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z3351,Z5032⟩,⟨⟨Z653,Z5978,Z653,Z653⟩,(R Z2212 u47 47),Z3616,Z5231⟩,⟨⟨Z1049,(R (R Z6194 u28 28) u75 75),Z1049,Z1049⟩,(R Z2584 u52 52),Z3876,(R (R (R Z5373 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z6452,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,(R u121 Z2959 121),(R (R Z4852 u76 76) u102 102),(R (R Z5494 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5540 u102 102) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1557,(R Z6580 u95 95),Z1557,Z1557⟩,(R u57 Z3034 57),(R (R Z4910 u84 84) u102 102)⟩,⟨⟨(R u7 Z343 7),(R Z5778 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1897,(R Z7589 u28 28),Z1897,Z1897⟩,Z3422,(R (R (R Z5084 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z6040 u77 77),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2319 u47 47),Z3718,(R Z5296 u124 124)⟩,⟨⟨Z1124,(R Z6280 u77 77),Z1124,Z1124⟩,Z2766,(R (R Z4297 u26 26) u90 90),(R (R Z5396 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5586 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1659,(R Z6779 u80 80),Z1659,Z1659⟩,(R u62 Z3182 62),(R (R (R Z4947 u26 26) u90 90) u115 115)⟩,⟨⟨(R Z491 u90 90),(R (R Z5823 u114 114) u115 115),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u7 Z1984 7),Z3498,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩,⟨⟨Z877,(R Z6102 u75 75),Z877,Z877⟩,Z2370,Z3780,(R (R Z5330 u26 26) u90 90)⟩,⟨⟨Z1193,Z6350,Z1193,Z1193⟩,Z2837,(R (R Z4773 u76 76) u102 102),(R Z5420 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5649,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1765,Z6894,Z1765,Z1765⟩,(R Z3233 u64 64),(R (R Z5006 u102 102) u114 114)⟩,⟨⟨Z561,Z5906,Z561,Z561⟩,Z2136,Z3550,(R (R (R Z5203 u26 26) u90 90) u115 115)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u115 115),Z6150,(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,(R Z2480 u64 64),Z3858,(R (R Z5348 u26 26) u90 90)⟩,⟨⟨(R Z1363 u28 28),Z6404,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2945 57),(R (R (R (R Z4797 u26 26) u76 76) u90 90) u124 124),(R (R Z5459 u102 102) u115 115)⟩⟩,⟨⟨⟨Z270,(R Z5734 u102 102),Z270,Z270⟩,⟨(R u100 Z1857 100),(R (R Z7217 u28 28) u75 75),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3357,(R Z5043 u114 114)⟩,⟨⟨(R Z676 u30 30),Z5988,(R Z676 u30 30),(R Z676 u30 30)⟩,Z2246,Z3635,Z5239⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6208 u75 75),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2632,Z3881,(R (R (R Z5377 u26 26) u90 90) u115 115)⟩,⟨⟨(R Z1470 u30 30),Z6492,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2963 121),(R Z4861 u76 76),(R Z5502 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5557 u107 107) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1574 u15 15),(R Z6600 u95 95),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R (R Z3094 u28 28) u64 64),(R Z4926 u102 102)⟩,⟨⟨(R u1 Z398 1),(R (R Z5796 u107 107) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R Z7593 u28 28),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,Z3428,(R Z5101 u84 84)⟩,⟨⟨(R u1 Z828 1),Z6048,(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z2346 u77 77),Z3737,(R (R Z5313 u26 26) u90 90)⟩,⟨⟨(R u7 Z1132 7),(R Z6300 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2772,(R Z4347 u114 114),(R (R (R Z5401 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5604 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z1689 65),(R Z6808 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3198 126),(R Z4955 u102 102)⟩,⟨⟨(R Z514 u15 15),(R (R Z5838 u114 114) u115 115),(R Z514 u15 15),(R Z514 u15 15)⟩,(R u7 Z1996 7),Z3512,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z6112 u80 80),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u126 Z2386 126),Z3786,(R (R (R Z5334 u26 26) u90 90) u114 114)⟩,⟨⟨(R Z1207 u56 56),Z6358,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R (R Z2877 u87 87) u103 103) u115 115),(R (R Z4782 u76 76) u124 124),Z5427⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5710 u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R (R Z1817 u67 67) u103 103) u107 107) u115 115),Z6900,(R (R (R (R Z1817 u67 67) u103 103) u107 107) u115 115),(R (R (R (R Z1817 u67 67) u103 103) u107 107) u115 115)⟩,(R (R Z3259 u95 95) u128 128),Z5013⟩,⟨⟨Z605,Z5956,Z605,Z605⟩,Z2177,Z3589,Z5209⟩,⟨⟨Z982,(R (R Z6172 u75 75) u77 77),Z982,Z982⟩,Z2507,Z3862,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107)⟩,⟨⟨(R Z1389 u95 95),(R Z6410 u28 28),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u121 Z2949 121),(R (R Z4820 u76 76) u114 114),Z5466⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5749 u102 102),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z7407 u80 80),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z3375,(R (R Z5062 u84 84) u102 102)⟩,⟨⟨(R Z703 u77 77),(R Z5996 u95 95),(R Z703 u77 77),(R Z703 u77 77)⟩,Z2254,Z3647,(R Z5258 u102 102)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z6232 u75 75),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2723,(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z5382 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z1497 u77 77) u95 95),Z6512,(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4866 u76 76) u124 124),(R Z5512 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5565,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1614,Z6652,Z1614,Z1614⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z453,(R (R (R Z5805 u107 107) u114 114) u124 124),Z453,Z453⟩,⟨Z1929,(R Z7743 u28 28),Z1929,Z1929⟩,Z3443,(R (R Z5140 u84 84) u102 102)⟩,⟨⟨(R u65 Z845 65),(R Z6062 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u62 Z2356 62),Z3756,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6311 u28 28) u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2789 62),(R (R Z4531 u102 102) u114 114),(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5617 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z1701 65),(R Z6886 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z3206 126),(R Z4980 u102 102)⟩,⟨⟨Z547,(R Z5846 u115 115),Z547,Z547⟩,(R (R Z2055 u36 36) u56 56),Z3522,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z932,Z6124,Z932,Z932⟩,(R u111 (R u79 Z2431 79) 111),Z3805,(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R u57 Z1248 57),(R Z6368 u95 95),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u120 Z2914 120),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R Z5434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5717 u102 102) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u100 Z1848 100),(R Z6996 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3326,Z5020⟩,⟨⟨(R Z621 u15 15),(R Z5970 u80 80),(R Z621 u15 15),(R Z621 u15 15)⟩,Z2188,Z3610,(R Z5224 u102 102)⟩,⟨⟨Z1032,(R Z6180 u75 75),Z1032,Z1032⟩,(R u121 Z2550 121),Z3868,(R (R (R (R Z5368 u26 26) u90 90) u102 102) u115 115)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6424,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u121 Z2954 121),(R Z4831 u76 76),(R Z5482 u114 114)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5757 u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1871,(R Z7491 u28 28),Z1871,Z1871⟩,Z3382,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨Z772,Z6012,Z772,Z772⟩,(R Z2264 u36 36),Z3689,(R Z5264 u102 102)⟩,⟨⟨Z1082,(R Z6248 u77 77),Z1082,Z1082⟩,Z2735,(R (R Z4263 u26 26) u90 90),(R (R (R Z5386 u26 26) u90 90) u107 107)⟩,⟨⟨(R u126 Z1535 126),(R Z6538 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z3020 57),(R (R (R Z4870 u76 76) u107 107) u114 114),Z5517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5536 u102 102) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1547 u90 90),(R Z6556 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u57 Z3031 57),(R (R Z4887 u76 76) u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z5772 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1885,(R Z7568 u28 28),Z1885,Z1885⟩,Z3412,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z780 u15 15),Z6032,(R Z780 u15 15),(R Z780 u15 15)⟩,Z2313,Z3712,(R Z5286 u114 114)⟩,⟨⟨Z1107,(R Z6268 u77 77),Z1107,Z1107⟩,Z2744,(R (R Z4287 u26 26) u90 90),(R (R (R Z5392 u26 26) u90 90) u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5577 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1654 u95 95) u128 128),Z6688,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5817 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1937,Z3470,(R (R Z5151 u84 84) u114 114)⟩,⟨⟨(R u65 Z854 65),Z6080,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u62 Z2365 62),Z3775,(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R u7 Z1149 7),(R Z6332 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R (R Z5414 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5631,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u100 Z1740 100),(R Z6891 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z3211,(R (R Z5003 u102 102) u107 107)⟩,⟨⟨Z555,(R Z5894 u80 80),Z555,Z555⟩,(R u57 Z2095 57),Z3546,(R (R Z5200 u26 26) u90 90)⟩,⟨⟨(R (R (R (R Z966 u67 67) u84 84) u87 87) u115 115),Z6138,(R (R (R (R Z966 u67 67) u84 84) u87 87) u115 115),(R (R (R (R Z966 u67 67) u84 84) u87 87) u115 115)⟩,Z2472,Z3835,(R (R Z5345 u26 26) u90 90)⟩,⟨⟨Z1353,Z6382,Z1353,Z1353⟩,(R u57 Z2939 57),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R Z5441 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5728 u102 102),Z267,Z267⟩,⟨(R u100 Z1853 100),(R Z7097 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3352,(R Z5034 u124 124)⟩,⟨⟨Z654,Z5980,Z654,Z654⟩,Z2242,Z3619,Z5234⟩,⟨⟨Z1054,(R (R Z6195 u28 28) u75 75),Z1054,Z1054⟩,Z2585,Z3877,(R (R Z5374 u26 26) u90 90)⟩,⟨⟨Z1459,(R Z6460 u95 95),Z1459,Z1459⟩,(R u121 Z2960 121),(R (R (R Z4853 u76 76) u102 102) u114 114),(R Z5498 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5541 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1560,(R Z6584 u95 95),Z1560,Z1560⟩,(R u121 Z3057 121),(R Z4911 u84 84)⟩,⟨⟨(R u7 Z344 7),(R Z5788 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1914,(R Z7590 u28 28),Z1914,Z1914⟩,Z3424,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z6042 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2320,Z3729,(R Z5299 u114 114)⟩,⟨⟨Z1126,(R Z6292 u77 77),Z1126,Z1126⟩,Z2767,(R (R Z4299 u26 26) u90 90),(R (R (R Z5397 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5599 u102 102) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z1663 1),(R (R Z6783 u28 28) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z3191 62),(R (R Z4948 u26 26) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5824 u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u7 Z1987 7),Z3501,(R Z5165 u84 84)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6104 u75 75),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u126 Z2377 126),Z3782,(R (R (R Z5331 u26 26) u90 90) u107 107)⟩,⟨⟨Z1203,Z6352,Z1203,Z1203⟩,Z2839,(R Z4774 u76 76),Z5423⟩⟩,⟨⟨⟨Z141,(R Z5652 u124 124),Z141,Z141⟩,⟨Z1779,Z6895,Z1779,Z1779⟩,(R (R Z3234 u47 47) u64 64),(R Z5008 u102 102)⟩,⟨⟨Z564,Z5910,Z564,Z564⟩,Z2151,Z3572,(R (R Z5204 u26 26) u90 90)⟩,⟨⟨Z971,Z6154,Z971,Z971⟩,(R u111 Z2481 111),Z3859,(R (R (R Z5350 u26 26) u90 90) u124 124)⟩,⟨⟨(R Z1364 u28 28),Z6406,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2946 57),(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z5460 u102 102)⟩⟩,⟨⟨⟨Z290,(R (R Z5739 u102 102) u114 114),Z290,Z290⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z7253 u28 28) u75 75),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z3359,(R Z5047 u115 115)⟩,⟨⟨Z696,(R Z5990 u28 28),Z696,Z696⟩,Z2248,Z3641,Z5240⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6212 u75 75),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R Z2635 u52 52),Z3882,(R (R Z5378 u26 26) u90 90)⟩,⟨⟨(R Z1471 u30 30),(R Z6494 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 Z2964 121),(R (R Z4862 u76 76) u114 114),Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5560 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1577 u15 15),Z6614,(R Z1577 u15 15),(R Z1577 u15 15)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4927⟩,⟨⟨(R u1 Z401 1),(R (R Z5800 u107 107) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7596 u28 28),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3430,(R Z5111 u84 84)⟩,⟨⟨(R u1 Z830 1),Z6052,(R u1 Z830 1),(R u1 Z830 1)⟩,Z2348,Z3738,(R (R Z5314 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z6304 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2777 62),Z4391,(R (R Z5402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5607 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z1692 65),(R Z6829 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z3199 126),Z4958⟩,⟨⟨(R Z515 u15 15),(R Z5839 u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,Z2030,Z3515,(R (R (R Z5181 u84 84) u114 114) u124 124)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6114,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u126 Z2390 126),Z3789,(R (R (R Z5335 u26 26) u90 90) u115 115)⟩,⟨⟨(R u120 Z1223 120),Z6360,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u120 (R u116 Z2905 116) 120),(R (R (R Z4784 u26 26) u76 76) u90 90),(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5711 u102 102) u114 114),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u100 Z1845 100),(R Z6961 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3318,Z5014⟩,⟨⟨Z606,Z5958,Z606,Z606⟩,Z2183,Z3591,(R Z5211 u102 102)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z6174 u75 75) u80 80),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u57 Z2509 57),Z3863,(R (R (R Z5365 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),(R Z6411 u28 28),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,(R u121 Z2951 121),(R Z4825 u76 76),(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5754 u107 107),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z7413 u28 28) u80 80),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z3376,(R (R Z5067 u84 84) u114 114)⟩,⟨⟨(R Z704 u80 80),Z5998,(R Z704 u80 80),(R Z704 u80 80)⟩,Z2255,Z3663,(R (R Z5259 u102 102) u107 107)⟩,⟨⟨Z1076,(R (R Z6236 u77 77) u80 80),Z1076,Z1076⟩,Z2729,(R (R Z4191 u26 26) u90 90),(R (R (R Z5383 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z1498 u77 77),Z6514,(R Z1498 u77 77),(R Z1498 u77 77)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4867 u76 76),Z5513⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5566 u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6656,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z461 u26 26),(R (R Z5806 u107 107) u114 114),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1930,(R Z7754 u28 28),Z1930,Z1930⟩,Z3445,(R (R Z5141 u84 84) u102 102)⟩,⟨⟨(R u65 Z847 65),(R Z6068 u95 95),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u62 Z2358 62),Z3759,(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R u7 Z1143 7),(R (R Z6316 u80 80) u95 95),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 Z2790 62),(R Z4551 u102 102),(R (R (R Z5407 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5618 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1703 65),Z6887,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z3207 126),Z4984⟩,⟨⟨Z548,(R Z5848 u124 124),Z548,Z548⟩,(R u120 (R u100 Z2073 100) 120),Z3524,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z938,Z6128,Z938,Z938⟩,(R u111 (R u79 Z2437 79) 111),Z3806,(R (R (R Z5341 u26 26) u90 90) u102 102)⟩,⟨⟨(R u121 Z1274 121),Z6370,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u120 (R u116 Z2916 116) 120),(R (R (R Z4789 u26 26) u76 76) u90 90),Z5435⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5718 u102 102) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u100 Z1849 100),(R Z7068 u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z3337,(R (R Z5023 u107 107) u114 114)⟩,⟨⟨(R Z623 u15 15),(R Z5972 u80 80),(R Z623 u15 15),(R Z623 u15 15)⟩,Z2198,Z3613,(R Z5226 u107 107)⟩,⟨⟨Z1044,(R Z6184 u75 75),Z1044,Z1044⟩,(R u121 Z2551 121),Z3873,(R (R (R Z5369 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6428,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u121 Z2955 121),(R (R Z4836 u76 76) u124 124),(R Z5483 u115 115)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5759 u107 107) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1873,Z7506,Z1873,Z1873⟩,Z3384,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102)⟩,⟨⟨Z774,Z6014,Z774,Z774⟩,(R u100 Z2279 100),Z3692,(R Z5267 u102 102)⟩,⟨⟨(R Z1101 u30 30),(R Z6252 u77 77),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2738,(R (R (R Z4271 u26 26) u90 90) u102 102),(R (R (R (R Z5388 u26 26) u90 90) u107 107) u124 124)⟩,⟨⟨(R u126 Z1536 126),(R Z6542 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z3021 57),(R (R (R Z4871 u76 76) u107 107) u115 115),(R Z5519 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18841 ok18841)
