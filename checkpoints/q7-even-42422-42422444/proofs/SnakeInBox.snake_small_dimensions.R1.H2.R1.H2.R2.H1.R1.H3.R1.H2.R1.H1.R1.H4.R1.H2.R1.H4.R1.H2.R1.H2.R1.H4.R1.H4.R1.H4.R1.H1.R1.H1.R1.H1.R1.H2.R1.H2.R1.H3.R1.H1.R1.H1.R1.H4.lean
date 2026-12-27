import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32126 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228570166) (lf 90117) (lf 90117)) (node (lf 1958055) (lf 1116994970625966138) (lf 1958055) (lf 1958055)) (node (lf 1098995421161226388) (lf 1130507971215212582) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293467) (lf 855765298966937620) (lf 3293467) (lf 3293467))) (node (node (lf 13691617421) (lf 819749693805723692) (lf 13691617421) (lf 13691617421)) (node (lf 9224227824150620029082) (lf 125358554316900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 1130525565012131902) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293515) (lf 8560009910810986151962) (lf 3293515) (lf 3293515))) (node (node (lf 101165338624136) (lf 116561117970484) (lf 101165338624136) (lf 101165338624136)) (node (lf 117111478853827) (lf 1103473177297993736) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 738665111585325064) (lf 1957999) (lf 1957999)) (node (lf 1785867) (lf 765702102512386084) (lf 1785867) (lf 1785867))) (node (node (lf 125905692565667) (lf 119860459126838) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476249747652) (lf 1130531059751780372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1153058410180968632) (lf 7231844329804901122060) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 116558433517592) (lf 7453367408067613327408) (lf 116558433517592) (lf 116558433517592)))) (node (node (node (lf 1597603) (lf 14228652096) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 1117009268706312256) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 138001058709546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 936836688792256534) (lf 3195179) (lf 3195179))) (node (node (lf 5436219409) (lf 918836590108164140) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405495) (lf 15034171604) (lf 106115691405495) (lf 106115691405495)) (node (lf 127008828350631) (lf 138001997561926) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 855768597501820954) (lf 3375461) (lf 3375461))) (node (node (lf 1812111373) (lf 125358016593972) (lf 1812111373) (lf 1812111373)) (node (lf 8412634141899923931268) (lf 1130517864806744072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 202317522337872) (lf 8781442887394336833544) (lf 202317522337872) (lf 202317522337872)) (node (lf 100059182432267) (lf 909817290588504100) (lf 100059182432267) (lf 100059182432267))) (node (node (lf 1400875) (lf 1117015865104990262) (lf 1400875) (lf 1400875)) (node (lf 128657491853515) (lf 1103469879971020826) (lf 128657491853515) (lf 128657491853515)) (node (lf 1720444884563640382) (lf 792710506137124876) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 8633977029991542095896) (lf 104465953390654) (lf 8633977029991542095896) (lf 8633977029991542095896)))) (node (node (node (lf 10000375941) (lf 13422805064) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091763) (lf 1053947874377547840) (lf 105015777091763) (lf 105015777091763)) (node (lf 1153045214564843680) (lf 1130511270421233712) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522869) (lf 882802288551657494) (lf 3522869) (lf 3522869))) (node (node (lf 117108257235077) (lf 123159530799148) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115557171377) (lf 128657088561258) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032805) (lf 1130534362313244752) (lf 8121032805) (lf 8121032805)) (node (lf 3441009) (lf 7453250305681208459296) (lf 3441009) (lf 3441009))) (node (node (lf 6375596055) (lf 15033417780) (lf 6375596055) (lf 6375596055)) (node (lf 126457260597442) (lf 1103472078054785036) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023603) (lf 8191264170624869285896) (lf 2023603) (lf 2023603)) (node (lf 1053947873035026443) (lf 1071957877524906022) (lf 1053947873035026443) (lf 1053947873035026443))) (node (node (lf 24741897609229) (lf 8633941019886220738618) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1130534358689366042) (lf 5436465227) (lf 5436465227)) (node (lf 3350935) (lf 8781695091172493295628) (lf 3350935) (lf 3350935)) (node (lf 9150620972045170425880) (lf 127555697705048) (lf 9150620972045170425880) (lf 9150620972045170425880)))) (node (node (node (lf 110511187370117) (lf 15302606948) (lf 110511187370117) (lf 110511187370117)) (node (lf 136351858475160) (lf 1026943873765376072) (lf 136351858475160) (lf 136351858475160)) (node (lf 15772442787) (lf 134703463465030) (lf 15772442787) (lf 15772442787)) (node (lf 3473729) (lf 104459510726678) (lf 3473729) (lf 3473729))) (node (node (lf 18143619768329) (lf 119858981683252) (lf 18143619768329) (lf 18143619768329)) (node (lf 13356277955) (lf 136354475262072) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098538) (lf 7453151213295266594824) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359103) (lf 7674755349754201849888) (lf 3359103) (lf 3359103))) (node (node (lf 11208532131) (lf 981890284097372214) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 1130488178797658132) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523800631) (lf 7305577262904345001996) (lf 8523800631) (lf 8523800631)) (node (lf 125352782102539) (lf 8781442906086034505770) (lf 125352782102539) (lf 125352782102539))) (node (node (lf 103915460010125) (lf 1035947773545726010) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034097868) (lf 1103478676735262756) (lf 15034097868) (lf 15034097868)) (node (lf 3211535) (lf 6493992585651732906004) (lf 3211535) (lf 3211535)) (node (lf 12214255668) (lf 8781587035567761784900) (lf 12214255668) (lf 12214255668))))) (node (node (node (node (lf 155659) (lf 128655075131446) (lf 155659) (lf 155659)) (node (lf 35737416605713) (lf 8412616123096857378880) (lf 35737416605713) (lf 35737416605713)) (node (lf 135254830104774) (lf 1103492970520854566) (lf 135254830104774) (lf 135254830104774)) (node (lf 3244321) (lf 7674755343157132083220) (lf 3244321) (lf 3244321))) (node (node (lf 647185) (lf 119858310578220) (lf 647185) (lf 647185)) (node (lf 12953559227) (lf 125358956970084) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616103) (lf 1103490773510832196) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 7010510430214329516058) (lf 3244369) (lf 3244369))) (node (node (lf 3959676955) (lf 1035933474257109044) (lf 3959676955) (lf 3959676955)) (node (lf 125908377182403) (lf 1130500272620437512) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523735143) (lf 7231871349203642138632) (lf 8523735143) (lf 8523735143)) (node (lf 15435874315) (lf 7305703376888051138596) (lf 15435874315) (lf 15435874315))) (node (node (lf 1026915284114751620) (lf 119860995997750) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747592) (lf 137999446966294) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2105595) (lf 7453223273088327909388) (lf 2105595) (lf 2105595)) (node (lf 954863186761662488) (lf 8781541988576371720240) (lf 954863186761662488) (lf 954863186761662488)))) (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (node (lf 12550824099) (lf 1035947773948379200) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 1103492970789290026) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 792723697592205334) (lf 3326251) (lf 3326251))) (node (node (lf 1812127763) (lf 837764097147093036) (lf 1812127763) (lf 1812127763)) (node (lf 105565935583414) (lf 136354073313400) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076870068535266394310) (lf 1130534361642156102) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539301) (lf 909811793030365210) (lf 3539301) (lf 3539301))) (node (node (lf 270357) (lf 125358553464884) (lf 270357) (lf 270357)) (node (lf 1630279) (lf 1130525561388253192) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 909828288926007304) (lf 974899) (lf 974899)) (node (lf 125351036878859) (lf 828755801064947750) (lf 125351036878859) (lf 125351036878859))) (node (node (lf 10994736881380184383498) (lf 1026920779055136822) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 130306155323595) (lf 1130496975293464602) (lf 130306155323595) (lf 130306155323595)) (node (lf 17249018049) (lf 101164465717260) (lf 17249018049) (lf 17249018049)) (node (lf 119860995751960) (lf 107764488273988) (lf 119860995751960) (lf 119860995751960)))) (node (node (node (lf 13221666949) (lf 15302492260) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 123158994157640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 1130514568956166192) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 96762929217558) (lf 3391803) (lf 3391803))) (node (node (lf 116558232961156) (lf 123159933452332) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197695665) (lf 136354476015736) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835916005) (lf 1103509466953613406) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391859) (lf 792721501253402656) (lf 3391859) (lf 3391859))) (node (node (lf 35736342700049) (lf 7084387493895012302902) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259987013) (lf 1130496974353940492) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859795) (lf 999873890375893000) (lf 1859795) (lf 1859795)) (node (lf 14631469063) (lf 7674728331454972461094) (lf 14631469063) (lf 14631469063))) (node (node (lf 1351104630041640972) (lf 981894682412384314) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1130507970812559392) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 855765297221779476) (lf 3383707) (lf 3383707)) (node (lf 102266124582956) (lf 882809986475393086) (lf 102266124582956) (lf 102266124582956)))) (node (node (node (lf 109961364447364) (lf 15302656100) (lf 109961364447364) (lf 109961364447364)) (node (lf 34638576115755) (lf 123158725115976) (lf 34638576115755) (lf 34638576115755)) (node (lf 1603338648727339076) (lf 138002669437008) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195205) (lf 909834881834975254) (lf 3195205) (lf 3195205))) (node (node (lf 48930482233365) (lf 864793387331960884) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624729795) (lf 9150639029324633423974) (lf 13624729795) (lf 13624729795)) (node (lf 129207851638955) (lf 909801896485765128) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473791) (lf 8560226086891635212320) (lf 3473791) (lf 3473791))) (node (node (lf 12013854883) (lf 8633941017687197483062) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 1103475377126588436) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023655) (lf 8191020978444014092300) (lf 2023655) (lf 2023655)) (node (lf 13691453464) (lf 909820589123387434) (lf 13691453464) (lf 13691453464))) (node (node (lf 8707655931444491223180) (lf 1026943872825851962) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 1103490771363348516) (lf 1745107) (lf 1745107)) (node (lf 3326223) (lf 738671708655091732) (lf 3326223) (lf 3326223)) (node (lf 1671220) (lf 1044943972181147718) (lf 1671220) (lf 1671220))))) (node (node (node (node (lf 548883) (lf 14228602938) (lf 548883) (lf 548883)) (node (lf 1369129474381414416) (lf 119860459208768) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16510599366) (lf 134701315194918) (lf 16510599366) (lf 16510599366)) (node (lf 3309861) (lf 1071938082557329428) (lf 3309861) (lf 3309861))) (node (node (lf 2214731789) (lf 7379517379178834346028) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 136354475901048) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 138001863344196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227993) (lf 765696604954247194) (lf 3227993) (lf 3227993))) (node (node (lf 12483518610) (lf 119860189790260) (lf 12483518610) (lf 12483518610)) (node (lf 117111478853765) (lf 1130507969201946632) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438324303) (lf 6494019600652427411464) (lf 69826438324303) (lf 69826438324303)) (node (lf 819749693805658123) (lf 855785095276511268) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 1324087979878400006) (lf 1053958873251921974) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1486246156383641610) (lf 138001460477974) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2105581) (lf 828753600296828940) (lf 2105581) (lf 2105581)) (node (lf 1008908581313396760) (lf 8781560002974881234992) (lf 1008908581313396760) (lf 1008908581313396760)))) (node (node (node (lf 4630618117) (lf 13691846728) (lf 4630618117) (lf 4630618117)) (node (lf 169328347856932) (lf 1026943873228505152) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321435) (lf 1130525563669954602) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 792724797103849494) (lf 3211569) (lf 3211569))) (node (node (lf 12013756563) (lf 9150449846254446313516) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028256) (lf 136354475966584) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266164902) (lf 1130525565817438282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 1071941381092212762) (lf 3359083) (lf 3359083))) (node (node (lf 2214846491) (lf 15034171444) (lf 2214846491) (lf 2214846491)) (node (lf 12027628456416746422278) (lf 1130534357481406472) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2023669) (lf 7453340364479616499720) (lf 2023669) (lf 2023669)) (node (lf 900819985864507403) (lf 855785095410728998) (lf 900819985864507403) (lf 900819985864507403))) (node (node (lf 102815948431523) (lf 1116992771602710582) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 1130511268944838682) (lf 130306155323589) (lf 130306155323589)) (node (lf 3187075) (lf 7453367388276404027404) (lf 3187075) (lf 3187075)) (node (lf 116558434123800) (lf 108863999901766) (lf 116558434123800) (lf 116558434123800)))) (node (node (node (lf 319495) (lf 1786068) (lf 319495) (lf 319495)) (node (lf 1107989974220161190) (lf 1026937276695609416) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504023779) (lf 138000521166896) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 114361557975062) (lf 3211583) (lf 3211583))) (node (node (lf 10256524826167014998022) (lf 123156846067756) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9445602264933595480224) (lf 1053968771272491110) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1117020816129425608) (lf 6051162634893771505672) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424633) (lf 101165807894560) (lf 3424633) (lf 3424633))) (node (node (lf 15033704600) (lf 981886985562439734) (lf 15033704600) (lf 15033704600)) (node (lf 44535120453641) (lf 1103490769752735756) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040053) (lf 5903624713299868942348) (lf 2040053) (lf 2040053)) (node (lf 125358956118027) (lf 909818390100131878) (lf 125358956118027) (lf 125358956118027))) (node (node (lf 103915460059301) (lf 123158994042938) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 134700912541728) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 7453178241490100633620) (lf 3260681) (lf 3260681)) (node (lf 14228488236) (lf 909831584239665214) (lf 14228488236) (lf 14228488236)))) (node (node (node (lf 352267) (lf 1835134) (lf 352267) (lf 352267)) (node (lf 1414164371814563866) (lf 1026930674659786824) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128108474425541) (lf 1130511271360757822) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211591) (lf 111056580591638) (lf 3211591) (lf 3211591))) (node (node (lf 10330573015638421454856) (lf 119859250151476) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15235375299) (lf 1103458883646619656) (lf 15235375299) (lf 15235375299)) (node (lf 9224435015574619766954) (lf 693629115311538184) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 425995) (lf 8781695102167609573408) (lf 425995) (lf 425995))) (node (node (lf 8338730055520019054755) (lf 954873084379725878) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 138001058529300) (lf 110514274869385) (lf 110514274869385)) (node (lf 1693419988264484952) (lf 76971719704588) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 125354526933016) (lf 1044928579018358826) (lf 125354526933016) (lf 125354526933016))) (node (node (lf 1450155) (lf 123157785591866) (lf 1450155) (lf 1450155)) (node (lf 1794259) (lf 1103509463061299236) (lf 1794259) (lf 1794259)) (node (lf 3211543) (lf 765693306419363860) (lf 3211543) (lf 3211543)) (node (lf 15301640244) (lf 999910174259609674) (lf 15301640244) (lf 15301640244))))) (node (node (node (node (lf 1335429) (lf 126456320278586) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 123159530963008) (lf 3691421747) (lf 3691421747)) (node (lf 189124053770264) (lf 1103512761730449446) (lf 189124053770264) (lf 189124053770264)) (node (lf 3260711) (lf 84668301131798) (lf 3260711) (lf 3260711))) (node (node (lf 3288473609) (lf 8633895976193365557292) (lf 3288473609) (lf 3288473609)) (node (lf 69823216705591) (lf 1117018065604640868) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 1130514570432561222) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244383) (lf 909828290133966874) (lf 3244383) (lf 3244383))) (node (node (lf 119859250946194) (lf 109959619084340) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907840311429) (lf 1130512367248523272) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449944145) (lf 7305703361494888349704) (lf 7449944145) (lf 7449944145)) (node (lf 119858310512651) (lf 7453340379872779288612) (lf 119858310512651) (lf 119858310512651))) (node (node (lf 12282290339) (lf 1053962171786805302) (lf 12282290339) (lf 12282290339)) (node (lf 129207314784459) (lf 16845045782) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941693) (lf 7453250294686092181516) (lf 1941693) (lf 1941693)) (node (lf 918844285347495960) (lf 8781695110963702595632) (lf 918844285347495960) (lf 918844285347495960)))) (node (node (node (lf 9463472261) (lf 125357748158536) (lf 9463472261) (lf 9463472261)) (node (lf 34638307581975) (lf 8634103152771341254720) (lf 34638307581975) (lf 34638307581975)) (node (lf 141302345375905) (lf 134702523875376) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375413) (lf 909820588183601174) (lf 3375413) (lf 3375413))) (node (node (lf 3556941843) (lf 1008916279237083180) (lf 3556941843) (lf 3556941843)) (node (lf 106115691389089) (lf 125358553677924) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500755045) (lf 134704133767248) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 828753601639006240) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 14630764596) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 1103466580496564236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007219) (lf 891787498916200456) (lf 2007219) (lf 2007219)) (node (lf 100064014286859) (lf 936849888703545382) (lf 100064014286859) (lf 100064014286859))) (node (node (lf 1053944578930204834) (lf 981890284365807674) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 936861435992506508) (lf 1130517866014703642) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260675) (lf 8560199054298754662412) (lf 3260675) (lf 3260675)) (node (lf 119856969007128) (lf 111063023157322) (lf 119856969007128) (lf 119856969007128)))) (node (node (node (lf 79791760533807327459983364) (lf 15705210986) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 136902151184537) (lf 123159933681736) (lf 136902151184537) (lf 136902151184537)) (node (lf 15772475619) (lf 1130534360165761072) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 882809985133166614) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 864791188308672564) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 136354072608888) (lf 4765294659) (lf 4765294659)) (node (lf 136355080077512) (lf 630578720528236552) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539321) (lf 7453367399271520305184) (lf 3539321) (lf 3539321))) (node (node (lf 2617548835) (lf 9150422830154240180278) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 1130517865075179532) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523817079) (lf 6493920523659648335884) (lf 8523817079) (lf 8523817079)) (node (lf 128657893703691) (lf 1044926379995103270) (lf 128657893703691) (lf 128657893703691))) (node (node (lf 97318390243469) (lf 1026937275756085306) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252492816) (lf 1103473179177041956) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3195149) (lf 7010483405318030360596) (lf 3195149) (lf 3195149)) (node (lf 126455380754476) (lf 8560226103384309628990) (lf 126455380754476) (lf 126455380754476)))) (node (node (node (lf 112711552835717) (lf 15301853284) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916399583387) (lf 1053952272424058952) (lf 103916399583387) (lf 103916399583387)) (node (lf 130307497435301) (lf 1103496270666399806) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 7010483408616565243930) (lf 3342663) (lf 3342663))) (node (node (lf 101715094446217) (lf 1116994970222805044) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940559313576148996) (lf 1103469878763061256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726061) (lf 6272631650169745866760) (lf 15906726061) (lf 15906726061)) (node (lf 1671175) (lf 747687704002871332) (lf 1671175) (lf 1671175))) (node (node (lf 55528894341157) (lf 8633977046484216512566) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035269) (lf 1130514567077117972) (lf 128107132035269) (lf 128107132035269)) (node (lf 141303956185273) (lf 7231817308207136849932) (lf 141303956185273) (lf 141303956185273)) (node (lf 954857689203441688) (lf 936849889374634032) (lf 954857689203441688) (lf 954857689203441688))) (node (node (lf 1400999) (lf 8634112156672061128762) (lf 1400999) (lf 1400999)) (node (lf 14698569875) (lf 1103478676869480486) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 855785094202769428) (lf 3326231) (lf 3326231)) (node (lf 1032244) (lf 1071978764487606360) (lf 1032244) (lf 1032244)))))) (node (node (node (node (node (lf 155653) (lf 14631223350) (lf 155653) (lf 155653)) (node (lf 1958079) (lf 954873085050814528) (lf 1958079) (lf 1958079)) (node (lf 134154714382484) (lf 1103489671985922086) (lf 134154714382484) (lf 134154714382484)) (node (lf 3391773) (lf 7453367392674450538516) (lf 3391773) (lf 3391773))) (node (node (lf 112161729912964) (lf 837764092583641132) (lf 112161729912964) (lf 112161729912964)) (node (lf 9224227824150619963546) (lf 128657089200234) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041038983332) (lf 1103509464806129726) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342667) (lf 7453223280784909303834) (lf 3342667) (lf 3342667))) (node (node (lf 101165808427144) (lf 119859652853812) (lf 101165808427144) (lf 101165808427144)) (node (lf 125907571876035) (lf 1130494775062216712) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960551) (lf 8560027915313891016712) (lf 7449960551) (lf 7449960551)) (node (lf 1835019) (lf 8560054952304818077732) (lf 1835019) (lf 1835019))) (node (node (lf 125905692565637) (lf 123158994010166) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 1103512760522489876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056427) (lf 7453205258689818394636) (lf 2056427) (lf 2056427)) (node (lf 119856968400920) (lf 882802289893998640) (lf 119856968400920) (lf 119856968400920)))) (node (node (node (lf 106663500726404) (lf 14631305280) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550856883) (lf 116561118478400) (lf 12550856883) (lf 12550856883)) (node (lf 1126021967331868874) (lf 1130507971483648042) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244331) (lf 87966836064278) (lf 3244331) (lf 3244331))) (node (node (lf 1204243) (lf 954865387127128108) (lf 1204243) (lf 1204243)) (node (lf 12953575611) (lf 125358957035620) (lf 12953575611) (lf 12953575611)) (node (lf 135805726941383) (lf 1130525565549002822) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 8191210137324945391642) (lf 3391845) (lf 3391845))) (node (node (lf 221205) (lf 13691240500) (lf 221205) (lf 221205)) (node (lf 8412670170696942895236) (lf 134699301928968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 202317522337840) (lf 855785093397463048) (lf 202317522337840) (lf 202317522337840)) (node (lf 102258474123275) (lf 999889283538681892) (lf 102258474123275) (lf 102258474123275))) (node (node (lf 58827831877675) (lf 123157517156406) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173263995074) (lf 1130491477735243802) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1720444884563509310) (lf 8560081960708442816524) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 119860458881048) (lf 1044939579503476798) (lf 119860458881048) (lf 119860458881048)))) (node (node (node (lf 11074117765) (lf 1736908) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957927) (lf 1116998269160849472) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589553824) (lf 1103490772168654896) (lf 140752589553824) (lf 140752589553824)) (node (lf 3359031) (lf 891809487940616214) (lf 3359031) (lf 3359031))) (node (node (lf 83572884127876) (lf 1053958872580833324) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115557171361) (lf 136353669955704) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258185) (lf 134705744511064) (lf 7047258185) (lf 7047258185)) (node (lf 3457393) (lf 765699903489130528) (lf 3457393) (lf 3457393))) (node (node (lf 6375858207) (lf 1035953265466703924) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 1130493675819008012) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 8781559980984648679432) (lf 2056419) (lf 2056419)) (node (lf 112163608395783) (lf 7453340380972290916390) (lf 112163608395783) (lf 112163608395783))) (node (node (lf 26941055082509) (lf 9150449853951027707962) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1130494776672829472) (lf 5436465223) (lf 5436465223)) (node (lf 3449251) (lf 720657306387398676) (lf 3449251) (lf 3449251)) (node (lf 1116976278928293912) (lf 1044957171689521246) (lf 1116976278928293912) (lf 1116976278928293912)))) (node (node (node (lf 10201669764) (lf 15705260138) (lf 10201669764) (lf 10201669764)) (node (lf 1116998273120780440) (lf 1035951073020133448) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8634112179769926238370) (lf 134703731900490) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522881) (lf 999903577189629974) (lf 3522881) (lf 3522881))) (node (node (lf 48930482233367) (lf 123157516566580) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624713411) (lf 9150621013826612281444) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545428901930) (lf 666607517547266056) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3383707) (lf 909815091565248544) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 1008911881861595190) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 1130491477332590612) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791)) (node (lf 128651317035019) (lf 909828291207708714) (lf 128651317035019) (lf 128651317035019))) (node (node (lf 130303739076749) (lf 1053962172055240762) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097864) (lf 1130500274499485732) (lf 15034097864) (lf 15034097864)) (node (lf 3244303) (lf 7231862348601457147924) (lf 3244303) (lf 3244303)) (node (lf 12482723892) (lf 8781560015069509140550) (lf 12482723892) (lf 12482723892))))) (node (node (node (node (lf 286731) (lf 12214845494) (lf 286731) (lf 286731)) (node (lf 4362477613) (lf 8633977051981774651456) (lf 4362477613) (lf 4362477613)) (node (lf 14899888326) (lf 1130514568285077542) (lf 14899888326) (lf 14899888326)) (node (lf 3277089) (lf 909808494495481876) (lf 3277089) (lf 3277089))) (node (node (lf 647199) (lf 94566456131628) (lf 647199) (lf 647199)) (node (lf 12685107373) (lf 128657491853418) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 1103496271069052996) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 7453232287984164061210) (lf 3342673) (lf 3342673))) (node (node (lf 3959644179) (lf 105561572507700) (lf 3959644179) (lf 3959644179)) (node (lf 117111747322053) (lf 134702523547656) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927759) (lf 7305658325498614562824) (lf 7449927759) (lf 7449927759)) (node (lf 15704342539) (lf 7674638258362913259556) (lf 15704342539) (lf 15704342539))) (node (node (lf 125355399856260) (lf 123159530881078) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044949476249731208) (lf 137999849668630) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056429) (lf 7674584201973245181964) (lf 2056429) (lf 2056429)) (node (lf 8412535036313332006936) (lf 7674755358550294872112) (lf 8412535036313332006936) (lf 8412535036313332006936)))) (node (node (node (lf 2483101701) (lf 128655746220096) (lf 2483101701) (lf 2483101701)) (node (lf 12550824083) (lf 1053962172457893952) (lf 12550824083) (lf 12550824083)) (node (lf 192420910841886) (lf 1130514568553513002) (lf 192420910841886) (lf 192420910841886)) (node (lf 3391789) (lf 909817289648668694) (lf 3391789) (lf 3391789))) (node (node (lf 10403094675) (lf 954868685662060588) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 14631469182) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 1103496271471706186) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 8560199061995336056858) (lf 3359079) (lf 3359079))) (node (node (lf 270349) (lf 126458065109044) (lf 270349) (lf 270349)) (node (lf 56629748359235) (lf 1103509461182251016) (lf 56629748359235) (lf 56629748359235)) (node (lf 811059) (lf 936849886690279432) (lf 811059) (lf 811059)) (node (lf 8456142859) (lf 7453250308979743342630) (lf 8456142859) (lf 8456142859))) (node (node (lf 10994736881380117200906) (lf 8634112154473037873206) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724082829) (lf 1130500273828397082) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248821441) (lf 1044936278015803404) (lf 17248821441) (lf 17248821441)) (node (lf 1026937273474383896) (lf 1044942878038360132) (lf 1026937273474383896) (lf 1026937273474383896)))) (node (node (node (lf 13221798021) (lf 15436709990) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974287311026) (lf 1026932878649098312) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6778806339) (lf 1103496269726875696) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 1044931877552914454) (lf 3440955) (lf 3440955))) (node (node (lf 116558434312324) (lf 1026940573351444524) (lf 116558434312324) (lf 116558434312324)) (node (lf 141300197630113) (lf 1035953273251348580) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 1130534363252768862) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 8560081971703559094304) (lf 3252619) (lf 3252619))) (node (node (lf 10625612834976808763408) (lf 7379535399074901999670) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 40136939708425) (lf 1103478675124649996) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 1044909887320686600) (lf 1859763) (lf 1859763)) (node (lf 125358553464843) (lf 7453376409769309945894) (lf 125358553464843) (lf 125358553464843))) (node (node (lf 97318390292645) (lf 1008916280176607290) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1130512368859136032) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 909808493555531796) (lf 3178761) (lf 3178761)) (node (lf 105564659515436) (lf 7453376422963449479230) (lf 105564659515436) (lf 105564659515436)))) (node (node (node (lf 13423018121) (lf 15436873830) (lf 13423018121) (lf 13423018121)) (node (lf 34638576050203) (lf 8486529204579442917448) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339044) (lf 134705745166440) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227973) (lf 107758045659158) (lf 3227973) (lf 3227973))) (node (node (lf 48929945329673) (lf 900822184887795764) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161600707) (lf 1053968765098475622) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234498250) (lf 74772696449032) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539327) (lf 8781587015776552484896) (lf 3539327) (lf 3539327))) (node (node (lf 15235080355) (lf 9150449851752004452406) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 1130496974890811412) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781943) (lf 8559955859918876213260) (lf 16577781943) (lf 16577781943)) (node (lf 14228324376) (lf 8560199070791429079082) (lf 14228324376) (lf 14228324376))) (node (node (lf 8707709976289488486540) (lf 1035951072080609338) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 1130514568150859812) (lf 14698586323) (lf 14698586323)) (node (lf 3178773) (lf 828753600833699860) (lf 3178773) (lf 3178773)) (node (lf 1736756) (lf 936859779073704010) (lf 1736756) (lf 1736756))))) (node (node (node (node (lf 548899) (lf 14631256122) (lf 548899) (lf 548899)) (node (lf 12953460909) (lf 123158994092096) (lf 12953460909) (lf 12953460909)) (node (lf 135254830104774) (lf 137999850078246) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162407) (lf 8781695095570539806740) (lf 3162407) (lf 3162407))) (node (node (lf 3288473613) (lf 954863188103839788) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 15034056830) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608643271) (lf 1103509465208782916) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277145) (lf 7453277323980437848090) (lf 3277145) (lf 3277145))) (node (node (lf 14631002258) (lf 123158724673588) (lf 14631002258) (lf 14631002258)) (node (lf 125907571875973) (lf 1103489669972656136) (lf 125907571875973) (lf 125907571875973)) (node (lf 13503584176538450182222) (lf 7453250292487068925960) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 837764092583575563) (lf 909828290805055524) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 1324114368157466630) (lf 116560447389750) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12175328513094792527882) (lf 138002265882646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105533) (lf 7010510422517748121612) (lf 2105533) (lf 2105533)) (node (lf 8633913979596758794264) (lf 8560226095687728234544) (lf 8633913979596758794264) (lf 8633913979596758794264)))) (node (node (node (lf 2483200005) (lf 14228717640) (lf 2483200005) (lf 2483200005)) (node (lf 169328347856916) (lf 1035951072483262528) (lf 169328347856916) (lf 169328347856916)) (node (lf 15034212570) (lf 1103509463463952426) (lf 15034212570) (lf 15034212570)) (node (lf 3244337) (lf 101166210138134) (lf 3244337) (lf 3244337))) (node (node (lf 14161240211) (lf 864785694911365164) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 15034122366) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 1103509465611436106) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 6493992592248802672672) (lf 3391851) (lf 3391851))) (node (node (lf 2214846487) (lf 125358956118068) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 1103463281961631756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056437) (lf 855758701897170952) (lf 2056437) (lf 2056437)) (node (lf 116560446799883) (lf 882806693175001126) (lf 116560446799883) (lf 116560446799883))) (node (node (lf 129204227498147) (lf 7379562422871689527354) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 1130512368456482842) (lf 114912724033677) (lf 114912724033677)) (node (lf 3195139) (lf 7674755338759085572108) (lf 3195139) (lf 3195139)) (node (lf 1026940572009267224) (lf 1044943977549987910) (lf 1026940572009267224) (lf 1026940572009267224)))) (node (node (node (lf 581639) (lf 1835220) (lf 581639) (lf 581639)) (node (lf 106115288719513) (lf 1053958874459881544) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772459235) (lf 1130525564072607792) (lf 15772459235) (lf 15772459235)) (node (lf 3244351) (lf 12348751894) (lf 3244351) (lf 3244351))) (node (node (lf 10256632912558071889926) (lf 1026915281496997932) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9445602264933327044768) (lf 1117019166055792742) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136355080093924) (lf 6272523563778688778248) (lf 136355080093924) (lf 136355080093924)) (node (lf 3449251) (lf 1044936279357980704) (lf 3449251) (lf 3449251))) (node (node (lf 15033958561) (lf 1008908583326662710) (lf 15033958561) (lf 15033958561)) (node (lf 57730333745223) (lf 1130512367516958732) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007269) (lf 6051198665889813790732) (lf 2007269) (lf 2007269)) (node (lf 136354072559627) (lf 8560199068592405823526) (lf 136354072559627) (lf 136354072559627))) (node (node (lf 95119232770189) (lf 1026932877709574202) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 137999447425056) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 693635712381304852) (lf 3293449) (lf 3293449)) (node (lf 14631141420) (lf 8560199081786545356862) (lf 14631141420) (lf 14631141420)))) (node (node (node (lf 614411) (lf 126459138850916) (lf 614411) (lf 614411)) (node (lf 1414162721943142426) (lf 8634112164368642523208) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 125909316706469) (lf 1130512370872401982) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 1044946171204288534) (lf 3227975) (lf 3227975))) (node (node (lf 10330573015638421438472) (lf 123157785034804) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 9224444022773874507946) (lf 7453205256490795139080) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 12214255627) (lf 6494001601647080685604) (lf 12214255627) (lf 12214255627))) (node (node (lf 1351717) (lf 981894682143948854) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1130507970007253012) (lf 128107132035271) (lf 128107132035271)) (node (lf 206716307161192) (lf 6272586616372495335436) (lf 206716307161192) (lf 206716307161192)) (node (lf 128653061865496) (lf 882806693846089776) (lf 128653061865496) (lf 128653061865496))) (node (node (lf 1450151) (lf 8486529196882861523002) (lf 1450151) (lf 1450151)) (node (lf 1728707) (lf 1103512761596231716) (lf 1728707) (lf 1728707)) (node (lf 3227927) (lf 7453277320681902964756) (lf 3227927) (lf 3227927)) (node (lf 15435874356) (lf 1044946171204403274) (lf 15435874356) (lf 15435874356))))) (node (node (node (node (lf 1597573) (lf 128655343566906) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 1026937276158738496) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248486395928) (lf 1130534359494672422) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3309863) (lf 999883785980035094) (lf 3309863) (lf 3309863))) (node (node (lf 5435957257) (lf 819749698637578284) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672799) (lf 1053968770332967014) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805324288199) (lf 1103496271203270726) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277151) (lf 101165405241370) (lf 3277151) (lf 3277151))) (node (node (lf 2214813717) (lf 14228750388) (lf 2214813717) (lf 2214813717)) (node (lf 125908377182341) (lf 1103492968507588616) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944113) (lf 7453277314084833198088) (lf 7449944113) (lf 7449944113)) (node (lf 1026915279751708679) (lf 855774095059959844) (lf 1026915279751708679) (lf 1026915279751708679))) (node (node (lf 127005875298467) (lf 1117012566570106934) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 138003608223766) (lf 129207314768067) (lf 129207314768067)) (node (lf 1153058959936815292) (lf 765688908372852748) (lf 1153058959936815292) (lf 1153058959936815292)) (node (lf 954873082366459928) (lf 891817192172601406) (lf 954873082366459928) (lf 954873082366459928)))) (node (node (node (lf 10000343173) (lf 126457259802696) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578662) (lf 1026926276613275712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589668560) (lf 138001058758704) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391797) (lf 93464394285078) (lf 3391797) (lf 3391797))) (node (node (lf 3556974613) (lf 8633977040986658373676) (lf 3556974613) (lf 3556974613)) (node (lf 141300197744825) (lf 1053968770869837926) (lf 141300197744825) (lf 141300197744825)) (node (lf 8121032807) (lf 1130525566220091472) (lf 8121032807) (lf 8121032807)) (node (lf 3309935) (lf 7010510433512864399392) (lf 3309935) (lf 3309935))) (node (node (lf 4228112411) (lf 125359358771252) (lf 4228112411) (lf 4228112411)) (node (lf 13490512067) (lf 1130488178260787212) (lf 13490512067) (lf 13490512067)) (node (lf 2056439) (lf 8560181037701221892104) (lf 2056439) (lf 2056439)) (node (lf 116560715268107) (lf 101166210547750) (lf 116560715268107) (lf 116560715268107))) (node (node (lf 1417261) (lf 1008911882130030650) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 137999044771866) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3293443) (lf 8781559983183671934988) (lf 3293443) (lf 3293443)) (node (lf 1117015863091724312) (lf 1044946176573243466) (lf 1117015863091724312) (lf 1117015863091724312)))) (node (node (node (lf 9740205138888510980100) (lf 16644735096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105565532897432) (lf 1026940575230492744) (lf 105565532897432) (lf 105565532897432)) (node (lf 15504007363) (lf 134702926594110) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 891817184522125334) (lf 3375425) (lf 3375425))) (node (node (lf 18143619768341) (lf 900819985864507444) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 125359358984292) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 666607513118081032) (lf 1925227) (lf 1925227)) (node (lf 3187075) (lf 882793493800976416) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 837769594705231926) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 1130525561656688652) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147495) (lf 828743704692031500) (lf 8121147495) (lf 8121147495)) (node (lf 136354475212811) (lf 7453277332776530870314) (lf 136354475212811) (lf 136354475212811))) (node (node (lf 130304007577765) (lf 116560715825210) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556937) (lf 1130494776941264932) (lf 123709085556937) (lf 123709085556937)) (node (lf 3244301) (lf 7453205263087864905748) (lf 3244301) (lf 3244301)) (node (lf 128654404042796) (lf 999903577189843006) (lf 128654404042796) (lf 128654404042796)))) (node (node (node (lf 11543879812) (lf 136354877866086) (lf 11543879812) (lf 11543879812)) (node (lf 105015911211163) (lf 1117002667207360584) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229124) (lf 1130517868430622782) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162443) (lf 7231844337501482516506) (lf 3162443) (lf 3162443))) (node (node (lf 101715631349897) (lf 102263037575220) (lf 101715631349897) (lf 101715631349897)) (node (lf 11953940559313576148996) (lf 1130491476527284232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676941) (lf 6493992579054663139336) (lf 15906676941) (lf 15906676941)) (node (lf 1671179) (lf 828755800930730020) (lf 1671179) (lf 1671179))) (node (node (lf 55528894275589) (lf 9150485880549023481910) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455598217) (lf 1103496267847827476) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153058410315284712) (lf 7453178237092054122508) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 819738698689445912) (lf 1044936280431722544) (lf 819738698689445912) (lf 819738698689445912))) (node (node (lf 1564843) (lf 9150620990736868098106) (lf 1564843) (lf 1564843)) (node (lf 117112149942421) (lf 1130500274633703462) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490073) (lf 909828289731313684) (lf 3490073) (lf 3490073)) (lf 102266795671606))))) (node (node (node (node (node (lf 286725) (lf 15033876534) (lf 286725) (lf 286725)) (node (lf 1071961176731369638) (lf 981894682815037504) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14967005383) (lf 1103490771497566246) (lf 14967005383) (lf 14967005383)) (node (lf 3440925) (lf 882786896731209748) (lf 3440925) (lf 3440925))) (node (node (lf 139275) (lf 900814488306352172) (lf 139275) (lf 139275)) (node (lf 9224218816401005428890) (lf 14228750462) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 1130531062570352702) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 738675007189975066) (lf 3178833) (lf 3178833))) (node (node (lf 828750302635262088) (lf 123158187737140) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111747289283) (lf 1130496974085505032) (lf 117111747289283) (lf 117111747289283)) (node (lf 8523735147) (lf 6494001586253917896712) (lf 8523735147) (lf 8523735147)) (node (lf 15301640199) (lf 828759099465662500) (lf 15301640199) (lf 15301640199))) (node (node (lf 94569074278532) (lf 1026932877441138742) (lf 94569074278532) (lf 94569074278532)) (node (lf 8560226109437932765320) (lf 1130534358286712852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2056411) (lf 720652912099065868) (lf 2056411) (lf 2056411)) (node (lf 1026904284635496472) (lf 8560172052492199690288) (lf 1026904284635496472) (lf 1026904284635496472)))) (node (node (node (lf 1089541) (lf 15033958464) (lf 1089541) (lf 1089541)) (node (lf 12282388643) (lf 123159933616192) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 1130511270018580522) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260715) (lf 1044923081459761174) (lf 3260715) (lf 3260715))) (node (node (lf 1543675923) (lf 981886984891351084) (lf 1543675923) (lf 1543675923)) (node (lf 12953575607) (lf 126458468663398) (lf 12953575607) (lf 12953575607)) (node (lf 131407143297191) (lf 1103509465343000646) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 7453376403172240179226) (lf 3424613) (lf 3424613))) (node (node (lf 221197) (lf 14631469108) (lf 221197) (lf 221197)) (node (lf 8412670172895966150788) (lf 137997836812296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 202317119488048) (lf 882806691161735176) (lf 202317119488048) (lf 202317119488048)) (node (lf 13690634251) (lf 1044925280483475492) (lf 13690634251) (lf 13690634251))) (node (node (lf 10994520700901422022666) (lf 8486529194683838267446) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128657491845314) (lf 1130493676758532122) (lf 128657491845314) (lf 128657491845314)) (node (lf 1720444884026638398) (lf 855785093665898508) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 123158993764376) (lf 891820490707484740) (lf 123158993764376) (lf 123158993764376)))) (node (node (node (lf 13221601413) (lf 1786060) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 116561924390984) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 1130512369932877872) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 909823886718533654) (lf 3424567) (lf 3424567))) (node (node (lf 116558434312338) (lf 1117009267364134956) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115557105825) (lf 125359359737956) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500738633) (lf 134706147213400) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 7453277327278972731424) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 125352782102580) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 1130494775330652172) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056403) (lf 936823495189987336) (lf 2056403) (lf 2056403)) (node (lf 14228750347) (lf 7305793449980110340134) (lf 14228750347) (lf 14228750347))) (node (node (lf 1351106279510458404) (lf 864793391492759610) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 1130496975696117792) (lf 6376005711) (lf 6376005711)) (node (lf 3482023) (lf 738671705165316116) (lf 3482023) (lf 3482023)) (node (lf 11543150636) (lf 1071984267011932264) (lf 11543150636) (lf 11543150636)))) (node (node (node (lf 109961364447364) (lf 16644784248) (lf 109961364447364) (lf 109961364447364)) (node (lf 136352328261784) (lf 1053965471529648200) (lf 136352328261784) (lf 136352328261784)) (node (lf 1876069) (lf 138002266783818) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1044939574134423574) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 1035927976698888244) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161584323) (lf 1035953267077333092) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 720650709317632008) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 8560199065293870940192) (lf 3408255) (lf 3408255))) (node (node (lf 12013838499) (lf 8412580088802280210486) (lf 12013838499) (lf 12013838499)) (node (lf 57730333810761) (lf 1103472078591655956) (lf 57730333810761) (lf 57730333810761)) (node (lf 2040055) (lf 7674512144379207122956) (lf 2040055) (lf 2040055)) (node (lf 94568200896536) (lf 7453340383171314171946) (lf 94568200896536) (lf 94568200896536))) (node (node (lf 6936768500368374268044) (lf 1117012566838542394) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1130507971080994852) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 7453223277486374420500) (lf 3260687) (lf 3260687)) (node (lf 12885426228) (lf 936857580050448454) (lf 12885426228) (lf 12885426228))))) (node (node (node (node (lf 548875) (lf 105565599039546) (lf 548875) (lf 548875)) (node (lf 3288702993) (lf 900825487046672448) (lf 3288702993) (lf 3288702993)) (node (lf 16510599378) (lf 1103496269055787046) (lf 16510599378) (lf 16510599378)) (node (lf 3195173) (lf 8781587009179482718228) (lf 3195173) (lf 3195173))) (node (node (lf 9961593097067841011718) (lf 6863008545114027376684) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12953559213) (lf 136354073247864) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 1130517868833275972) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342675) (lf 747682206444732442) (lf 3342675) (lf 3342675))) (node (node (lf 10404224882845061103626) (lf 112163608395828) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907840344261) (lf 138001058430984) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523735119) (lf 7453232278088559411208) (lf 8523735119) (lf 8523735119)) (node (lf 1032203) (lf 792723700276658212) (lf 1032203) (lf 1032203))) (node (node (lf 125355869642884) (lf 1026937275487649846) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 138000118136854) (lf 1663051) (lf 1663051)) (node (lf 2056381) (lf 738667310608580620) (lf 2056381) (lf 2056381)) (node (lf 8633895965198249279512) (lf 909823887658270768) (lf 8633895965198249279512) (lf 8633895965198249279512)))) (node (node (node (lf 4630585349) (lf 136352327729216) (lf 4630585349) (lf 4630585349)) (node (lf 837769598262853778) (lf 1117012567241195584) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1576329145188204574) (lf 1130517867088445482) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3440941) (lf 90165859352598) (lf 3440941) (lf 3440941))) (node (node (lf 12013707411) (lf 981890283426283564) (lf 12013707411) (lf 12013707411)) (node (lf 35738356162593) (lf 125359359688804) (lf 35738356162593) (lf 35738356162593)) (node (lf 8781695141208057757862) (lf 1130517869235929162) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424615) (lf 999883785980543002) (lf 3424615) (lf 3424615))) (node (node (lf 172045) (lf 136353669906484) (lf 172045) (lf 172045)) (node (lf 56630151028807) (lf 1130531058946473992) (lf 56630151028807) (lf 56630151028807)) (node (lf 679987) (lf 101164197281800) (lf 679987) (lf 679987)) (node (lf 837769590141796363) (lf 828759099599880230) (lf 837769590141796363) (lf 837769590141796363))) (node (node (lf 12550774955) (lf 1035927978309894198) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 138001058578458) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303889002688) (lf 7453340366678639755276) (lf 141303889002688) (lf 141303889002688)) (node (lf 1053958871238656024) (lf 909835988728627270) (lf 1053958871238656024) (lf 1053958871238656024)))) (node (node (node (lf 73735) (lf 15705145450) (lf 73735) (lf 73735)) (node (lf 1107986675685277862) (lf 1053954476413370440) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6778806307) (lf 1130517867491098672) (lf 6778806307) (lf 6778806307)) (node (lf 3473723) (lf 1071953475719790614) (lf 3473723) (lf 3473723))) (node (node (lf 30238650343447) (lf 1053962171115716652) (lf 30238650343447) (lf 30238650343447)) (node (lf 7121298999747529801888) (lf 1117018066544164964) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835915977) (lf 1103512766159634536) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 8781442900588476366880) (lf 3375481) (lf 3375481))) (node (node (lf 123708011454617) (lf 918836590779252790) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933703852103) (lf 1130500272888872972) (lf 48933703852103) (lf 48933703852103)) (node (lf 1728691) (lf 666609712141336588) (lf 1728691) (lf 1728691)) (node (lf 128657088397323) (lf 7674737338654227218470) (lf 128657088397323) (lf 128657088397323))) (node (node (lf 103915728511147) (lf 900822188511789114) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 1130514567882424352) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 81369766215700) (lf 3211529) (lf 3211529)) (node (lf 109962706092076) (lf 891817185730150462) (lf 109962706092076) (lf 109962706092076)))) (node (node (node (lf 106507) (lf 15705309290) (lf 106507) (lf 106507)) (node (lf 1414164371814629418) (lf 8634103157169387765832) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13134550210374361710628) (lf 134706147819630) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260741) (lf 909835981346619414) (lf 3260741) (lf 3260741))) (node (node (lf 48930482233353) (lf 112162668757044) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235342531) (lf 1117019159881777254) (lf 15235342531) (lf 15235342531)) (node (lf 9224444023324234498218) (lf 1044909887320145928) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 11543085067) (lf 1044923081460219936) (lf 11543085067) (lf 11543085067))) (node (node (lf 12013887651) (lf 864791192469504054) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 1103478675661520916) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023607) (lf 8781316788803793485836) (lf 2023607) (lf 2023607)) (node (lf 14630977560) (lf 8560226092389193351210) (lf 14630977560) (lf 14630977560))) (node (node (lf 8707709974640019669132) (lf 1053965470590124090) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 1103496268921569316) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 7453232284685629177876) (lf 3195157) (lf 3195157)) (node (lf 1785908) (lf 8560226109981379395658) (lf 1785908) (lf 1785908))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033909306) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12886352044) (lf 1053954475876499520) (lf 12886352044) (lf 12886352044)) (node (lf 66526426767385) (lf 1130525563401519142) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211559) (lf 855768595756695574) (lf 3211559) (lf 3211559))) (node (node (lf 5435957261) (lf 981884785868062764) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956091) (lf 1035953272311824484) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108608643239) (lf 1103512763743715396) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293529) (lf 792718202718519322) (lf 3293529) (lf 3293529))) (node (node (lf 14631256219) (lf 1026930672914726964) (lf 14631256219) (lf 14631256219)) (node (lf 125908377247941) (lf 1130511267736879112) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943847) (lf 765686709349597192) (lf 16040943847) (lf 16040943847)) (node (lf 112161729118219) (lf 101166076330020) (lf 112161729118219) (lf 112161729118219))) (node (node (lf 1324114369164140550) (lf 1026940574022533174) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 120410282221763) (lf 134704133701654) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007277) (lf 7453232280287582666764) (lf 2007277) (lf 2007277)) (node (lf 954868684319883288) (lf 999895880608448560) (lf 954868684319883288) (lf 954868684319883288)))) (node (node (node (lf 4630683653) (lf 14631370824) (lf 4630683653) (lf 4630683653)) (node (lf 169328347742228) (lf 1117015865776078912) (lf 169328347742228) (lf 169328347742228)) (node (lf 141302345490641) (lf 1130531061228175402) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260721) (lf 909818389160312854) (lf 3260721) (lf 3260721))) (node (node (lf 945853788618653843) (lf 918844286689673260) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115691421881) (lf 1035953272848695396) (lf 106115691421881) (lf 106115691421881)) (node (lf 1908841) (lf 1103512764146368586) (lf 1908841) (lf 1908841)) (node (lf 3441003) (lf 7453223284083444187168) (lf 3441003) (lf 3441003))) (node (node (lf 4228128799) (lf 126458467762228) (lf 4228128799) (lf 4228128799)) (node (lf 12027736542807803314182) (lf 1130484879725854732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2007267) (lf 882780299661443080) (lf 2007267) (lf 2007267)) (node (lf 1026920777309929483) (lf 891813892429758502) (lf 1026920777309929483) (lf 1026920777309929483))) (node (node (lf 129205167038635) (lf 918839889582620730) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 1103492969715548186) (lf 130306155323533) (lf 130306155323533)) (node (lf 3227907) (lf 909804096448970764) (lf 3227907) (lf 3227907)) (node (lf 1053962169773539352) (lf 1071965575314260038) (lf 1053962169773539352) (lf 1053962169773539352)))) (node (node (node (lf 1122313) (lf 15302557796) (lf 1122313) (lf 1122313)) (node (lf 136902151184567) (lf 1117009269243183176) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 1103509463866605616) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 127555697704982) (lf 3277119) (lf 3277119))) (node (node (lf 10256632915856673923078) (lf 1035922480751755308) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9445602263833815416992) (lf 126458467958886) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108541542600) (lf 6493884492663606050824) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473785) (lf 7453340377673756033056) (lf 3473785) (lf 3473785))) (node (node (lf 123158188531864) (lf 8412553067204515938358) (lf 123158188531864) (lf 123158188531864)) (node (lf 48933166964745) (lf 1130514566540247052) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007253) (lf 6124985642184786214924) (lf 2007253) (lf 2007253)) (node (lf 14630764551) (lf 8781559997477323096102) (lf 14630764551) (lf 14630764551))) (node (node (lf 103915460059277) (lf 119860996030522) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 1103509462792863776) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 8781343814799604269076) (lf 3326217) (lf 3326217)) (node (lf 15033794604) (lf 8781560010671462629438) (lf 15033794604) (lf 15033794604)))) (node (node (node (lf 1155085) (lf 128658162139236) (lf 1155085) (lf 1155085)) (node (lf 11584834533905444192282) (lf 9150620998433449492552) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 130307766132933) (lf 1103492972131467326) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260743) (lf 122052099637270) (lf 3260743) (lf 3260743))) (node (node (lf 88520954912905) (lf 1026922976333217844) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530236715075) (lf 137997836271624) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906726117) (lf 720650713075810312) (lf 15906726117) (lf 15906726117)) (node (lf 12482723851) (lf 828753601907441700) (lf 12482723851) (lf 12482723851))) (node (node (lf 55528894275619) (lf 8412616117599299239990) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614601) (lf 1103489670777962516) (lf 114912455614601) (lf 114912455614601)) (node (lf 206716307161176) (lf 828747003226963980) (lf 206716307161176) (lf 206716307161176)) (node (lf 10201579544) (lf 891813893100847152) (lf 10201579544) (lf 10201579544))) (node (node (lf 1564849) (lf 9150611983537613340730) (lf 1564849) (lf 1564849)) (node (lf 1728659) (lf 1130534359360454692) (lf 1728659) (lf 1728659)) (node (lf 3277079) (lf 792714904183635988) (lf 3277079) (lf 3277079)) (node (lf 15704342580) (lf 1071967769371279434) (lf 15704342580) (lf 15704342580))))) (node (node (node (node (lf 1335443) (lf 12483280954) (lf 1335443) (lf 1335443)) (node (lf 3557187619) (lf 1035944475413495872) (lf 3557187619) (lf 3557187619)) (node (lf 1549304248486395928) (lf 1103478677137915946) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3326247) (lf 792721498568917014) (lf 3326247) (lf 3326247))) (node (node (lf 3288604689) (lf 7084387488397454164012) (lf 3288604689) (lf 3288604689)) (node (lf 11732417495893935570974) (lf 1117019165116268646) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 128108608413863) (lf 1130517868967493702) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 1044936278955327514) (lf 3318163) (lf 3318163))) (node (node (lf 2214813709) (lf 14631403572) (lf 2214813709) (lf 2214813709)) (node (lf 8412670172896167502018) (lf 1130514566271811592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449747505) (lf 7674638242969750470664) (lf 7449747505) (lf 7449747505)) (node (lf 1026915279751708683) (lf 8560145024297365651492) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 15503646887) (lf 119858982273078) (lf 15503646887) (lf 15503646887)) (node (lf 119860459299010) (lf 134705744510998) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438225983) (lf 8560054939110678544396) (lf 69826438225983) (lf 69826438225983)) (node (lf 1008916277894905880) (lf 909831590682116158) (lf 1008916277894905880) (lf 1008916277894905880)))) (node (node (node (lf 11074084997) (lf 128656283091016) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578646) (lf 8634112159970596012096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709957996704) (lf 1130507971886301232) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424565) (lf 101166881308694) (lf 3424565) (lf 3424565))) (node (node (lf 10182836929063844724740) (lf 119860459044908) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115691323553) (lf 1117019165653139558) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274569) (lf 1103509466014089296) (lf 7047274569) (lf 7047274569)) (node (lf 3375473) (lf 7453232291282698944544) (lf 3375473) (lf 3375473))) (node (node (lf 6375596059) (lf 126458870415412) (lf 6375596059) (lf 6375596059)) (node (lf 15503794375) (lf 1103469879031496716) (lf 15503794375) (lf 15503794375)) (node (lf 2023651) (lf 7674755336560062316552) (lf 2023651) (lf 2023651)) (node (lf 119859250151435) (lf 999900283486847014) (lf 119859250151435) (lf 119859250151435))) (node (node (lf 26941055131685) (lf 8412580091001303466042) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 1130525562596212762) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3318163) (lf 999876089399148556) (lf 3318163) (lf 3318163)) (node (lf 123155503890456) (lf 114361558040656) (lf 123155503890456) (lf 123155503890456)))) (node (node (node (lf 9740205143286557491204) (lf 1736830) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 136352328261814) (lf 1117012567778066504) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 138001461477438) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 909831583300042774) (lf 3408193) (lf 3408193))) (node (node (lf 13745439023113) (lf 112162400288820) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570601027) (lf 1117019166458445926) (lf 5570601027) (lf 5570601027)) (node (lf 61030076604459) (lf 5903624711100845686792) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 7453376406470775062560) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 7379562420672666271798) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 1103509461450686476) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447)) (node (lf 15033417739) (lf 792726998811541546) (lf 15033417739) (lf 15033417739))) (node (node (lf 103915728511117) (lf 123159933567034) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329734856) (lf 1103475378200330276) (lf 123159329734856) (lf 123159329734856)) (node (lf 3293453) (lf 720657310145576980) (lf 3293453) (lf 3293453)) (node (lf 136350985551916) (lf 1044939574134636606) (lf 136350985551916) (lf 136350985551916)))) (node (node (node (lf 13691363460) (lf 15436071014) (lf 13691363460) (lf 13691363460)) (node (lf 102816351084699) (lf 14631469260) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074085041039229092) (lf 134702925807678) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195211) (lf 7453205266386399789082) (lf 3195211) (lf 3195211))) (node (node (lf 87971199090824) (lf 900825483422728244) (lf 87971199090824) (lf 87971199090824)) (node (lf 1459221259480481796) (lf 1103472077786349576) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676909) (lf 7010501413119470108680) (lf 15906676909) (lf 15906676909)) (node (lf 1736711) (lf 7453250307880231714852) (lf 1736711) (lf 1736711))) (node (node (lf 10773132750418740527108) (lf 900819989488533558) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128106595131529) (lf 1130525562193559572) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153058410315284664) (lf 693631314334793740) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 837753097467363352) (lf 7453340386469849055280) (lf 837753097467363352) (lf 837753097467363352))) (node (node (lf 1958059) (lf 1035930177333149754) (lf 1958059) (lf 1958059)) (node (lf 134154714497220) (lf 134702523793446) (lf 134154714497220) (lf 134154714497220)) (node (lf 3195163) (lf 1044936278552674324) (lf 3195163) (lf 3195163)) (lf 105565330604086))))) (node (node (node (node (node (lf 548869) (lf 125356540198966) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 1008916280579260480) (lf 1450033) (lf 1450033)) (node (lf 16577716423) (lf 1130512369261789222) (lf 16577716423) (lf 16577716423)) (node (lf 3178785) (lf 7453376399873705295892) (lf 3178785) (lf 3178785))) (node (node (lf 253969) (lf 112161729183788) (lf 253969) (lf 253969)) (node (lf 9224227823600260169882) (lf 15034171596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029942616135) (lf 1130534361105285182) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 828753601236353050) (lf 3211601) (lf 3211601))) (node (node (lf 1269787) (lf 1026926274868150324) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 1103478674856214536) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960527) (lf 828753600028393480) (lf 7449960527) (lf 7449960527)) (node (lf 15301640203) (lf 7231916400593078714404) (lf 15301640203) (lf 15301640203))) (node (node (lf 125355869642914) (lf 1053954475205410870) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044945627757707400) (lf 137999044263958) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056379) (lf 6272631652368769122316) (lf 2056379) (lf 2056379)) (node (lf 918834389742698520) (lf 7453376415266868084784) (lf 918834389742698520) (lf 918834389742698520)))) (node (node (node (lf 872488965) (lf 125357211287616) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 1026940574693621824) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 1130512369530224682) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309867) (lf 1071944679626637334) (lf 3309867) (lf 3309867))) (node (node (lf 1812111379) (lf 8633913990591875072044) (lf 1812111379) (lf 1812111379)) (node (lf 12819325111) (lf 128657491918954) (lf 12819325111) (lf 12819325111)) (node (lf 135805189808295) (lf 1103512763877933126) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 7674755346455666966554) (lf 3457381) (lf 3457381))) (node (node (lf 2214764557) (lf 15034122292) (lf 2214764557) (lf 2214764557)) (node (lf 8412670172896167501956) (lf 1103503963624030216) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 891813890416492552) (lf 974947) (lf 974947)) (node (lf 14227505163) (lf 8781695104366632828964) (lf 14227505163) (lf 14227505163))) (node (node (lf 10994736873683535806474) (lf 8634103147273783115830) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724082885) (lf 1130494776270176282) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249018081) (lf 909828289194442764) (lf 17249018081) (lf 17249018081)) (node (lf 1026932875427872792) (lf 909834889216999492) (lf 1026932875427872792) (lf 1026932875427872792)))) (node (node (node (lf 11074183301) (lf 1835212) (lf 11074183301) (lf 11074183301)) (node (lf 855785096552530086) (lf 119860459274312) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6913040483) (lf 1103492971191943216) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 936845484885409814) (lf 3359035) (lf 3359035))) (node (node (lf 954846693886673028) (lf 116559776301100) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288670369) (lf 128657894621290) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032777) (lf 138004682096728) (lf 8121032777) (lf 8121032777)) (node (lf 3359091) (lf 7674638256163890004000) (lf 3359091) (lf 3359091))) (node (node (lf 4362346521) (lf 126452293746740) (lf 4362346521) (lf 4362346521)) (node (lf 48933166964805) (lf 1103475376589717516) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056371) (lf 8560226073697495678984) (lf 2056371) (lf 2056371)) (node (lf 136353133035531) (lf 7453367402570055188518) (lf 136353133035531) (lf 136353133035531))) (node (node (lf 1351106279510458380) (lf 954873084648161338) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 1130500274231050272) (lf 7449747535) (lf 7449747535)) (node (lf 3514795) (lf 792714901499068436) (lf 3514795) (lf 3514795)) (node (lf 100067101294636) (lf 7453367415764194721854) (lf 100067101294636) (lf 100067101294636)))) (node (node (node (lf 13422895236) (lf 1785982) (lf 13422895236) (lf 13422895236)) (node (lf 1531963) (lf 1117015866312949832) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 134704134553680) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 1071961172301299734) (lf 3178821) (lf 3178821))) (node (node (lf 18143619751945) (lf 100064014286900) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 1053967665586847844) (lf 15235326147) (lf 15235326147)) (node (lf 130307900334283) (lf 792708304429301768) (lf 130307900334283) (lf 130307900334283)) (node (lf 3441023) (lf 8781559994178788212768) (lf 3441023) (lf 3441023))) (node (node (lf 15235063971) (lf 8486367065097252634678) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1103473178103300116) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712130743) (lf 666609716570521612) (lf 16712130743) (lf 16712130743)) (node (lf 10200973336) (lf 855777393594843178) (lf 10200973336) (lf 10200973336))) (node (node (lf 8707709976289488486564) (lf 119859250708538) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 185823035670546) (lf 1103489671851704356) (lf 185823035670546) (lf 185823035670546)) (node (lf 3293455) (lf 7674584206371291693076) (lf 3293455) (lf 3293455)) (node (lf 13422362676) (lf 8560226107782356140102) (lf 13422362676) (lf 13422362676))))) (node (node (node (node (lf 286739) (lf 13691732026) (lf 286739) (lf 286739)) (node (lf 4362477585) (lf 116561924325440) (lf 4362477585) (lf 4362477585)) (node (lf 16510501062) (lf 1130517866820010022) (lf 16510501062) (lf 16510501062)) (node (lf 3227941) (lf 999880487445659668) (lf 3227941) (lf 3227941))) (node (node (lf 1140957193) (lf 7084369473998944649260) (lf 1140957193) (lf 1140957193)) (node (lf 105565801365676) (lf 125359359623268) (lf 105565801365676) (lf 105565801365676)) (node (lf 108203214782563847118798918) (lf 134703328460868) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178841) (lf 7453250302382673575962) (lf 3178841) (lf 3178841))) (node (node (lf 120409073868947) (lf 116561654906932) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377215173) (lf 1103486371437723656) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324327) (lf 7674593206973476683784) (lf 69826438324327) (lf 69826438324327)) (node (lf 94561490010123) (lf 8560081973902582349860) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 1368103) (lf 1035944474742407222) (lf 1368103) (lf 1368103)) (node (lf 1486230763019452426) (lf 138000520839190) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2105589) (lf 8560027917512914272268) (lf 2105589) (lf 2105589)) (node (lf 954865385784950808) (lf 8560199074089963962416) (lf 954865385784950808) (lf 954865385784950808)))) (node (node (node (lf 2483134469) (lf 12885934144) (lf 2483134469) (lf 2483134469)) (node (lf 29140480991253) (lf 119859653361728) (lf 29140480991253) (lf 29140480991253)) (node (lf 1576329145188204574) (lf 138000118513706) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3178801) (lf 1044925280483049494) (lf 3178801) (lf 3178801))) (node (node (lf 14161191059) (lf 8486367059599694495788) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 128657894572138) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076843046387410583718) (lf 138002265997386) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457383) (lf 1044919782925336602) (lf 3457383) (lf 3457383))) (node (node (lf 1279039888104259596) (lf 14228111412) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 56630151012419) (lf 1103512759717183496) (lf 56630151012419) (lf 56630151012419)) (node (lf 1666396739890462770) (lf 1044936277747367944) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 900819985864507399) (lf 7453277330577507614758) (lf 900819985864507399) (lf 900819985864507399))) (node (node (lf 15772000427) (lf 1053942376819408950) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 1130507970409906202) (lf 130305886871693) (lf 130305886871693)) (node (lf 3162371) (lf 855760900920426508) (lf 3162371) (lf 3162371)) (node (lf 1117009266021957656) (lf 936857586492899398) (lf 1117009266021957656) (lf 1117009266021957656)))) (node (node (node (lf 188423) (lf 1671294) (lf 188423) (lf 188423)) (node (lf 1107989974287311014) (lf 119860996145224) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 7181492323) (lf 134701986283568) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 111063023042582) (lf 3522875) (lf 3522875))) (node (node (lf 84022336846697872777953286) (lf 119858311184428) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9445602264933595545776) (lf 125358956331108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835899593) (lf 5460866824533992112136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408249) (lf 909828290536620064) (lf 3408249) (lf 3408249))) (node (node (lf 12886220952) (lf 954865387798216758) (lf 12886220952) (lf 12886220952)) (node (lf 57729796874311) (lf 1130507969470382092) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224480056518695862450) (lf 5682263784414951669772) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136353669906443) (lf 7674755353052736733222) (lf 136353669906443) (lf 136353669906443))) (node (node (lf 97318390292621) (lf 119860459159610) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1130517866417356832) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 7010456383720266088468) (lf 3227913) (lf 3227913)) (node (lf 13691617324) (lf 7674755366246876266558) (lf 13691617324) (lf 13691617324)))) (node (node (node (lf 221195) (lf 16644833400) (lf 221195) (lf 221195)) (node (lf 1414164371814629402) (lf 9150611991234194735176) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727093284) (lf 138004682702958) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162439) (lf 936859778536783894) (lf 3162439) (lf 3162439))) (node (node (lf 10330573015638421454868) (lf 116560715268148) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14161633475) (lf 1117021358905032810) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234301610) (lf 7453178234893030866952) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 425991) (lf 1071944679627096096) (lf 425991) (lf 425991))) (node (node (lf 15235113123) (lf 918844287360761910) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 134702523645972) (lf 128106595147973) (lf 128106595147973)) (node (lf 2039929) (lf 909804095509020684) (lf 2039929) (lf 2039929)) (node (lf 15033630744) (lf 999892582073565226) (lf 15033630744) (lf 15033630744))) (node (node (lf 8707709976289488437388) (lf 1117015865373425722) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 134701180977188) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 7453250299084138692628) (lf 3162391) (lf 3162391)) (node (lf 1835060) (lf 8781587038866296668234) (lf 1835060) (lf 1835060))))) (node (node (node (node (lf 1204357) (lf 125356808634426) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 119860996079680) (lf 1466419) (lf 1466419)) (node (lf 189121973256216) (lf 1103509463195516966) (lf 189121973256216) (lf 189121973256216)) (node (lf 3227943) (lf 909811792090447894) (lf 3227943) (lf 3227943))) (node (node (lf 2214731785) (lf 8486322023603420708908) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956087) (lf 1053967670821339236) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407277777095) (lf 1130534361507938372) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342681) (lf 855785094605422618) (lf 3342681) (lf 3342681))) (node (node (lf 119859250946194) (lf 1035937872303685684) (lf 119859250946194) (lf 119859250946194)) (node (lf 117111747289221) (lf 1103490769484300296) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040935654) (lf 828759097586614280) (lf 16040935654) (lf 16040935654)) (node (lf 116559775629323) (lf 1044936279626416164) (lf 116559775629323) (lf 116559775629323))) (node (node (lf 10847144912192639614982) (lf 1035947773277290550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206375243971) (lf 138002668584982) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007229) (lf 747674509863337996) (lf 2007229) (lf 2007229)) (node (lf 1008911879848329240) (lf 1044931877553242160) (lf 1008911879848329240) (lf 1008911879848329240)))) (node (node (node (lf 4630814725) (lf 15034024008) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 123158188245056) (lf 1499191) (lf 1499191)) (node (lf 123710025113761) (lf 1130534359763107882) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309873) (lf 792726996127137814) (lf 3309873) (lf 3309873))) (node (node (lf 1220629) (lf 954873083708637228) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 1117018066141511780) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274597) (lf 1130534361910591562) (lf 7047274597) (lf 7047274597)) (node (lf 3457387) (lf 738678305724858400) (lf 3457387) (lf 3457387))) (node (node (lf 6375612447) (lf 136354072559668) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347334) (lf 137998104707084) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007251) (lf 7674737322161552801800) (lf 2007251) (lf 2007251)) (node (lf 1053942375476805643) (lf 909828290939273254) (lf 1053942375476805643) (lf 1053942375476805643))) (node (node (lf 129205167022243) (lf 954868686601584698) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027697860) (lf 1130514567479771162) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3252619) (lf 8191264172823892541452) (lf 3252619) (lf 3252619)) (node (lf 1117012564556840984) (lf 936859785516154954) (lf 1117012564556840984) (lf 1117012564556840984)))) (node (node (node (lf 9739988966106397196292) (lf 15436775526) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136901614297241) (lf 116561655349320) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 1103512762401538096) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 130854232637462) (lf 3309887) (lf 3309887))) (node (node (lf 10256632915856606773254) (lf 837769590141796404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1597507) (lf 128657491214442) (lf 1597507) (lf 1597507)) (node (lf 136355080093896) (lf 7453115184498247565320) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506553) (lf 855771896036704288) (lf 3506553) (lf 3506553))) (node (node (lf 1335331) (lf 8633913996089433210934) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 1103496267310956556) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023543) (lf 6272559594774731063308) (lf 2023543) (lf 2023543)) (node (lf 125359358771211) (lf 999890383050309670) (lf 125359358771211) (lf 125359358771211))) (node (node (lf 103915728511141) (lf 123159530913850) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465225) (lf 1130534359092019232) (lf 5436465225) (lf 5436465225)) (node (lf 3178765) (lf 828750302298767380) (lf 3178765) (lf 3178765)) (node (lf 125355869110316) (lf 936853182003937342) (lf 125355869110316) (lf 125355869110316)))) (node (node (node (lf 9887652990688889487364) (lf 136354743648356) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916399648923) (lf 1035937873914544200) (lf 103916399648923) (lf 103916399648923)) (node (lf 128108474179749) (lf 1130514569895690302) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 127550328864790) (lf 3293511) (lf 3293511))) (node (node (lf 101715631349909) (lf 1035930175722176564) (lf 101715631349909) (lf 101715631349909)) (node (lf 1459205866317692932) (lf 1130488177992351752) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906726093) (lf 8560009900915381501960) (lf 15906726093) (lf 15906726093)) (node (lf 12885426187) (lf 7453232293481722200100) (lf 12885426187) (lf 12885426187))) (node (node (lf 29140078338053) (lf 8486403093894271664182) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147913) (lf 1103490770289606676) (lf 128106595147913) (lf 128106595147913)) (node (lf 206716307046488) (lf 7010456379322219577356) (lf 206716307046488) (lf 206716307046488)) (node (lf 7084324427007554584600) (lf 909828291610361904) (lf 7084324427007554584600) (lf 7084324427007554584600))) (node (node (lf 1958065) (lf 1026922978078392378) (lf 1958065) (lf 1958065)) (node (lf 14698569923) (lf 1130496976098770982) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 8560081965106489327636) (lf 3293463) (lf 3293463)) (node (lf 16643981364) (lf 1044949469739286608) (lf 16643981364) (lf 16643981364))))) (node (node (node (node (lf 1597587) (lf 13691781184) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 1053958873923010624) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 1130500274902138922) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 909815090625380374) (lf 3162411) (lf 3162411))) (node (node (lf 5436088337) (lf 7379535393577343860780) (lf 5436088337) (lf 5436088337)) (node (lf 11732696719070832541726) (lf 136353133084792) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 131407143526599) (lf 134703462678598) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342687) (lf 7453340374375221149722) (lf 3342687) (lf 3342687))) (node (node (lf 270363) (lf 15034056756) (lf 270363) (lf 270363)) (node (lf 7822338331541218279556) (lf 1103496267042521096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047094321) (lf 8560081958509419560968) (lf 7047094321) (lf 7047094321)) (node (lf 1053936877918584843) (lf 7674755351953225105444) (lf 1053936877918584843) (lf 1053936877918584843))) (node (node (lf 126456052375714) (lf 1026943872557416502) (lf 126456052375714) (lf 126456052375714)) (node (lf 128656552321218) (lf 138004682096662) (lf 128656552321218) (lf 128656552321218)) (node (lf 1720444884563640414) (lf 7453277316283856453644) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 8412616101106624823320) (lf 936853188446388286) (lf 8412616101106624823320) (lf 8412616101106624823320)))) (node (node (node (lf 13221568645) (lf 136352864600136) (lf 13221568645) (lf 13221568645)) (node (lf 11437512780695877238806) (lf 1035933475868033088) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589668512) (lf 1103489672657010736) (lf 140752589668512) (lf 140752589668512)) (node (lf 3473717) (lf 855780690384781334) (lf 3473717) (lf 3473717))) (node (node (lf 117108257235091) (lf 119860995915820) (lf 117108257235091) (lf 117108257235091)) (node (lf 141300197744801) (lf 126458065305702) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500755017) (lf 1103512764549021776) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408241) (lf 747685504979615776) (lf 3408241) (lf 3408241))) (node (node (lf 4228112407) (lf 136354475212852) (lf 4228112407) (lf 4228112407)) (node (lf 15503777987) (lf 1130491476795719692) (lf 15503777987) (lf 15503777987)) (node (lf 2023635) (lf 909801897425715208) (lf 2023635) (lf 2023635)) (node (lf 102263037575179) (lf 1044936279760633894) (lf 102263037575179) (lf 102263037575179))) (node (node (lf 26941055131661) (lf 8486367067296275890234) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027648652) (lf 1130531060154433562) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3326211) (lf 1071933684510818316) (lf 3326211) (lf 3326211)) (node (lf 8634112137980363456536) (lf 122058139484248) (lf 8634112137980363456536) (lf 8634112137980363456536)))) (node (node (node (lf 9740205143287027277830) (lf 1835226) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1116998273120780440) (lf 119860190232648) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15772442819) (lf 134703329247300) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 936853181466918934) (lf 3440961) (lf 3440961))) (node (node (lf 48929945346069) (lf 116560446799924) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 126458870612070) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 6051198663690790535176) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 891800693055733792) (lf 3416479) (lf 3416479))) (node (node (lf 3422904355) (lf 954868686333149238) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745221) (lf 1130534357749841932) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679)) (node (lf 1053967664244621323) (lf 8560081977201117233194) (lf 1053967664244621323) (lf 1053967664244621323))) (node (node (lf 130304007577741) (lf 1026940574290968634) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027423944) (lf 1130496975964553252) (lf 14027423944) (lf 14027423944)) (node (lf 3162383) (lf 8781370836397368541204) (lf 3162383) (lf 3162383)) (node (lf 11543756844) (lf 8781695118660283990078) (lf 11543756844) (lf 11543756844)))) (node (node (node (lf 112161729912964) (lf 136355146301546) (lf 112161729912964) (lf 112161729912964)) (node (lf 9224227824150620029098) (lf 15034122444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003056068993060733092) (lf 138001460691006) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244363) (lf 720660608680460314) (lf 3244363) (lf 3244363))) (node (node (lf 101165808427156) (lf 112163071459380) (lf 101165808427156) (lf 101165808427156)) (node (lf 1459221259681832964) (lf 1130493675550572552) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15906480301) (lf 7453223270889304653832) (lf 15906480301) (lf 15906480301)) (node (lf 1736715) (lf 7674611236765148987428) (lf 1736715) (lf 1736715))) (node (node (lf 10773348923200854310916) (lf 116561924243510) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035209) (lf 1103509461987557396) (lf 128107132035209) (lf 128107132035209)) (node (lf 1121531563521933496) (lf 7010483400919983849484) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 112160387006488) (lf 8781505959779352690736) (lf 112160387006488) (lf 112160387006488))) (node (node (lf 1564839) (lf 1053944575842664506) (lf 1564839) (lf 1564839)) (node (lf 134154714497172) (lf 138001058676774) (lf 134154714497172) (lf 134154714497172)) (node (lf 3244315) (lf 7453340371076686266388) (lf 3244315) (lf 3244315)) (lf 13691699254))))))
set_option maxRecDepth 524288 in
private def p32126 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa544b44647855e41ac3235159852e255a8abd10322ab121428b5153843608c28a8cc77079a321a8a7c4b9201d4536110829904dd1b8637186e10b4544f62c18203227a042a5b1c21b04de191c37186cd0ae52d865d484dd176d2cfe59f8b61166a046c59d4b61824e04745b04b3f96c62e8c0908b3ea29703ec89d5061843641828a4c1a7228f0234865862097bf1b6c30f4b4397be2d0c5a451458a3a32b28a1c5850b0630ac69c8c26a2831b2c30b513f8132024c579513d8fbe14143ed4bdf838606fc5ef513b8572053a89cc609226f1b2c2e751358b0a160c58e8d39163144860289120a267013c068513189ba302a897c5850b060f341e88c07981634e460350e9809e43a2896c0a101194186118906104dd44ae3718646a253026404990df21662bca5a9c5850b0634e41d08b5307563272893c09d01322bea892c231224741dc2b94b43837a2d0a822c03b2089448601480568c7718ec118511f9816123464c45d98dba176288ec5850b062e9c5db848d1a722eca88dd0050d4144662848ad78a062b5a88bc07100a205748819115834e444e30a91118dba1882876d0ed0c2d443e0289102a1cb177c36d85d693f3161c2c189fd0a0a27e22e0c3cd07a232622dec679011a17042f445b18c26186c2d885bd0b9619dc872510d8bc60232872d0e500b5442e04683330bc644263658672a20f186c34e8676a20b01440298c06a20705740c950b38b0a160c859510185be0ce287fc5850b060f341e890fd989234e462250fb9a72328a87ccbb31a722eda87bc0570006033a87ac03d205d43ce28e8c68a1e31b7431850eba1d60232877c6cb0be543b636585e2a1d7179482080cea1d302342f185b78b6e17cc06b50e78a3a2c8231bc5bd0c6d43960038332a1c7137443150e180de01c45d450df8142026459050dd80860612868c6db0bdd432601c807aa17f013c86450af81b2018a84ec08d213a172a851c587034620742878818a1370db4190410b821607d462c410b821642bc2c6858b040e422e0fd81e6821707fc8528bc121a242bc0e98c3718de042c5eb82b9173e04e4845410ba1a242bc0ec8c5921ba2cc404c81d3186e306c0ae8051214a2f04021807d00e206ec2c390a3217e0aa41558211213618bc66085b107660eac2d7861f192e32dc0d2802d05b6042c00a50b7a16e184a86ed0d1214a2f040218c6f00c640c407c8bd702362e1286dc139019d43660ff824ca1af132c0c550d58b6217bc06850bfa1a242bc0ec8c5903a630dc0ae8237217e2e7a869c6db0c25434685781f5219f16342c590cd83f607aa337c6db0cdd432e36e85e0a19302a4863c08d0bc643162db85f301a142be85781fb186e07d462c81bd037e2fd45af90c3808601ea85fc0510322184c2d885cb0132428c85f80e10006015a860c0f900c542fe02880e1019e064485ec5f50d72186285dc0cf00ae42e62f790b78db6172a2f6c6dd0bd942d61ba8408a1670eac1d0508ba166028c054908aa167013c2c382a9046e07fc06b8c1b0bee05740c890b18b7a186a857c5850fa542b607d90ab8072018a854c5a509be429e37286b38dbe1aca0c6c61b011a16f42f34187830e00640c650a58b0e161408a50a382662e7a850c15d0321427e108808d0c5e427636d85dea13716142c180a1042218bc2d885df011a0f041e186c2a1332d7c84bc04100f542562c28583079e0f2c361cca91a7232da2e2c5c50d85424e8038570a123006c0108184a11f00fc80d508d88521032845d0831781422601f8066a10f1514299830f07f942161ea83b6a107161c2c28118a013156480450818a8a14ec207507f8aaa0c2c1fe5061a0c2191a83ec5550af905ae0b4816b0a9d41ee2a884cd899a15ea83cd0690b93172437045a38ab2168a82fd05f0c8d41de36790758dbe18ea2e1c6d10b86197c15745c98b921b342ba5073840e0aba838c0b7046509562b385510b5209542be506f8ab215d2836d03d004541ae2e4865aa0d315842d15067856208f4832c65b0c871b8c321463d8c7a0ac42e1865ea0c71b84830c6e30c7117ee10c82328b8f171c2fd505f8dc61b3282ec5c30c8a08f2302c60520b71b4c31e5059803a007c231505789ee0e641db50558aa60ff2829c017003e0c7a6a2c2e9073934e617483a4952b2a5425b84c115392a5654c84bb152934de69b8d45069e34e22c0c5a70b0134de1b28d4706a634da828c0c3003a062a827c5a709b1413636d862e850b161c1458284a097161c14250498aca15fa69dc28d0b350d961b2834d1a75411e2b48340a08b03d403250438cea410635c85f4a07f0d0424dc4930936153a81ec16502ce153a205c5690682102a81dc583074940e62b2857aa06f14f42a4840ca06b16a42c050338ac615fa818c0fb00c522c6458828b138540be1bf8066a05b10dc1f1502b8b06161c4ff502986fa019a813c6db0d091046208853f0815409621c859a886b10d42cd50238b56166a810c40d081615a480f501385c6404a80fc36d203b0b841a0501b86f6019a80cc4370865405e1ba8340a02b0dec0325013874e0e72808c37507c5403e2b9846b201b1b3c351c6df0d45402e2a2853709fe166a804c5730b42401e36690058dc61b82801c0b3022540062ae857487df0fb41f780229fff14a41184ffd841614927fdc221052609b20e2c20b0389) (ReplayFast.packedGroup 6 0x327480c8bca8b83161421981070b06161c19483d10b8233041d0901307b607c4648919113912b5e2c2858303ee425466583d1079a470c56b4b89827601bc026808d0bc61b2c2f98b8b19421a1409d806f009a02342ef86db0c0e161402a85470a7647c45cb901904a22e245cc919f029532862c2858703ee328460a8c1b0b3a279c135918c994304ec037804d03ee02342f286b90d3616142c1858719420ca469c9099230209ac4f191a313cd4606915813b085d426609d806f009a02342f086dd0cfa17f48c086c3238a0e3a650c5850a8614ec2c184b315ae3284568c48d15a132862f086dd0c4217f409d806f230209ac0ae810d034a029c0dd8b85024a4262342cca10d0a486a919c5850a8614ec2c18329091a12cc568cad50a0a2b42918c671245f1b7433e46858d0a32861e183c7078207dc3614685827601bc02685850b0607dc04685e10bc61b7436585fd0cfa17cc3429207171634e48f891d103e247d2342c1f700de04ec026808d0bc61b2c339911f0bbe1b6c3428ca106ce0f6288fc04d06a2447a8efd1df0219328e2c28583078a0f0487d4ad78b0a150c29d8583194632a4259859d15ae2b52916c04d011a177c36d85cb00b600140c6522b83e230c2914c2c7029d489e2ce8866a23f0ca4198833705ae0b7c81d911f196d48960f88c22a44704ec037801105be043413591d6a443181c0a5521f8152472290ec203190d486e037804d172231fc054813901ca431a90bc585242d486604685df0bc61b6c36585cb0ce60cc4003805aa42f31ec80c8bc8a42b0d441e1804d040607f46118c0102ba485419882d705be40ec63b52158b0619dc34e861b22aa064a901c3292101304e1e88329009a304c16b82df2076447c9018336a077161481d4c1387a20134198833906aa123460949ff8b06161c4ff52138a3a3112908c51d187927fe4fc850913fd483e2c28bc720323132906c585241640640f88bc4a41707c46164c8d83e230da44fc3c704021b0a2d7c5850b060e9417182d708660e8413581a1052216342c4858b0b0e07dc2d790b320320f6c0f582d1191a324444f820b136532365a6811d178d16be037804d181e32340ae802d0696016c2e586db0b5e00540548b96a4130d741ec4c9186aa0d2c6485139855a2702657c5850276013419483c9078617049018cad20322f3465781f701da3124156805f2272052a903c04d173e02a406880e5198d481628b91db809a476a8f8c13b00de47c2901c355195d48062c2838d22860f0c61690b3203247fe5a4811d178930be5c680a901a203946174b8b809a2e2c05480d101ca304a8cbc04d232e31445c780e501a947d6037813b23e946062f186cb0c2e30dc0fc8c1b009a46040ac819104722e7a8fec201027607f45fb8c2f171a47ee07291f9847242ea8fbc13b00de07f48facbf723e22e328f9c1fd184d47c605491ef847243a28f6c1bf23d5321e0858c86a3d7009c03b51e1813247828f4d1370c45478e026858323c5479e1e0804d05be0d4419951e58132023c5a651d5a3aa02328f1d155031947860fa8c48a3bf004419851dd837a44f28edc485031947660fe8c2ca3af07f461551d58bc644dc02d51d3973e321c054826b02192f2e6548bcb0b820f1c08e8b52a3a32e445c991cfa38a471a8d1c59d234517a62f4808ca39b2e7c1e68b92a397450c1e68c368d8716142c186c2885f167421751c9809a03840684b7d96fa04845ad4b61a0562d845e051c789ba0e4a8e2c26b002204322dec5bd066d470e69c8cb08b83170465483c9196d47062ef808ca37f0ab4135889ca37b43845d4815d031943e62c2858307960f3c87c51bb84d627728dcc5850b060f2c1e78c77236f34e463950fba1f632c20c6c18d032546762c28583079a0f448ce46c98dbe1b2429751b5832246ce30d869d0bee035a8d8c2950ff5467e2c28587233e0a4c14b89e6a35f16142c38961145e0a644dc51a7809a469a283c507133146b6135829ca35744dc31950d5a1aa172a8d4c36118fd469e0158056a34b038404b90baa30330dc8c08bf4a347137465851a1809a00b41b18058a177013487b869d0c3606440078005217543de02685d30bee43da84ac3d3212943b68768194a33f16142c3899d052a25428cecbcd1a722f2a8cdc04d01c2035232ac6b90ca946661e5808ca32f30f411c8b8ea32b076410a496992d22702865c015011a432c2d951938d3a189a8c8d191178146060b19180a32309ac61b466b8d9619aa8c7c16303d546360f88bf68cf3196433c50e5a1ca02328c5c04303a646260b18184a30f17840465027811a0f6481385dea30b307c1358c3ca307459415951818b06161c0e581b8a2ff03dc132517da26e176a8bdc0a9019d45e613581a4a2ef01c40d2463b8dbe18ea8bac295055d45ce2c6858b22e307bc0f881eca2df1b94324c6df0c9145b68778608a2d70764861516983ea2eaa8b3c14d08854596368865ea2c70a5483051618db2457a2ddc69d0b752e665cc8bd397a62e240768af497a703940718afa97332e645e980e11649457e2ac8572a2bb069c862d0c50c45456e22184328da31b4c36851598bce023288ac21b0465413610d826ea057160c2c2886292d30aac2c1858712d24564815461f8c3e4134108506b82ba290688a90a092d3160c4b48293053229024b4c583135e)) (q (ReplayFast.packedGroup 6 0xf3c1e4889f0a0e09ac5ad85af195d2d6e0d0858d0b0a162c2c38cb1216607ac5ad8b8b837e22925c2c5df113e16142a3853b0b0e31ec100826b181e2e5c11c825112a1218e1008507187a227c62685df0bae16342c285470a7616244318c350796314c80c82d116a70944568d19f235d218e2eb889f0a0e0f241e78c490b5e314a2efc5d7113e141c2c685850a8e14ec2c485830bbe425433e86c310c60f441e691cb03f22b4480c8bcb05a2467469c825118ee2b5e15691ae95a316142c190fa90c716342c28589190e332c80c82d117ae0ab441146c38bae425444f85850b06330465d83d1079a2f2c69c8cac8cfb43fc62c45df83fa47f461145d78bae177c2fec10b0b0a160c433850510c5177e10185d7980e227c037804d0b0a160c64c808d0bc21b742fe86210cfa2b4436185d70bbe321c6398d3915ae31da2efcc9900de09ac086800f014e02a40d281bb037e06f45a991d11709175e3618ad1113e3264037804d180e02342f086dd0cfa177c36d85d7171631ec6438c9d18ee42cc8f68b4e97171b0c568889f193201bc0268c07011a178c36586730bc21b7431085fd0b0a160c2c3826b13c6279c0868011001e029c0d281bb037e06f45c2850f06712e165c28b5f17ea011c03d46c3913e3264037804d0d8607e404685e30d9617cc6174ad184021b0e44f8c99180e01bc02685850b062f6c04685e10bc61b7436585fd0c4219f430b8ad10d862e2c63d8c731802321c69c8c772206471c24282db184b407c6384b8b913e326403785850b06161c13589e3021a003c0d281bf16a62e2c8988c1a9717227c64c806f04d6161c2c289e7009a440c28491d28d872b4444f8c9900de013404685df0db6172c2c285830d8631ec6398c011a7231dc5c5901f18e200b48d4805a971702342f086dd0cfa121488f818c8d87227c64c806f009a02342f186cb0be62e2c568889f193201bc0268bdb180e161488c91f5184a1214361850910cd1b0e037804d011a177c36d85cb0d8632a4648901f00b6325c1b08cc6a23316142c18c2d19824464612c08d0bbe1b6c31785830b0e17040c6823702ae467c0dc8c1383760842568c89f17b63264037804d011a178c365867315a2304c60d4ad1913e2f6c64c853b0a860ca425985850b062b44037804d011a178c36585f3240d2f6e44f8c9900de160c6128bdb225e30025edc06f009a02342f086dd0c4217f4603826b021a003c0d281bb037e06f48f18bda984b227c64c8c2503fa450c5fb806f009a02342f086dd0cfa160c28b91db223f004c1c74c99827604c490b8b88984b3094603806f009a02342f086dd0bfa188464c8c0104d6043400781a5037606fc0de8bdb968a430c5ed4c998bc61b2c30b804d18a3160c8ab4c2580de01342c28c5103fa308c09d808d22aa17841a586dd184a17f433e901324460e3c8eb4c51913e4762603c5070b0a160c6038c5118b2326461a90fd83f6438c60f4ca38ab2448a64cc1ff17f648cc62c4c51980e0a44280921c980f141c037804d187a04ec8b68c59011a17842f186dd0d9617f433e85f3180e30d462881f9239e307a628cc3d0276465c5fd4c078a0e30f409d806f009a45b404685e30d9619cc62881f9180d31466098c58980f307c8c6835518a1227e2c285470a76160c2c38c0707860f1c1e086c3113e080c64c8d3918ee302c87e91fc99330f1c1e183c10d86328c2c2858718e632640fe90ed240143f61288b9304d608e44a84c358b0a160c87e4c07980e30d4085851d223e141c6038c350216484c8d181fb183d468e2c185851a72438c6244c3597a630d428e8c0700de013404685df0db6172c88f86c31922016c1b38cc6992301bc026808d0bc21b7433e8007071d30d62838c0700de013461e8c91027607e40468bfb0bc61b2c2f99196980f080c1008bd300de160c6038c0103fa44bc6114c0780de013488f808d0bc21b7433e85fd0b0a160c28b8c3504d60434008800f23b60e3c6034c35a23e160c28b81fd23e6455424b8369186945b6283806f0b0630f409d81fd0402307c5fd912f82ba481288fc5070b0a150c29d85830652468c88f81ff021612cc28e8ad117f5447e28391a3223e07e4648916d2346447c0fc8507225d447e28391a300de013488f808d02764844643511f8bc61b2c339911ea34708048d1813b2429468e1a8806f009a48628c6c06f009a141c04685e30d9619cc2f086dd0bfa06848c291dea2ab01bc2c18bf722aa48b28c0c1fd183d45b609d9180a25f32441a8806f009a02342ef85e10db61b742e585fd225e45b413591818a3a321a8b6c06f009a0434001805a992316142c18587230a324462c512f983e147461b50ed84d6204a283c1f30a0d42662c2858704d616744f34c2f809a30ba650d16d0295327616f91c69923278c28289e697a704ec09c8b90971304ec09e8c808a0f07d42834685800a015a2e0d0ed0119141e2c285830a0e1a140fb91510b8246da342c6850a0e01bc0268b891902485c098808d0bc61b2c5c885f3243d2e26283806f009a16142c1813d03ee321c04685e10dba19f42e08c731a7231dc0f88c2315af13741c845c1990e48cc60045078d0a16142a3853b0b0604ec5c48ad703ee17045e58d3904a247348cf8bd3225e08e42834bd380aa16146609207198e40642f78bd317ae1b6c9104bcb8b0a) (ReplayFast.packedGroup 6 0x332c07d8ad1212a2e4c8558b5e97272fd404981c316b12e2e28385830b0e2c2407d8ad117162e3600c803922e606e25c5c50700c62c224cbc5890bae16344cb82ce944b079c86449978bce2b5c2a3853b144a09448568996944b289456b4b599836014484f4b4d8a0e160c2c38b31160a2bec26e826b2271278e2c285830b0e2e648c289e28bcf07f42f34a258bae28945ac8b4c944b16342c581eb0a8e14ec12885070b0a2c1460f8bf7171a08e4512889515a22d0a431c37500cd179e2eb85070bce2c74615826b10c62e2c01c903118c92e2e6158c490b1a16142c5858703d62e2c5aa4863985609ac624858d0b120b445e682ad10c52d4e2a1853b0b060dd41bf8bce90c716142c389b88bcf175c2f38ad710c62d4a5acc26b0bae16342c2858b0b0e07ac5ac8b8b17892d6628385850b0e2e2c5794b4d84d61614283858d0b16161c2a28b09144a03ec56881e717c622940e08b4d007201fc032907f13a92d4e2c290190276141c5828c1f17ee30c402883cb144a42b42c29019186201bc5a48093168b02342f286b90d3610aa59bc5e501192b5e2c4858d0bae0b44509c5470a762d4a44fc25115ad179e2eb8b930bce2fdc135889f142600e48188bfe94272fec5fb858d0b16161c0f583bb168a06fc450489f8bce2fdc13585d717f616342c285890b0e0b4444f8bc28bcf175c5c9813b00de01445098b3700722d64135815d219206ec5e581a52062189c34e85e718d22f4e1e0912c979f12bc28b4bcba06230ea5accc1f185a02845e54b378b0a16342c5858703d60eec5e7826b166e31345c58b58966f0f045e98b4d014247c459b4bd3878209ac2c3809523e222840df8b8e979f307c5a48c2d01262f2e1e091f6978b16342c581eb0b0a161c5a688a516862894568c03d206128962c685470a76162412482cf15a1284e2eb8b930b1a16142c482d11426456c028813b00de1104135815d144a178436e8621034a2eee0dd90c8944b28946268bcf197602748cc4a2587820234050809f178d11062c484410b0a307c5e282ad1449284e2c4858d0bae0b442c2858b0776456c2c28587142609ac4e74a138b12110460f8bc5055a284a5c9c13b00de141c5818b21160a2c2402880a1078209ac0ae808d0bc21b7431081a5037606fc0de8af321862bfa4b4c4dd12d1265e283858516062bd45988b290472265a2ebc1f10bad2b1e1bb80668bbf439403b45d78bae07dc5e98b608baf141c2c2858903ee2d842eb90810bbe2c4463b8c8709ba31745c98ac708662eec2214ac78a0e2c445638bbb86ea2e7e0338b3f807600e459f4b93858e2d6e07d814e8bbf151c29d82510b06161c13585df18162e4c65b805102ba02a411c895b12ae143c8d981968bbf09ac2a3853b04a216142c1858716b6278c2ef84dd0472306a5adc26b0b0a161c4a845d783ee2d842a3853b04a2141c2c28b05184630ac5fb8b8d186e08e41e685d716b647c45cf901906ea2f140488b49176300e40334b9f8a0e2c142c58c2d012a2d2401c8b85076e2e6e1b88066970b00e403e4b5b8b0a30c44cbc59d1339175e2c285430a76309c25985d7132d2b1e2c285890b06110456346c38b12110436149ff89ba27fa361c5850b0e46ea309c50715f6027c59045078a0e07fc5c24507a14a2e14283861303f62ea2309cb5b0a0e2e9c2c185850d8634e45d9838d0c26022c0438b85205601342a1853b1736042c259911d21461f6488190cf0b6242cc1a88bb89737080c5c24613970a2e6c0ff90a50d862d6c2c185851a722e14283804d174e2ecc309810b07a212340fd91bc9737429404c8b850a0e45a2361d0a5170a07ec10186c2970b141c5c290a5175d2e162c18585170a34e484046138b06161469c8507009a07f481d801f05c6420c5d88bab17662e9c5d4802d0696026402d85cb0db6184c8ab4b85970a2e6c5c28b5b214a141c5e08bab176e2e9c03983cd173e2e1e09f8b86973f0264283902b009a2e1c11c85030b812e6e0fc90a50d85177e2ef8b9e9733312460f84dd18b12e161008b5b214a2e125cbc7cb0f920a543ef4b858a0e2eac5d38099170e2eec09f91fa96b7141c2c285830b0e480c5ad8d39074a2ecc00f811896b707dc85281f10d87141c5b045fd80e243a22efc4dd1719175e61b848d17ed16be33785ca8a2304fc0a18b9a8a0f16142c185070132026c28885af23ca313485991e1040643f408545af83ea14462eb85070132023c04d85110b5e16142c185df169e321c85990e318ed17d633286630565177e2c3858521da175e28380990136144404b85850bae483c61e8c59244e314a2ebd2250a0e025c04d920d0a2232342c29227245516be2c285430a76160c2c38c4d18f63304905826b13c6279c26e850f195a278469c81f30965144628380990b0a161c0fb918121da30f2283c5070bfa080c283c5d70a0e16342c285890b06161c2ef85af212a19f436185f504d6278c4f38511199640641688bd7113f0ab44dc45f58bae16bc84a889f0b0a160c8a88c87190234e41e88bca8b5f08045c285df0bae022c44f804d00aa16142d78b5b237230046408c73242e40645c88b99015247242f785f50db61ae42e5861900ae440c016848518492d6e2ef886384d6161c2c288128b5f2e1443185df0bae227c1e483cf0b5e320463b9217216604745a745af8bae))) (q (q (ReplayFast.packedGroup 6 0x27fa30bc1bb037a430c78c40d18b6e185c7958d0d1d1638d4135813b0152013433986230d9617cc068467380e206ac0d4815702b606ec86e8ef68c4f25a409d8099009a09ac8bd85ef0db6172c026807121ee1a7431386850355185e2db86170c0208e470b8e4519d238e4037809904d605740d586230c421b2c36e85cf0c6219cc70f82ad042206ec0de90c31c5519ce04c86730556053c06c80f72242372a339c099042206ec84b8dcb1ce203ac89046578082030a30bc051113e33bc7498e8f1c2e0264038815d027e428485d861701ba1b2c6e88623212e06ec0d345b78cae16dc3398f2f1e5634347458e351b2a01c4135813b015206fc0d486230d9617cc02680d181a225a60728f508ce708e43398e168b6f25a432b806f0276227c7978f2b1a1a38d46ca826b009a02a40df85b70351227e09d806f00a2227c7ad8e4504d60574509c0a9035616de2db8622913f0144037889f04d605740d586230d96185c850489f827638e444f8d128caf3d0c7be8e9f1eca34c46d6806f02ba026401381bf0cae069a4ffc3d71f8e3f2c80f8fce92d33a2c7498d7b1d1e014403681bf20d5227e04c8755a1761b0e0728f688d0710cc1f884268ce701bc11c8e4519d238e46b7809904d6057401381bf0356195e313869d0bba01da329c69d0cad0b4e028813b235a0b4c850461b827609ac850829f05a7185c3658652859b0b4c2c982cc8c033cdc2f3c2391c9d17960fa81888baf196434145bb807a018a266c0150b76186a220c0a501b6033a0d2c507161906268528189034a07e41008b608313110462e84410312141c58880fb00c600ec01c8b7302422d3a220c5e5031206942a3853b0bce13345ad824b0402110463744cd8312179c2f281a503f2175c09d90e10b1a162415582cf01f601ac0318019007600e433984cd046e46b432b869d0c021a043618b7902422d52361c13b0b0a1d548e290190d86471c8e944cd8a6614ec2c48261099a067a3aac13b16fa42648e945e78bae06240d281f90402141c584858516622d7c3aa45e5831206940fc8c210a0e2c1407d8063007600e45b58121169111064b48c648313069428385d703122c441008441173e321c61e850716220dfc56b4441831206942eb82010bcd06262c4858d0bae0b440d281f90b06161c0c48c49179a30ac156826b138a27041008505196d06262c4858d0bae0b440d285e508822cfc43181a50bae16242c682d10bca19cc220889f167e06242f28b3f03f2163429985430b16406c033837f08f628944cbc161031506262c681f90b1607ac13585330a8614ec80d806706fe12a423d818913fe16342c581eb0b0e31645eb8b43237d06260b08188913f07e48408375176247fa361c3c1079a3302220c1a50bae16242c682d103f211042c2915a88831b0c2204673840206922f2c1f90a0e2c241008b4c8bc70cf420745d783e60692288d147035506962eb81a5176e227c28885e316c22eb4283899715ed178e5d5858520322ee45d3805100e62ebc2f18b8717a5178e2c2901917720f045d380510bc61b2c33985e48a23227c0d28bb700e6175c5d78ba70a222eb45d5850715ee16342c5858715a2265c5d28ba903ce06f45cb4511975e14445d58051177a43e42838af70b1a162415582cf15a22e945e190ad1675227e0d285d7175616342c482d117462ebc2a3853b113d17962c1851f0a2e2efc242849722022eca0d2c5d7034a17945098c5c96a700fc80a4a138a0e2c445688997187a2f942c685850b16308c0f381bd0fa517960d285d718ee01bc5e481310bca45445a98c3d179202746008051011a178436e8621190e141c58885e71716284c6114b8b8a0e2c440ae84dd034e06ec0df90c9169d2d4e6438c3d15af146c6424a138b1a162c2c1858706fe43d40338019007207bc0dc45e7990e30f428e8c7a8bcb2f246008507162217942f38b5313c62f940ac813100a2160c28b848518fe064c5c8861b0152038c34e85f701a1278e01e80668bcf16142c4915a8bcb2f24098806f19020f2c0fe8c3d013a014404685e30d96185c611805118a106962eb85850bce2b5c2f29019034a31248a28cb6834b179c2eb858515ae179480c81a513c6284c87985d70bce2b5c2c285e5203206945c689e296bf40645ac4a13971630ea4f1c5d70bce2b5c2f285852032284c0d285470a76278c5af8249184225a62c1858704d625a25afc585203206945ad8b58834b04ec0378c591836330402883c1014202342f086dd0c4206946378507132e2cc20d2c507166201bc61b919102ba06940dd81bf21922d7a509c5890b0a406409d806f0b1a0b3c5098205171b2e2c5ac80fb21562b4407d858d0b16160c2c38bc496b3141c8734a138556161480c8507166231646608ad1078202845c98b5917762d7a4cbc5830b0e03ec5688b8d00c517962f28a128eab141c58290991651179656b85e70bae04ec03785070b1a162415582cf0bca2c746058c4919622b44028909517d62f0c8568b548bcb16242eb858d059e2b5c2f385070b0a265c5cc8bcb160630542ce8755215a17925e5cb9900a217948568507165216742c288668bcb0f345c5813b00de16342c585830b0e179407d8ad1178b07bc0dc801900c52f0e0e18093213d17962838b29227e02342f286b90d3610ba5cccb8b055604ec03785071662) (ReplayFast.packedGroup 6 0x2340d4824f1d263d6c7be815d04d608dc32b46278076018a127c24f0eaa189c6cc8ec1023a3a3a5aac37713c51d5604681a90c4e3a3c1278d991eca091c71c8237012604ec0548b550eaa344a5d2c6192082035a5aacad116aa3bf2313c1a902ba093c04682370c4e35ec0df81a70c4645045cc462782ba189c0d581a704d606fc6d6424f8352023411b824f1efa3a4c7ad826b02ba195e0d586278c4645040c8424f849e06a404686271d1e344c04c865697470f8c5af83de96b701045ad46579eca04ec11b8e392176036406e8def0cae089c5bcc56d04a1189e0d4824f0c4e0232328c1ab22221942313c15d046e189c6988b990c2a42c488885d3034e06ec84b8dff16f22d82313c23702ba2e6430a90b12222174c0d581a704d606ec67790971ba22d840758ea88bdf43bc06b424f849e17bc7628e93023637cc85580f91eed17be0d4808d046e17bc72e8f651d3e2e6430c904116762e5a127c039011a40c4123c2470a82093a2dbd107066506a604682371d163d0c7958f2f04d604ec2db8d95037e06a431190ef1c6a02a406b45b79d163d0c7958f2f011a08dc2db8d0d0c4e38d25b1c6250caa0a722dbc5b71e85177e03685de831b01440c645c180a21702371c55d16c516c602985b08817102c20646df85d240fa30dc0510c351b7603891788db7026c90446d380e6471a365c073193910be1e9842e8d8f154482446c5896a34da35dc04720a1110609984408d7304cc8e446b782664692358c06d23d50d961b3836480b7013402d4057809a015a02ec04d00b90166026805880bf013402f419180a2064203bc06d00ed069e03881a6821b01bc086433580a60cd2199c05306650cc602983308673014c19c433780a60cda0cbc051032d064e0288192832b01440ca40d7809e035a069c04f01a5035602780d4819f013c067438f80e60e3a1c8c073072106ae03881aa872701cc1c941a980e206a2357c55120711ab636986ac8c8b1b4c32246a58da61a92315c6df0c55180e36f86028b6b1b2c2da46918d961a42307c6cb0c1d19ee36d91c08ccb1b6c33d46638cca198a327c6650c9d190633286408d571b1435b46a78d8a1aba34fc6c50d4d14be371852e8d3b1b8c35846598dc61aaa1f3c65907cd1a6e32c869e8d2f196434b468b8cb21a2a349c69d0d75184634e86108d1b1ae434d46698d721a4a305c6b90c1516ce36e85b28c1b1b7433445bf8dba1832297c6c70a5d0f9e34683e6802b16fc00a45b98b7200522dac5b5002916ce2d98014973f09ac09d829c973301448504b978152013c86d4b938ac641ea5c8c56520f916062a88580971b15448194b8b8aa240d223ec55308f913b62c184ec8503161c140457b8aa215ea1ffc55507fd10962c2842489e3160c27844278b0a109a211c585084511ee2a9847a8907154c241447f8aa611fa240c5530901100e2aa840287fb15541fe44018aaa1002277c58309dd13ce2c184f289d7160c275457f8aa215fa2bec5510af90a1e2c382868507161c141427f8b0e09fa5c3c38d0bc92df628391349663141c5984b298a0e2ca2592c50716492c862838b20963b141c58e4b198a0e2c6258ac50716292c262838b08960b141c5824b038a0e2c0a57fc50715fd2bee2838afa95eb141c57a4af38a0e2bca57bc50715ed2c462838b10965b141c596462f84063d541e383d10c5d187e30f81a696f303ac7e84b7389f6166a5b5c45f00452d8604c912096bf0ed48124b5b80fa01ec0a78b4909fe0a340f34b4980fa01ec0a8814f09fe07848114b3f89fe079a509ca13023a046c6b14a139b0604846ed4631813a0ab41084621834e188436e863104220aac0a7432f837e06f46c440d1a1e21882046c0d114263d0c7be8e9f1eca39740468ed5065e178608e8dac865f3a7c054813900de2eec01c90af02ba01448ae408d82ba02a409c806f00a22cfc6d68093037e069c31086dd0bc202341978f19007a2902197c06f02ba06fc0d386230d96183c2da8051005e445c00a817f02420cbc25b8dff1f963f4c1bb9044967f00e4520d0311f39284e5208e931e5e3d6c5098e44948317bc5a48a411d1e38e46cc813b015208e45aa8efd167e04747604b3f807a2cfa5aac05102b246d2520c07102ba290470b8d6f04d606ac31086dd0c62393c5aa811d1c3d2d560df809301f608445a7c2ab04b52d3612d8ece948308e40ae807100a2284c6bd81bf14812b5e56b803d1d05284e11c813f02ba01c4028826b14252d267458b439b2a04740908ebd1bda289601d80f500c518be7a783751e9517be01c85b7144a3a3c71c90af007227fc2f786db0c5e2cfc760809d055a304c8644b3fa0623d8a512ca250be717cc70b4b3b807242ba2f9c239027e057401c8b0d1cfa2cec36585f31d312cee03886231776069a2f9c0510be611048608dd0961b00e456bd0311d3128960ae807104d606ac31186cb0be600e4857803913fe393c8568e1f023643046e549ff8276014411c917a8b6f16dc74546738152173e02790c48b6f00e48578e350152013c09d8f2b04d6431433940d18b6e03447a18f7d1d3e3d946988e5d0b9e03947e845cf827202640ae806f00a2173a44fc0a90272172c36d85ef23911a1605481390c2f026402890d52241173e30b9117034e121431186210d961b742e785e100ae017c046802d065a)) (q (ReplayFast.packedGroup 6 0x39bc12d82370d6d30ee104809d1e3e38ac44f805f06ce3c821ebc071034e188c8889137230e0f5c02f4c37837601fc61ac4f7182530c6104811b1bc930be44f805e985b039c0768e0a98430234092913b1cf9173e2e78c209857183417c45cf807202342e78e8f22963b0403180f91785309e0c9861d0cf20cd22e7c039184a057461390ad1cfa018c06c80f91ba22eec70b80a5034e04cc2e74c2780aa2d3a612c62f1d15308674990ab01f603e4762811b1be5306e1e382031f212f3e85580fb01f23b045e1c11b1bdd2d3e3178125178604c45e48b4f01b233a4054804117ea1dda5a7c62f024a2f0c5e48ce9169e038c69f4b4f8c5e04945e18bc902ba306c020809d00e201ec0dd8b4e979301048604bc3979e2f2406c815d0072307c098862321de046c5e18dca983708dc5cb8ce8979f42ac5e4c11b19c11a1609c80a90bdd177606c814e865f03dc0a741258c5e05740928099065e1a146c181bf034e464c2ee86b08d0b0cbc09280990c5e057404686851792036407b8da7037e009c5e74bc982ba18845e48d6f01ca36d25e4c15d0c42369c15c8d6f057e2e5a342c32f024a18bc5e480d917ca06fc6b186851add2f960ae9117034e1214311913717c92f2619781250c5e05743108d63179208dc5cc90b10ba62d8406e8d6e979318bc0ae8125011a18841978c1b1b4d188604c8071037e1882197c32f024a2f24603ce1f01ca3b8a5e4c32f024a18bc1048eb50086026470f813901523b8c3bb81bb1c3e01fc054813917923b841d98ed9005a2eb25e4c0a902720d9c5a6cbab00bd1dde0ae8bc8865f049404c862f02ba01c4046832f01b21ddc5a69097037618825a6cdfb01d63ee2285c05b216e2e62197c09902ba0cbc2858043180e2d34610909703762fac0d382ab0c4644dc02f850718c63ee45af83671f6d30861978b4d0a16010c0ae8dfb18422d825a6c50b008602640ae80f7184a185485891110ba6069c5b0805f169a06ec705836700fe0ecc7044c2582ba443c2428be51843172c5ef8c1f834e2fd60dd807a97cb02645b0805f169a382c1b383551c12407c703450b84123c4c10480f71bca1a14715432fa276142c1974b4d81322d8402b802d1c052d2627d8477076d142e021850718c62d22197d13b1e26082604c81bd17a507a62a8825e824b18bc0ae8071011a07a406c8be5024a360c0df8093034e187c31182ab2282064411b8b4c824b0364092809319ae369c0ae82b915a20cbc0d386232282142a092c0d902ba01c40928cd7037e0822092d14b024a369a5f2c1e917ca2cec6794be583d2023459d8d290eef036489d450b83220afe11b825a8413069c30f8623055645040c8823704b634a20f4c08d03d2024c1048d8319ae0afc5688da6876b0b6419942bf812607941978da7057203ec1078776841307a405080870c5e08246798ee1057e3ad41da820d222d0ed687a8ee509162fd215fc15d037a069c3118ecf21de42ac07c8ddb0a16387a104c0a10c5e02345f28b1d163634f46108043180e307c0dd8209212e01fc1da83b30b360afc2018a1f1847080c2774c1f8c5e2f94043815d034e188c8778c1f1a512d7e03e8b5f02a5307e58d8b1d16b6307c6704c2196362c740ae8c2119c22d6c6944c2199fe06f40d3862321de021c60fc0a7226633a260dc2b904b52f9604680a100722f9482280f500fa452c0a883db1f6d2f961068be50c5d30561da807e97cb05740d3862321de021c85580fb1bf6393c285c0a7226507a6317815d00e2023428581e91b0633cc0df81a70c3e188c1559141032208dc5098c15169907a60ae81e919ae06fc0d3862321de33a45e6c139178702a489941e9944a07a45688da7037e05745e141e9a29605740f4820b1787069c31190ef17c907a60388bc30c3e06fc6c441e583d216640f2450b8c5e142c5e68cf32156305607c8ece979b057403890970376187c155814f01ea03dc694450b8c5e02345e68cf30a164322609c18502ce13c2285c15d00a201c40dd9117034e464c2854bf59dba0dd44f1450b8a16456409c8e1e8a17142c1018ee6979b18bc5fa8bcc981f0b841b78322980f010c0f0807a979b33845e681bb037a430c67f4c01a08244ca5fbc4f70b352f36053815d034e188c8778bcd19d12fd65dd8bf4972f2e6485e8b9697eb18bc0ae81a70c4643bc8568be59bf6393c0538bcd827244ca5d7c0a9175d2ee615d8bb8975f43bc35c462f975e3af43178d0d17ca2f325f5c0710422187c3198005226e015a5f2c09d023637b40208e3501c23d445f281bb037a3bdc44f805700be00b41b58f471ea611dc0c34be581c22f4c77b8be50b96015c02f802d06860dac1b383551e8e3d4c7a78f4b08ee0ecc170832097cb02a45edd0d10d712f5e1708322969f2d3c30f4bd382b600ac5e7c1a723d2015a317cbaf1d7a02343178bcd823a36525e5c0db1c6918be75e90ab01b2027409880711c6a013c0548bcb1dee278c31790c6979706f40ad8bc98b9e069a5e1c071037a056c30f4baf811a2ebc6ca8f37227603dc5e14bc5a1de44ca5e1c1211bd92efe8f4805a977b198c15842e585ce0b942a74bb98af209725d7cf37049e343404c8c0b18122ebc6f68b5b81ee2d6a5d7ce350052029c09c80dd175b015c5d5c5cb0eab434489946578c8618e2127d0ad1e6d06a63078622811b) (q (ReplayFast.packedGroup 6 0x425c0dd81d917a63c620edc08d03ea076a56bc45308f5110601d90c083b704940ed8e9f19de385c2208d7b15ae39f458681271ba12c3611c84411af62b5c73e8135161a3a0c2dd80f91d312c360ae81c1034e188c87780d488832b5c73e815d219206ec0d3862321de385c0288239088237445e48e9895af2c346bd8e17047204fc56b8a251ba12b5e0ae80a5019e17c488881a703822b5a0edc12503b62eec605c15d023a2f6e76a826b0356188c87789ff1c3d2eee0ae8121113e29065dd8dff007629025ddc15d04d606ac31190ef13fe28946e54755827604e472e41db824a057404681db0eaa227e698826b0356188c87789ff19d11d560ae80510eaa227c5d6cb4f1b59227e5d681f700e243243bb81bb03ba077c80881a7050613bc8889187103609ac7ea83d11f951d560fb815d00a21d5444f8db28eab057486481bb034e188c877875517552eb609d81311da92eae7e78ba393fe39ba5a7c26b035635bc5a1c62312af43bc4ff41db811a07dc0ae807100a2255c0a981db086e2d0c6988d431a8209ac09d83d30a212d0e04681f702a610dc3bb8dad1b7636dc6b783d323e11dde01c806707b601f20edc14f011a07dc03881db113e1d5469887771a851d560fb90c9007206ec0ef806700fa069c1a18629076e1a2c1b883d9078e0f0c7f141db811a3f3c69e8db30eaa09ac07d81dd03be091c300828303b5255e10982c71b4e4324694489f80e236b46dd877784d604ec1e385108eab34f48648db2824b3a2c0928d95011a04740908ebd1bda3cdc163832e8ce710dc0a9462185560b1c3008b9e8873054c10a843903ba077c2cd4125811a04946868e8b0c423af4339802b22d63bda339c09700ae172c8688c511c69188679b808d1d160494686916b1dee00ac71a8139015218bc04d8f4f17560d0c6058c09058e08540ee8ba2824b3a2c0928b428c3f04846ca41259d16093c75e81251e6d076e277895682cf076c278816708a6062a0d4c15b034e06a40bf45cf87d241fa196c2d90661049685580f9023637b2046c08d1eee02340928f628413114c2784125811a3a64104811d024908260468e99011a369c09285cf011a0824694832d01da3ee2196ce4f1f7202a41968041026202743bb81bb00fe227c02b805f005a0d9c7d383b31f6d0cb608d8dfa84132cec10442bf9fea0f4c7f84209811a393c2e78125177604c40ae8673034d0236046832d04120afc6cf8e93023a3b1215fce931b3e452c68d808f004e391409c8bad01ca3e32104c32d0b9e188404e82091d1e35ec0ae81bf034e188c89b8e17057e33bc01380e100ad0afe7478d7b02ba049c6e881bf034e188c8a08071013a03e415f861e84131d541048b4e87af086c1364209823a02746b780a901c208246c48bdb005a36c46098477030e06ec1eb911706f2121426a4c13813a35bc0708db9113e017c1b58db497b703845ed805696b737bc0748f688eab1d545a7c11d1b311d563aa8b4f01c604746da42bf97320aac15f47558eaa2d3e08e8d6e8eab2e5c11b806f013a051408e8cd71426057401d80f90eaa362412d87730556187c0dd8c128eab05cc0de81e50ec918862e7832d011a1d547478d7b1cfa05740df8093034e188c89b914b19de009c02b80d90c411d56196808d024a3664760914b1a261d543618e388eab452c68980931c72009c317c0570c2f172c8688bcc8b9f3a2c3178f2a865b02342e78b1d0c2e3cbc7498f5b1a362d3c7628b5b0eaa0cb47c54bf5846241d432e82ae865b2d6c04b813100de0cb47228bad81522eb2196c15d00a200940168f81076601fc0dd81a7222e188c8888485226e461c80f805f065a3e1a5adc0e11c891d5604b81310eaa39125a4d03d03151d5605487550b962d2402f4b4f9d26311c5ad8e451be603740148b4e97cb41042dc4b4f80de04e45a780a917ca2eae5d5805c97cb2fd40228be497eb01f41d98be59f1a0d847c04b4f80a23e2c04d8b4f00b2172c60d867a969f3e2c5a4c3671f19185e2e78b1d011a2d247958c291d1e344c04c86171bde010471c813901522d6c76080e10d6e08dc5f28efd17ea2d3c7b54bf59c7202645d5805f06d63da25f2c0e117732eac8d346179d1e029c71c813901ba185a5a7cbb900f6078e0f181e10b352d265a48c250b9e30845a78cef183e37440208e1701c22fd25a7cb49184230945a78be5186e01045facbf5013a05740d38623226e43bc02b805f000600b41a183df07661ae47344be5985a2f946184c21986a3082617c2bb0b352f6e5ed85ca9827061c27a8c1297d700841904b4997d60364612815d00a2173c61a809d169233bc7538c1f1ba2010470b813318912d265f58c3501b230945a78b490082010c6184b4981b20f5c0dd807f187630bc5a48186985f30bc737851f1ce530be04e8c53185e0da41b38ff298a702747f68feb113e2ebe1b5805e87af04c404e815d00a2069c1eb8623175e39ba628c0a90d7131265fa83d6986b036461285cf024a33bc73e820901ee3a0c5f2cbe500862fd25f5cc2502ba01442e78c21013a2fac6778ea7183e37440208e1701c204cc10483d71d0606ec03f8c350ee5307e0ae80e716c208242e58e8317be010c60f4beb984230945a78beb0082010c6168c3097d72fac61bc0ed01c239c25f5c13118761dcc61b809d02ba01445f583d70556) (ReplayFast.packedGroup 6 0x32ee2e286d48bbb17741984cb79ace03946a64cb189e613dc1ce462587860d443128336995f011c0634cad8132015a654c019002e08b264ecd391a8a325e27b84ec99230b6c2d985cc991b013c8634c85809611dc0c54c818096008a63fc15b038245da63dc45b0ad6153a068c21101a245da041c48109f613f40414c7782b606f40d34c7587a2121c1994c7389c20a440d0827e98e3416c32f4c6f8542088c13f4c69853241e2632c7f709821fc2631c44708d5032e2d4859a818b032c00b80c498b314142d04c538616100a628c5a70d5d31261fe854908f530ee1f5907e8d6b0ba41a0432788d21a9435a431d863a006c1934c3785c60c7a61ac52b08d130c61f58400985b01b403881c698530fac1ff4c2587d6308618a8400983f15b42094c1b861e100a60ac219052e08f2609c3e907fd302e1cc8426980f0c542404bdb873210e25e9c64b20b644525e7c56d04952f2e0da828489c714142714bc98732108a5e1c2f307f92eee2b6840c96e7154c5b94bb987d60ff25d5cbab04652ed61798468975b115c22a8022975714a42ba4ba387d6108a5cfc3f108492e2e145859a96d7459415841c78416071a5afc30f07f92d6e0da84ec969f06d413f4b3b843609ca272c07300e21392586c6d10d69139622484e484eb088414c82749427014433b910921624434005819293ff005c0c24969808a01f244fc3a1074a0b8c1df46c3808e062a329c6c30272194a361c6c31c2a050475146c3827e04ec0a18e1a8ca704f409d8e628ca30b7c1ab8627866618962d7805a8c43154c0c5461f805a02641b1805a8c03116427545f3a2b2194c14e45e7805a0d2c19985dd8b5e01622c0c4ff0779144620f90028a0f2e2c2c08152894700fc814449f827e08e4067443987e210c4211424f81560442104c095006201da046c4f504110216042808d1c72093c3618d12849f093c7608f6308822d6a127ce8f1ec642b45e48d98824b00ac02d408d811a0214092824e865f11845b542cb893e128c2a74125986e301a046c24f010a023470b80e51d5102360468085024a17740ae82bd05950bae231854e85970b1c1658f9c849f0494042808d049e0bac6798cef065e07d4698432f99d2057413581ab0c4a195411c8147173d0bae04282eb01b2189a175c2eb1cfa374406d8e1685d703648558a12849f0234092815d010a03641278a2519de053c15e8d31059709ac3288620849f0234042824f1a520234042824f1d320234042824f1676179a127c0d92451076e17682eb0a9d049604281251a1a25a471a4125824a110479b416780e209ac2884125810a37b40928bcb1d7904966f68e8b049e187a042c08d024a076c04281671a26023c6cc8e8f059645ac77e42cb83ea0b2a195d0b703250b2e0ac8f651c7208e44ff90bd0321059e0428167059611047b142cb9d822f0c7474167811a07d40428e8f024a023471c8f65047227fc2fb90b10322055c0ac8efd15a200f40b38184810b076c0438125011a17cc28380970136023c0428bb51cfa3a9c6bd82cb1ba2010484b895703ba0b145af42cb83ea3a7c70b81df847202945cc90bd019d02160ed85f3011e025c092808d010a360c0ef82cb1b5a369c15e832e859705745a741e9846e2e620efc1df03ea36b20efc15d04d606ac31190ef13fe2c32042c08d03ea02140ed85f30136025c283812502ba02345ed815d212e06ec0ef81dd034e188c8779141173208dc5d581e90c023e720f4c2c701ee05540f49024810b02340fa81db0be6025c092815d010a01441658ed51bb609ac05380290356188c89b91410b6a0b5c02e910f06860cac24283411db90b2e0ed85f3010a049404684391bf6029c014889f1f390b1616582c50b35227e0ae805104d606ac3119137228216d402e910f05ae0d0c195848506823eb221cc09b113e02145d180a700522eb4163850718ea10e25d6c15d00a209ac0d58623226e43bc8a085b500ba27fc88782d706860cac24283411cd92e8e6ff8bb91b95227e0ae8fcf04d606ac31190ef174517ce0ed8125011a227c67785f303ea3a7a2f9c5f31af602540488ea71cfa3a6456880fb00d63a0c1ba837f03823a94755848b222d227e04681f5113d29061f483fc92af077c60a489f824a2f3c44f80b71482302c4ab489f8882227a520cbbb14822eb46944bcf824a05746098bcf04d606ac31190ef13fe2f4a609cbbb175a255e0ae8957113d2eb60ae889f215a2eb244fc15d113d255e6d390c90376069c3118f9d12ae393a5e9ce1f0236372a5e7cdff02363b525dcc239172d076e04681f503b604945dc8e8f1eca04ec8fc8e389793048408e8def144a3b025dcc1db1a262ee47b14167807a091c0b3880897733a3c2208def179e04846cc41db811a07d40ed45e186de0d020edc5e11d3e076c09f8e1683b7076c2f081251d3e47e470b42c18582166a2f3c5e71b4d2c366b781211b9517860ed81250bc202323aac4f709e1179e0908dfa8bc305742f08e5d04d606ac3119137234e015c7158027179117863aa90bb04722c3476a85e10eaa42ec11c80a917723c642f39194961b1d5485d82391f3a02a45dc8f19046e179c8ca8dad024237fc07b825a8bcf0aac0ae8b0d1cba09ac16981ab0bce188c16391371c3e469c08e8e2b179345ac6b74b0da17608e47ce82c71daa046c6ff811d1b5a))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c879507787aa10ea6efd0770ae137566ea8ddf023a35b289fc3f9021e109289dc4b90ae544e6174839e977b2ef4375513593120a5c555513182260a12762c2191d8944be228912d8ad2153a890d115046608644aa50eda1da15d288fc0bf0169032e14680caa23b3b9c24151198aa2169c2cd51078a9212a2881c3f3004544068c18574a1ff158414b85a0a1fb16ac86d50fb8ad212ca82fc29522be417c1eb4ca39946445282ec55b20ba0c4a87cc4bb1d4a430e86186e6a1ef418c2d04dd1861a3742879c63d0bf543c6260852285e30bc41d24ea58abe3a9255dc509157543b625886cea1cf008c11586c587ea153a1b2c6c506c943961488f52a1c7152405a50e1898a3d4a86ec01b0315032e2a880ca957f140c55f4cd799ae15d286dc3db0875435680290c0a19719041194f2b9e564002864cb6b2001431e18c90c583061202861c6d122bd43062848ce0a17f15a426b46058c0a08d2586cb0d09c542660b1818aa0f345bc2d0501b8ab215744734c698ac231a20b3c13b02cd3fce01a80bc9c7312e471c448f8abe123a003c09b000d39ce16d8e7299df01446774625813618920efc13f03bd3e0627c8ff29c5700bc7c04e038aaa38aa365c3c90d9510be0a1842e82d305a483c4bc18782406a5dbc4f91c052ece25b8c6297530a5c83446b1811e1ac25d3c06f0b0616140398bb71a722ecc0388ba903f22e9c0fe8bc10a8614ec84c50af8b4e35ba1d0c3a1073e0fac1718400a14712342d850a180de01c459d5099891a12cc384509582f20722849c6d10ae54206264857aa0fb007400b818aa0f3090c0cf506b858e054a833c161033d41765868574a0a3114c27a847c996332c42764fb78a4a32ec2bb4f63813216c278fc54d04990cd616c83348c4f06f431845b18c4e16c2694c15d032d2b8e02380c893e7130425d89f294ef3edc6948e7e94eb130c53a44bd898612f42638ae294e729cc53b850314f129ce284850514e5351e25d883a8d8b3c7c36243659e3e351c1b28d4a9e3f3d8c78f4839907229d6263887694df12dc26184c114e929ae53784bb14d5107e059841ea09342f406a5039807240ba81ac3eb084940ce2a782e52053117401150238ab2424c2cf501b85b60e3a80ac497068140462108432a01b13dc22f839709d532b60148cac9fef15a42544ff3836a079a7f5c35900620f0c16c8e831d4e19c27f4c06f015204e48654fe7807e0df40324fe582a234ec0a74e398ab6111c71c85729fc712340c94fd58bb6183c0bf45c98b92167a7e9c15903193f3e05b8c129f97170c2bb4fc78842044a7d7c1331f5d34368bb91931a193ede093811b1af93ebe04e8c8c9f5b04cc7d3c0a522653e96609831e9f3b082c1594bc5814a2f127c5c54908013e1e11c86b6882715a42094f81838601da164c42b0d3617e2160c2c905813df60ac8190891f14242474f778a120a5c6704d259a4a349c1b08fa49a4b0d541a38d249ed715cc83b82329ecb0d9c7d74f6386aa0d441ab8ff69eb705740c64f55827e47e27a9ccd722bd3d3e89185fa9e9700c40df85de9e8f47745824f43970e2c726dbcdb722293cbe1a184d89e571b3c83a85fa9e3f3c7c1b383691fd13c7e7f2836b1fcd3c6633a91092082443400491329e27114423e4ef78a9214f42074ee789b2135c22884809dcb111c23444b1a0ea08d2256c4b10a7a12b2770c3551f6530861f48c209dbb15642cf4ed9873213aa76ac2950b453b4616f838e9d9f04e485f4ec58c761b3a760c17908dd189e00980050c4d3af62e5866f06612fd610c8bf48bcf0b642f34eb59b6208c2755c3e9081d3a9e30682f6974b2e940cb4b8b8b0e2e2a752c5090b3d3a8e14b90691d3f0abc74cc6630dd5001e2e8867506a20cc4003805883b7405c2b681da8b6316c40c94e93827204ec8334e8f84463a2e14582809d070b641a383309cfb05640c94e7980720192739c3c1071e0bdc737c66b0cfd39b61d68e6985c60e7220fc41f02310bc61f982f10a9d398e09f80d69cbb0c6c02384809c9f2dac2bb4c6f851231ba722c92901761eaa71cc6cf0d4611a271ac5870512166a715c3e91c3f15b42a74d3b8b5634ea70dc03b00d1385e22484689c2b080c0854e098ab215c2703c399077937462288dd0986f11f423d804b186d380e22981af09d90c9e2828449064e137a189c503089e137a181c3030626008a6ffc297056137ee10385229be73ca479b84dd1e811a9635286c09bdb11446f2c33d095d376e04780270bbd3766195805a9ba3132c23d4dcf87b6110a6e5d0050b4136ee28085a09b7308cc6dbc6410db215d26d9c55309fa166a6d8c69f0c7d36b610c80bb0465178e2b485e29b4f0a648044d9f8d9e41d48a94d7f889211aa69bc02700ad1936355864c8ca30f243284d319a6e34c46ec81211afd366682e86e69a6f34dc73c4d9587e2109a6c4c02700b245f435846578aba088411986570479360e62d859a9aef1574110829320cd35be2b2857c9a8736a46a0c11d1da134f62b285a90af934de6e781271aed34c608d811d1ab934a60908d849a370d8c23388389a27011403f416f82da05bc2a74d0d80e2456267fc3c905be0ce491883928bc30b842f04cf3879a0b7c246833899df050c8864ce98132026c7854ce18abe168266bc6e10d99332e260846f198f40342b94cc18a46) (ReplayFast.packedGroup 6 0x50c1e285f2a5a30fbc1fe52cf8d4e1ba294ec39b08452d8e0a1909e84d30fd4207415f84d2057c5b19176a13f02841e2909e8d57112434f86ab253a11aa937c50524de0b4410391caa59b44ac13752cb87560f82964c5a70af54b1e24684891f6536662b08d9920d14b1627f82148b730b6c01b85b8a3ab01348ea52c382823e9a960c3cf1d054afe1e18e82a57b0f2416f8330a577050406b52b985b20d1c17b52b7875601f400d839ca56b114c27652a5a54a1972959c09900b54ac62e88058a55f11645ad52ad97a609ba831d06322294aae5d492a99d324992953c3d102b216da952c649209932ee65d8572a547086c29752a1a0ea086c296852ea53f0884149823aa53b484c0b981a103cd2d3e1458b4ea537081c1674b5b89f22d6a266c159099a3df2003c3c3000d3eb606d8faca18f13fc8634c0789f6301a7c0c28b1f0138ae0498e2a9c0f13dc703527d86e60f7a908c4fd24f943ae2b385a72421420602790ea9d2704c47494f19809e3c627f1c563210116de24685b71fc54a661ae802d00b14a5e30c85d100ae00140c945dd81c2001c1a890410d72004400185dc9d9f01bc767529580920c7a5b5cb6b0ae54a4e10d9291817636e2907d20f24c94a3e01f8068a51b33c47508e8d23f23862945c341081d494e7ee9252a51315345e740b58a7e150405a46858d0a17fa943c455061211ea942c56d081d4a0e2a5853d04954a06214843ea4ff15ac257527d88ae060423e4a43844e04624d8c9b1148548162b69204a1ef0a5487b9152a4f710c45cf513d961244f4579527984363d1a93bc30907da10024a6ce1f12991b162b486c49c3f161470f5275a4ea3d746d081c11e1949d693a81bd0386366a93acd8d037e3c02939c297052a22327a3c29504dd2bfe58481891e8e2bfa70fcfdd07e2387a938c1f103ee13b2937c291201149b6025847aa27b07ec89e81bf160927fe00e89fe99c70b8c01143a387461154171848081cf039c6ee8ce301c23732073c0dd19d6039c71140dd81b6037467a4f4783f63d1a935c4dd034d49a681d818885df0bbc1ce463d8c7a08c2933ce95055a39fa7acceed1a9639dc35b8f58982b158460a49b194020a4c4d85265852a0ac2931c395076d49861cf84269f5f02a47d7515b80e60f348ad525f8056189292ec56b1fba153a4e1d2491385496e14a894aa4b300a402c5257814a04cc646525590162074149882e9ee33dc48d887fca4a715b43624fdd844a089c0114f71852e0a644064eaf9ee23f741358eae8b9315642e449c393860a644b54303860649462b683f5044e153a927c4291db941e62b6824c849315b42a6824884e30a5483c827092b343fc4ac85a0a49b08b4172524b936e0a644af5249852e256614a8958a48f02b4057854ea187086c10c89529b3f367c8af4edda1863b72922c4f90b0634ea921d00518b1227e44f83baa3330fa48cc523f898248fa920c505247f0a5c804523d8dca1a8c70b4779916e10543bc523b8ad212aa26fc44909bd48e62148ba8a37305e48dc52378ad612aa91ac297055d38262828cc11c1148ce0bc87d0a0ef10a483b522b9d321682343d22f0d0d41ee2b185a720f548a618283fc9d6b3ad423552278ad2153c814c45b205148961828400a4471304861902299af156466b5221840607fc256521f8a0a138290ec0a101a1486e2a58ff69b97057468646bd9b961af290bc1790fbd461e8c3922f178148565d49063228d484e22484e0a423095c2be4db1a28e36c46bf520f98e208ca906c5c50cc1482e1058820a10b0e348425209a00a36ea903c20b104548161f9854ea40714148e55201871a0bcc1db51ff860611ea8fec50521fd47ee0fc824504fd47de10585228b3f14142b0859ea3eb1b5435384909bcb15a46f251f384023fda23fc45108fd47c619e8ff6a3db141429051eb8032008418f51e98ac216828f2c2190aba08ea8f1d1db04fd47862ac855d0ab626b28efd0bf0a9d1f9e26387e6a3bb131c48942818502476e114822b004547661d283bca3af082c15751d383fa09fa8e8c2e3073d473e2ac8db8a047141476e4ce18a0a1054263902298e7173c1f1444f889e143c6398ce0a0e313242bf452d87ca14b483851cd842e08c274fce9f0b41472e660915ea393142425d85209ba313ec6e85071a0e21002819c587004608a481951c78b5238d28e2c179098246e62ac91b8a3870fac8e0c31507f946fe17183a2a37b15642ae89aea3770c5452051b9a2be46de80786cf0a5618ea75ac5291d6946762c3919ca36b05e43ea51b38176051c87951af8ad611742a751ad82f21f728d1c5490a7e468a8d4d04b03f60a028d2c1790fa5468e0cd84b2a33f152c13f519d8446380a8ccc3fd05e6331a8cbc3eb07fa30a48cac2e323230124190518d816e17ea153c223054e09fa8c2c0b71851460e0258047080146060bc88548b87170c2b9517984460a1a5fac29717e9441e8838408998f331c70b50a7a28a429c8bc47cb82f21f2a8bdc04b064545e6287855f0b3d45ce2988535095145b636780bb0961196632c86cca29f111c2ad914ea0e70a4483951699b6208d28aec2230ad6093260fc3f1183d456e0528fae9d8b3b1480051578ad20cf4204513b8ab644ea8aac50121fd45460a6843ea29705e48a3c21904614516227850f09bd450e021807ca1e7)) (q (ReplayFast.packedGroup 6 0x26f24aac297052a2552454c8a9111e227414c88b2915349cc44d8293115126c64e189b0a71740044d4538981ca03ac0768dc2a70f3f745e75385a08216e263ac2d918e94e0e58993291635265e2a98996a703006c1a0537f80e242029bec5f122221b729bdc13301a936260478d88a6f301040645329808a154c2aa9328a6ef0364132537580920322994c2e326512dbe2a8826516dd4dce4968cc2a6e309945e7536f875644e29b6c55104ba31aa9b4c045263100466468f1900220cc23b7d3690edd4dae0b98f8092a70a5414b8952a6d3051c4125367816204429b2c46714a1496e14b925aa6c7264c4ed829314451f2e3f287cb104d44b61f4912ca5db0db423d4a7794ee4bb29b0c30f18912e865d08ba8a6bf0c3c520520f8436483a669c55309fa34ea668ccd326be33440de8cd4a6bf06fc0e08cfaa6bb354c2338d5e9a2344241994cf985120a0a669ccd319f2070c688535b89f611ea9acc0bf02013e2e18a8f8b180d432e70b8cc70d5214a48655357803e0fdc9aac111084d0c9e1c68326a6a70a2c14293518362478a99bc3eb24510a16011810f050108ae00f81b504560234142810f0739431627e831b21894cce0da828b266301f40f6532d88ae0604603522b852a48ac93240b9843e02e411952a5852a4a9493249d99656276465e517da2fa1ac2835c35106ba41aa988c429179141ae9968ca493b30d44652492da6624c4405b85310a6e4d444968101267631aa496c92d266e41ac4ec463b8d4618ec295846c93b327649a885530a62154429b9333081d4d3e04d80991895276699b933101f6276406c93110aa22cac5ce8c550052029404c934ea6a34cdc99893111e5e03ec99c8b2b00524c4499893370aa224b479789d901b22e7405283e3197a026c9a7c0590b96434499180d3190608dc15c825c93b324b499b933126220d0c79780fb13b22cac1b383e319794d360f984aaa42b0294069518182b2065a797c5530aa2136463549d98aa61544797492d8a6214dc2068429125a4cdc998814d2622154c29c85970aa215548c0934f156e286c55c8d9f242a3d4c4ec898d05224d329a7d31126624cdc0a6892d0a6214dc206842923023ad49889331266e053449685310a6e10342078429230215442aa80d90aa610645108ac30d1e485405c90d101a62e7499984d8a30315442aa885b230214e42cb8555104221747a98291052a204498fc1ad04fd448e2ae9123228d24b699b9331029a4c4405b8551125a09740808c6b0a62165429b840f081a0ddc21b8bb100ce00fc1df931e925b4cdc998814d2622155448085510aaa24b42988537081a10a429c85970aaa24bc7a98295052223bc9a6c25103f209fa9a5c3ad12d14d262d78336a36b46d443453478a5608c299bd331016e4cdc07e5181a30215543e853458aa6154426951818aa615548c0534386e613629a0c2d104b94cfe1b8840ea67b14c429b933926770ddc2075337a66e4cd299cc5530aa2136299bc58f08864c442a98551266e4ce45d884d9024e2d7299cd33101b24c441a1837f082e1a3c8688fad17394cde2a9855117aa0dfc26c5331a662155405d87eaa66b15544295333867a134a998c5550ed54cbe2d792bc87cf0eac1ef42dd8cce0bea00ac2dd07ce0052996cc9300964c62995c66f0ccd4ca61d68324a64f0ecc4b4532586da0dcc6495323827e3e9a990c09b25314c7e2aa891aa63b15745b5531b807e2f5a98cc5530aaa2f5a98bc4c114a14c5649680bb0f5d2ad62a985550976130455a53138aa6154443953118aa615442aa88550982216a95cc035257115ae2b58250a1f748ec87d833d09b14c3e27c930d88b213b28e9cf3f1caa08e47d1427d84fa474a985c0ab1f8d1aae10386aaa613093c213530782f23ad2982c1b105092fae00c8beaa60705cc807530189fa11f2929d25300454bfe10e8232a5fb16342c581e715fd22be45990c1115d3e261e183c71f112cde0268099166d4bee8d591a6a23f0fac111810f223d39be1f49284938316142cd416785b60e4c73782f8829309ac1e684dd02ce27040a48792a5f349a41718188a5ef0fa45dd52f58ab2331a979cc1325e301241fe50a3853208841364e9989f206d4141827f0a9602c47e384f0947f13ec24149bf8756010403f4967947e26fc14c89669cf70f448514d8183821f3a2f4c135013e17a2323cffb0526191a5d0ce991bfd2cf6245848d1c252ce659e8ba1024e2ce259ec12102362cf26bccd790242046c6c04d799af2049c73d52ef8036019a976cd671ba604746ee487b9abe35546b083d102b20b641a385b690e721cc43d4e81824e0484740487b90ee12dc43d51ad90ee46b43fb4cbb99761492439c4c1097621ca7eac02f03863f5471552eb8056016231ac60b0c694ba64ff80c289d707f427552e7803a030a972d24701854b8e81e86c2a35746ac10852e188a2407a96fc16b25194b768528af6a5b70b7c1e48332804f009c02c52d7802e4b5a137c22104dd35ce038806f1ae54b660ad81bd01a14b5e00f8320a49b008400f924c994304cc65080cea56b423c221418d807a062c0c284fd08f5004e006801303191ef651b81470f7946de27a92b4847f013c028823e9d6b46dc2938eb4a36f46dc2b952d58a9a150420652d38a1212ec6d346a58a421a94234529ba012472c148929a8be7) (ReplayFast.packedGroup 6 0x20ec6aa82391aba2ebc000848503ea07ec6ac8d5727563d6a41dc001094a12740f9883a9cc7000419e801700cd2ebe7318baf1ab9398e00080051a9a08e46aa84a503f219da5d7c00103f6080c33b449fa77235720c8cbaf1a9900066a680a3003e0d0424f8d6506ea333c65b80010116022489990b9032100060028d4d000235645d7c1f51aba07cc11c8d548003007c1a0849f1aca0dd466783731ad635349d58001027e35741018bd31ad9127e6a6849f027e35745a6c1f51ab214742f7c2031ad9127e00f849f199e32dc9d48341068635340518b4c893f007c6b38341001e0ddc6a88d6b0a3235b40fb8f191ab1000600f8341068635340518cb72266323482080012561001600b8005093e019c667449f893e35649d5801f000a0d042428d67196e398c82085d1252e355424e8baf1ad5127e00f80050682127c0fb81f10ced00161a185ef2082174494c8ccf000a35540f98d59196e4eac02f419186e60db465b8d6b2342357a002d299199e17bc82085d10bee42c41a18191000a3564044849ea53317bc2fc800f06ea0dc46a88d651ace4a646ac849f03ee4eea002c343000a016a0c8d2b3000b00140c845ef9a9a17bc0998d51001e333c731cd4d014632dc06945ef9a9a028c06b449f9a9a013c051801f03ee07cc0fa81f11ada35546ae8d57027e01c42f7910d2752359473183731ad6122469490b106ea17dc6678cb7093d398e1a084851cc64f4685e8d28a77f028c00e90e9046e067a9dbc343207e35ac916c36b1acd376691691d51bb212140168d6b272b17846af53918942129c2a751a3844a468c8d7535d878e4432977c0511aae01c42e5867b257f4e946ae52a787a212341994d119abe358416c83c300a60d0c9d481f71ada4a9c6a881f303e207d46aa8d571aba123409a8d1127854a9e1ea800f07054a6633c8d5f1e324afc6b04f19a77e41340a293a906ee125c2f08ccf1abe03b494c85d10c164e54101939102952cf61bf806b01b212b22dfc09701da0162256cd67000635840078d510b7e35ac1a984ad1ab2027441d8203040207f46ae8d551aae04d4156848b221e1864305814a907735646b5851b1ad912b66b081f303ee355459e84ad107516fe0018d6121ea354c2df8d590946357c0f982d9068e07dc6aa92a71ad916fe84790f5000635846af82d9068e003c6a8809d040e354c6a6813306620f446b681fd0b7e355a198cf190661412600d8ac680074bbc1a080031aaa129424e8d6d1ad614646b28d6b211e278c0fc81f308fe4d749db4003a092000c6b2800f1aa20d042428d4d026606546ae93a91eb64ee2824c0031aca003c6a88d4d02660d0424283c727a1065611c90490329000e0078d511a9a04cc1a0848500064f466b682031aba08e406a81fd0bee355c9e7d0b11a51000e0078d511a9a04cc00153a98136027c9d453cd868a0cb29e5c0d900d54f261d383dea78f172c9e2ccb700bd4eae04e8099275335440078ccea74f02648d350b781c6359a817c5f90cf20cda80bc1f91aad3fa604d91d49f4b0f0416d83928f9b0dd49779016801f1f347d2800f1ad93e9610087cc9d0714646b2400f801e35ac0f98c278a36356243dc61d0cf20cd23e6c00f1ad61f346b693a90b7601ac0318d53007e359c28c887b18030dd46b247cd9aaa003c6b581f71ab21f346b093a900d60dd45d2c51f1ac91f369d4800f1ad6359c9d38d65211e357c16c8353091616ec6a98159184d003e0078d611d0635b40058fe91a99003e1bb93aa801707dc6ac4009827e013c11c8009221a43a48a0800f032d0026004800b174916f62428343067a358402985bc8cef35b41e383d107a60f346b28d611ad2358c19f833d0f9a116433b8cb08f9b0cf469c867788620f8a2dfc1e5037a1f321bdc15b032505f685b805a80070dec33b8d61000630042428489202e40bc6b540038c2a186488885bf208203548998239000602a46ae89e303f6354c6ab81f502fa3562600ce7d13c6354a33bc37b091a0f4433b8cf314760ce46b18d5f05ae0e9c01f8fa48cef19d433b9041216244cc007819286f70d0c1ba837b1ac2357c16c83d1147616dc33a800f18014f0e038910ca783064485b805e99030b9464053bf8a3e35aa9dec02b27594eee1e38d6ca76f355c6a98d5903ca06f43eb4fe9a76e355402984a31ace357c16c8d5b01f62b44818806b1aa600941bf81591aca0f0c05092bf1fd219c433b91110b7e42c40c882391aba05f49dcc1fb1aad4ede74193b5840235b2741cd4d1d0635649d493b49d074ea42518d5f07a2359c7418677216216ec6a981f31aaa12340ac8197047207d46ae53b580d60dfc9d9c51d1ac94ec61bf806aa75f0b1c6ad53ad8136016a9d3c4b506520f549d38381275701ac9d4c0fb1ab54e9e01f90311ab54e9609f8d4ca7470f4419b53a185be0b6c6b08d5f273f0dc48444f5b80e23d6a9cec51b1ad54e6e05083511cf547461d391d0a733108469c4dd9891237649165397828604ec6b484211a9d4e566a881352727080c6ae4dd98002002c6ec51f99a9a32dc8fc5391855a35729c7d109066d4e36667927386aa359a826c51d1ad940be00d902e97a7146c0fa8d589477123416c83d1067105f60ad81bd02fa45dc5e9904c937b0dbc80a496792ce27f414989ac92cb26a451d829313ed25564aa89650532))) (q (q (ReplayFast.packedGroup 6 0x85496281f50376357414f86150c324444346926b0dba358c6a786b51ada4c3c9cc842f1ad10a7e10a8b3506f634a46a9823703ae356c88c825c835700146b58009016a35b40f88d5724fa059c0ae81f5053e35741d483b11ac6357c1e684dd05b60e4c33f86812282464c3498d2903560a64289400982ce00146b58d61058202d46b682d300120f7c24383d10002333c0f88d57053e0ea41d88d631abe13741a5839324620cca243c2df05b2358c2ce8d5e80130de46af82d90002333c1bc8d5f005a359c1a183d1066619e42ea800885a7000c0028d6b058235840008ccf090e358c2ce8d5f069635840028d6b0582121c6b1859d1abe0b6405a82d31ad916761bc93c8890f358400282c1016a35b41e8816705be0cc41998671222208540f881bb1aae057493542d387a216dc0ae82d2866300049c642d383e2355a160cd611aca0f0c0008ccf06a24ea40b3804d03e2355c0fa92bf271e4f0a14fcb3516660b046ad416783e6355424280051ad60a7c0fb8d6d091a358416986b502ce359493e901f0b0208520b3c1f1000a35ac0fb8d6d03e635542468d61090a0b4c35a8d630002333c6ab939509ba0f34016835d02ce119426a42d3868600146b581f71ada0dcc1b78d5f03e20004667802d1aca4ea40f98d55078e07d465b92ef00b10a7e0f98d55090a00146b58001199e07dc6b681f503e212346b085e11abe00b414f84d50d6a02341698d6524fa13ec1de42d38002333c1ae8a72853f00146b58001199e0d0c1b98d651ace4ea41e392ef001316fc004429da65e016a0bec15900564eb40bf86110ba50016001800509120a7209bd181001f00ac0be40058002333c0f98d5503e2355c002910f21a6172c9e28001245a333a001c1f31aa900060078d61000635ac09b8d55091600046b6829f1ab2147c6b2908f1abe07f41a48d5710f6443a14fc001053b07dc6b6413780024ed2007c0011ada07dc6ac80031ad6003c6a8820103fa080c6aa8d571aba057409b84850326450431986271aa6147c60089e2826f00046b681f71ab2000c6b587cd174900060018d6b000212142438d610f9a3a0a008d38100cd00060008d551076000c9ce4001800635ac61380011ad200446ae859d001e354409b83d303e2355c88786190d1a10b2008c00317a635aa000c0031ad6003c6a88001026a2f4c6ae4001800635ac61381f11aae07d46ae8001001b08e46a64001a21e186432a8615245e0004008829d0c36003414f429d8556443c30a911102ba0a548bb81bb0429004600082d3053a00366a78267023210846b183cd27421b4a001c0031ada00346b0837720924052006cb3d1aca4ea40078d511a9a359c1e1813301c60d34198800d0021000e0018d59167a4eca198c0e3069a17f2001c1f71ada128c6af86b927960cc40018d6086632cf46b28d6706b20f1c9d4800f1aa2353409982d906611ae62518b3d1aca0ddc68845fd82660cc21dac3c3068a0ed22dec3611acd12b69d59137278912566a6813f23f10cde1aa8361272a35820cac4530901035e01593ab00b6172c5ef8c771cf6355c0fc8d54816b359c6b581f71ab22cf466780b51aa24eac07680d700be174430593ab0406357409a8191855a052a05acd67275607f40c88d570b9602d41008d548323003c66793c501af0d841aa8d5f0016358205ad0d31732353411c939280170b844de4009a75e3542002cccf1a9a32dc9d58d5903e635540fa8d5d03ee35b424480870329000600f8d4d000235840028d4f00120f441e783c9078635b46b48d631aca10841ce9019202235441ed8d670402080c0718d551aba12b47c38cce801302d46aa80011ac2353400580d7066e35b424680091aba07d40fd8d591aae14748878d650c3a19e46798a3b1ac6404c6af40d7816a35540008d611a9a028c04393ab1ab206440fb81f101ae35b46ab85f7091a4f3a19bc0b51aaa3534051820303fa35746ab813f047217f2005c0b51aaa002c6b480051a9e353405184211ac601cc19b84951ada080c6ae813f23dd125619b80051a9e002c6b484211ac602d46aa80011ac23534246800919fe357426e93b8866f002c6b48d4d0146021c9d58d59032207dc0f880d71ada355c2f8922f0d9502d62de8d51001e333c24a84851a9a013c0f98d59275607e46ab807103fe357409f910d221200146a780b3016200046b08b3516660cdc2b48357016916f624a81f91aae01c40f98d592756353402781ff1aba04fc88690ef0146005c64686b901b2333c2de80688d9700146a780011ac210843658d62892b07cc6ac93ab1a9a07fc6ae813f03f2355c03893be816b153c24a8d6a8017028c6a680b5257643bc0058d550282013c50993c3202d284e9d5883b83e6356205ac00b1aaa08dc0008429000a353c059801d0826067a005c0b51ab200046b0800b1ada12346a680a303e207d46ab8d5d04724f4495d400b801602d66a6814101464eac05a8ccf001e35445098d6d107642dc6464a13a75635340a080011ac2004e2468012816b4eac6a6814100023584009848d1ada02d441dc071067307f46ab40b59a9a05040518cb71919004e50980130671001608380b504d200067318ccf000212140028d4d003e2cd4599883b1aaa08e46ae8baf010e04e40668d4f016202cc0fd8d5702ba064c86985cb276e017a5d7cd4d000a) (ReplayFast.packedGroup 6 0x15548964395872a4d5a73dc28b1d312cde0388b369cc70f247684e4f86d24ef26fdc5ab22a1144e12b85129bb30f0c9e64dbba19e44f2013c08f004d36de06f92c295af13d456b4d7380da35ca6d1c3e925e536762c1853b0a86145c25785851a72080c0c440dd81be03726c7c225235d35be1648fa69adb0fa421181129ad7011c8364d69818603140248bb89acf067c11b90809acb03e470d4d63888616441db4d61808a0b8c1d6832098eb10841d24349869231d26afc53f1e3d35766ae885d1772219a6aec84f061621726adc4b50a493566170909a9aaf11942694d5581820c442004d538a22103a6a8c19b02e1353e18083fc998333042b94d4d88a2301a688c569067a441a67fc5092011102619e856907d21022679c66324692e2e27f8b8a999f0fa45a183fc996f45949324c8587be10ea631c443211e03f2613ce3905e644ec36792a10d992bbe0bc8c6295d314142848ae895db2bb42818aee980315a42074bd3888e3a94967848e975f13ac27846bd8d7a148219cc50906712e960389148969b0fac218843905c6102a5a1d02108752cf60db8170966b15448e34b33a2d22eca125d0d9049529ee86a86a094df0fa460983fd00920c84170840e94d7419411d419589ea0652521c1790d4641d49a3846a947711142938dbb09d9284e06b8a0d8a92302a078c04f009a03c24dec6e50dd641d43248663222a499408d8f468f2b28843ca887b84ae35ba41dc4c3098229ea3e6c0e101c633622eec3c30bb91b4e1f5839926121002365c45301ae13ec0ca918b1c0d1ae61868a3e897312e42ad9124801b0f3400646a5a47a167a349c5ab1c6919de28292128cab0a4c14c8a0c8c9b0274156826b25b10e3e1e5838e8c4f05745a186dc8c3f02bc881461b836a08ac898461989c219341364611867615b41f4855506220dc41b78fdd165a4d6483c85fd82d6008a2f7c04100f912f62788e6d03d9002625e80088b7b13dc76c45b788c2035a2d8c03d00d1167627c81b5051607b2289c5670afd13ce0a38e4e895b0fcc19f840e893f011c01e8100892b1564433448783f215aa217c01f0036030a1d4c0bb1249004e0098da31b1e06f46ce43918446290a1bdc20109d90ce625b84470d490cde10c9290866313f424042ed8a7e2d7a169c501236d0b0605b8db6853f13e498781e70a0237ea0d5c4f9036a13c20b4ce07060a059e0118461036e035e1cc8754819f15542cd40cd875a46fa05ac0ab0225004e0098f5f03823c3a009c1c3037e3c0a006c2db0da500265378a6a800b13dc3004003819e42e48d34001800235740068b4d1ac900069d280011aae00346b2800303fa4132000c00d1aca004c0048d61000600146aa8001199e4eac02680711eb6443424291370116357c17083410002333c00183430959022e016835d2759003600980091ac2000c0028d550002333c9d5804d001a02d40fe8d5700e2022c8868f5b226e121430f901f1abd022e0068203257d00360048d610002333c00180051aaa4eac00692bf03f6355c0b38485203e357c016808b0cfe44dc8a08057019a2e62045c0d7001235840b3848506820b5c0458d631ada003495f81fb1aae1374009839282cf022c6b18d6d001a4afc0fd8d5709ba00146aa8013221e18549178390801b022c6b180730026000c0028d552756059c7ad800d093d059e00180051aaa4eac0458d6300e6000466780131ada00246b08dd902ce35ac24283371acd00360098003000a35549d5800d0b81059e6b6851b0005035e6b680091ac2000c1b9939c811735b400180051aaa000466793ab011612546ae408b801235840008ccf000600146aa81fb17a6355c6b583730d6a12142ce910f1abe434c01685cb0b7a4aca009c0091ac2000c0028d550002333c9d58495196e35740fd8d5701ae3594009808b1ada407c1e68d5f1ac600b435a805706e6172c6b590d30912443a06bc003000a35549d58001199e12546ae83c70bdd022e0098003000a35549d58001199e12546ae81fb0ced004e00180051aaa4eac0008ccf092a4e4a004c0090116004a004c0051aaa00246b280d70006000466793ab24e616c2066c0cd1a99035e246848b016a35b2009c003000a35549d580d71ada0f4400940d78012359400180051aaa000466793ab016a122c1ab81fd1aae443c86993c68013000c0028d550002333c9cd8d6d067200146aa8001199e000c9cd8d6d272601c41e18001199e0d4400193ab009a4e9490c4005800608046b693b3000600141a182011ada4eac0008ccf0a3635ac1b983791ac2357c1e882d9005a3af402d4005840235b4001939d03f2355c1008d6d00062cd459980091ac212741a086b505da358c27984dd000a419c90281691ab500166ab8207000900260fc8d5700e207fc6ae82011ada000c9d58001199e01341e8800901ae358c8e882e3074e404c26d91b706424e5c02591591aa6464c63b40d783f2355c1008d6d09ba00240018001199e059c6a9833101ad059e0b08c84801300046678d5f069600b41008d6d07a207e46ab807103fe357400193ab0002333c9d291d4800b354c0f281bd0fb5000e6ac80031ab207c40028d651ab2059c6ab910f2282355c03893a90002333c02681f703ea35b495f935c800b35640028d6b001207cc6aa81ab03e2355c0ae837307c602d46b6927d02ce)) (q (ReplayFast.packedGroup 6 0x3e474d8a411b46304c2c98ccf086e052407c93271b52164c60980f9199e10dc6a04149a64e0fa42cb858d0206097c16581488c4f023c69b42cb817e0fa4203901f05c2489c08180d904823b440b5816f059635c46d78d9b0c4e365a165c2cb023a388a165c11d1dae3b0c3138ebe84bf040c993824f017e0fa470c8e7f1afa04cc048825f080e407c17082cb048203642cb858d25be3b42165c3e90b2e1634913425f87d205268318e6f04b904ae160828d0b2605246d18c131482030c055825f0f9a4c9c1658d7d025639fa3e6c14f0885097e0a482c1051a06ec0a7825e8f6b0fa4741849318011e4e09d81391cc10b2e80c879684bf304c6d180c3015a028c52083e90b2e16342c9844320262d4c993825f203e0b2c3c98e231dc633d46c2804f027223cc6ed479380de04740988d711b6a36fc66c87cd079a025c646425f9482110c99383e920c63aac2b6825f1a851df61d487a882930a2c1608115018a0a342c9859902920aa40fd81f5046e053c101844314ee4adc277877d099a046c1d487b51d863bbc26e8ee28efb37746e98dcd1bea3844705806f026202a404e83cd21d105262ab85970b1a164c2cc81490c9b3f9422141df920a42043be414985160b0408a80c5051a166480c8a77256e07540f081dd264e077c10084ef0c9a37746e98e011b9a38446f48e0b1be2013c0ad81488c9b133408d8ed71dc63b0c777826b09ba24143c944cd9cfe38647548e951d62036c8ad41df8c9a133473f8e191d423a4474680db03bd1336037811b014e388c76b8ee31d6e3b6c75f804f05b600cc11c84cc8c9b37746e98e011bd237c43268df4920b02ec47748f38b2e16341e483cd1dbe3bbc165901e91c7053c21f48258ada1ef60f982508f77124c2f0479787d240841fe46e1828a4a0235ec2b10cba197c83a86d11755155e2cb858d0b2616647f2843e85830a3414582c10aae164c25f906d141d155e2c9828b058212fc93d8107086210e4146882507e2165c2cc906d081a2eec21d843f206e104489c85570ad20f54810814502220ba435a81af24e2005c1b984ed00fa11ec28081e502e61b84561924924561af44fd84b713e91b86370922b13e6253435e46e18dc2453c4a389fd12ce4182370c955128a41844fb44bf9e06304a160c4bf051a0a2c41282c10ada214c3cb85690dc21eec51989bb25a6258a370c4bf051a0a2c41282c10ada214c3cb85690dc11eee861895307e21eec4f589d107fa47041798e3913d11eee3dd9115241e18e408f92cc8f7704a409192a4897f0a341458825058215b442987970ad2155c4a089f1146e2b7c4d190c305262a4c2e78a69097e3dac094931c8f2f2b844e1893f13de28d44d090c3137a10a45cf8c13020e02dc956479191d2453446c46e1927a23cc96988e285830b0455982c1051a0a2c37087bd07e230a405b842f1ad202b42078a37128227c488a90750cba2a4c15885cf05220a4c1a090b713451b86146828b215236541608c13016e1e4451b8941051627c44d19115052618e483a912b0cba09bc212c11f05610b061f890a9084a3654412828d05160b043708a35185202dc214893f13de26f44d08791224a1eea3c8cc2907e20ff402482e30b2e387c2c6904920ca11842e790d48dc3209455842c18f221564146828b137624143708a190582304a370c28d0f220a2c85485970b1a28644dd83f1084a10a46ca8c2907fa02dc17186e1209a0ca43cb935f067a28c45e98a328f2f281c83284150f2d1b86482821b12c608cc14c86e10c711e461f890a9084a10a4146828b0f22259437386d1123e249c2e791dd22bd1e461f890a9084a10a43c88ed5052a086c89686e50dd641d4331823302360ac23c8c3f121521094214828b13ae27442e789cb0f22254c87091c113d11e4614583f1215210942148d9513a20e644f689d70b9e272c1ca85970b1a41946708790a1530a2c08390a70852093c8549103051a0a2c898910718522862898cc29124d441e883912d9daa45bc93c51079852275a881c28b049e30a455950a98516093c4128c291561429e1f8840ca11b07ec0f24f87852609ba412c8251e331594775c3f108621032412c8250b2629fc2b283f114821abc7c3906314de0cf42f048258aca164c412857a9d8f3c64763851b1dd53c6628f85191d992096146828b104935762a5824a904b35741ca856507e2165c2c68593211a132478c8c0b07e215941ca90171e3236541c6906d0852209278cd3671e312096412887110d221b42248815052a1414854508d9aba0e542b283f1251535762b283f10b262e4c357910722060e348468b930b9e357442c90a710ad440e1f89102a24b051c907510787e20e64881c40f0b3217841b983b6a1ab15b489c840ea17b024c2ef4a1d943a143c50f50b78b2e16349c88250a1370f4c6b74cb7996e41ba840c0bb0f1d26f611089bd175141b61ca843108760f6c80b506587e2304c8248e6f2612363c35a50638aca103a826c3f12509253614a8297129941267688c12a02f0fc420550118a82103a7c3d35f07e2159452086af06121324945424184820aa27add0631da93d1e08d92649e3f0a5466b496591e6241476a894092ab25544b24f19a07e103a781c24f24f53b66137826d179a42f48874ed1817e03040114bd3896e2f4a75ec0e326f53a66099919a9d07) (q (ReplayFast.packedGroup 6 0x4ac03a85930006110c0a480f703a2368c5208e6f03c30b840ebcfdd04bd074607b81d103ea07ec0ff9079044e4de457181e483a303dc2cb858d2506091c92881f926f22b8c0e6c1f303c90526160828b0153304c4ea40758256164c0018443028a10ec214828b0582045406c828d0b2e16340dd82a900ea314485780f701f6304c054814913b62e844a74149885205240e6899305263a847eb8e611a662f3404d802920821744003805926423f341a18fc9080a178417084c9207e32a419141cd852a49947508fd71cc234cc32d806f014e1e4c04d90050b4a0f1c64641499c020a54149899c815304544db8a2f12c20a647508fd71c0234cc014809b053208843178d98810b012c23b8c0e80eb164c1548443028a10ec21480750152252447488b1138a08642ae808519ad02a64a88ba111f6280410c90c90aba36e405b814880eb051403a80a9052643249558ad8815301d4054899c8293304c9b140a99e3e266a03ac07512da25ac46c855919ae086c042cdb9016e304c925407580ea03dc6098a2f18d2288203acfa1053228ba001c28b058204540018e9b00ea0a2c160812b022a077400180a903ea0212054ce191afa036473f81f50266024453b80f903e64a32042c00302560a2c160811500ea073475081dd1ae635f406c828d0ce603dc07d8ead1ba6386420890370ca633c4991804f03a2023c87780851d5101d614582c10256045400180751c32164c11b8e9501b20a342cb858d03763a6c054814919e2026497d8e8503c6075c6be813f01aa17c42ec86b083af203483087e48293036407d80f91cfe374c04e80a5194102a614582c10256045400180a919e203ec07c8e7f24ce374c0938ea11afa4adc10184cc81530a2c160812b022a000c03a8e19046e3a5406c828d013202a475082451d1a1adc73f90bb0ce6050475640a985160b040958115000601d470c804f0ada08dc06c828d052204fc93380d50ce643bc756841125aa40dc12881d103f23aa474883cb278501d6095828b058204540018e9501b20a341548ea11d3601d4933867301ee03ec7568411206e194c6e98e1919e207447d3804f01323aa48778073010b0f2c88640758376036402a8e7f01ee03ec6e98e1919e232b485c932280ab04d402a400383c201d409585930006036416081bb082240dc0e88085039a07740eb814901520dd48478581190905261658fd08153041c32981e90c12056c0548bcd1cea35c4675808f029102a62f885f922221a6c36e80a91fb5078603a812b000603641608411206e07440fa80859f2a3e340f08e4880eb04ac2c98003087e041c06c82c105160a3403a8411206e0b240e88ff11ce207ec09e8bcd1ed217dc2fc90b10d360aa411b81ff04063d4404282bf1fea34a4287842c859303640fd81e9059239d409e83cb01521a3459b842a859303640fd81e902722f342fc90410d3602a41648b371a9203ec7df42c9879a080c7fc41e99ede38ec0f0c13d059101d60958593000610fc06c82c1037601d495b81d503c207a409d82cb0c1216e47b782c91c7518267918e2d05930f2c1648bcc8b7303640ad86dd0c4644dc87793a7179a10ae67580fb1ca50b2e7b48f211ce2056c9be8bcc83d33f6c7e8813d079610ac34c90ef179a398203ac12b0006036416080751fb604f47308411206e2f340e885f91fa21a6c054c3cb085501d60958593000610fc06c8075012602a40f48e531d9e0f2c7df41e98152000c1608411206e3ee40e8c5930b320b2a054c093027604ac2c98003087e0364160859901ee03ec2089037015207440a481e905970ba46a28d3921b606bc2768515068107a67388d3f1eaa3d420e8ce751a923d547ab40a9812604ec0fc8201193a02a40a481211c1d052603783cb168a3b3c0268cea815339c415f8ece80eb03646de8da901ee03ec0008d7119b22f3404c90411d9e17441e98b611b7e08046cb400380ea000c6d4812b086e000c2c985b90205015604e82110c6a052a001c075086e01bc0a4812b01b20b04054804d0596000c6c28ddd256e07540f081dd26f24c9c7718ec31d6e3b240518edb02b600ac64893a6800704ac03a80a901b204c404b80031ae22f342fb90ef208242c430485d1029601546d081d7234e363202ac28b051a4e9c1568d8d1b5e07440ff82a91b3607a46cb4003886e04ac054805501fa025c098804d02920364160828b051a164c2cc81bb256e07540f081dd0bde4de49938dcf01462414479893d055207fc11b887b1dce28fc7ac80031e0238b45cb8ef88007000c68d8e6a927b01340378e611fa23d9c78d8fc9179a0b6c0ad802b17c924160378f5d1e1a3e347c18e4902b64e145e648f3812e04c4156814b25f6182471690ef17990b2e02a80b701f902a6095843700ea02a405b84370256164c07e82cb0b732e146e78bb08153036416088f3179a410405485b901f233640ea81e11a2a056c68045b9800207540f08df102b637a2054c8f30152013c03785b901f224122dcccd9256e07849938d3f1a0216e469a490580de041c53b92b703c24c9c7058de90b72381203ac437025606ec6a0811d00e923ce6e680f919d501d621b80d91c462f342f885d900ea03e43588cf48f9b414c9ba407580ea0b2e0838a7684bf15b486c9386829304ac145828d037629042c98ccf086e304c1278da30292) (ReplayFast.packedGroup 6 0x4c742b981450d9a10fc80284291daa24e220cc00300ea077c054812b0fcd0b2611086e50dce1924322823b1db208f2095c55d0526088432b82331ed618e483a8643225619748f282b101c612ec76c40a983be0b041458593029e081403a80a9059204ac4f383e914822d0c21482970b463d4c3729075098e130420c935f224223d220cc5fb11d50b2650088f921e617ec0a28639087e401491c40a985160b0405b80a8840b08141608866840b15bc0a7807500060b04145828d0b260b24214843f199e238c0a280d910020a5c158865d0cbe192432289d50ac20a5c110914d040a08f2164c28b029e0a3415490af18a215942b780750006165c2c6859305920fa46098a41081e093c1b7924d0bc2127481f8485099202b4116825b25c6055c0b780d901ee10642218695264e42c40f282071d46065c8d88ebb1d1204746c942c9851601d42b7800303be0a5c5d48ba10dca19244088221229a36640718205979a17e434b841883bf053c16088028333038c66d414f8b2606640a78a411cde077c80f81e183c2110a0efc199029e39bc52082e1182602fc6d183e90b2e16340e8cd8f0045053e0e881990b2621ec0a7807505820814164842903be196c8028ed515510b260a78075040a0a540cc859310f60b0421d843f1776104481b814507e62aa42ac82c9068248ac1778501096a067491d42ef856245948af42c98b2621ec2cc833d03aa21cc5b5420585822aaa0e8c2c103a22aaa0e6c1f9039907461608075029e066410281d0857f0afc23d42418a3645d2102c593040a10a47ad8924840b21ec42d41db852a483c158865b200a168c49b41d1858206642c9887b029e01d42cc843b087e104481b814515560a5490782b10cbe1b4449b915f0fce07546324199829e01d400182c1033207440ed8aaa83d31ec405d892e83b70b040018075029e06640e881db262a155c21482950b461bac33181df825249920edc14f00ea0a341608003033207442c981db0852238a0edc1df03b61e020efcf5b224a1eba0e8c56d0b2e16342c983e91b46304c52080b701864944755840d08521eec0e8829503be3d6c3db9115241e18e483a814501da038c802865d088616948ba8b530a3633b20efc78303b70a540a389372552168a0e8cda31826030c11389390ada3aac60980b70f7244541f4856d20ea197432086d9028e0ac456c8495052215cc85b84bb15a906662cb858d0b2606641608850829f0b0414585970b1a164c0a789d5033321ec62883e91b46304c5209063085e0dbc7ee903e829f0b0414589e503a20a2c0ef8593029e110c21482c10b2e16340f480fd18c6081417781990a963bdc22881da83330a2c160859308860bbc2cc83310ada43d44f1818d08f60dd40cc881d095e0902102c593088615b41608599035e081493884f1256e0b240f28dcf13c508162cb858d0a963bdc22c81da83d307440ef8593029e110c214858d099a07a46d18a411cde081422c901e83d316342cb8593029e110c0ef81d108521334215856d0582166424f81e907ea4944113907d081e11641a083db073a17bc0d785c909dd07a614581df029e07442c685970b26110c21484cd0856207424f82c10b324de457181e90a963bdc22c85c906820f6c1ce81af09dd07a621482c1085a07a428088731db917260fb820103ca07ec5bc442d858210b22dcc4c1107110b628a81e88857114c2159251085a2b8c0ca44cd85820a2c2c682ef0856275224fc01f00360322216c56d26ea0fd492892e1081d10ae6d18a41017e2eb410242ef903a277c911881a83a30a3413281d08497152c871424193e63b7428489e0829f0a3414582c1029e07844ea41e9835e32c20efc28b0582164c21d879713a907460e8856d03be368c609842f1fba092a0efc593051a074447180750b2e16342cc864d0516077c06284371bae051c3c741e38ada07a20e8c56d0b1a0904177854d044e103c21581d103c60402215c0ff020600ec06442ef979e07fc83c42418ada368c5208d5d040b380c1208fdc80eb0bbc2c9858d0b2e0a3414582c100ea081460980b7145a26e42158a110b9e46ec50284c5144d10ae10d8a2d079712547b542f186823bda177c28d0582240a120c2e11cdd081652082f3182602dc6d183e90aca31448579063096a002c1b782e1081a0d0421484c9093a124c3da8a6f248e085c12080c310f603dc116844302de0f548098755040a081c17782331216236448386a50fe90bbe31f85c51ab50b2e28a8600857f2eb40c1848284bf48448ff41d586e64bb20a4cea5121104ae14582c113a901d6160828d142d000e145828d0b2604ac001844300ea05240ea81e1136d07562cc828d05160b0409580030b2610ec221807510f60524214811501b2078412f8a2f0f2a335c2e482910a020b2c17781d5113e2edc0d7930f057d07562e4850119ae0a442b682c10b2e16340ea81dd040a090c0ce82f1176e0afa177c5c90a02335c148828d0b320eec0ea81dd040a13bc0ce8a1c85970b041468a1085933514177840e829304ac00185930886051403a887b02920b040f08aa9196e2aaa15fc87309a63aba12fc12b0b26000c221807503c207442b6810103c607a6207928903fe357a0f1c1e300360cec03341e383ae127c03080390682067412381f5211907866d18c13148239bc07b81e08293)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3daa30bc42921c914fe964853f07fd182e86985cb25650b2610c82c88bfb13fc0f745c9810e01622dcc617004d150622391f48a07140c29044a78b7a15245e444a1888e12dc2344283836a2f2c141854b04062d6a23fc3eb2005102e2668fde87c7152c2a084af0402486a181c4cf061e15ec2c88c4885f7155492383fb1ad50a1e01d806683cb46d43f741198b1e10ea02ac39118d5004e6d581271da500460f98bb1002200f40fc805508fe04645c6839100260794033803b08061f4208cc4a1094a015400880f901f62ec4033801703fe0c0c2a6819d03f2100c1f8840519620a1c08c82fb04ba314455042fb85f60f8c2d5843e872316e453a883e8607019c00b801900220c0c20581f90721102e25385990b2616342bd9391048608b471a825c87230c0c0ff80fb094e00441c8858b0b224e442bd824303e64d021c8c30300ce006425084a509da0e4481d840b27224e642e4439197620c0c033801903fe005c07c84a700aa06249c8840d08020e44141811308620ef453f4391848608b2181c06703fe005c5d880fb01f21284252803d00aa16542cb8539072207e40f6827f09da045c8ec8b3906050e4629c85970b2a07e425084a504fe13b49aa9139202e10c41f183be863f07fc0c4430396d200046c08b6485f710f455982fb0a0a2aba17dc43d05f629dc6ea8d31131635e414c835f138d0bee7098e811b8101561b882e106820c0c1b8803f002200f41708055094e4c641f482fb017e17f40ff92f886070dc494742fb98260156191831f09f63c4a01ec03d00aa019a15fc3450f05092e16c87950769035634a80d483c701b40398d7a82970e44143811880ab052c01e816121ae01520c6d02f226501562dd814b20ce1b7402a414b80aa16ec07c830302c21b8483381ff0d35018e145827e80ab078c0b0860b040207e4833803d00c6062c8db846501b208dc0ff81f302960c0c1a1899702e606140dd84fd0d6e2d541ba86730a261a6c0c682bf15a2092c81b80a3020e4e6406985f1245e1834346805505f6147c7bf8ecd1ec23e4409f809f00e20f046b342fb9fc238347f7803505b60bea02acef11fbe01547cc468d899a1e043c9851d1dd23fb47ec8f6d013a0f3434647939ebe3e4c7c78f8509ba3e923c0c4bb0f011ade2b6840f1dee15142a686b683c705843059067007a018c0ff830304a61a6c00881e28f1f0fbc200478385b20fe235bd20524a5182e0b0803d21ae1b820a5c14b0b760c0c0b0860b20ce07fc35b80f90d351ade0a585bb0c16419c0b0820103fe07cc181803d03162b5c34d8ad104a606342a484010f061e3c3c986b71b8e37241568dc28f27389473282ad1c951ade181814b0c1605840f985bb20ce00f40c581ff0d36094c0c6854908020804568878308ca146c1a18e41006a1e4c72186b705b21e5661586708f270dd428c8e468f1f20a4281882a8f07389c7338e4d055a20823c0c82910321fcc8b1887c8d374a0c0c6460b82961b821fcc05307a2442a16eced10801052e2dd803d02c20fe40c58465040207fc0fc81f300220dfc06c830306861e0c0c281bb05ba1e3c02a8e5f0f020274336860b0296147409a8e6685bb391c34d8e431c7e371c71b8e411f12027c09a803500e20b6433d82dc8f1f0ab472f851d1ccd1e0e10081f306fe1e0c5688e211c3a147471347839ca238f428e8e568f03372472d8e59006a0b6417d43f987f2419c2dd86dd802203e40f143f9807a1b721fbc3f907ee008a370c30302c200f40c5845103191b760b090d68d6f393472183491c811a96187818a8ce705840ff81f9007a19cc0c2430386fa0c0a34dc04f00a6390a34cc7dd041620b2181c201007a265c0b0869903fe4be40c5847306051a660b0906706e200f40c584731fed1a561e8902e8d1b04fc9bf467382c200f414591e30316007c22a84fd04be019a270c5730d9e1acc66081bd09c1195e021818a8ca7081c9b5464d82ba069a02ac2ad00a918d627c8461036613b2143c113050d00461bb849d002118be1a88f628c133bfc6c581bf1e15180622f84611da11786800900721fd172600b819d03fe0a0c11645a58aca134a2d1d2170ff1155e15491db235113be8218bcc899b2ba4576449f9cc648c495e4489836a46da216cbbd2181107e20f824f07fd10ae21783a0883347042a48c06879741441d4c30d09ad0b0653582b08007000c160885e829f0fa40a742c98aba3daa0edcddf2229053e1fe901d1cdd02a60ed814f043602a416083cb098e000c1608aa114b208ee2e78846840b0fa46098e6f1da20b841fe41dfa4b627320edc2c1000624c20eac29505dd053e160828b00062772095c30d032902a605b80030582304c550407584ba03fa001c2c100ea08140ef80a90526000c05b8c130256053c05b8c1310b9053e216864904de08842ae8e9302360ea49158ba1213635da095c0b718262aa2001c1df00ea02a414982210516000c0a78205058204ac49b82330c7241d480286432256197413790a115b215849078959175230548ba83d301c63eba095c1df00ea02a414982210582164c00182050b321574095842b083224e4164814524ca48ac0ed865f0852191421d8411206e08ec19e81d5091213044a142c98aba0a4c110843f08523b540ed8d9901c612ec164442d8b26197437282b10dc23b52215c55d0526) (ReplayFast.packedGroup 6 0x283c9208a84922f0a6462c45e18a0a1782458c5910b26079a0ecc1d900fd0e2e5dc8c3b11c60c041cf4185a4161f42054c1690ade245c4dd84b5122e06140b480a911620e2c2608849133626ca1c5c30b18a630ec1c583811a7228946b149bba6be21ca4d9c5551836114484382ed25c9266e9b08c1b061e16441c580f50885245e48b81691336374442149a18b56459a4cdc4c110a9260e1f8843122ad1ae62d5814d1b9d061635c818512ef4d7c0b446b982d2061426086b892d74d7c35cc5cf151d06160b4897714fd02a64b5816913360c3425a935b08ae1ae427d80a9030a260a4cdc96b02d225ee9af884292d705a44b585cf098221224b5c16910860f6c4b5490f8b56254a054c1690152243c25a84fd26c225ea054c90f02d202a42d584bb0982260c1f4895314820db46008aca930705a4487897b87b6210a4b9c0ab1ad1243e0b484b512f625cc487497b82d225ac2e783e092ef25ac6e8890e92d7130455640a982d202a44b583db121d25ae05481690ade12d4421887309fa4d82054c16912ca02a24b1c5af25b502a62b7819b04ba05a4054833d108613fc1ed896b0b5a0aa44b18c5d1b0525ce19e845123e624324b5c4b507c60a2c25a9221263d259e1ff8d4f1da110064c18ec5123d0616200818492cb15a419e8eaa92c7066c92a819b1ee124362b48dec82d305a448649538862333a47cc8f903cd244613085b1034905a626384b51222066c2b7816912a6258c5208b4d148d206681184e3085220624b1c4c7096a24440cd856f02d2254c52448e3917630a2087c10f11c630a24aec4ff019d25667e78f2a92a71144397442b9f620d5c696410f821e0fac2158426929b15642d0493f852e316249ec431202d24de6dd92f8926310543d548b5860e4d6a416c3f511f91d0e18488b48e5f0c549ad419d887244e4397419b83360672398c3ef107d066e3a18553096a15b49af83e91b4624348e083fd08a20c2470f925d0b0646fc0c4819b105a0914398419b896a0814101819a833b067448bc4bb10ad06760ce8911898e20ca12fc4fd04bd20a625d8828921f12ec435490d898e351a484c2b5185d22d6228831b116923ce21992f68803005c18d88f3096a4a1c2a9847b0a92150c29e8400916f22dc0c449058aa6160c229925086f707e41bd48fd8ada4a2a47cd14303d523d67ee8e0291e712d4241847d06362eb2178c45505e1194e6148653177123ae0b781e691c74bcc06148db81fe0a1c08148bb87d64c2245cd1a50fd9121e11182a1090e31ba45bcf431b7522d62aa83ef24b922c6188838b0076100a448c84107fe0ff41828ed090830fb41f78ed1062e100a22dc45d0a92116c41fced107fd20ee0f3865703d520b62aa83ff25e6386c0d2925c9057368c1908a40880335ac2004819871a2e8a3a1c4c10ade21cc2b78391067a21a439788608e633674255472f8862307a0cec4b50bc60cf42a4819d24fd194e1808ed08be7454c638917487e7146c15740638342018a0b4c39102d10bbe1f9922682d317cc177884110561b3c36a86a30d6617140b4872f117646e43fa4169908217cc1778169097e194c2aa88190d2613dc45a91b91219194e45b91b9121d17ce420882b0d9a401436a85c50d9e1acc35181bb05de12fc0b482890556161c13385f30ca61cc427f883914a629942d580ce8e631d0c526465389f2194c3cf87310d26298a3a1c5590a0a488c6bf867718b243c429083c502b60a6c05087431a191e7e28a92ae8ca71b542e286cf0d4614245d9865321e11cc60da82890a720a8c13f472f8ab214146638d7f0a42137c01b8e728be7099c3978731107643c48048edd0a4202842f942ef8722210448a8975043215647b580b7182629420b4c4bf02d220b417784c10aba282448a91b3052e1e7c5288a4b14b60fac6148bb9016e030418285fb02ce18e49218a6c85df457c367907505de23f42fd8a03016e30a450242efa2be1b6433186cd200a1b3c83a855d052e43fc7bb8c5905de140441f8885825217ea416c82d123208644588a56907f20fc32a8884907f245c95787f48f6f41d43dad18d182505a625f897d12ea1ed44b888db22be471436a8973112225bc145883b09fe20fc3db801700f205a44bc483f9076402499b829126a520ee28085090a0a25dc95789788dc717ec47e44bf8dc620ec52e84bf14cd09be14c9005225641a4214826f020e40d241dc3910dc620ec41f822111620a647a9842910561b3c324826f020e40d483a8221024608cc48848b18aba24647b580b71852297a41fc83b12fa236c651918512e520ee4a588eb0aba08647b5918513911b8e52a89c714ae25c498b890f05321b8c0918ca2907314143db482d907629c2415c57322be15744be4655841648d20efc1df12ba077c32a89b283bf077c149925b12f910ae215839e8973086425c481d888e156c613481b840e3e0240cc913260e22e23eed19717451ee626c8391198513b60d084ec819713fc06547b78b8a1aac29147b5898225ea141c28b05051ebe0da919f03551e5618d8e5d080105a60b483171c0d1e4e3c9827b18151e4e27b839918450fde1fb929d0045059e1908c0b021e059a3c0c32f0a9d1b867ce920d23ed0b4e0d082d28dbb13e42cd469b8bde030c06280af20fd066e0cd92368d2b0d2c7a4468d85b20bda339c219016e)) (q (ReplayFast.packedGroup 6 0x102a3aad36324960a5414b894e89d713dc27587548afb169c2be499b803e0e6c9aa4397872e1d524ccc33f07c526460998af4931f0f7c22146c58b061164177c6c505de008a4c3ce69175d25fe2c184591d0525f60fd92fc8ef31de4462497981fe39e2493c9271f810ef627b83bc92eb07e410091b692e33cec0728e32869734941a5496f9dda352c0708e76928707cc0ff82d0927f012419146958d2a343c68483451a151a5634a835d06a23d1234ac6951e9924ee6dd82ce924f3b84697491996422c541a28b18922b2454695834d1a4d24561aa8f6486970d2c7d4448b9f6a3d042458fc4869734b41a58fb0910b31441f4856514820dbc20747bf8ada3baa3d4c7a9082a293a32cc6590ae51eb67c5831509f649dc8ec80430f1e4cb403d46e38d461acc70b920109bd074663d81d0802b1eb400a86e3132246ec4c347b1a4f23d1c88a47ad802a1b8c4d391bd135e02a43fa915f0d9e1a8c4c889990f1b30a45dc80b705e630d47b546e3802a1b8c4004413886210e41f884128dc700543c689e90dc51e36371801501521e344d4915f0d9e1a8c4f5898c8f1b02a400a878d0f5a277c27f80031386264a3d6c0a9002a25fc3c6cc13148202dc17987b08ef73e2c60380bf01822eb2371c015100919ce14c90c0802b0054339885889cb048c7c3423f976207ba08fcf8b062a4cb40c1878e802b08fc08f80150f5a46ec2ae80a90ae61b6433186cd200a1b3c83a91fd118e221449740158f5a08fc05487bf0dc6157405485730d9a40148fe8015125d047e3d6811f237608fc054855d0ae61b3480291fd10b9047e27287ad047e02a43bd855d0ae61b6433186cd200a1b3c32486e30f1a3e1c08f89148dc715742b986cf20ea0fa42e783ff148202dc1798b4d0bf6331c49944e58f5a13fc001855d047e02a42b986d509ca1dec3718015125220e449740158aba02a42b986d90cc61b3c83a85fb025200546ff8ab88dc70fa42e783ff14820c145a686e2922b0ac46ff9362920f05cc89147bf81521dee3bd855d0ae61b3c83a83e907fe290405b82f30bf6331c49d477b924e0054556423f8f5a02a43bd87bf047d21062e78809969a290211fc55d047e15cc367907513c11dee3d6877b0f7f46ec410477b8f5a02a427f80030aba15cc36a823f0ef6286a3d6c7ad1336157405485730d9a40143679075182602dc2fd91fd12451eb63d68a0e882744e420947ad982602dc2ae80a91e9e23fa3c6d1fd13b51e2e2b784d68dc70a2c3718ed08f130a4c7c3811b26391e1e996884123811dee41c8a228dc708a40d880b52095178627d8ee7147d143e1f5926089cb1784272850f0f1a10544bc8991148225949af82f3135638e44d3450f89ca143c37187ac8a1f1394054850f143e051c98e82971581143e2f0841509ca1574054850f0ae61b64331877b138e29e23bdca4105e6157405485730db2198c4b2935f0f7e38e44e38ae68a1f13945058965148228f49af82f30a1d1b8e27286738aba02a41f483ff0ce61fd2287ce3914711396272850f0f12139428786e323761e1a371c4e50a1e02a43c583e918260ff4371877a8a1f13942f080a9082a20244af898b12e2262421883f11326455c287898e9013178420a84e5101246ec9af896e9013178420a84e501522904179880912ea4bd44be480994820bcc2e7896523c2331c4c2450fa2be1b3c359850f228a40241c6843922691ec666390cb0ab2239a371c0b705e6432a272c0a90aba139440486e30ae61b3480287b0901302a427289190dc72084272c4e50dc61e161f491bb0f464d7c1fe8b4d0f491b8e272855d015215cc36786a320ea0fa460983fd016e0bcc2fd878489cb15742f080a9082a139437185730d9e1b3483a9005182602dc2fd935f10111b8e27285e1082a15740548c1326be02dc2b986cf20ea1b8a272c55d015213942b986cd200a1b3c83a86a30bc210545208c1305e602dc70b85fb122a25144b290ff0a1e250a272c0a9047f15742b986cf20ea1a8c5208c1305e602dc70b85fb120d00562ae85730d9e41d42fd912300661b343218219047e1acc22484e5198e05d436480b9002924662ae85730db2198c48c81471bfe24ba48cc55d0ae61b3c83a8dac8f6324fc3d847859c2e1e123dbc7b70ae520268fe89188bc3178440485e10fea17844f7885893db13ec18392628bc317844f688010ffe470c40149ed815215dc36786a3100227ac4024885910a3e722f0c5e1015215742b886cf13da1d9a2f0c0a90bc215742b886cf20ea36b43f549f188a23a0a3dac30925a117863da85e10ff227be2ae80a913dd1ed6054855d0ae21b3c83a87b493df15c43dbc7b70d9d1ed63da87e493db41d43db8dad0ed527ae52082f31c2e26144ca85cf169927a6520935f23762d344c049e596c614823dfc7bf138e2baa4f0ca1b1156452c48049df91be2634983889293bb04a47ce42f188a20bc24e4c58517ed24361a189c88bbb025c2ee48b5899624323d7c28b0f5d115622a88b483c701bc0f149d787da489213ec133171d09ee13d827c93a3161c87349cd8aca29ba19bc55d066d272e1f8930893930da4835444b89f24cca17ac2f5089611a24e3c1471bfd22ee1cf88ba938b012419249c3a2be20e436a42e58a9e0b941fd9294937b0cfc25949bb841633ca4d9c20b22e9266e054897f1506) (ReplayFast.packedGroup 6 0x211a1d0c39d03550ad60da829e829b0cc40dd82ab022e053423f88430aaa491415a860f15110ad61f5838b097a0e8415a447f866206ec155811710861554922847f0c1f457c36690050daa17142ac884d0df61be462c9203244614144f2447f8aaa49148af86cd200a1b3c359828d152e1d54637847f151105362d5915f0daa1714198828d029a37ec4d0842907aa3d4c148860f05a11d0e80d919889731554922447f83422062198c33108fe12e43a1819b260e1f7a3a1c923097311fc19887e9033646e43e7447f822e21221d4c11715010cc608b847f07520cc21f1c4c110f10ea6260856f096a02a41c88a81067a0f8c4bf43a389821f5a198c331022e1d0a198c11707460cc425c43a38f4e12e42ac915f07460ea436786cd05e61a8c60989d3016e11a42958f6b0fd11e9e42e8a810f9e46e448d4617977224721d4c5591772100c05b83a8874737ec30b83a288ff045c2b78873022e11fc3a1c4b9151e1f548dc891e89731f7c43c93070ff111fe08b847f10f221f440587f9242e12e223fc843022e11fc198d15f0d9e41d4198874314861fa23a1c7650f8a36b43e3447fa2be1b346fd84291ea60a441d189d3109638e41798bb910890e8e0a685ab05120b444c781f119f209fc23f822912cd0cc68af86cf20ea26143d38dad124105fe2a9858507d62ee46c78742822f243c16e817f1086114408b92f7233a06742148c13016e273c508891d1eb6219a16ec84326be25d2123c3e905b905fe4bd817e83730fa418488fc833b238c6148bb905c622ea0bfc90f037205fc08b819d05e246720dcc1b90b56045c1ef844303e60af41638246833b39bc479913911c505fe53f8117121e05fc198819d0f510cc612983a282ff0cc408b897508a206e40f889bb02fe290459287428663243c0dc820714122a0c7048a84837325d422881b909fa0a340f78969066106e642388430372290215ac4bd186106e608b8975056a16ac421890f090e344c1d1806b0372163449d41b9822e11440dc89bb0e850e8e0a688da856b045c4878975090e210c15a81b91482045c22889bb0b161d0a15ac25308a21204184831b251e0e8c15a82c311e90e8e2d585530b3627041d18afe91eb16ac168858d11e926ee1128d50837307ec0fc81b902da15aa4bac117029e210a48acc1307d210bc47e42cd829a094c166490f832a210c08b858308a60c6c18488f48f2b23ec47b8f7711d1045e08b88428eab16ac2b7926f0a0a0534130929a8c1f081c2924117822e211a265c56925c905fe035908900ce03042014117a6be045c0bf847587be26820bfd35f02fd0ea62b986cf20ea284a0bfc17f106210543b4417fa6be045c2a983a902fe0a3427e8d3b13820e8c2a285430f2a0cc40348969163a2e1c0f7417f941215bc1308fc1022e154c0bf869308ea29020bfc3a9141215dc3678649099622f44e78a8b034605fa265c90f022d12f621788ba875328242bb86cf0c921b342a9811709ea1a4c0ca8309075202341ce87ff109e09bc40743a98aa613d434985ab0342254c0bfc8671302428c4e7411788ca15bc00a8453032a414427a84cb0376045c18a825d12ea128c25e87cd07520aa43aa8f111e62348c0ac802b02fe183c2ed86b11b4a4c9c7cf836702f912f6001855317b616b44e443a9802a132c08b819509ea000c22990c7062a28242a987cd097a28140d083a90d8a085c2bb86cf122a192413689d487530054828856f0752065248ac01508a6065427a84cb0f9a045c18a87548f9b0a2c0da84bc8c4f45f43134117899606ec00a9051032a114c2a984650ade27d415489bb13be09744ba811706de0de41be87551229045e12e89f5055247ac3e690530eaa08b426b85830ad21b142a7804507e2045c6fc8da502423a5a4efc4cb000600540ca84f520a2114c2b790c506124cc40d98023061e28624ddc015032a132c4fa905108a6160c2a9856f1376277c1f88a0b23d6414c11691de9417132c001856f002a26ec0ca84f520a2114c2c18553218a0c2499881b31416008a4efc015032a132c4fa845309ea000c25e81a1141215dc367864913bd28662a9858308a6282e60990bf248d27d622580450b3926ee0dd9051032a11941a1837906fa09744ba8f151e763ef40be8d2c8997005427a84531376283c42189bb002a065418489f520a2132c49e8846937727d44dd8d4d10a127462b489d093772824427915f0db2260450889bb117927d600a84f508a628244fa8a0b13ea210a505ca0f23c215cc36c8663141622fa509c9810bf624724efc9df1301283e1cc8bae94172aac50b8655131127d600a9051032a15bc4fa49159a463cc47cf8f11122a05f24e0c5ab1381274e54489d3150209bc4c24a09896a41440544a07828235ba3c0c5830f0128160d984bc9407124c77b4a01973227f6889864c807f00fc81892b493f70c1c2f042eba07a0baa0ecc04303b127de05b87ac87970f2c0ca47ad984a1eb24fac30f09ad27ce71780e51a0527be25a8ad7015127ae18c848087430e8496b93548c3f187c20649e9889601042ce49e1a12e47624efc9cf1ff628424e3c445176926ae1be83fc89d7111427545038a06421482e46e38a420f5437149a5897626924d4cf871ff606840838a128f87465c47147c18f8214243e149a7934e141455d49a7957e2b02205c4d10012))) (q (q (ReplayFast.packedGroup 6 0x41d46d682190aba136c14c90a3229a479411e864d02122f14311429f936e30a44dc416d852609bc0678015084a1afc367915f227626b40018eb5132605cc4bf8c13053e05b4056822c884b10942708951133a18bc8af44e1819e0054279839909c2457c4e584ea89c341d421284e10c5e445405b84eb9852264a270c6a3019e0054279895b129e0fac36989c70d351096067896d1292457c65186cf0db202dc83a86490cc6257c61484ea8527033c00a84f3203615cc36786cd0db219248028663084a138430b829311e1185e1cc89a911f648fc3bf879489c3005448588e90f22240c30b810714191096067901b0ae61b34802801509e6236447388d7052a3b5480484290a02129c470426f819e005427984e10ae61b3c36686d920ea1924802866304de4c1c4548425059219543d3c12905611956459889d115e116430b44259136223c3d8888c84df033c27085730db2198c36786490d9a005427987a704de240c32a82939f0e0a4c212426f8c9209bc4d486559106195447d426f921623a413789008f4f236447388d7136622023a1d1930c991b262ce87a900f2476a275c961133a1ec44a844e18ab21574270901a897b4c1c49c40cf8982033c25e84eb0aba268a275c4bd0f4e033c27587430892331c17985730d9e41d429686c90432268a25ec4f30f4e155427580cf0b561ebc27f828d1716270449c89e7092a12f23d7c7af0e871e9c3a184eb819e1e9c27587f5135e46f43db44eb819e13ac3d384b910e11e9e067885c89d713ac3d380cf260e23423d3c4eb019e2502275c7a709d6033c983889b0aba3d3c05b87d59852233a275c4f30f4e155406787f509ee1a4c279901b0ae61b3c49c86a307321b4c17984eb08d11ebe06784e1242e448a3d3c0cf0f4e4c1c46347a7819e24ba270d3071135033e8af80cf09c20a3436a84f309fe20e2067c0cf10da033c270828d09e616ac815895d10b11386067915f0daa171436786b30d460aac3d3826709c211246bf85052406487c29080a125b1138627080cf0fb5138606784e08f4f457c36690050d9e156427087a70892331c17987af122e224c95088808f5f457c36786a31afe112436a85c50d66220c2829203243e05d490e85208f4f229c466889904de230a270d15f0d9e1a8c8dc87f5089235fc2ac850509c11e4e05090268eff14040024123873206ac3d785490f25033e067885f09e60e6409185150009048e27980cf09ee283c2a48bc90852048a308d15f0d9a401432993071d4a225a091d15f0d9a4014752886a819f13cc2c184f7019e34ec29a85ab051a402c34d84b910a1033e8af86cf09e641d40918459019e1e3430b86110bf64c1c05b877e8c2323bc30888f08f1b13cc37c93071126184444a46f991c2237c308c3eb0d35033e2d584f70b060a2434980cf0a6e184434dc5bd179214049274617a2be1b3c3248da7214614040d08c968247457c36784f30b56192483a86170d361be42fd9307016e048c8a6877f914630a445246f9a2be1b343bf86f9126a09bc47b46f9a2be1b3480286d50b8a1be23bfc92b25a623ba34dd15f0d9a40142798653260e225c449881d1119194e47088df11ca3a941f593108c2f16ac27b858305121a4c0678535141e184634d892489e7130427988dd0aba043c0b98ccb05e6185c48d44f3821e10260b98eb4821f045c0878a8f021e045c54487bf022e043c5448a81124215bc3088a411b4610e421884f305c60c842048a948c2302dc6098a80845308a4308462f8d9e1b6483a86490cc61ec2279c10f022e0b244c244e584461ea222fc2c9133d112e2f79170833b15541f58d8f0ca5043e427884309ca066c0a6844b033a088c317845f260e1f3c08788450446161c2aa819b07d630a488f8bb925e602dc17981d11c72432c54d410f9d6a05ec8af86cf20ea02e436c86630dae171c36a85c50d66180c351810f15161e9c3d1850509e6137c29084151ce513ce75a817502f64c1c0a380bb09e603c415980f3052202647458107025e01b435885db226e16d417a805a88bf066c2ac891d08be1fd2317c5591422285422fccc705e62ee20ced15f0db2198c367864920ea1f543c687b1033a273a225c4e503361564421845f089618bc3f4445f89ca066c421915f0db2198c367864920ea05343ea87df0efe203c476891d052a0fac22f9009107e140431a477f829a13940cd88430faa457c36c86630d9e192483a877f101f1ec440747dfa2be1b6433186cf0c9241d43ef88870f6222823efd15f0db2198c8dc820b22ea23b23eaca1111fe26d48c28ca28f532d3c8398f808eff23b43bf814703a91e9e5458495198d12f62b98cc7089212f23c6c19d12391d5622c925c89cb13043ff855d029a207c00a85730d9e19243f493071e9e1f3c421844b09ca203a37dc19b13491be68e490771d4918be8af86cf0d461e34317469ba60e22fa317d15f0d9e22f4521891c8c23118459e445f87d6266a22ec01f10590fb622e89ba872f117c1cb430387da48a2176c2ed060517962c285831a72179213dc6111cdd09e613c827a8c1f010434d43a9878618ba087c3eb021d0cc610c821b0ff505360a684c1022e2a3c0a684c10662053405484b9075112f636786cd05e64a820a6c14d109d11fe05b84028897112c4fa89e9002e006c61883a10a96044c5e5414d829a) (ReplayFast.packedGroup 6 0x2c2428e82031661020e2a190c70b1a16142c184fd021607b40418b3f019a128c7a1410b8b1a16142a1853b0b0613f423b810b03d616041df81f71a7243d45988b1903e64b7458281f5160612cc588848d04d627e2085c4770b0a06ec098813b216643d480c8189162a2c1458e8b29040607fc16d838f02162c0c34084dd0e8504ee098916b09fa11dc2a190c70b1a06ec1db827d0cfa04ec8188e15059e1b8a09dc5850b0634e4882838d25ba2c145848b2116fa437c5818b31078605741018b1104d604ec686427da2d60afc01e827c857f14042c2858308ee13f41db8d3922d6150c29d85450966153c13ecb59161104c68b5858d0a8e14ec2c184fd037604c413e82d1057e1be45d8803d04a2374426786e3002a133215fc58d22d613f40dd813104fa0b442c2858308ee0edc69c838d057e19f488286130dc7151c29d85830b0e2ec41288dd1099e005428b89b1190d184e96e8b0516222c843098b7d160609ac1e18dca8cfb080401e8b30857f45ac2c2858308ee0edc69c90a5174e0afc371803d16b10afe2808b09188a31345e38c410cfa30f401e805305b20d142f48bfb0cf24a9a13ec5850b0611dc1db8d3922d642945d38203021607fc3ef8c45189a2f1c13e8c4117f6123404f82be8fbf1b8c08546f993222bea371c5850b0611dc1db8d390a8614ec2a2850109662d642a7cbb11356269a098d16b216643d40c492dd160a2c2457d8b1d040604c404e8b3103fe13741e686f91605109693888f885030c0c1458e8b084a0a022a0ca9d15ba2b4c4208abc895707dc47c43f989a621cc7e2431f8aa612042c5854e85af26c406789548543156c2a0913a847300649734221953a3a9454f421b830e46b45f841df8512088c37182a116f1067e10d82210fc1014600d8067034a067c00d80670b06007c01081df00a2145c6ce8203092e062458c8ce3047101460cf801b00ce007c01080511e862e1c16b40518036019c0ef8b03166201440cf858716120c7c0c48b1d055207ec15c83cd160a4bf457d912702ba1374848899103762e9218fc01b003e00841c682d799c62df411ccb15068e2c920efc19f0036019c2c28583003e00840fc81f303fe2c145848b1103120804894838d1a72338c8418b3116fa246458a8af700a60f441f3813b1e962bca0cfc01b00ce16342c285890b0e0b5c00f8021095608e40fc819f040207cc0ff849d160a12145988b09063e2c4458c80710a3a44a40ef908316420fe44a18af720322e2211cc587003e2c0c3ef820303fa2c44582908315ee09ac4a5823915e91f7e2a1853b0b062cc44de8a728957150c29d8583165a1f7c6ce8b31095629ca3efc1f31612080428d8b308fab15bc4fd811685df266417747cd8ac641c23dec4fd08a606d40ca87cd01ae27d23dbca4106124a2a3dac19b23711ec605492028eab1d5441347af8cc6190432787b08db7060c9a9454b8a7a152c3de42f9868a176c335910905b20ed417c84851aad1a1e07180e519ed16762ce8ea4880f0a2c2298489036a431c1cb820323c510161548188833316ac5b940e9880e101481e40e781ce1a1c5e040e787821b6a06ec0e72712066406e80e919c906669c4819919b91e567b892548dc314243704791822646a23c6c315147d0b767c582dc8f133cd41e78f3c8eff066c80446f980a21be23b2c4d310e62cb23aac20b0fad1cc67638ee91de21474765445788ae0fbc1fe46f982ba2e92371c1f903fe09fa36ec3fd06123b4215ec28d057a23e22a4c4fd03060c6c88e445789fa115c0c0848087df152486283ee87732ec41dc40cb8b0a032a30bc56d0c2d15f63da87308ae3159c2be45038ae21b542e285028da72ee40bf81b88d371dec08b46438c86053a346c4530b79195643984d31e1d194e10a839109b23c3a326cac918762a42321c3e91b1e0812317c7f502f21f6a279c4f30ec9185e113824c8b3310bc4eb42d58b22166416a461194f612822ced11b094115360b7933089e705e43b344eba6561a32270c5830ea912f62c186dc884b153497943958a0a1b8a14fd00d192e06dc011429389b2330a0b6c02121b905260c3814c82130e5421890fd1279033e26080cf002a13cc084816d02924c1c1499123059205cc05b826f0faa231a149c4f3019e0054084816d029215740678573260e1b64331801509e6448c1648173016e09bc0948dff115a30a4455426f851606d47c0859d072e01e40fa91e2829315740a4890b04de222c091893884df15cc36a85c50d9e1a8c27b91f7097a3ff4280839907aa16f44e383b6829315742b986d90cc61b3480284f704de06d40a49235052e081c51d93031f0109be2ae85730db2198c366900502922ea491a90ff0852082c28084a711110526480890307320fac5d1869b085211640a4416d8212033c00a84f302da4c1c137889b02462672137c4f3019e04240b6930704de00548af86cf0db241d43318293053e3ad4094817310360aca14fc233046a085c0b987a88527033c00a84f3112622543c6839907d6108c22c84290c2109be00a888f024625820b6c0cf002a13cc80d88e70ae61b3480286f908b2194a084c0cf002a09bc0dd829302da15741648573016e1b3c36c86490cc604243c4823d13b630a44f3423d825237fa084c55d0ae61b3c3668643059202dc14f8109144630a451741098c92)) (q (ReplayFast.packedGroup 6 0x3cfa053c08109de010c79b8073000e37ac06f809724ae38ca040cf3904063d040fa826c80fb001c1a189788087001c6f580b11d0e04b46c88bfd17fe01f41d780430102046c75c81011fc9020603e812d1b220eb479983ab1e723cec0038deb0102045479a408180fa04b46c8804300f20eb41d583af01623a1c0408ac7000e37ac08d8eb91dea3ccc2018f3f0906141c2338ab70152415c551408180fa04b46c883ab1e7245ac5aa82bf1e59010e003812d1b2201f41d684031e6637ac0588e87014e0eac79c807b000e37ac79d803506b2037c01c80431a0e3bd499085cd0c1a17b417f92331fe501f60968d910102001c6f581cf1e6600d40588e87014e01bc0968d911e76037c0dd807d003600e4021839f1a0e3bd426d804d06c206bc794815b034e188c89b85b52642016416c8f3903b23cd203ec12d00fa36420e7c12d269636420d6c43707c1045616792b8816304b46c881cf1e7a10847e38115003a005c00f80b100fa01ec63a8b4f075e06b4145820303ea2edc41d41cf839e3ce40038deb078a037c5038e32839f04b46c88bfd17fe0eac1838f3d170a01f40408d07039e006c04c8097073e3cb475c84f9058a07748128152860f108495b40b385d2411c0598fc7214e044a059c2e9208e1ad400e8017016602c420686c527310a1e8168f3c84cf36dc82192c0825b001c0968dea83b3001c1d5936f1a8a30a41f3836d06e60dd47998f3f15ae341c04c8f2d03b23bd42338854839f3cec0038deb1a0e00a406f80570b9643446db8e3281cf3cfc28c851f063e3d02057c06d000e37ac06f80a50282323204ac007024e37aa018cfad1c65001e7198007006202ac0734031815e02b400f80951e6a00c47998f3b17fa2ffc1a1835f0a9d001e0188f331e76001c1a18361050d001e00380e79d0e3cec06f8bcd0bf21a5c20b4007809e039c79e8141000e093c01880b51772031407a8d0704ce032406f8041008e364477a806d004e023c2e58b4517be0f4c63f81cf1e81001e0738f3b012a3cd40188f33000e037c75c843d060e341c08e84550ba10c1e01d886281cf013c04a8f3500623ccc7e385111e6e0ff403980c501ce3ae408181330076019c1ba8f390782027c8c340e780623ccc003843701ea3ce40738d06823b00b42df4095812a00c452040959c66047404a8d91212e13fc19480311e66001c06f8bfd17fe10442188003016a10d4743848d1e7102561948007012a3ce42088431086e02d41db8eb8823b047479b80311e663cec0e9c347093d04762f78d91012a3ce419480071c66074c3c484371d7204749858e8683a73cec0188f33068e037c1968675208219a45e6841d1d0e043c0558ae2812b3cec0188feb1e6500c604a8f3900623cd479d908f1a0e0d5404a8f39211e341c9938d9101be009c2e8866907023cea04ac0311e6a3cec1a683c3000e037c20b868f0d2219bc34492bd1e6e10442188e6d1b2202541ec40319e76001c06f81d31a0e0dc48228e3307f63ce421e8307082e1a3c218803087f7074c68383710b024dd400385b91b22411475c84b3108202d41dbc11d1d0d074e2c0800703a63ce41b690af26ea0fec25991c1076d074e2dc81d31b210c7e0fb8f2c83a7037c79d8367004e1754345808f07b20f1c7a081d3063e3cb22dccf3b01be4c9c79c86051a0e026c1b385b90c2518160248b9a8b03037c05180ab1c663a1c09c85811b2217bc9938f390c0a44cc2fc868b0c2642246834613a64e3ce42f78f3b01360d9c18c460581be0d0c1b88d0701360c642dcc689226e017a2c0ce3301563a1c17080df0b020d0c1b885b91a0d160671980ab1d0e04e405780ad01463cec06f8bfd17fe44cc82085d1023a3ae48228d07004e0dac2a7d03f1e7d151e1b08f3a89df423c68344eb86aa3cea18cc3ad06320f62259c36d07bd128e68380df00b912362778dd8876f13641c88f3e800f001c4294287850e341a071cdf30f41001e05b80df01c63ce479d80071c660c1c1db8d0701361e740818913028a105c347866921a217445e6802725d618140974031a1a200c21dbc007050d0c1e1ac83671e66341c024806680632f3405a8e86800f038c18383b71e6a173c1a18f3b1e72037c2f78d9100623ccc1be8d07000e115633484168063376401884ea876f0dbc520430786863cec07180df0b9e17bc6c88307070219a42e880271a0e0dc4520438181be105a183c6c707d23cfc1c0830f0bc621ca071cc7307c1037e18380e31d72037c5128dea874b031406180af07f9037e79d80df1c650b3e1678666863f0f1c0fb8f4081c7038c79d431987823cda183c9711a0d038e0718e32859f19bc6ec42bf8a3e3cfa13ed109274509b628e8f2c84d70d841b583551e663cfc0058f3483a736240df81cf83fa3ca20e5c1331c65068e5c08b7f0b3504ee0d1850504da186432785270dd63162098d13f0d96114c06b81b706320fda085c173141103363f580bb0ed5020e2a190c709fa020c22a930108f60c34066916b07662ec45848b210a3e2cb2066c0670b0a160c1d288b6810716142c184fd0376020c0fc80cd039611dc0e981fb03fa16041df838d1a720f5487a8b7d220a2c5496e8b0915e62cc41e88031193242f2066c0830b1a151c2a1853b0a8a13f418f8307094603340f7903b1e8503362c18585019a0ecc0e781891642) (q (ReplayFast.packedGroup 6 0x13c02b80d900fa097411b80651d6645fc07d8de11c5233ec05280290686485482085d100b2021c0448ce9031a0dcc7844065804e00d402787550f960acc32e865f0da2457c2b9852900ca01fe42a8c29159d019683a806480fb1d540c382151e0a1f2c159865d0cbe41d4368915f0ae614a403e8065816e019203ec187021e314c55c4057830e099478287cb0ee20acc32e865f20ea1b448af85730a52015c68b80eb00cb08cc4a2405786860df49d8837700c9013e02184d900721d5410a804f04ca1dc407688551a2e0df4520404f8086136426980390eaa00d40138187042a015c03e807f19f602047148343009e16fa040c02d1e0e0de41b78f0b1e121774714407f80fe1f5c0bb87f080ff051407e8081013e024404b8d1d19aa079402083db00fd02061a18485010202546738d2109323af468285f702b242c40cb4095890a16fc09b85cb21a2025424c8ebd1c99025675e8e3081030d0c06c84850102339c09980d5067a3462040c0d9068612142df81370b96434404080a7012a127474c8e30814f0f4475e85e71c8102562df85cb21a20252040d0d106860dbc04080959d32390a040c66f090a4e8a03ec145046e097408280b705921fc202bc04309b20d0c26984850eaa061c10a837d06fe0ddc02b80659e0a3dcc7bc8f75006e092a02bc04309b20df407c840310a9010e3aa8035042a3dec132825d00863dec0c38f0f0fae1fc40bb80571a3e03e40948df680af08dc06c809700ae392c027c5cb21a23a62021c215006a1d547bd825d046e099406c81871e1e1f2c1598ecb0cc245fc07d85c51bee392c68f8033014a034c82085d10fae015c04d8ffc80731d54013803500721f2c10a804309b23e5a021c3430aee1b6433182b31f9604d436a85c50d9e18ac7db8523078e010c6168705013e409a021c09f0e361c7481340398eaa061c10a8f0c806b009c1c884c1030e043c018c85518762182013c2150d32061c8d686550ca63c14132825d17c6216c0ce8864801b4b1c245400783ee4d32002c00500ca001c799836d1e720dbc0734007800a0d0c0038deb006a341c014800d0b9a128a006c0071bd600d468380431e6e0b6c002802906863a9a002c0351a0e00147998547000a00d400380df080604043cd4005804e3ce401a8d071e760d9c002800701be04043cc4005806a341c0138f3900860194006800b1e820b8400380df1e760d9c28e8f2d068204040f8800501c5009e7198065009e36440218f37001a002c7a083cd004e01f479e4027806a341c04780ae801b00d468380651e7e039c79c901f1c66013c6c88031000e37ac05280351a0e003475c804301be009c2e590d122664c8c0a08f311e7a080c01c8081000a20f2027c3b307bd00d6032939f1e76013c79c806500863cdc0038deb01be3ccc01a82db06b20bdc333866d0cca19a47d284db012a0ddc79f80a9083502567998043009e3ce479d8359012a0ee45224095800e100a027d08f1c663cec799806506ea278c77a80071bd6029402780431e6e0b6c01a800d1d7201cc05385b30be20252053c0431e6e0b6c0038deb006a02c417e80a5001a3ae406f8175017a029c2f540b1800e37ac0068eb90cce029e86880959b6e0a1a032cf3500863cdc03285f1245e398a032c0431e6e3cd47198095257a0d0c16f83c900ca001c6f580a500a601cc06f93231e62278c77a803301020e4c33f85b502b607ec79440818406010c0404095800e37ac0218f3705be0f2406f86710cea48bc820839326463cc4101808183f637ca032ce331e6a010c79b80071bd6037c68380290102019495e40819a0e13ac79a407d801a40b475c40658cea19e482085d50b923e9a01cc43707b900c61b58f3a801b05140218f37000e37ac79d800d07920f041e68f351e723d0401c80651a0e00a42df85cb21a200c2032c0431e6e00341e48f3507823ce41ba80071bd6051407f8e79022900e679d8007068609ac68380391e660d7c79f90150036019201cc0ff16a5003603e8f411e7600341358d0701620202006c00d1e6204d479d80431e6e01cc0038deb025a00e405380948073051400380df013e024404e8f391b223cb401c903912ae3cfc8b580ff211e1ddc77a84831cf23ccc1f0846718a61eaa04ac07d1e820034798813500863cdc03980df0cf6181c0fb81911e5901f603e8081812a3642032c0ff00c901f60408f331e76051408d81a700fa341a0d3c36706aa3ce479a83b30965046e0068f31026a3cec0218f3700e6001c6f5811b025b341c0268029012e42742df411b81023ccc0068f31028a001c08d8f3500a604b49938f38825b010c79b8073013e17a4345831912d1046e1b8897881030204053c04f1c6502060218f3700e63cec0068f31026a020468380071bd6029c0588115824e3642058c3431761029e0218f3700e63cec0068f31026a0204683800705e6029c04f8091013a3ce46c88f2d007240e44ab8f3f0162199c33783491e6a0dd44f18ef50906100c9b240b180863cdc16d80071bd600d417b40a780863cdc039813505b6001c6f58035221a19ac17b4081809a0d8404b909d0239003679d81fb1e52029c799800d1a0e01341b08097023a44dc0e593c2801b00341018f40801b029c04081fb03ea010c79b8f2909ba3ccc79680b121ea3bd463b86290bae0032058cf2d0a36) (ReplayFast.packedGroup 6 0x5c2f2925103ae0adc2a540ad82aa02b410181f50e6102b62aa815515f649442b6822704a2152c1008730813f027c1fa8227002e15b4134845d263202b42f280de815b027c22e856d002e007430f8269263206c402180c5044e02b40fd907d13fe11e418a86d313e2000c15e90cd08661624993844283630fd4113801f0ada49a406fc0a525c502b6021809f0ada09a422e8017263203141fa80ad1cf2082483e80df04c902b604f8043018a02b400b801f07ea15b4134931908ba13841139139064227c42d888b6815b005c00e83150315027e021801f002e00742b68069015a24fc134809f0b1616342f29269207607ec41d8afe813f005c03485550ada09a448a820907ea089c9c8825104b215b4113855504d20fd448a849b002e01a407f809f072206c411c4259857245fc0d881548473069c2618868813f25bc343809e84130fd41138617034a4e42056c9050aa6010c00b8069044e007c2b680c5062a09a4178913905ca02b498085e515fd010e00e801f1da202ac02141dd8ad212b2076c2f9041103760b0865681970ae4934409f99da03b471240459a7a09642d482550aca15ec0ee82bf0472304c0668045099213ec42b88010bf618e48028b3510ba19cc40840459a7a096415f82550b5215942bd82391826033425a804510ae200442a85fb0c7e1a7c04f8aef0fa1027e60980ca808b34f42d48b93034e011412c82bf0aca15ec11c8c13019a027c065c0cb10a1027e42a80ff030e1f440bc832927620c8a022c0451a7a09642d485650af60afc11c8c13013e0dbc26a409f86be010a022c2bf04aa34f412c85a90aca15ec11c8c13172612b48bd80ff019a3f9c25a832301ba45ec17982c70586011404f85fb0c7e1a7c42a8ec10fa108e62b28551085e031411c834907d2173c1fe831723760c1c36182c5092602b2162c35906910afe2d485650af634f412c8345099e210c2b285511482304c15f82c4868b211c1a2888510850d164e6884283bb1fac0ee823b910a08ea0eec3451a7a16a42b2857b04b215441c0842f06920d6426486bb03b90e0660987ea868b16a42b2857b1a7a09641a285a90aca15ec1bb840f07e21fb21a2c3070fd50c8e66f83451bd1077624980c51b4602b61f480c3015a491c0ee85e512fa49a2022c31d064601142fe437da48e476c116435f9aa610421acc42f06810d2675580c4868b03940758dc4865b41f465743299bc637a41ac8de680a3014493440598f0e0c0c3d6831509f603045dc8058864f445440a431f8b32278218cc4c10df50c1e7f38e1b08050c1622984248443150454c8ee50d42401411042cf862a1eb420c8047059d0bfe29482fd833615ca177c55d05d3416c3689147021615ca169c17301cd0b3e1d2840285330a648f442c5809210bc061919108e2491a15fc5450b0a0ff41ff8e69251e17bc45b40df8ac6037a07fc775059e1dcc3b582bf0ee21db416283eb01fe2ee40d3842705e6130c19342cf8ed21dac3b683eb01fe302a162c76d18761da215fc7850ed50a1e0b980b71f16045a136c419022d09ae26d87b084970c3c22b4243898214820fbc53d1ab907c62aa8d3a823b0d8408e41dd85d240ec36f41d98a2e102a0dcc30f0371073e27c8a048397090c8fd41c586861de20d8c56725920fa47018a410f76103a058c58708a2154c27e921101620bbc4e841af8b12190a0d3c831034e20da0c8c55d17ea0a5c0b98190834f20cc420883481071624041419d8056182c7be4197a2a64a8c0b9844501cd064650485c28277457c36a85c50a12402487c8101027647220c6c19b22bd05de83e811282b729845258a511082296a09dc143078a1e4a09bc4470a121b9437386e90d461ab42e284a1091e0d14290412d8ae61b3c36a862b0b8a04ae0e282d323ed04a66b58c2082370a6409d411580ca1ef2082c1b707d9040628484bb239503fe4b98c2881fb099486c40e7980e045a071c30f13dd037e2aa84c90f9a11442bd90550b1216a418d830924ba096a06ac3ef2381034e1878c1b008e0e9205ec04725d102c6936847c815f088c12840a7a2be1b3c83a8235123902962a9912e813f1f843e38179100d025e2d18878812b166c29c827e812324b45f7400d800a00342a04089851607bc45880790362008a043c45909d902062b783cb022d01f6095811680cb114c0d58181030608ac1cd802280c315545208da307d2173c18284e1029d016603d91d880af156c32c8490809f026463b802b177d010e428927b10a500e614a877e806b0a5c74f4027842a061c01380350072013c02b930700b23c141328215030e013c02b8027006a00e498380590ca6195402180611995010e98380590086113480780618ab21fe2021c0d91e0a097411b8f0f17c62f84030852708d61a8c35f90f100861492030c0d91e0a097411b8f0f17c62f846608cbb008714040218cfb06ee01848d186b680b3082c3f24057804e00d401c804f1d6a1f12027c0270f96013c1058039006a015c36786a30f9e033c3e8830300b20bcc18b8e391c2e3f743ec897f0c5d01663e5804f041629043e84057a2be168a027c027006a00e402787cb0b46457c36c85f5028a0f540f2843d086222e2027ccbb0ab2168a021c485078e026c2f393211e12172c24e90d3032e3bca01cc027006a061c10a87550072010c26984d9090a))))) (q (q (q (ReplayFast.packedGroup 6 0x1940b991cd0c35081632490a120ea06ac396914702e6039c39d41f7836a101c182415b82621b3c0eb864902b607da0f0c1310d9e075c229870a82b7056c66981e083ef01bc03887f50e421cac24482750e450786367864921421d64244881483af0a340d580cf0d6601cc03884e30ec2075c2d5875c83af056c6d941318d9e04c4359807100e6138c38641318356033c36790750c5601b403881310e6e1d7c38f87f50bf6072405b8173022e3e2c3a64131a05606ac06781310e3a1c4422981d701ce1c5a0ebc6cf20ea05cc8a3870e82631bc40d580cf0d9e1924315806d00e242840e4817303ae078427b83990e0e1bd42a9868d011a1a4c09882790d050786315807100da07240b981d9821e06aa0ebc1ab0ea21cf4229811701ce0a240cc8852839f073c37b41d1818a155497241cf8de21b3c0ef81b18c92428437a41ad8e1a06ac0398071161a06320d5c70103563c6438141ab8ea61d6c3a788410e8d0626038862b038d059e0368071038e1d020b2cf870e41056e8528ba681eb15bc07a41559ff6445c94f40e98ade009a065c0cf03364c1c3f740b596f62db428e8b82801b0c9c3f74009809246440b383992611001e0068a41000e13f48dd83090012114c49e89868013001c02191bb001a202400a8a8c800f03d442084ff148200340038d61074e227c07a83031082368c6098a410086000c1f485550b0600242b4845912fe032c1be4009948203d400383a7001a0c0c4208da31826010c00186b509a2002405a8557050612fc1b280e902aa22444f181ce82ab098c16b8fa2800f03d427f8c13001a001c5d782cb01d314f430082c4800f010c00680f51082304c0ad80b50006368c1818557050212fc52083b302aa257427f801513620764003845b04c6386c7d08d2306ce3e7a003c569182600342aa924701d2413c003415b8086055407a84ff000615541dd84350f2d05562c3840481eb010c12e8c13001a010c5209191029e465417380f502aa10e45464155802a033c0d5815b055225547cd8fa1069a0f7c7cf40f58086000c2aa80f51521053e170919081d3010c00183e90aaa15a4741822d02ca23aa065d03d08c2073a061c00312ba00346d989cc801b25942e78043019603a406180cf001a12e4548400d8196010c06180cf14820c3c00684cd0a2e09841fc40c381d2030c25c896a8187030c60940fda31e07ba061ca4101960c3c2e783110602003406180ab0a1e03f456640e9829e03a4065815482d710e4218913908210556609800d14820c4406180ab24f6010c06785cf1519053e0748c13001a290418880c3015649ec18785cf151103f635d810e81d3032c02180030aaa03a407ac0150b5a12f2074c64d01972904006804307d201142b2840f06de096c2bf400d94820c04824800d09f2173c00181b3095618d2006c00d06020fa46aa800301d24d4460985cf0196043c18782f300060fa42f180f5081e1034225836f085216443578873044103d62e7838b021e159454640e986024122065c00d06020c3c1f48d550006032c84c91e28197032c18783e91aaa15545a485650b9e0e2c021830f151a033c54440df8046476c982400d8b9e037c1f485e3182602fc0068301061e032c1f485550b4a35aa006cc1301fa1b1c074830f07d235542e78043000607fc0c58163029e03d45c2820303ea07ac16a80150019053e07480fd0b9e0e2420881ad020503f607483e918264044180830f019615541f482eb0aca03a42e7804301f20e2412e82bb108a254c1f040e981fa0c3c2e783e91aaa356489c83010196010c0018555029e00740748d6d1746155c4d08a86829f0fa44b340fd8b9e037e0fa89692119032e02185870b06173c2c28a41237e062415480450a760fa484385e31d560dc43b2404387d20ff41f480432306029407e8c12814b010c05280cb07d239bc97b80df029e0cfc0aa85890b0a1794934843307fa433c41583b303c10556737833f0ada0fa42aa903d20fa320412340df9cde010c05280cb013e15b41f485550b9e178c19d82eb0bca49a40d883fe808702940b583e9148207442f18873013e05ac0aa8043021e39bc52082e107d207442f18c130aaa15b406580a506e20db41b78003165a09ec70180f701be16442218a9083a3010c0aa80a517d60812021c3e90b9e13fc52083ff062e000c065856d07d2103c170834100861794845926880870fa42aa804303a1073602480fc814b02940418585013e0fa460983fd237e062494285e5036317bc86740a59482032c1f480a5037105ae065856d07d215540aa887b04ae09342c4816b04090556609815187d24bcc52080fd8086030a06fc46305d600642a6409f813e032e11282271b460fa40118a4105c24a12056c39d09e1027e609809f0ada0fa42aa92f10f01027e520804387ea089c2b68043013e09a42f1837106de02b462880cb018a0c2c9af85ef20fa05341528251040207348d688731e4e3c944f987c08197027c2b6826906de02b46288043044e15b407e9370815b027c00b801d008602b435280c4815b02b404f8043018a0c2c3b7810f008a2a42056c09f0ada09a41b7837106da0fd42f1840d008602ac0628555061e02b400f80cb24a215b413480df02a1032e0d280cb15f50546113905903ee0554128820102a21cc20aac5431212139c34140df803e) (ReplayFast.packedGroup 6 0x324a06ad32d01a906c68918287059106b60f080ce835706dc13f41958126070c108412189f635343bd82dd062a0c7a046c4fd08a608ac0da808d04be30da080c9fd1a51015e28484b7088e08dc06b805721f204048a7877f0daa3df435385c52282123c8e483c3014204820c6c47b05f611f20c4c9eb022d05fe2828aa68107020c669414b8ab2082c09692030fe904ee2d8928f0901035e0cd82fd0ab6457c09d80431482035c46a8947260e06e457240d7827629041798c13016e010c0cd82fd0a52149c8af814b01ae234c23486a90c82010c119888a81af052c06b819b22be1efc49c9307159d052e09d819b22be05fc43340d78276010c0cd915f01ae46ec549413b8336457c42987bf1555035e56d80cb11a1011e0cd8173027618b4360812b037642444ff817302761b040cd8047031246dc28085230a42081c10683d5236e140422984f502e604ec373819b046e1efc056885110ce052c18a872f129a3b742428dd1092e12644f18143078a069c06b8694831306ec8c4918b009606245dc8e071085062642891bb1089011e42981892312011c02584028313023442f8399108d052e22984f5015a46dc0b9856f0406052c8bc818910be114c16688510e5e034c26b4189833620bc6cf880c8277416c36882ff0461007600e813a82ef00743c14167803a3fa20b2c01d23a9056e00e909e826300747e94121803a33ba089c01d0b6503d600e85b481af00742e040b38a3e319a055c3ef0dba0ffa04fc4311bf501ee84783df13c61782039cb91008a096a038c5730d9e41d4038823513ee01ba038c5730d9e41d48a989d480df02a42b986cf20ea454c4e7406d959641ec562403ba40e1f4a00bc00303ed004e00981c103863072009cbdd037e2f82008c067211200ec7d58dfd00223f0c0098fb31f82099c72a401380223f0c033803b21122ec47d58dfd1f8236ac6358e551b6e17c491781211d3a02cc7dd82db071d0046033803b2112006c00b806b176237f47d58dab0026048474e8fc10222044c7e38c311f7600440e98fb280230d0421c81530022457415191d31315019622c80d6803b06ac00e86cf03ae1c3403286f3003a01c4036806f0dca059c87f850109121bb2038c06d03560194379801d0d9e15742b984bb0e12130403786e502ce1c7495791550ec101b60d580650de60074367855d0ae6130432e820b246a1d840d580650de601b403881c70c5a0bbc378406f8e1a007436781ab00e6457c037807100ca06ac2ac8271003a19741204073803a1b3c0d580650e5a457c37290ff0cba146c91a401d80e605cc055801d0356043c1378166803b1924032806f003a06c40b28722803b007432481ab031a01ec850873e80f7059c04f872680e700740d5807302ce02ac83a81ab01ea04c403d872102b61cd475a879f063101ee83a80f5026201ec0b380ab09f200740d5855d228e15cc25a80cf0e52114c08a9287074104c639391470e6501ee03d80f5015641d40b381ab080e033c0e740f5803a41d40d5818d05fa3ffc395407b803a06ac039c0730c9241d4032806f00f63e1c850872080e701cc17e40ab831202ac00e86490c56059c0d582090e1e1c7485084c122761c4c2b987090aba11648ce8710815718ac0b38065035601b4038845301ce05cc0e3801d20ea06ac387914704620bfc388407b8e46451c39640738c9241d403780710a5209cc1188722803b01cc00e81310fde019415581ab0ade001a039c01d0c5601940368071038e1c3a00ec64921421bd4315806d00e203d400e807302e6072438a407383b2007607a8131003a01cc18a818680e704c483a801d02e611fc11a401d8262059c07a801d062e065403d83990c5601b4038807280f70c5c0b3862b00da01c41de8041186201ce3a890950e3100760988303026201940d580f50c561a8c0b3806d00e205dc2958219003a06dc0398f8b0f1e0884179819b00f60004117846d035901ce00e909702ce06dc01180ab1da2019415581ab0ade01bc03681e31aea13a48ce8262803b086429581ab02ce01cc03d8d7301560cbc01180e7003a088611281aa80e7086429581ab1f16088403983ad0f1e0074112c0cf0e6901ce03980711dfa08bc6f7422180da01c46c3822f000100760d5819b02ce0074114846107da0a7c0c787090a02015a0bbc0f500ca06ac0989075055615bc11980b71f16009a07ac06502621b64331907502ce06d407a83970d92059c091815b02e608c410b8177179503d60b39075026201940d5815b055603d20adc7bd02e608d411880b7042e047c08a861a826319240b381890e8a04c439d815b080e1d2a0adc1ab019e066c0c486d90cc61c9c0d5840902ce06ac032815b09ca033a104cc2d00c9062638b806d031201920d6c1c70e39059e0d58065055600540d68763031a1b3c31581670e3e010c3a641ad8356019415581ad00290786021885280cb06ac0f080650aba156439c40658356078406780650ae61c1c26381a701c61bfa102c1730d3507860d5806503af063438641cf8e6a451c394415b8c921cec098d0a10e4d019637b81cf0d9e04c40eb81ab019e01943af874b09721d5a032c1310d9e075c366900502b6140403287f50e421cac14c8723080e1c92032c1e102621b3c0eb86cf20ea06ac0328737228e0b4c3a640658d9e081483a84070f7a)) (q (ReplayFast.packedGroup 6 0x14e04a934f0aa232fc64583d10bce05dc06c8c6704c2091463c813f1729013e04a85970b2a01340f79329009e2fb4655802b12c64aca027c51d17e632d401592b3008316bc8f34013812a008c242802f160e315424e8c430932315c6258013169601045f08023012a312c5838c4306a2069c1c18c4f2652311c16f808e8027025462a8c4b013601045f0802b06a2013c0fc8012809f01dc13e85da808302542a98551009a265c06e8187187e00945a581bb01d900be04a802f160e008c6258369034e12d4242851918ae1294621838506d202540268be11c9e0f0c9a4402f896a1214011802f0a36147c65f84a519360d5c0d38385008201360258996808302549a785530b2e15442ca8bed00561944655932916ae07bc0e183a3235900be011851f163d008e026802f004612d41c3833d008100be011804d06da00bc25a85350a6208042549312809b078c0114049812a004c5a58b41037a2d1a020d313004500be01184b50aa614d4298855101b5008e07080e50aa615440118cc317de0dcc02984d2804703ac0708343005e0394011804100920de401b804d03f6013c2e5834325660172027c66f21a6013c5ec910f17b9013e73e8093066a300a026c1ff005d01261a1809518aa2fc41c38ca5013200ac02d85cb0cde4b6c65991d103f60472020c02301d603841a1802f01ca02541b9836d18aa2fc401b809900b6172c2e690d30bb239f460b81fb1866013c26d82010082333426e8cb2808302541b98c5526de04ca011c0e106860394024836d006e03ac1b98bf1012a315404c805b0ba618dc2e685d9264a013401785350a72165c2c78595067624b40d181350082049c0ff8cb3182e0b6c0ac81130146008c0fd8170826b2fc404a8c55026738ac5ae4127812a315404c81ff182e067411b936d055608440ca81bb137e2d72024c0eb01c20d0c07280950b2e163c2ca812718aa2fc41c38ca5013200ac496829d034632cc02481e0824f12149a240eb8aa2154c59584d303b2038607285530aa213645958bf11986049c0b640939cfa3012017c02f03b20382047c02b0686121404a805d0b9619bc86983331cfa0f445fc849918ad01761a1809500b6017404780d901d6183c5b640538686121404a8cc31646313c64f837900560264647805b05b2172c33790d306660f4466284991cfa3042017c13301ca154c2a881a702ca0a4c0d380e5012a154c2aa816d160e2c3c58b8053068e2c4c18e83a707662c6c57883c9005e024c0e185df026a050c57c902d164d05b60d380950aa6165c2a885550b2a0d841aa8c8918860c741d981ef16a2070c31380d90389059657e8be906aa2fba099c0e10266154c2a8934282672cac661833d024f165c2c78595034e071c0b6804901fb24b40d140e181c203949a28cc91906050c5958bf10056025462a80991986049c652901f038e03f40fe8517023b0474619412786aa0f3c0b2411d89b6013a07ec095165631545f88c831992333404c802b02860f4c0b2408f812a02640478b4a81c3039404a80fd006e4d146498b2b18aa2fc404c80e1205a10dc1a1805b0b9a17643068e2b16ba4b2c65982db05ed038604a934518aa2cac0728099190603f464980370aa6165c2c7855117aa0b4407085d30c6e18c40dd802681c3016c08e81be806f0384589803715f903f62a98551203e03f41bc84d081fb039404a8b2b18aa2fc46418ca5013200ac07e902d086e0d0c1f0805b076617345ae85d91c5503f6595802b0aa6165c2c785550b2a2f5409a80fd079232cc99482e3074e2d744e28127034503f6595809518aa0264099816481cb03f4072413386aa330a072c0e50aa6154443980e503e60cf425a838681cb07cc1a181d3012a165c2c7859503ea0dcc9928b2b18aa330c016820903464acc2e58133173a039407f4133a1a22e7407b8bd501b204cc2aa913301462b8a104c1f303ea0dcc9b941f583e607d41c341f79076061a0fac5510aa6134c0ec81f3a672069c0f18b2b038e06fa0f1c5530aa20e420f0c5530aaa0b8c1d3832483a7074c07e8c5e82db154c2aa836d17ad03f602580950aa6165c2aa8595030e05b43108325076603f20e9c0950aa6154461c8b0b005a074c63584d909a60dcc1a1848518c24acc2e5866f0669074e2a8855510b6025461c851b18da073e2a8855310e6145405441c786d60d8464941bf991e0d8c66140e1805a00ac5f340db895e21ca04ac0db037e02540e385310a72093415b856a81b7071c29b80db093a300206dc1bf012a073c163825303c62f545ce80ff0b2e163c2ca80e101b62cac22081a2839f071c0df85530aa214dc63581cf072106fe2a981e1030e071c2a8855503c606fc0e941e3838e07cc0eb41e1842602520ecc5370bc5075e2a985350aa212d46f2839083a7154c2a8853717e2178c26c409583ea074c2ca81c70a6a49c42a8825d18b6154c29a85970a66163c2ca8015136202540fc81fd21f5074e29c81f51049073e19e9284838f154c2a884d3038d07262a98555155a032c46041c78aa6154443981c9038e084c2a98551043507262a8855310e64db40e385350a7216540e4837b03ea2de20e4c5510a2e133466641c78a6a071c2ca9270838f15540548517134e33320e0d1ad16c906de65e8b2b036e069a0dfd1ad019e21520dcc5530fe106de4ec901d06ba) (ReplayFast.packedGroup 6 0x8a016c001012a31b461c851d18cd00ae43980fc8027154c2a893390722004c0078d65005300942cb858f0b2a03f2012c5530aa21ee40008cc5012a313c007802506fe147465c40258002331404a8c4f0a36330a011c87318d500060078023000216ec07c8ad1007a14c429c820304a200b2000c001125a009404a85530b2e15442ca8bef006e46b2000c001001e14c429b933b0aaa00a40628595012a165c01581ef004a154c2a881c0805700a4855800e805300040128023001e154c29885970b1e15442ca853701f22d940d1887708ce4cfc5ba4001801e02542cb8595005208fc000402993c6003a000c00f1762003c011802901f200940158001012200942a985512359000604a8b6516da070c000402b8aa215544624029804a008c00780950aa6165c2a885550b2a16c473c81ef262a00a40e040258056008c007802501f60104017806a8083008c007802515a202542cb8595039200de0fe81e6805f003c2988537216a0462015c501085200ac0e78edc805702542cb85950046003c0128ad103fa079c2aa88c7215a0122012c5550a020094214802b005e3b740f48025005602dc016802304a61404214802f1dba15541018a23125a025463e8c4f055a2f42016c0950b2e163c2a8802c805f008c04a85970b1e15440cd8203268100ae011800f0aa6165c2c785510b2a00ac0d3802f01f2131c26c81a2805f01ac007402b8a6e00ac2f18ab4805b080c16880748057008c014800f0a62165c2c785950a6e4cec0d14029801e155407c80c4804b4cd42c7843e8047003c2a985550046319c01281a700520d6c1a78c5f26363182014cf2f004b003c0128c6b06ee14c429b840e804b025461c80b30047003c2a985350a621544009837f06ea31ac10080da8027154c2a884d90aa2154c02a400f8026008c04a85530aa200b4242802b001e2c1c60e8bf9269e443c86985cb004a0d0c53a84d918a9009604a85530aaa049402d805f17c2009401480d920fa031c5b6400f8aa200ac01684850026008c04a85530b2e1654007818720fa06ec41d801902ae00dc9a7802f181a064c8a090d30c66172c10882ab00820d0c53a84d9197900be04a934f0b2a165c2a98187107600640dd907d090a163c2aa851f009600bc15591ab00b6017c01480d9018e2d9c0d180b50752125c5bb402f8096069c2a8851f0b2a02542cb8553030e20ec0ab801903d641f424280410b96434c0c9800526ee00ba025c5530aa20d0c26c890c8083155402d805f005203640638b6e806f00ac2ca80950b2e154c00781871076055c0f58551005a12140098023163e2c0428f851d03262cac597861d09b2125c33c8343006d00be1a18c17090a00bc60193210b9619bc1da833d180900be2aa80852652301460491e7019219e45b385d524b100ae015918b0046058c310804b0b2a0efc2aa8842805700b40098095001e00ac0eb8c54805702540078be100262fe40ac8b0700464d3c2a8802d090a154c26c834306560492007c551002600b42428023012a154c2cb8595005e00ac58f8b010a3e147473e8b2b165e187426c800f092e19e41a181ef006f2c5c96d83b5270500ae0168551002600bc2428023012a154c2cb8595269e00ac606851f0a3a305c60c84d9001e125c1a181ef180a04942e5866f23ce0ed46049329180500ae0168551005e00ac24280230aa639f430a90d30bb2172c959834314ea014c26c8cbd026a022c9b48c92805f1214009802315fa2f645f683a90a3e14745f48bf1092e2fca007c02d090a154c2a884d9068600bc0098023012a00dc5838be1001e2fe201bc4b5090a147401b8afd17b22fcc1d4849717d100de05085530aa246b404b90091dba0f140a18131160200ac0b3402f8026008c04a8b1f181a2fb4007d34f001e39f2016c013004602542a9855109a621cc5958c55197a305c28e8ccd036e0d0c0fe85510aa621cc2698cbd012a315428e8ccd269e165c2c785550b2a30cc016815d005e05cc01b854110ee2ecc3548641008208dc28593c10052036419681a2808315443fb809518aa4db4155915301a100de2a8855309a621cc619802d0a2e136c88b8a01229e448c0dc402f805a025462a85530b2e15442ca8bf103ce05f48d6819d046e033a009c023012a154c2cb85510b2a063c00984d310e607e462a8cbd005a00bc5f881e7235a1f643eb851d054100be04a85530b2e16540b081f6805b154c0dd8187012a31545f881bd1865004e009802f00460104017804d00a600b40098023009e00da029c0230aa615441a184d913b1013e2a98187090a013c24c8cbd194a497c5f8404f8aa2154c01382ab030e1214027851d17e600ac3128ca6809f326c5f6802b2566172c2e9866f0c6e4b6c0ca8cab26522d5a01bc5510aa601340168187002600bc2428023009e126426c80370686014c64d404f93b20e140d34037806e12142a985350a62154425484d906861474653807719290136009802f004612742528cbd0a3a3332016c013005e008c016804196561264597851d163d00b6009802f004600b464d8ca509321474653402d802600bc2428023012a165c2ca802d093232f44ec81a7070a01340f78bf1265200ac9598041196500b600984850046154c29a85310aa212a426c8343009e014c02e8c95005a01de1da86790baa4aca02ec51d0025))) (q (q (ReplayFast.packedGroup 6 0x21a202cc00100aa0164146805b09fe270400e405b819e02a408781732246261202cc0012489015606787f080a724a42fd898c8023014c429826d0b6205a400880f91825014e029805502d215bc12e801080ab2b5c847845309ea268409d405382d215bc00a801104c201ec4d0404f924e10ac1a9836b1a4d01360918114809722d4007c4f50402003a020c1ab050900ee09b8ea48073457c36c86630d9a4014367864924f2417c0ea8ed522ea00e409e809d07a62e92011c2950046417a01ad15f0d9e19246d38035214500be8af86cd200a1b542e2855918b209ac8f6859f0536056a00ec02f10ca007442f90eb1006013c43382970fda217c2d3803b055e3a8c32e8661085241d42e2843b0bf60f5405b8525096a14fc428403b8fda219c0278561052e086442f85a7041e00ec7bb90ff17521434214843f028a0b04158863d0cbe04c43228141182900ee0278867052e1fb437286eb20ea198c3d385fa803b007407f402f90a200ec42f856f005e001c017803d88ca03a201dc495005e007401d890312661d9c34d817312ee15cc36786d50c56171401e80590f0e04ac444403d923a00ee01d803d01aa00f40878181003a02ac3d1403d805e46ec0878173007a035c36786d920ea198c11a88bd13ba284201ed1bb12ee06c44c0403b805e15bc013802d003a02943d9401d81b201040d3803b007a00742e7810f02e6034c016893322da035a00eca7d0fda00f4027803b0082219c0d38aa3236626243a48dd103360074552403d8082069c01e804b0b9e2492025c91d007b00ec067804101ae1b3c83a81a7017608d40b9810f0b9e214201dc04b0076014c017803b120602ec02688ad0082069c42f804b20f628a40bc8b32807700f402a805b028e013442f804b005e159c96488b9007612d4159865d0d4641d423593470fd9016e0208867028e013402581a710be016c628403d828e01040d3885f009641ec43391b3052e00f202dc4b5099e01b437088ca80ab01040d389890b9e2602026c04b005e217c02081a720f6219c0268903126a051c2af8509085a48ac148829711e2238414585670ae2072c05740538082069c0178a2705da285a026c0bb10ce01340278147241e204a027c02f1045013642f85a700922112025ca8d0082069c2e78aa88083010443287ed0176012c24a8415009e014c0a390ed0d7a44042ba833725264a4436786d7043a087c30185c701de3f5409f804d025d014e24a802f144e131c8768173021e3534073831509f628a422985031455013e20a84950fda02ec01780cf098a035c0ed86cf0daa1b5c351860320ea290c25885c50b8e02e497f817302f6043c0278147137222b414584ff10ce270c02b8a2b056a28a2027c0f101e603bc02782f501e9013e2ed85ff0d6204bc09c810c8097249406c877d005e012c179804f092a105443391cf20de0cdc94990ed0a56087436786d90d46180c3318821131227540a382b30562066c14884691faa04bc0838f9d1d1e22fa027c04115510136342810c8097010455480d90efa00bc24a841510ce473c837929321da085c36786d50db205cc331810f00961314521882113aa22fc0a387a909fe0a2c1598aa702fe1aaa025c41501b21df424a804121da05cc1a1810f0bc22a8a020c85f10a2169c06c804102a201ca020cc1310a100f62168934806f25dc0d8402f805e00dc43280d710ce1b3c366855920ea01043f6803d11921ed45628a8710a60c54296819703be205201ec04f009a136c3f68041009600f4428404f809e01342d5802f006e219406b86cd200a1b3c35988670b0e088c1448c6f090e2dcc0d08677089e2b2a027c04d09b61fb4020802f006e219406b86cf20ea219c2ac810f02e608c40378217051227fc3c8404d8fda00dc4328867005e066c026810f02e6367c0ef89ce809b0004017804b09f61a4c026806110a101363f68041007a2a9a025c8610fda0104017803710ca066c45c8eb4809300045c54041805e010c428403d806e21944338559005e066c03881730242043a01bc255005f01140178864806b140404340338306060427e81f1049615f4488402f800200b44338559005e214c492898914fa13ec17486930c961b9c4ea90a30532068428091b702fd00be0168867006600bc0d3403381c6306c2e780b704da05cc053402f805a00bc8dd8980805f131c01681b123762472016c0cf10c100a611b80cf104e00a41f1802d046e0b2405b80cf005201fa016c2370052033c4a24029805a08dc00a84db019e15742b7802f006a00a45d48ba10dca1b9c0a290750c921914439875510d206ec27c8033261a00dc1018e7b02aa205a019c1a1036a3fec40b4029846e033c01780331bfe05142148869052e157401480378ade0e4421e83db021e05cc8a38c6480670a5c2ae865b241200ca01ac55d1d4600d42808033885212d42b788731a220e42017c297046e033c00a90091ea610a42808849094e2182016c297002500ae11980298c7241d4802865d07e61682012c5f30a3643da011c5591946367c2e18033037a06a2009c4bb19fd003e0fc930c8003004c01285530b2e163c2a885550b2a14dc00080c5001e178c015400fa67a003a000c013001e14c429b933b001e008c07c80010026154c29a8551005247c443940238026000400785530aa200b41bf837522e6) (ReplayFast.packedGroup 6 0x3400983ff07fa0bcc2ce8429049e40d200ec8410039008654a80050026069c01d84290fb9007e5e18610802f007400a8841002100160028876802b001442d4013800a1502008c00510dd003e0028a8c801b001454f4009800a21fa003c021003e0fda002c0070012001406b86cf20ea003c00887ef001a205405d9153040a03fa008c005001e00248dd87bf1089003e00288530f7e2142003c009000e46ec00387e9021e05cc00280d70d9e41d47e78234800f210c003800909f6003c00280d70d9a401436a85c50336217442c855918b247b4135902305220f541038185085221444f68049227e1b6c0444007801213ec00780050336101c00981730022001a009c453010201f43ea8189020a017a008c009000a011c3e8400f83be0012004c00500721fc4004800f03be205a007c0d70d9e41d401c91151f9e2152004c0390fe2001406b86d9104e002440b87af10f1002601c8025000a035c36690050d9e1acc2b78223004e21e42ac8855003a048c43a806318b1001e3f287f902961f12002c009000a001c0098011002a1f843fc87c50fc6067c969811b0fe61fd4228800f09ea00d425a8de50fcd00560088331004600542e780168047069c02a84c702e608c4891864122c2202a00bcdd1061a1ae48f089ef019a3daa008c0390045002600280390ade004c0088009004a013c35c85cf018a09840668b7080230a3427e808300c22112003c017000a00e400885870ade013c0a6800702e6009401987ff224612d404680a8804b00e44244017800a00e40098017004700240188148802f0a242c38199002b1fa43ff80371085004e01c80118fde010c434400780721fc43f087f90dde0aac0dd8007015200bc3fa400789fa005a002c0290096001c01480150ade097400287f9101600dc42e400589b600e42ac80050fc200443fd802302160092008c407009a2602002c1bb09b60a5c009802b0fe6003c0029117002243fc804806f096a02c43f140118a0201c4008402b852e0864177802b0cbe08f2021c805006e214a003c057002a00a4021880126be001a021c55d00ba1f143f584530085017601b81850322217202bc02900971f943fe804b034e015426389068097005403e81732246012c414404392ee039c0b9812c807b13e493881e68073033c03b80cf0072043c0b9819b00723ad448d4039819e00f4021805d019e0194232803d00ae00e4067819b01ae1b3c0b9863b05e601b403a8e0700f2062a036c0cf007205cc02b80d70d9e41d48a9803d0086275201cc073007a09bc03684db1042204402b80cf01ae1b3c83a819b007a06ec8a9817510ba1bf401c4077808600f2039c03d0086033a036c03d0b06013c0d64065807a06d4036405d819e035c36a85c50d9e066c01e84ff10b20e5442e4057807a15bc032807300ae007400185ad00b9015e03280cf007a2f6c02b4075836616da039c0650b0600f402787ee80cb033c06b86cf0fea00f40cd86d509fe1a8c70b82f30b8a0e54520892e80af010c492403d807a033c06b86cd200a1b3c35986a3033608dc155807300ae11246bf85a30ab21414911867718b2137c214814302be0e3429783e500e9015e03987db007a033c0cd80d70d9e1a8c02b846f05e611ac222846502921b542e2801d0b7a415c28083d50485015e039803d019e015c12984f303be1f2406b86cf20ea1f1405d911480af119401e80cf029201cc06b86cf0c9201ec2d1862f00ae077c3e487d900ca01dc3e24065807a01ec31781f908ca0524032801c80f7119401e80cf0292061c03980d70d9e1a8c0cd856f08d63c5c22284d300f600140fc8499192e1f6a03dc0cf08ca15bc0cd81871e2e134c06b86cf0d4611ac2228bb300e608dc0c781011df607f42b790fa80ef08dc0028a0116760f5c08382910492302c00e407588460072039c03d0196033c0cd80d70d9e290c2328149003a21043f540718aba3fec323864b0a36424a037c55d0dca1b9c37586490c8a198c8eb8154805715640158f6a8053033c014880680c70a44031881880db0a2c153404f89fe013a035cf190039000600081ae80c300044e0405f8002274202ec0011391016e00092e280b300049234053800240ca027c0011a7500b6000816e8037000481f40198002166a008c4890fc5001e02a89e300aa00b42b780110032001c01980bd1825001e6098055000e004405e40078ade001c00cc019002201540b98053080100660088055005a15bc1678001062a2b5c229858309ae00642a484cb023d006618a859913fe01640274011805a46ec4238001005a01545208477061211cc23c80190ade11d400a8583003615f41f5903d04ba411c008401b815a058c2be4019805a006400d831b048d01660008583208e0fa40944055805a015422980e7022e214c5ed802d00aa114c073885080ab00b408b80551a9a1e2c3c64055800200b408b84fb002a214c349810910a1013e0d382610695004601681a70022013a029c1a7082a1e92016c0cf001300b400480e8805b002401680290ade001c4cf402d801200a44c64009834e00b400480cf1262016436790751c8a014a004c02d034e002420a80fe8013002402a8959019e265202cd06f271500b6016805b00130fac067805900aa0c0c5dc8c29016e0024054884108bd016e016809f10a501660a48059019e)) (q (ReplayFast.packedGroup 4 0x159400583032515002e11d800f139900260228215001e061c05f80c107d208ec2b280450002005400586c701f2103c52082e1203a014c154879503ca3c7467e80091e35002e060823b00ce002c00a804502a6040a005c00f04760fa426a8a41002a02fc060856514de10340ee800b00a60eb408880068017003c11d83e909aa077400a8565081a103c7688a410016280c5378579096a061c00089370036004c0168c9703ca00440069274802b02fc06083e90476003c2b280450b4e4b248578a41139a425c01f80f70606110c26a893707624464029828e802708ec0078045029e0e9c1d88019000e09dc147400d99a2003430440118fae1f1c3e28db10fb5003e00785651fc6132422881dd0b2216240c68c12801f0fa417685650f6d000660980051482073443d8e6f0a260dbc000400d86ce069a004c36b034d001e6ca8432800b0054008801d000e00142b48015002229041f48da31826003c2098585130610e41cd845900b2014c3e14007802a004452083e9062a2d7c184893d001d001600a8011002e003c1f58da3086205ac003800516be405a002c013000a005c006800f002a0044011802107d6007c14884b707fa4bcc179830123b63b942ce83390d4210a41ea869d174610ec1c68593062601040044023802e001400a800f07d6) (q (ReplayFast.packedGroup 2 0x69436384d509260742001c23b001e011400080090006169c4e6804901860aa4028400387d2002c600800b017e03041f48565067e1034001841f00a62902001c3e90aca1034022800f0012002c19f8ed1017e030481480030476000406f82a924d2016c016803d000e44e452084ff1ac207b2005c3e90476) (ReplayFast.packedGroup 1 0x100d60012000c853000a304c000856500063aac11d800f008a0fa4979825b00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32126 : (runProg 6 (evenMask 217) (s32126,get4 s32126 0) p32126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h56 h64 h75 h78 h84 h87 h90 h107 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have good : Claims4 f s32126 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5092 u20 20) u42 42) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5586 u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2187 u110 110),Z6416,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3447,(R Z7141 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z5193 u90 90),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1496,(R (R Z5711 u38 38) u42 42),Z1496,Z1496⟩,⟨Z2611,Z6592,Z2611,Z2611⟩,⟨Z3668,Z7305,Z3668,Z3668⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5342 u42 42) u90 90),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1740,Z5978,Z1740,Z1740⟩,⟨Z2825,(R Z6802 u108 108),Z2825,Z2825⟩,⟨(R (R (R Z4159 u20 20) u45 45) u84 84),(R Z7508 u108 108),(R (R (R Z4159 u20 20) u45 45) u84 84),(R (R (R Z4159 u20 20) u45 45) u84 84)⟩⟩,⟨⟨Z897,(R (R Z5456 u38 38) u45 45),Z897,Z897⟩,⟨(R Z1865 u108 108),Z6164,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z3123 u108 108),Z6938,(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨(R (R Z4789 u42 42) u90 90),Z7706,(R (R Z4789 u42 42) u90 90),(R (R Z4789 u42 42) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5117 u20 20) u42 42) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R Z5615 u42 42),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R Z6456 u28 28),Z2336,Z2336⟩,⟨Z3519,(R Z7197 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z344 7),(R Z5224 u38 38),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1580,(R (R (R Z5761 u42 42) u45 45) u48 48),Z1580,Z1580⟩,⟨Z2655,(R Z6640 u108 108),Z2655,Z2655⟩,⟨Z3775,(R Z7366 u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5367 u38 38) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1761,Z6012,Z1761,Z1761⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6838,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨(R Z4255 u90 90),(R Z7553 u108 108),(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩,⟨⟨Z1023,(R Z5492 u48 48),Z1023,Z1023⟩,⟨(R (R Z1921 u69 69) u103 103),Z6234,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6988 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨Z4845,(R (R Z7737 u28 28) u108 108),Z4845,Z4845⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1368,(R Z5649 u127 127),Z1368,Z1368⟩,⟨(R Z2504 u110 110),Z6504,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3570,(R Z7240 u75 75),Z3570,Z3570⟩⟩,⟨⟨Z481,(R (R Z5270 u42 42) u48 48),Z481,Z481⟩,⟨Z1643,(R (R Z5785 u42 42) u127 127),Z1643,Z1643⟩,⟨(R u56 Z2677 56),Z6688,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3828,Z7428,Z3828,Z3828⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5402 u48 48) u90 90) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6046,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2957 121),Z6871,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4455,(R Z7596 u28 28),Z4455,Z4455⟩⟩,⟨⟨Z1082,Z5517,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6292,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3328,Z7036,Z3328,Z3328⟩,⟨Z4896,(R (R Z7764 u28 28) u108 108),Z4896,Z4896⟩⟩⟩,⟨⟨⟨Z182,(R (R (R Z5166 u20 20) u45 45) u84 84),Z182,Z182⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5687 u48 48),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 Z2551 121),(R Z6542 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3617,(R (R Z7261 u75 75) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z551,(R (R Z5319 u45 45) u90 90),Z551,Z551⟩,⟨(R u65 Z1689 65),(R (R Z5852 u48 48) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6742,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3880,Z7474,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z840 65),(R Z5435 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z6108,Z1833,Z1833⟩,⟨(R u57 Z3031 57),Z6894,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4691 u127 127),Z7642,(R Z4691 u127 127),(R Z4691 u127 127)⟩⟩,⟨⟨Z1119,(R Z5561 u45 45),Z1119,Z1119⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6358,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3384,Z7084,Z3384,Z3384⟩,⟨(R (R (R Z5073 u20 20) u84 84) u90 90),Z7811,(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R (R Z5073 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5098 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1196,Z5592,Z1196,Z1196⟩,⟨(R (R u107 Z2236 107) u108 108),Z6426,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3471,Z7158,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5200 u45 45) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 Z1530 126),(R (R Z5726 u38 38) u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2620,Z6602,Z2620,Z2620⟩,⟨Z3691,Z7323,Z3691,Z3691⟩⟩,⟨⟨(R u14 Z602 14),(R Z5347 u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1746,Z5988,Z1746,Z1746⟩,⟨(R u56 Z2830 56),Z6810,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R (R Z4171 u20 20) u84 84),Z7515,(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5465 u42 42) u45 45),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u108 108),(R Z6176 u75 75),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z3195 126),Z6953,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4803 u42 42),Z7717,(R Z4803 u42 42),(R Z4803 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5122 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1279 121),(R Z5627 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,⟨Z3525,(R Z7204 u75 75),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z398 1),(R Z5234 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5766 u42 42) u45 45),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2660,Z6652,Z2660,Z2660⟩,⟨Z3783,(R Z7384 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z5376 u42 42) u90 90),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R Z6842 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4291 u90 90),(R Z7568 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩,⟨⟨(R Z1047 u23 23),(R Z5498 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1953,Z6248,Z1953,Z1953⟩,⟨(R u126 Z3303 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R (R Z4860 u42 42) u45 45),(R (R Z7744 u28 28) u108 108),(R (R Z4860 u42 42) u45 45),(R (R Z4860 u42 42) u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5142 u20 20) u38 38) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R (R Z5656 u38 38) u48 48),Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z6512,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R (R Z7244 u75 75) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5285 u45 45) u48 48),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1650,(R (R Z5821 u45 45) u48 48),Z1650,Z1650⟩,⟨Z2694,Z6702,Z2694,Z2694⟩,⟨Z3835,(R Z7440 u108 108),Z3835,Z3835⟩⟩,⟨⟨Z775,Z5418,Z775,Z775⟩,⟨Z1821,Z6056,Z1821,Z1821⟩,⟨(R u121 Z2961 121),(R Z6878 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4557 u42 42) u45 45),Z7607,(R (R Z4557 u42 42) u45 45),(R (R Z4557 u42 42) u45 45)⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5524 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6316,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,(R Z7044 u75 75),Z3341,Z3341⟩,⟨(R (R Z5059 u20 20) u84 84),(R Z7772 u108 108),(R (R Z5059 u20 20) u84 84),(R (R Z5059 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R (R Z5172 u20 20) u48 48) u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1458,(R (R Z5692 u48 48) u127 127),Z1458,Z1458⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6552 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3633,(R Z7266 u75 75),Z3633,Z3633⟩⟩,⟨⟨Z559,(R Z5327 u90 90),Z559,Z559⟩,⟨(R u65 Z1698 65),Z5864,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2764,(R Z6758 u75 75),Z2764,Z2764⟩,⟨Z3884,Z7481,Z3884,Z3884⟩⟩,⟨⟨(R u65 Z851 65),Z5439,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,Z6122,Z1837,Z1837⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6898,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R (R (R Z4757 u20 20) u38 38) u84 84),(R Z7674 u108 108),(R (R (R Z4757 u20 20) u38 38) u84 84),(R (R (R Z4757 u20 20) u38 38) u84 84)⟩⟩,⟨⟨Z1125,(R Z5566 u48 48),Z1125,Z1125⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6374,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3390,(R Z7091 u108 108),Z3390,Z3390⟩,⟨(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),(R Z7828 u108 108),(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5105 u20 20) u42 42) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5600 u38 38) u45 45),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6434 u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3495,(R Z7169 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z336 7),Z5210,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1553,(R (R Z5736 u38 38) u48 48),Z1553,Z1553⟩,⟨Z2635,(R Z6616 u108 108),Z2635,Z2635⟩,⟨Z3727,(R Z7339 u108 108),Z3727,Z3727⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R (R Z5355 u45 45) u90 90),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1753,Z5996,Z1753,Z1753⟩,⟨Z2839,Z6818,Z2839,Z2839⟩,⟨Z4195,(R Z7522 u28 28),Z4195,Z4195⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5469 u42 42),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z6200 u75 75),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u126 Z3201 126),(R Z6961 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4819 u48 48),Z7722,(R Z4819 u48 48),(R Z4819 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5127 u20 20) u38 38) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5632 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2428 107),Z6484,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,(R Z7216 u75 75),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z430 65),Z5245,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5772 u42 42) u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z6664,Z2664,Z2664⟩,⟨Z3801,(R Z7394 u108 108),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u43 43),Z6028,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2949 121),Z6850,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4323,(R Z7588 u28 28),Z4323,Z4323⟩⟩,⟨⟨Z1054,(R Z5508 u127 127),Z1054,Z1054⟩,⟨Z1962,Z6264,Z1962,Z1962⟩,⟨Z3318,Z7010,Z3318,Z3318⟩,⟨(R (R Z4867 u42 42) u127 127),(R (R Z7750 u28 28) u108 108),(R (R Z4867 u42 42) u127 127),(R (R Z4867 u42 42) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z5149 u20 20) u42 42) u45 45) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1393 u75 75),(R Z5666 u42 42),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2535 121),(R Z6520 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,(R (R Z7252 u28 28) u75 75),Z3608,Z3608⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5297 u48 48) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1656,(R Z5828 u45 45),Z1656,Z1656⟩,⟨(R Z2713 u120 120),Z6717,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3860,(R (R Z7449 u28 28) u108 108),Z3860,Z3860⟩⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R Z5423 u45 45),(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨Z1825,Z6074,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6886,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4627 u45 45),(R Z7619 u108 108),(R Z4627 u45 45),(R Z4627 u45 45)⟩⟩,⟨⟨Z1107,(R (R Z5535 u38 38) u48 48),Z1107,Z1107⟩,⟨(R u7 Z1996 7),(R Z6334 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,Z7062,Z3355,Z3355⟩,⟨(R (R (R Z5063 u20 20) u42 42) u84 84),(R Z7783 u108 108),(R (R (R Z5063 u20 20) u42 42) u84 84),(R (R (R Z5063 u20 20) u42 42) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5177 u20 20) u48 48) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5697 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2589,Z6572,Z2589,Z2589⟩,⟨Z3644,(R (R Z7279 u75 75) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z5332 u45 45) u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1704 65),Z5954,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2770,(R Z6775 u108 108),Z2770,Z2770⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),Z7488,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨Z859,(R Z5444 u42 42),Z859,Z859⟩,⟨Z1848,(R Z6132 u28 28),Z1848,Z1848⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6913 u75 75) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R Z4762 u20 20) u84 84),(R Z7683 u108 108),(R (R Z4762 u20 20) u84 84),(R (R Z4762 u20 20) u84 84)⟩⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5571 u48 48) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6394,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3424,(R Z7114 u108 108),Z3424,Z3424⟩,⟨(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z7837 u108 108),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5110 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),(R (R Z5610 u42 42) u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2265 u42 42) u43 43) u48 48),Z6446,(R (R (R Z2265 u42 42) u43 43) u48 48),(R (R (R Z2265 u42 42) u43 43) u48 48)⟩,⟨Z3503,(R (R Z7184 u75 75) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z340 7),Z5218,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1566,(R Z5741 u38 38),Z1566,Z1566⟩,⟨Z2646,Z6632,Z2646,Z2646⟩,⟨Z3753,(R Z7356 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5362 u90 90) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1757,Z6004,Z1757,Z1757⟩,⟨(R u56 Z2884 56),Z6832,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R Z4223 u45 45),Z7533,(R Z4223 u45 45),(R Z4223 u45 45)⟩⟩,⟨⟨(R u87 Z954 87),(R Z5484 u45 45),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1905,(R (R Z6220 u75 75) u108 108),Z1905,Z1905⟩,⟨(R u126 Z3208 126),Z6976,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4838 u38 38),Z7732,(R Z4838 u38 38),(R Z4838 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5132 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z5639,Z1358,Z1358⟩,⟨Z2500,(R Z6494 u28 28),Z2500,Z2500⟩,⟨Z3563,(R Z7232 u75 75),Z3563,Z3563⟩⟩,⟨⟨(R u14 Z446 14),(R Z5251 u48 48),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1638,(R (R Z5778 u42 42) u127 127),Z1638,Z1638⟩,⟨Z2668,(R Z6674 u108 108),Z2668,Z2668⟩,⟨Z3823,(R Z7413 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5396 u45 45) u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),Z6038,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2953 121),(R Z6865 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4367 u127 127),(R Z7592 u28 28),(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩,⟨⟨(R Z1074 u69 69),(R Z5513 u45 45),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1972 u110 110),Z6276,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3323,Z7025,Z3323,Z3323⟩,⟨(R (R Z4882 u45 45) u127 127),(R (R Z7755 u28 28) u108 108),(R (R Z4882 u45 45) u127 127),(R (R Z4882 u45 45) u127 127)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z5153 u20 20) u42 42) u84 84),Z163,Z163⟩,⟨Z1439,(R (R Z5680 u45 45) u48 48),Z1439,Z1439⟩,⟨(R u121 Z2544 121),Z6532,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,(R Z7257 u75 75),Z3613,Z3613⟩⟩,⟨⟨Z546,(R Z5314 u90 90),Z546,Z546⟩,⟨(R u1 Z1663 1),(R (R Z5837 u45 45) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6727 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3864,Z7462,Z3864,Z3864⟩⟩,⟨⟨(R u1 Z814 1),Z5429,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z6084,Z1829,Z1829⟩,⟨(R u57 Z3019 57),Z6890,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4659 u48 48),(R Z7628 u108 108),(R Z4659 u48 48),(R Z4659 u48 48)⟩⟩,⟨⟨Z1114,(R Z5545 u42 42),Z1114,Z1114⟩,⟨(R (R Z2052 u38 38) u48 48),Z6350,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3373,Z7073,Z3373,Z3373⟩,⟨(R (R Z5068 u20 20) u84 84),Z7789,(R (R Z5068 u20 20) u84 84),(R (R Z5068 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z292,(R (R (R Z5182 u20 20) u84 84) u127 127),Z292,Z292⟩,⟨Z1481,(R Z5704 u127 127),Z1481,Z1481⟩,⟨Z2605,Z6582,Z2605,Z2605⟩,⟨Z3651,Z7298,Z3651,Z3651⟩⟩,⟨⟨Z586,(R Z5338 u90 90),Z586,Z586⟩,⟨(R Z1735 u38 38),Z5970,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 Z2807 126),Z6794,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R (R (R Z4145 u20 20) u38 38) u84 84),(R Z7497 u108 108),(R (R (R Z4145 u20 20) u38 38) u84 84),(R (R (R Z4145 u20 20) u38 38) u84 84)⟩⟩,⟨⟨Z882,Z5450,Z882,Z882⟩,⟨Z1856,Z6148,Z1856,Z1856⟩,⟨Z3115,Z6924,Z3115,Z3115⟩,⟨(R Z4774 u42 42),(R Z7692 u28 28),(R Z4774 u42 42),(R Z4774 u42 42)⟩⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5577,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2128 121),Z6406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,(R Z7128 u28 28),Z3430,Z3430⟩,⟨(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R Z7850 u108 108),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5094 u20 20) u45 45) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5588 u42 42),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6418,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z5194 u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1497,(R (R Z5713 u38 38) u42 42),Z1497,Z1497⟩,⟨Z2612,Z6594,Z2612,Z2612⟩,⟨Z3670,Z7314,Z3670,Z3670⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z5344 u45 45) u90 90),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1741,Z5980,Z1741,Z1741⟩,⟨(R u56 Z2826 56),Z6804,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R (R (R Z4163 u20 20) u48 48) u84 84),Z7510,(R (R (R Z4163 u20 20) u48 48) u84 84),(R (R (R Z4163 u20 20) u48 48) u84 84)⟩⟩,⟨⟨Z909,(R (R Z5457 u38 38) u48 48),Z909,Z909⟩,⟨(R Z1866 u108 108),Z6166,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6940,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R (R Z4791 u45 45) u90 90),(R Z7708 u108 108),(R (R Z4791 u45 45) u90 90),(R (R Z4791 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5119 u20 20) u45 45) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1274 121),(R (R Z5616 u42 42) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2342 u110 110),Z6460,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3521,(R (R Z7198 u75 75) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z387,(R Z5225 u42 42),Z387,Z387⟩,⟨(R u87 Z1581 87),(R (R Z5762 u42 42) u45 45),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2656,Z6644,Z2656,Z2656⟩,⟨Z3776,Z7367,Z3776,Z3776⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R (R Z5372 u38 38) u90 90) u127 127),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1762,(R Z6014 u108 108),Z1762,Z1762⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6839 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨(R Z4259 u90 90),(R Z7561 u108 108),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩,⟨⟨Z1032,(R (R Z5493 u48 48) u127 127),Z1032,Z1032⟩,⟨(R Z1922 u69 69),Z6236,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6990,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R (R Z4851 u38 38) u45 45),(R Z7739 u28 28),(R (R Z4851 u38 38) u45 45),(R (R Z4851 u38 38) u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5138 u20 20) u38 38) u42 42) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1369,(R Z5652 u127 127),Z1369,Z1369⟩,⟨(R (R Z2506 u108 108) u110 110),Z6506,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3572,(R Z7241 u75 75),Z3572,Z3572⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5273 u42 42),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1644,(R (R Z5788 u42 42) u127 127),Z1644,Z1644⟩,⟨(R u56 Z2678 56),(R Z6694 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3829,(R Z7430 u108 108),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z725 7),(R Z5403 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z6048,Z1818,Z1818⟩,⟨(R u121 Z2958 121),Z6873,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4469 u38 38),Z7599,(R Z4469 u38 38),(R Z4469 u38 38)⟩⟩,⟨⟨Z1088,Z5519,Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6300,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3333,(R Z7038 u75 75),Z3333,Z3333⟩,⟨(R Z4903 u127 127),(R Z7766 u28 28),(R Z4903 u127 127),(R Z4903 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z5168 u20 20) u45 45) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R Z1445 u84 84),(R Z5688 u48 48),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2556,(R Z6546 u28 28),Z2556,Z2556⟩,⟨Z3619,(R Z7262 u75 75),Z3619,Z3619⟩⟩,⟨⟨Z553,(R (R Z5320 u48 48) u90 90),Z553,Z553⟩,⟨(R u65 Z1692 65),Z5855,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6744 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3881,(R Z7475 u108 108),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z843 65),(R Z5436 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,Z6112,Z1834,Z1834⟩,⟨(R u121 Z3046 121),Z6895,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4719 u127 127),(R Z7646 u28 28),(R Z4719 u127 127),(R Z4719 u127 127)⟩⟩,⟨⟨Z1121,(R Z5562 u45 45),Z1121,Z1121⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6360,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3385,Z7087,Z3385,Z3385⟩,⟨(R (R (R Z5074 u20 20) u84 84) u90 90),Z7822,(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R (R Z5074 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u56 Z1197 56),Z5594,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6428,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3472,(R Z7159 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5207 u90 90) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 Z1535 126),(R (R Z5728 u38 38) u45 45),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2623,Z6610,Z2623,Z2623⟩,⟨Z3696,Z7326,Z3696,Z3696⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z5351 u90 90) u127 127),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1749,(R Z5990 u28 28),Z1749,Z1749⟩,⟨(R u56 Z2831 56),Z6811,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R (R Z4175 u20 20) u84 84),Z7517,(R (R Z4175 u20 20) u84 84),(R (R Z4175 u20 20) u84 84)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5466 u42 42) u48 48),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1870 u108 108),(R Z6184 u75 75),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z3197 126),Z6954,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4807,Z7718,Z4807,Z4807⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5123 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1280 121),(R Z5628 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2423 u43 43) u45 45) u48 48),Z6472,(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R (R Z2423 u43 43) u45 45) u48 48)⟩,⟨Z3528,(R Z7209 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z418 65),(R Z5237 u42 42),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R (R (R Z5767 u42 42) u45 45) u127 127),Z1606,Z1606⟩,⟨Z2661,Z6654,Z2661,Z2661⟩,⟨Z3784,Z7386,Z3784,Z3784⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z5377 u42 42) u90 90),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1768,Z6022,Z1768,Z1768⟩,⟨(R u57 Z2946 57),(R Z6843 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4311 u90 90) u127 127),Z7572,(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨(R Z1049 u23 23),Z5499,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1954,Z6252,Z1954,Z1954⟩,⟨(R u126 Z3306 126),(R Z6999 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R Z4862 u42 42),(R Z7746 u28 28),(R Z4862 u42 42),(R Z4862 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5143 u20 20) u38 38) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1390 u75 75),(R Z5657 u38 38),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u57 Z2515 57),Z6514,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,(R Z7246 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5286 u45 45),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1652,(R Z5823 u45 45),Z1652,Z1652⟩,⟨Z2695,Z6708,Z2695,Z2695⟩,⟨Z3854,Z7442,Z3854,Z3854⟩⟩,⟨⟨(R Z783 u48 48),Z5419,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1822,Z6058,Z1822,Z1822⟩,⟨(R u121 Z2962 121),(R Z6879 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4567 u42 42),Z7612,(R Z4567 u42 42),(R Z4567 u42 42)⟩⟩,⟨⟨Z1103,(R Z5525 u48 48),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6324,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,(R Z7047 u75 75),Z3351,Z3351⟩,⟨(R (R Z5060 u20 20) u84 84),Z7776,(R (R Z5060 u20 20) u84 84),(R (R Z5060 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z5173 u20 20) u48 48) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1461,Z5693,Z1461,Z1461⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6562 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3635,(R (R Z7268 u75 75) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z561,(R Z5328 u90 90),Z561,Z561⟩,⟨(R u65 Z1700 65),(R Z5865 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2766,(R (R Z6760 u75 75) u108 108),Z2766,Z2766⟩,⟨Z3886,Z7482,Z3886,Z3886⟩⟩,⟨⟨(R u65 Z853 65),Z5441,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z6124,Z1838,Z1838⟩,⟨(R u121 Z3059 121),Z6899,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4758 u20 20) u42 42) u84 84),Z7676,(R (R (R Z4758 u20 20) u42 42) u84 84),(R (R (R Z4758 u20 20) u42 42) u84 84)⟩⟩,⟨⟨Z1126,(R Z5567 u48 48),Z1126,Z1126⟩,⟨(R u121 Z2115 121),Z6380,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3412,(R Z7097 u28 28),Z3412,Z3412⟩,⟨(R (R (R (R Z5078 u20 20) u42 42) u84 84) u90 90),(R Z7833 u108 108),(R (R (R (R Z5078 u20 20) u42 42) u84 84) u90 90),(R (R (R (R Z5078 u20 20) u42 42) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5107 u20 20) u45 45) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1210 87),(R (R Z5601 u38 38) u48 48),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6436 u108 108),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3498,Z7172,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z337 7),(R Z5212 u42 42),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,(R (R (R Z5737 u38 38) u48 48) u127 127),Z1554,Z1554⟩,⟨Z2642,Z6622,Z2642,Z2642⟩,⟨Z3729,Z7347,Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R (R Z5356 u48 48) u90 90),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1754,Z5998,Z1754,Z1754⟩,⟨(R Z2851 u23 23),Z6823,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z4199,(R Z7525 u28 28),Z4199,Z4199⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R Z5472 u42 42) u127 127),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R Z1897 u45 45),(R Z6212 u75 75),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z3203 126),Z6962,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨Z4822,Z7725,Z4822,Z4822⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5128 u20 20) u42 42) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5633 u48 48),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6486,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3547,(R (R Z7217 u28 28) u75 75),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z431 65),(R Z5246 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5773 u42 42) u48 48) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6666,Z2665,Z2665⟩,⟨Z3803,Z7400,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5391 u45 45) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z6030,Z1788,Z1788⟩,⟨(R u121 Z2950 121),(R Z6852 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4331 u42 42),(R Z7589 u28 28),(R Z4331 u42 42),(R Z4331 u42 42)⟩⟩,⟨⟨Z1056,Z5509,Z1056,Z1056⟩,⟨Z1963,Z6268,Z1963,Z1963⟩,⟨Z3319,Z7022,Z3319,Z3319⟩,⟨(R Z4877 u45 45),(R Z7752 u28 28),(R Z4877 u45 45),(R Z4877 u45 45)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5150 u20 20) u42 42) u48 48) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1426,(R Z5668 u42 42),Z1426,Z1426⟩,⟨(R u121 Z2538 121),Z6524,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3609,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R Z517 u43 43),(R Z5302 u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1657,(R Z5830 u45 45),Z1657,Z1657⟩,⟨(R (R Z2714 u84 84) u120 120),Z6719,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3861,(R Z7451 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R Z5424 u48 48),(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨Z1826,Z6076,Z1826,Z1826⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6887,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4643 u45 45),Z7621,(R Z4643 u45 45),(R Z4643 u45 45)⟩⟩,⟨⟨Z1108,(R Z5536 u38 38),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z6336 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,(R Z7064 u108 108),Z3357,Z3357⟩,⟨(R (R (R Z5065 u20 20) u45 45) u84 84),Z7785,(R (R (R Z5065 u20 20) u45 45) u84 84),(R (R (R Z5065 u20 20) u45 45) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5178 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5698,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2596,Z6576,Z2596,Z2596⟩,⟨Z3645,(R Z7281 u75 75),Z3645,Z3645⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z5333 u48 48) u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨Z2771,Z6787,Z2771,Z2771⟩,⟨(R (R Z4131 u20 20) u84 84),Z7490,(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨Z864,(R Z5446 u45 45),Z864,Z864⟩,⟨Z1850,Z6136,Z1850,Z1850⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6920,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4764 u20 20) u84 84),(R Z7689 u28 28),(R (R Z4764 u20 20) u84 84),(R (R Z4764 u20 20) u84 84)⟩⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5572,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6398,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3425,Z7122,Z3425,Z3425⟩,⟨(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z7838 u108 108),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5111 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),(R Z5611 u42 42),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2266 u42 42) u43 43),Z6448,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3505,(R Z7185 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z341 7),(R Z5221 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1572,(R Z5743 u38 38),Z1572,Z1572⟩,⟨Z2647,Z6634,Z2647,Z2647⟩,⟨Z3754,(R (R Z7358 u28 28) u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5363 u38 38) u42 42) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1758,Z6006,Z1758,Z1758⟩,⟨(R u56 Z2885 56),Z6833,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z4229,(R Z7535 u108 108),Z4229,Z4229⟩⟩,⟨⟨Z958,(R Z5486 u45 45),Z958,Z958⟩,⟨Z1914,(R Z6224 u75 75),Z1914,Z1914⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6978 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,⟨(R Z4839 u42 42),(R Z7734 u28 28),(R Z4839 u42 42),(R Z4839 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5133 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1363 u28 28),(R Z5642 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6496 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3564,(R (R Z7234 u75 75) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u14 Z452 14),Z5254,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1639,(R Z5779 u42 42),Z1639,Z1639⟩,⟨(R u56 Z2671 56),Z6680,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3824,Z7414,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5397 u48 48) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1793 107),Z6040,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2954 121),Z6867,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4383 u42 42),(R (R Z7593 u28 28) u108 108),(R Z4383 u42 42),(R Z4383 u42 42)⟩⟩,⟨⟨Z1076,(R Z5514 u48 48),Z1076,Z1076⟩,⟨(R Z1974 u110 110),(R Z6280 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3325,Z7026,Z3325,Z3325⟩,⟨(R Z4887 u48 48),(R Z7757 u28 28),(R Z4887 u48 48),(R Z4887 u48 48)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5155 u20 20) u42 42) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5681 u45 45),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z6534 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z7258 u75 75),Z3614,Z3614⟩⟩,⟨⟨Z547,(R Z5315 u90 90),Z547,Z547⟩,⟨(R u1 Z1666 1),(R (R Z5842 u48 48) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,(R Z6731 u75 75),Z2719,Z2719⟩,⟨Z3866,(R Z7464 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z817 1),(R Z5430 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z6092,Z1830,Z1830⟩,⟨(R u57 Z3020 57),(R Z6891 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4667 u48 48),Z7637,(R Z4667 u48 48),(R Z4667 u48 48)⟩⟩,⟨⟨Z1115,(R (R Z5550 u42 42) u127 127),Z1115,Z1115⟩,⟨Z2067,Z6352,Z2067,Z2067⟩,⟨Z3375,Z7076,Z3375,Z3375⟩,⟨(R (R Z5069 u20 20) u84 84),(R Z7791 u108 108),(R (R Z5069 u20 20) u84 84),(R (R Z5069 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z5185 u20 20) u84 84),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1487,(R Z5707 u127 127),Z1487,Z1487⟩,⟨Z2607,Z6584,Z2607,Z2607⟩,⟨Z3661,Z7299,Z3661,Z3661⟩⟩,⟨⟨Z589,(R (R Z5339 u90 90) u127 127),Z589,Z589⟩,⟨(R Z1736 u42 42),Z5972,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2815 126),Z6795,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z4147 u20 20) u38 38) u84 84),(R Z7502 u28 28),(R (R (R Z4147 u20 20) u38 38) u84 84),(R (R (R Z4147 u20 20) u38 38) u84 84)⟩⟩,⟨⟨Z884,Z5452,Z884,Z884⟩,⟨Z1857,Z6150,Z1857,Z1857⟩,⟨(R Z3118 u108 108),Z6926,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R Z4784 u90 90),(R Z7695 u28 28),(R Z4784 u90 90),(R Z4784 u90 90)⟩⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5579,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,⟨Z3437,(R Z7131 u28 28),Z3437,Z3437⟩,(R (R Z5088 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5095 u20 20) u48 48) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z1177 87),(R Z5590 u45 45),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2226 107),Z6422,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3454,(R Z7148 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z302 7),(R Z5196 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1498,(R (R (R Z5716 u38 38) u42 42) u127 127),Z1498,Z1498⟩,⟨Z2613,Z6596,Z2613,Z2613⟩,⟨Z3689,(R Z7316 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5345 u48 48) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1743,Z5984,Z1743,Z1743⟩,⟨(R u56 Z2827 56),Z6807,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨(R (R Z4165 u20 20) u84 84),(R Z7512 u28 28),(R (R Z4165 u20 20) u84 84),(R (R Z4165 u20 20) u84 84)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5458 u38 38),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1867,Z6168,Z1867,Z1867⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6942 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4793 u90 90),Z7710,(R Z4793 u90 90),(R Z4793 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z5120 u20 20) u48 48) u84 84),Z35,Z35⟩,⟨(R u121 Z1276 121),(R (R Z5625 u45 45) u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z6464,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3522,(R Z7200 u75 75),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z389 1),(R Z5227 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1584 87),(R (R Z5763 u42 42) u45 45),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2658,Z6646,Z2658,Z2658⟩,⟨Z3778,Z7377,Z3778,Z3778⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1763,(R Z6016 u108 108),Z1763,Z1763⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6840 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,⟨(R (R Z4271 u38 38) u90 90),(R Z7562 u108 108),(R (R Z4271 u38 38) u90 90),(R (R Z4271 u38 38) u90 90)⟩⟩,⟨⟨(R Z1044 u23 23),Z5494,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6240,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6992 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨(R (R Z4852 u38 38) u48 48),(R Z7741 u28 28),(R (R Z4852 u38 38) u48 48),(R (R Z4852 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5140 u20 20) u38 38) u45 45) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1372,(R (R Z5653 u38 38) u42 42),Z1372,Z1372⟩,⟨Z2507,Z6508,Z2507,Z2507⟩,⟨Z3575,(R Z7242 u75 75),Z3575,Z3575⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5275 u42 42),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1646,(R (R Z5817 u45 45) u48 48),Z1646,Z1646⟩,⟨Z2680,(R Z6698 u108 108),Z2680,Z2680⟩,⟨Z3830,Z7438,Z3830,Z3830⟩⟩,⟨⟨Z758,(R (R Z5407 u90 90) u127 127),Z758,Z758⟩,⟨Z1819,Z6052,Z1819,Z1819⟩,⟨(R u121 Z2959 121),(R Z6874 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4515 u38 38) u42 42),Z7605,(R (R Z4515 u38 38) u42 42),(R (R Z4515 u38 38) u42 42)⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5520 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6304,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3335,(R Z7039 u75 75),Z3335,Z3335⟩,⟨(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z7768 u28 28),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R (R Z5170 u20 20) u45 45) u84 84),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5689 u48 48),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2560,(R Z6548 u28 28),Z2560,Z2560⟩,⟨Z3620,(R Z7263 u75 75),Z3620,Z3620⟩⟩,⟨⟨Z555,(R Z5322 u90 90),Z555,Z555⟩,⟨(R u65 Z1694 65),(R Z5856 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6749 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,Z7477,Z3882,Z3882⟩⟩,⟨⟨(R u65 Z845 65),Z5437,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1835,Z6114,Z1835,Z1835⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6896,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R (R Z4751 u20 20) u84 84),Z7654,(R (R Z4751 u20 20) u84 84),(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨Z1123,(R Z5564 u45 45),Z1123,Z1123⟩,⟨Z2083,Z6368,Z2083,Z2083⟩,⟨Z3386,Z7089,Z3386,Z3386⟩,⟨(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z7823 u108 108),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5102 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u56 Z1198 56),(R Z5597 u127 127),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6430,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3489,Z7166,Z3489,Z3489⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5208,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u126 Z1541 126),(R (R Z5730 u38 38) u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,Z6612,Z2632,Z2632⟩,⟨Z3706,(R Z7328 u108 108),Z3706,Z3706⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5352 u38 38) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1750,(R Z5992 u28 28),Z1750,Z1750⟩,⟨(R u56 Z2833 56),Z6812,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7518 u108 108),(R (R (R Z4187 u20 20) u84 84) u127 127),(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5467 u42 42),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R Z6188 u75 75),Z1871,Z1871⟩,⟨(R u126 Z3199 126),(R Z6955 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4809,(R Z7719 u108 108),Z4809,Z4809⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5125 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1282 u90 90),(R Z5630 u45 45),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2426 u43 43) u48 48),Z6476,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3530,(R (R Z7211 u75 75) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z421 65),(R Z5239 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1614,(R (R Z5768 u42 42) u48 48),Z1614,Z1614⟩,⟨Z2662,Z6656,Z2662,Z2662⟩,⟨Z3787,(R Z7392 u108 108),Z3787,Z3787⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z5380 u42 42) u90 90),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1771,Z6024,Z1771,Z1771⟩,⟨(R u57 Z2947 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4315,(R Z7578 u28 28),Z4315,Z4315⟩⟩,⟨⟨(R u87 Z1051 87),(R Z5502 u127 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1957,(R Z6256 u28 28),Z1957,Z1957⟩,⟨(R (R Z3315 u120 120) u127 127),Z7003,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,⟨(R Z4864 u42 42),(R Z7748 u28 28),(R Z4864 u42 42),(R Z4864 u42 42)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5144 u20 20) u38 38) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1391 u75 75),(R Z5659 u38 38),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u57 Z2516 57),Z6516,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3594,(R Z7247 u75 75),Z3594,Z3594⟩⟩,⟨⟨Z499,(R Z5288 u45 45),Z499,Z499⟩,⟨Z1653,(R Z5826 u45 45),Z1653,Z1653⟩,⟨Z2700,Z6710,Z2700,Z2700⟩,⟨Z3858,Z7443,Z3858,Z3858⟩⟩,⟨⟨Z803,(R Z5420 u38 38),Z803,Z803⟩,⟨Z1823,Z6060,Z1823,Z1823⟩,⟨(R u121 Z2963 121),(R Z6884 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4575 u42 42),Z7613,(R Z4575 u42 42),(R Z4575 u42 42)⟩⟩,⟨⟨Z1104,(R Z5531 u127 127),Z1104,Z1104⟩,⟨(R u7 Z1993 7),Z6328,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,(R (R Z7049 u75 75) u108 108),Z3352,Z3352⟩,⟨(R (R Z5061 u20 20) u84 84),(R Z7778 u108 108),(R (R Z5061 u20 20) u84 84),(R (R Z5061 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5174 u20 20) u48 48) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5694,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2584 u58 58),(R Z6566 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3637,(R Z7272 u75 75),Z3637,Z3637⟩⟩,⟨⟨Z564,(R (R Z5329 u38 38) u90 90),Z564,Z564⟩,⟨(R u65 Z1701 65),(R Z5868 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2767,(R Z6762 u75 75),Z2767,Z2767⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7484 u108 108),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5442 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,Z6126,Z1845,Z1845⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6900,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R (R (R Z4760 u20 20) u45 45) u84 84),Z7680,(R (R (R Z4760 u20 20) u45 45) u84 84),(R (R (R Z4760 u20 20) u45 45) u84 84)⟩⟩,⟨⟨Z1127,(R Z5568 u48 48),Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z6382,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,Z7101,Z3413,Z3413⟩,⟨(R (R (R (R Z5080 u20 20) u45 45) u84 84) u90 90),Z7835,(R (R (R (R Z5080 u20 20) u45 45) u84 84) u90 90),(R (R (R (R Z5080 u20 20) u45 45) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5108 u20 20) u48 48) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5604 u38 38),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2262,Z6440,Z2262,Z2262⟩,⟨Z3500,(R Z7179 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z338 7),(R Z5214 u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1557,(R Z5738 u38 38),Z1557,Z1557⟩,⟨Z2643,Z6626,Z2643,Z2643⟩,⟨Z3730,(R Z7349 u108 108),Z3730,Z3730⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z5357 u90 90),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1755,Z6000,Z1755,Z1755⟩,⟨(R u87 Z2864 87),(R Z6825 u108 108),(R u87 Z2864 87),(R u87 Z2864 87)⟩,⟨(R Z4211 u38 38),(R (R Z7527 u28 28) u108 108),(R Z4211 u38 38),(R Z4211 u38 38)⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5482 u45 45),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1902,(R Z6214 u75 75),Z1902,Z1902⟩,⟨(R u126 Z3204 126),Z6965,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4828 u42 42),(R Z7727 u108 108),(R Z4828 u42 42),(R Z4828 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5130 u20 20) u45 45) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5636 u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2488,Z6488,Z2488,Z2488⟩,⟨Z3548,(R Z7221 u75 75),Z3548,Z3548⟩⟩,⟨⟨(R Z436 u75 75),(R Z5247 u38 38),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1633,(R Z5774 u42 42),Z1633,Z1633⟩,⟨Z2666,Z6670,Z2666,Z2666⟩,⟨Z3805,Z7405,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5392 u45 45) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1789 u43 43),Z6032,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2951 121),(R Z6859 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4347,(R Z7590 u28 28),Z4347,Z4347⟩⟩,⟨⟨Z1058,(R Z5510 u38 38),Z1058,Z1058⟩,⟨Z1966,Z6270,Z1966,Z1966⟩,⟨Z3321,(R Z7023 u108 108),Z3321,Z3321⟩,⟨(R Z4879 u45 45),(R Z7753 u28 28),(R Z4879 u45 45),(R Z4879 u45 45)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z5151 u20 20) u42 42) u84 84),Z141,Z141⟩,⟨Z1427,(R Z5670 u42 42),Z1427,Z1427⟩,⟨(R u121 Z2541 121),Z6526,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R (R Z7255 u28 28) u75 75),Z3610,Z3610⟩⟩,⟨⟨(R Z518 u43 43),(R Z5306 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1658,(R (R Z5831 u45 45) u127 127),Z1658,Z1658⟩,⟨(R (R Z2715 u84 84) u120 120),Z6720,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3862,Z7455,Z3862,Z3862⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z5425,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1827,Z6080,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6888,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4645 u45 45) u127 127),Z7622,(R (R Z4645 u45 45) u127 127),(R (R Z4645 u45 45) u127 127)⟩⟩,⟨⟨Z1110,(R (R Z5543 u42 42) u45 45),Z1110,Z1110⟩,⟨Z2030,Z6342,Z2030,Z2030⟩,⟨Z3359,Z7067,Z3359,Z3359⟩,⟨(R (R (R Z5066 u20 20) u48 48) u84 84),Z7786,(R (R (R Z5066 u20 20) u48 48) u84 84),(R (R (R Z5066 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z5179 u20 20) u84 84),Z247,Z247⟩,⟨(R Z1473 u61 61),Z5700,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2598,Z6578,Z2598,Z2598⟩,⟨Z3647,(R (R Z7287 u75 75) u108 108),Z3647,Z3647⟩⟩,⟨⟨Z583,(R Z5334 u90 90),Z583,Z583⟩,⟨Z1715,(R Z5964 u75 75),Z1715,Z1715⟩,⟨(R u126 Z2803 126),(R Z6789 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R (R Z4135 u20 20) u84 84),(R Z7491 u28 28),(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨Z873,Z5448,Z873,Z873⟩,⟨Z1851,Z6138,Z1851,Z1851⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6922 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R (R Z4767 u20 20) u84 84) u127 127),(R Z7690 u28 28),(R (R (R Z4767 u20 20) u84 84) u127 127),(R (R (R Z4767 u20 20) u84 84) u127 127)⟩⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5575,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6400,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3427,(R Z7124 u108 108),Z3427,Z3427⟩,⟨(R (R (R Z5084 u20 20) u84 84) u90 90),(R Z7839 u108 108),(R (R (R Z5084 u20 20) u84 84) u90 90),(R (R (R Z5084 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1244 57),(R Z5612 u42 42),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2267 u43 43) u48 48),Z6450,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3506,(R Z7191 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z342 7),Z5222,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1574 u23 23),(R Z5745 u38 38),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2649,Z6636,Z2649,Z2649⟩,⟨Z3756,(R Z7360 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5365 u38 38) u45 45) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1759,Z6008,Z1759,Z1759⟩,⟨(R u56 Z2888 56),Z6834,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z4231,Z7537,Z4231,Z4231⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5487 u45 45) u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6226 u75 75),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3231,Z6980,Z3231,Z3231⟩,⟨(R Z4842 u48 48),(R Z7735 u28 28),(R Z4842 u48 48),(R Z4842 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5134 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1364 u28 28),Z5643,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6500,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3566,(R (R Z7238 u28 28) u75 75),Z3566,Z3566⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z5260 u38 38) u45 45),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1640,(R Z5781 u42 42),Z1640,Z1640⟩,⟨(R u56 Z2672 56),Z6682,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3826,Z7417,Z3826,Z3826⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5398 u48 48) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1799 107),Z6042,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2955 121),Z6869,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4391 u45 45),(R Z7594 u28 28),(R Z4391 u45 45),(R Z4391 u45 45)⟩⟩,⟨⟨Z1077,Z5515,Z1077,Z1077⟩,⟨(R Z1975 u110 110),Z6284,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3326,(R Z7031 u108 108),Z3326,Z3326⟩,⟨(R (R Z4888 u48 48) u127 127),(R (R Z7759 u28 28) u108 108),(R (R Z4888 u48 48) u127 127),(R (R Z4888 u48 48) u127 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (R Z5156 u20 20) u42 42) u84 84) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5685 u45 45),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),(R Z6536 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7259 u75 75),Z3615,Z3615⟩⟩,⟨⟨Z548,(R (R Z5316 u38 38) u90 90),Z548,Z548⟩,⟨(R u1 Z1668 1),(R Z5845 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2735,Z6733,Z2735,Z2735⟩,⟨Z3868,Z7468,Z3868,Z3868⟩⟩,⟨⟨(R u1 Z823 1),Z5431,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z6094,Z1831,Z1831⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4671 u48 48) u127 127),(R Z7639 u108 108),(R (R Z4671 u48 48) u127 127),(R (R Z4671 u48 48) u127 127)⟩⟩,⟨⟨Z1116,(R (R Z5559 u45 45) u48 48),Z1116,Z1116⟩,⟨(R (R Z2078 u72 72) u103 103),Z6354,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3378,(R Z7078 u108 108),Z3378,Z3378⟩,⟨(R (R Z5071 u20 20) u84 84),(R Z7792 u108 108),(R (R Z5071 u20 20) u84 84),(R (R Z5071 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1490,(R (R (R Z5709 u38 38) u42 42) u45 45),Z1490,Z1490⟩,⟨Z2608,(R Z6586 u108 108),Z2608,Z2608⟩,⟨Z3663,Z7301,Z3663,Z3663⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z5340 u90 90),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5974,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u126 Z2816 126),Z6797,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z4149 u20 20) u42 42) u84 84),Z7506,(R (R (R Z4149 u20 20) u42 42) u84 84),(R (R (R Z4149 u20 20) u42 42) u84 84)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5453 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1860,Z6160,Z1860,Z1860⟩,⟨(R Z3120 u108 108),(R Z6928 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨(R Z4785 u90 90),Z7699,(R Z4785 u90 90),(R Z4785 u90 90)⟩⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5580 u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6410 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3443,(R Z7135 u28 28),Z3443,Z3443⟩,(R (R Z5089 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5096 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,(R Z5591 u48 48),Z1182,Z1182⟩,⟨(R u107 Z2232 107),Z6424,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3469,Z7152,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5197 u38 38) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1499,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1499,Z1499⟩,⟨Z2619,Z6600,Z2619,Z2619⟩,⟨Z3690,(R Z7322 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z599,(R Z5346 u90 90),Z599,Z599⟩,⟨Z1744,Z5986,Z1744,Z1744⟩,⟨(R u56 Z2828 56),(R Z6808 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R (R Z4167 u20 20) u84 84),Z7514,(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5460 u38 38),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1868 u108 108),(R Z6172 u75 75),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6947,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4802 u38 38),Z7712,(R Z4802 u38 38),(R Z4802 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5121 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1277 121),(R Z5626 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u110 110),Z6468,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3524,(R Z7201 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z392 1),Z5231,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1590 87),(R (R Z5764 u42 42) u45 45),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2659,Z6650,Z2659,Z2659⟩,⟨Z3780,Z7383,Z3780,Z3780⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1764,Z6018,Z1764,Z1764⟩,⟨(R u57 Z2939 57),(R Z6841 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4275 u42 42) u90 90),Z7566,(R (R Z4275 u42 42) u90 90),(R (R Z4275 u42 42) u90 90)⟩⟩,⟨⟨(R Z1046 u23 23),Z5495,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1951,Z6244,Z1951,Z1951⟩,⟨(R u126 Z3302 126),(R Z6995 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R Z4853 u38 38),(R Z7742 u28 28),(R Z4853 u38 38),(R Z4853 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5141 u20 20) u38 38) u48 48) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1388 u75 75),(R (R Z5655 u38 38) u45 45),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u57 Z2509 57),Z6510,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7243 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5276 u42 42) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1649,(R (R Z5819 u45 45) u48 48),Z1649,Z1649⟩,⟨(R u56 Z2683 56),(R Z6700 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3833,Z7439,Z3833,Z3833⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z5411 u90 90) u127 127),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1820,Z6054,Z1820,Z1820⟩,⟨(R u121 Z2960 121),Z6876,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4547 u38 38),Z7606,(R Z4547 u38 38),(R Z4547 u38 38)⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5522 u42 42),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6308,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3337,(R Z7042 u75 75),Z3337,Z3337⟩,⟨(R (R Z5058 u20 20) u84 84),Z7770,(R (R Z5058 u20 20) u84 84),(R (R Z5058 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R (R Z5171 u20 20) u45 45) u84 84) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1447,(R Z5691 u48 48),Z1447,Z1447⟩,⟨Z2576,(R Z6550 u28 28),Z2576,Z2576⟩,⟨Z3632,(R Z7264 u75 75),Z3632,Z3632⟩⟩,⟨⟨Z557,(R (R Z5326 u90 90) u127 127),Z557,Z557⟩,⟨(R u65 Z1695 65),(R Z5859 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2751,(R Z6753 u75 75),Z2751,Z2751⟩,⟨Z3883,Z7478,Z3883,Z3883⟩⟩,⟨⟨(R u65 Z847 65),Z5438,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z6118,Z1836,Z1836⟩,⟨(R u121 Z3048 121),(R Z6897 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7656 u108 108),(R (R (R Z4752 u20 20) u84 84) u90 90),(R (R (R Z4752 u20 20) u84 84) u90 90)⟩⟩,⟨⟨Z1124,(R (R Z5565 u45 45) u127 127),Z1124,Z1124⟩,⟨(R (R (R Z2105 u42 42) u43 43) u45 45),Z6370,(R (R (R Z2105 u42 42) u43 43) u45 45),(R (R (R Z2105 u42 42) u43 43) u45 45)⟩,⟨Z3388,Z7090,Z3388,Z3388⟩,⟨(R (R (R Z5076 u20 20) u84 84) u90 90),Z7825,(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5104 u20 20) u38 38) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u56 Z1202 56),(R (R Z5598 u38 38) u42 42),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6432,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3491,(R Z7167 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z335 7),Z5209,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5732 u38 38) u48 48),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2634,(R Z6614 u108 108),Z2634,Z2634⟩,⟨Z3725,Z7337,Z3725,Z3725⟩⟩,⟨⟨Z644,(R (R Z5353 u42 42) u90 90),Z644,Z644⟩,⟨Z1752,Z5994,Z1752,Z1752⟩,⟨Z2836,Z6813,Z2836,Z2836⟩,⟨(R Z4191 u90 90),Z7520,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z917,(R Z5468 u42 42),Z917,Z917⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6192 u75 75),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u126 Z3200 126),Z6957,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R Z4816 u42 42),Z7721,(R Z4816 u42 42),(R Z4816 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1296,(R (R Z5631 u45 45) u127 127),Z1296,Z1296⟩,⟨(R (R Z2427 u43 43) u45 45),(R Z6480 u108 108),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,⟨Z3545,(R Z7213 u75 75),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z422 65),Z5242,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5770 u42 42) u48 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2663,(R Z6660 u108 108),Z2663,Z2663⟩,⟨Z3789,(R Z7393 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R (R (R Z5381 u42 42) u90 90) u127 127),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1777,Z6026,Z1777,Z1777⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6846 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4321,Z7582,Z4321,Z4321⟩⟩,⟨⟨(R u87 Z1053 87),(R Z5505 u127 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1960,Z6260,Z1960,Z1960⟩,⟨Z3317,(R Z7005 u108 108),Z3317,Z3317⟩,⟨(R Z4866 u42 42),(R Z7749 u28 28),(R Z4866 u42 42),(R Z4866 u42 42)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z5147 u20 20) u38 38) u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1392 u75 75),(R (R Z5664 u42 42) u45 45),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u57 Z2518 57),(R Z6518 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R (R Z7251 u28 28) u75 75),Z3596,Z3596⟩⟩,⟨⟨Z514,(R (R Z5291 u45 45) u127 127),Z514,Z514⟩,⟨Z1654,(R (R Z5827 u45 45) u127 127),Z1654,Z1654⟩,⟨Z2706,Z6713,Z2706,Z2706⟩,⟨Z3859,(R Z7447 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R Z5421 u42 42),(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨Z1824,Z6068,Z1824,Z1824⟩,⟨(R u121 Z2964 121),Z6885,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4583 u42 42),Z7618,(R Z4583 u42 42),(R Z4583 u42 42)⟩⟩,⟨⟨Z1105,(R (R Z5534 u38 38) u45 45),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6332,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z7059,Z3353,Z3353⟩,⟨(R (R (R Z5062 u20 20) u38 38) u84 84),Z7782,(R (R (R Z5062 u20 20) u38 38) u84 84),(R (R (R Z5062 u20 20) u38 38) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5176 u20 20) u48 48) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5696,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6568 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3642,(R Z7278 u75 75),Z3642,Z3642⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z5330 u42 42) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1703 65),(R Z5871 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2769,Z6773,Z2769,Z2769⟩,⟨(R (R (R Z4125 u20 20) u84 84) u90 90),(R Z7485 u108 108),(R (R (R Z4125 u20 20) u84 84) u90 90),(R (R (R Z4125 u20 20) u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5443 u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R Z6130 u28 28),Z1847,Z1847⟩,⟨Z3071,(R Z6911 u75 75),Z3071,Z3071⟩,⟨(R (R (R Z4761 u20 20) u48 48) u84 84),(R Z7682 u108 108),(R (R (R Z4761 u20 20) u48 48) u84 84),(R (R (R Z4761 u20 20) u48 48) u84 84)⟩⟩,⟨⟨Z1128,(R Z5570 u48 48),Z1128,Z1128⟩,⟨(R u121 Z2119 121),(R Z6386 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,Z7112,Z3422,Z3422⟩,⟨(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),Z7836,(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5109 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,(R (R Z5609 u42 42) u45 45),Z1235,Z1235⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),Z6442,(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,⟨Z3501,(R Z7182 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z339 7),Z5217,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1560,(R Z5739 u38 38),Z1560,Z1560⟩,⟨Z2645,Z6628,Z2645,Z2645⟩,⟨Z3732,(R Z7353 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5358 u90 90),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1756,Z6002,Z1756,Z1756⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z6829 u28 28),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,⟨(R Z4215 u42 42),(R Z7529 u28 28),(R Z4215 u42 42),(R Z4215 u42 42)⟩⟩,⟨⟨(R Z943 u23 23),(R Z5483 u45 45),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1903,(R Z6216 u75 75),Z1903,Z1903⟩,⟨(R u126 Z3206 126),(R Z6967 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4831 u48 48),(R Z7728 u108 108),(R Z4831 u48 48),(R Z4831 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,(R (R Z5637 u48 48) u127 127),Z1341,Z1341⟩,⟨Z2489,Z6492,Z2489,Z2489⟩,⟨Z3550,(R Z7227 u75 75),Z3550,Z3550⟩⟩,⟨⟨Z440,(R Z5248 u42 42),Z440,Z440⟩,⟨Z1637,(R Z5777 u42 42),Z1637,Z1637⟩,⟨(R u56 Z2667 56),Z6672,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3806,(R Z7407 u108 108),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5395 u45 45) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1790 u43 43),(R Z6036 u75 75),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2952 121),Z6864,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4355,(R Z7591 u28 28),Z4355,Z4355⟩⟩,⟨⟨Z1067,(R Z5511 u42 42),Z1067,Z1067⟩,⟨(R Z1971 u110 110),Z6272,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3322,Z7024,Z3322,Z3322⟩,⟨(R Z4881 u45 45),(R Z7754 u28 28),(R Z4881 u45 45),(R Z4881 u45 45)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5152 u20 20) u42 42) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1430,(R (R Z5671 u42 42) u127 127),Z1430,Z1430⟩,⟨(R u121 Z2542 121),Z6530,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R (R Z7256 u28 28) u75 75),Z3611,Z3611⟩⟩,⟨⟨(R Z519 u43 43),(R Z5313 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1659,(R (R Z5834 u45 45) u127 127),Z1659,Z1659⟩,⟨(R (R Z2717 u84 84) u120 120),Z6725,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3863,(R Z7457 u108 108),Z3863,Z3863⟩⟩,⟨⟨Z811,Z5427,Z811,Z811⟩,⟨Z1828,Z6082,Z1828,Z1828⟩,⟨Z3018,Z6889,Z3018,Z3018⟩,⟨(R Z4651 u48 48),(R Z7627 u108 108),(R Z4651 u48 48),(R Z4651 u48 48)⟩⟩,⟨⟨Z1113,(R (R Z5544 u42 42) u48 48),Z1113,Z1113⟩,⟨(R u56 Z2036 56),Z6348,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3372,(R Z7072 u28 28),Z3372,Z3372⟩,⟨(R (R Z5067 u20 20) u84 84),(R Z7787 u108 108),(R (R Z5067 u20 20) u84 84),(R (R Z5067 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5181 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1479,(R Z5701 u127 127),Z1479,Z1479⟩,⟨Z2602,Z6580,Z2602,Z2602⟩,⟨Z3649,(R (R Z7288 u75 75) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z584,(R Z5335 u90 90),Z584,Z584⟩,⟨(R (R Z1734 u38 38) u42 42),Z5968,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 Z2806 126),Z6791,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R (R Z4139 u20 20) u84 84),Z7495,(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨Z881,Z5449,Z881,Z881⟩,⟨Z1854,Z6142,Z1854,Z1854⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6923,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨Z4771,(R Z7691 u28 28),Z4771,Z4771⟩⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5576 u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u121 Z2126 121),Z6404,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,Z7126,Z3428,Z3428⟩,⟨(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z7844 u108 108),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5116 u20 20) u38 38) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1245 57),(R Z5613 u42 42),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,Z6452,Z2334,Z2334⟩,⟨Z3517,(R Z7196 u75 75),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z343 7),Z5223,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1579 u23 23),(R (R Z5752 u38 38) u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2651,(R Z6638 u108 108),Z2651,Z2651⟩,⟨Z3757,Z7364,Z3757,Z3757⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1760,Z6010,Z1760,Z1760⟩,⟨(R u56 Z2897 56),Z6837,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z4239,Z7552,Z4239,Z4239⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5488 u48 48),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6232 u75 75),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6986,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨Z4843,(R Z7736 u28 28),Z4843,Z4843⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5136 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1365 u28 28),(R Z5646 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6502,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3568,(R Z7239 u75 75),Z3568,Z3568⟩⟩,⟨⟨Z470,(R (R Z5269 u42 42) u45 45),Z470,Z470⟩,⟨Z1642,(R (R Z5782 u42 42) u127 127),Z1642,Z1642⟩,⟨Z2674,Z6686,Z2674,Z2674⟩,⟨Z3827,(R Z7419 u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5401 u48 48) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1805 107),Z6044,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2956 121),(R Z6870 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4419 u127 127),(R Z7595 u28 28),(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩,⟨⟨Z1079,Z5516,Z1079,Z1079⟩,⟨(R Z1976 u110 110),Z6288,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3327,(R Z7033 u108 108),Z3327,Z3327⟩,⟨Z4894,(R (R Z7763 u28 28) u108 108),Z4894,Z4894⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R (R Z5165 u20 20) u45 45) u48 48) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1443 u90 90),(R (R Z5686 u45 45) u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u121 Z2550 121),(R Z6538 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,(R Z7260 u75 75),Z3616,Z3616⟩⟩,⟨⟨Z550,(R (R Z5317 u42 42) u90 90),Z550,Z550⟩,⟨(R u1 Z1672 1),(R (R Z5846 u48 48) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6734,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,(R Z7470 u108 108),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z828 1),(R Z5433 u42 42),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1832,Z6100,Z1832,Z1832⟩,⟨(R u57 Z3029 57),Z6893,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4679,Z7641,Z4679,Z4679⟩⟩,⟨⟨Z1118,(R Z5560 u45 45),Z1118,Z1118⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6356,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3382,Z7081,Z3382,Z3382⟩,⟨(R (R (R Z5072 u20 20) u84 84) u127 127),Z7796,(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R (R Z5072 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5188 u20 20) u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1495,(R (R (R Z5710 u38 38) u42 42) u48 48),Z1495,Z1495⟩,⟨Z2610,(R Z6588 u108 108),Z2610,Z2610⟩,⟨Z3665,(R Z7303 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z5341 u38 38) u90 90),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5976,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u126 Z2818 126),Z6800,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R (R Z4151 u20 20) u42 42) u84 84),Z7507,(R (R (R Z4151 u20 20) u42 42) u84 84),(R (R (R Z4151 u20 20) u42 42) u84 84)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5454 u38 38) u42 42),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1863,Z6162,Z1863,Z1863⟩,⟨(R Z3121 u108 108),Z6937,(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨(R (R Z4788 u38 38) u90 90),Z7704,(R (R Z4788 u38 38) u90 90),(R (R Z4788 u38 38) u90 90)⟩⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5583 u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6412 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3445,Z7139,Z3445,Z3445⟩,(R (R (R Z5091 u20 20) u38 38) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32126 ok32126)
