import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s40131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 747682205907861530) (lf 57349)) (node (lf 12013854883) (lf 9150539907251877609496) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 9150593983432754987092) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 7453367386077380771848) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 684626317392527492) (lf 819738704125280280) (lf 7305793446681575456800) (lf 684626317392527492)) (node (lf 59926672416805) (lf 125355869110316) (lf 59926672416805) (lf 59926672416805)) (node (lf 927853687049044106) (lf 134700912082966) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 7305649320498383061004) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 14630469643) (lf 882806693175001126) (lf 5436219409)) (node (lf 3691405331) (lf 123158724870216) (lf 3691405331) (lf 3691405331)) (node (lf 14698569923) (lf 134701986283568) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 7010483405318030360596) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 981901276059746388) (lf 111063023091786) (lf 85232590957989897410068490)) (node (lf 34638576148511) (lf 8486457139288823463994) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 6051225685288554807304) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 909815090625380374) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597573) (lf 3539303) (lf 8781442897289941483546) (lf 1597573)) (node (lf 125355399856260) (lf 12885426216) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377182341) (lf 1103463281693196296) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892553) (lf 6051198665889813790732) (lf 1892553) (lf 1892553))) (node (node (lf 5167751181) (lf 1138728) (lf 7453232293481722200100) (lf 5167751181)) (node (lf 130303739076749) (lf 8265060173910305767468) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 134702523695130) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 7010555458514021908492) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 1138794) (lf 909818390100131878) (lf 12013756563)) (node (lf 101717107957927) (lf 14227947604) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005383) (lf 134703462613062) (lf 14967005383) (lf 14967005383)) (node (lf 3178773) (lf 8191093040436098662420) (lf 3178773) (lf 3178773))) (node (node (lf 1279072873453092876) (lf 1117015861950873696) (lf 107758045757508) (lf 1279072873453092876)) (node (lf 12819325087) (lf 9150539929242110165056) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 720650712538939400) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 882798990016725014) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 8781559990880253329434) (lf 1409392645)) (node (lf 1035927981061849222) (lf 981886979388424232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 1103512759717183496) (lf 13893181639) (lf 13893181639)) (node (lf 7315742821) (lf 792710503452557324) (lf 7315742821) (lf 7315742821))) (node (node (lf 253963) (lf 125353386082344) (lf 882806693040783396) (lf 253963)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 134700912541728) (lf 5302214727) (lf 5302214727)) (node (lf 1007723) (lf 909804095912099852) (lf 1007723) (lf 1007723))) (node (node (lf 30238650343447) (lf 100064887128118) (lf 909820588586516522) (lf 30238650343447)) (node (lf 136352328261784) (lf 16643981418) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691792317210304249880) (lf 7305541231908302716936) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3473693) (lf 792714903646765076) (lf 3473693) (lf 3473693))) (node (node (lf 12819095707) (lf 102264782405656) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171377) (lf 8412670170690432434248) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944727638820388896) (lf 7305658325498614562824) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293515) (lf 909835981346619414) (lf 3293515) (lf 3293515)))) (node (node (node (lf 73735) (lf 3441021) (lf 7305676353091263610912) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1117004865827602472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12101460473106039078920) (lf 1103512759985618956) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1648378493627121710) (lf 8781343810401557757964) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1433735) (lf 12214919222) (lf 909817290588504100) (lf 1433735)) (node (lf 35737416572945) (lf 125356808634426) (lf 35737416572945) (lf 35737416572945)) (node (lf 101553310987325458780586000) (lf 1103486373450989606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1818814) (lf 6051225691885624573972) (lf 1818814) (lf 1818814))) (node (node (lf 48930482233353) (lf 954873081494143048) (lf 7453376415266868084784) (lf 48930482233353)) (node (lf 855787295844221098) (lf 8486457137089800208438) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 990912328639266970) (lf 666607517010395144) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 81369766690836) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454609) (lf 8412535036313332006936) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 1117002666804592712) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7453277314084833198088) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 720660608143589402) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548869) (lf 3514795) (lf 828755800259641370) (lf 548869)) (node (lf 8338730055520019054755) (lf 1116976278525526040) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 8486511200076538052698) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007367) (lf 891787498379329544) (lf 15504007367) (lf 15504007367))) (node (node (lf 900803498022609030) (lf 918817895927611416) (lf 7453376406470775062560) (lf 900803498022609030)) (node (lf 97318390292645) (lf 7527091331768779194412) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 134701985955862) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 6272640659568023879692) (lf 1007699) (lf 1007699))) (node (node (lf 10805715081) (lf 15033171979) (lf 101166210547750) (lf 10805715081)) (node (lf 12550824099) (lf 136352864600136) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 134703731900490) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 720657309608706068) (lf 3326217) (lf 3326217))) (node (node (lf 981871590588432522) (lf 1035944471588290644) (lf 12348751952) (lf 981871590588432522)) (node (lf 106115691405495) (lf 1116994970223198266) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 7010456377123196321800) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 101166075904022) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3457387) (lf 101165405241370) (lf 1204363)) (node (lf 56627600613411) (lf 14630469672) (lf 56627600613411) (lf 56627600613411)) (node (lf 8412670170696942895236) (lf 1103472077786349576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711983305) (lf 828743704692031500) (lf 16711983305) (lf 16711983305))) (node (node (lf 112711552868493) (lf 102263909990440) (lf 7010528450110397169700) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 8265096202707324796972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 909811794976522266) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 792710506137124876) (lf 2040053) (lf 2040053))) (node (node (lf 5704425491) (lf 837769595577647158) (lf 828759099868315690) (lf 5704425491)) (node (lf 104465954169010) (lf 126458467762266) (lf 104465954169010) (lf 104465954169010)) (node (lf 1818822) (lf 16442392656) (lf 1818822) (lf 1818822)) (node (lf 3227927) (lf 7305658332095684329492) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 126453166194790) (lf 108857557385286) (lf 2214846487)) (node (lf 1581121) (lf 9150593972437638709312) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 828752500516749320) (lf 14967070879) (lf 14967070879)) (node (lf 3227973) (lf 891809487940616214) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 828752502127362080) (lf 4630814725)) (node (lf 22542605918217) (lf 1008911876090232872) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 134699569823756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 1071933684510277644) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 9060565032) (lf 101166076330020) (lf 647199)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1103478676735262756) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 693635708220522516) (lf 893021) (lf 893021))) (node (node (lf 10256632915856673923078) (lf 1026922978950807610) (lf 909828291610361904) (lf 10256632915856673923078)) (node (lf 11585104751532957909034) (lf 8265042165009354391606) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 8781280757807751200776) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244321) (lf 101165002588180) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (node (lf 869299194305118384) (lf 8265123239698251857992) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095008) (lf 6494019600652427411464) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490125) (lf 111056580591638) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122439) (lf 3383707) (lf 7305703374689027883040) (lf 1122439)) (node (lf 783720904639398026) (lf 1026943867054456872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13490495625) (lf 1103472078591655956) (lf 13490495625) (lf 13490495625)) (node (lf 1958095) (lf 6493974566855176880140) (lf 1958095) (lf 1958095))) (node (node (lf 1695919) (lf 12482723851) (lf 999889283538616356) (lf 1695919)) (node (lf 11215908654132681310224) (lf 109964048269376) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12396644407632368042000) (lf 134701315194918) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 1026930675532202056) (lf 909823887658270768) (lf 101715094446217)) (node (lf 855786745484361882) (lf 8486511180285328752694) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869909) (lf 738665108095549448) (lf 6241869909) (lf 6241869909)) (node (lf 3244331) (lf 765696601867108374) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453079184) (lf 9150449835259330035736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235342531) (lf 9150566957436944203852) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426148) (lf 891813890416492552) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342681) (lf 6493992588950267789338) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 765696604417376282) (lf 286739)) (node (lf 10773096719422698307588) (lf 918828887084204072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125907840311491) (lf 8486529217773582450784) (lf 125907840311491) (lf 125907840311491)) (node (lf 15503777959) (lf 8191264170624869285896) (lf 15503777959) (lf 15503777959))) (node (node (lf 352267) (lf 1008889888475185176) (lf 909815091565248544) (lf 352267)) (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 134703730999318) (lf 59928551710789) (lf 59928551710789)) (node (lf 111830139851395718072385586) (lf 747674509326467084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 15301640203) (lf 7453340380972290916390) (lf 1204243)) (node (lf 34638307680279) (lf 125358016593996) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762974726248130400518164) (lf 134706147819630) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453))) (node (node (lf 2214813717) (lf 1008926172627337306) (lf 909831583702794302) (lf 2214813717)) (node (lf 106115691372703) (lf 8265042170506912530496) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 693629115311538184) (lf 15101321435) (lf 15101321435)) (node (lf 3244351) (lf 90165859352598) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3244399) (lf 7305793443383040573466) (lf 1597587)) (node (lf 56628540137507) (lf 868392) (lf 56628540137507) (lf 56628540137507)) (node (lf 43435608825923) (lf 134702523547656) (lf 43435608825923) (lf 43435608825923)) (node (lf 59930565173291) (lf 7453151215494289850380) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 7527046280383705464964) (lf 112159246352424) (lf 8781415881189735350308) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 8486484153190006341676) (lf 3288719403) (lf 3288719403)) (node (lf 1062970472097464460) (lf 134700509888538) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121147447) (lf 7453340366678639755276) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235091) (lf 954863185621057590) (lf 792726998811541546) (lf 117108257235091)) (node (lf 106115288719513) (lf 126458870415456) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 5460866824533992112136) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490073) (lf 6494019607249497178132) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 837753097467265048) (lf 122052099637328) (lf 4228112411)) (node (lf 1441187619047604256) (lf 8043699260418551283784) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690018385) (lf 738665111048454152) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 111063023042582) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 738678305724858400) (lf 13221568645)) (node (lf 1333088032240467976) (lf 918844280247222312) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 40136939708425) (lf 1103473177566429196) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941677) (lf 6493947545257412608012) (lf 1941677) (lf 1941677))) (node (node (lf 1187975) (lf 11543863340) (lf 7453340379872779288612) (lf 1187975)) (node (lf 16040452267) (lf 12214681654) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1103490771363348516) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 765693303332192276) (lf 2007229) (lf 2007229))) (node (node (lf 13745439023113) (lf 1116994971498381370) (lf 7231979457584931782704) (lf 13745439023113)) (node (lf 105016045559979) (lf 7822338321638029361206) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350219) (lf 6051198663690790535176) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227941) (lf 882786896194338836) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293657) (lf 126454038577176) (lf 53330676293657) (lf 53330676293657)) (node (lf 869298094524989600) (lf 9150566955237920948296) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6913040483) (lf 7453250292487068925960) (lf 6913040483) (lf 6913040483)) (node (lf 3260753) (lf 6051252716781923729434) (lf 3260753) (lf 3260753)))) (node (node (node (lf 40134926016521) (lf 100064618266635) (lf 882806692772347936) (lf 40134926016521)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 134702523645972) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958125) (lf 7305631306099873546252) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 12886040640) (lf 7453250308979743342630) (lf 2214731789)) (node (lf 106114751766673) (lf 123158187999296) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586579) (lf 1103492970789290026) (lf 6107586579) (lf 6107586579)) (node (lf 3260675) (lf 7453178241490100633620) (lf 3260675) (lf 3260675))) (node (node (lf 101165808427156) (lf 954875280517398604) (lf 909831590682116158) (lf 101165808427156)) (node (lf 105565801365676) (lf 7822320309438543102010) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321741) (lf 855758700152012808) (lf 6510321741) (lf 6510321741)) (node (lf 3522861) (lf 891797393312530454) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 9150485864056349065240) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8486529206778466173004) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 999900281473581064) (lf 15369789637) (lf 15369789637)) (node (lf 3473755) (lf 7453223280784909303834) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 7305703371390492999706) (lf 1106053)) (node (lf 125905692565637) (lf 94565113888808) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 1117018059967381604) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1071931485487562760) (lf 1892581) (lf 1892581))) (node (node (lf 1400971) (lf 1116976279532273688) (lf 6272640672762163413028) (lf 1400971)) (node (lf 130304007577765) (lf 8412616112101741101100) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 720660610626617370) (lf 59928820162573) (lf 59928820162573)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 15436177510) (lf 882796792335859750) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 119860995244116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653364884) (lf 1103492972534120516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 2214764557) (lf 119856096428122) (lf 891820483728162884) (lf 2214764557)) (node (lf 105015911309487) (lf 7822338327135587500096) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843423) (lf 828750301493461000) (lf 1843423) (lf 1843423)) (node (lf 3375425) (lf 91264834125846) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3482023) (lf 891797394520850458) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1008906378532012072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 1103492968507588616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 109412288176133265261609034) (lf 8781316788803793485836) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 139271) (lf 119855827861544) (lf 7305703376888051138596) (lf 139271)) (node (lf 3154468903) (lf 1026915280154820652) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 1103489671583268896) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 882782498684698636) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 116558434312338) (lf 1008906381418037302) (lf 7305793452179133595690) (lf 116558434312338)) (node (lf 105565532897432) (lf 15301689444) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526963769417) (lf 6051162634893771505672) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326235) (lf 765693305882492948) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 1116976278524985368) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 918844282260521032) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332287299617) (lf 6272640657369000624136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490121) (lf 999903577189629974) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 7453232291282698944544) (lf 11074183301)) (node (lf 58827831877675) (lf 1117002666804314152) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852101) (lf 1103492968776024076) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 7305604284502109274124) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 94565113888779) (lf 891802891542118436) (lf 1302667)) (node (lf 1450033) (lf 112162668904506) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1103503965503078436) (lf 44535523156041) (lf 44535523156041)) (node (lf 134156258083004) (lf 909808493555531796) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 48929945346057) (lf 1008911876090232839) (lf 7305793455477668479024) (lf 48929945346057)) (node (lf 105015911276715) (lf 9150503894947532996662) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 7010429355525432049672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 909808493958610964) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454623) (lf 7527091320773662916632) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033746499) (lf 8486529204579442917448) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 828759097586614280) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 7010483408616565243930) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 10200743943) (lf 101165807894560) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 134700107169812) (lf 113813212455107) (lf 113813212455107)) (node (lf 15973843120) (lf 6272631652368769122316) (lf 15973843120) (lf 15973843120))) (node (node (lf 3288473609) (lf 14228185172) (lf 7305703377987562766374) (lf 3288473609)) (node (lf 864788446912544912) (lf 136352327729216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 1103486374122078256) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 6125039689778361270292) (lf 3514795) (lf 3514795))) (node (node (lf 3959676955) (lf 112159515033676) (lf 107764488208452) (lf 3959676955)) (node (lf 35738356244511) (lf 8486403096093294919738) (lf 35738356244511) (lf 35738356244511)) (node (lf 761933) (lf 74772159578120) (lf 761933) (lf 761933)) (node (lf 3309873) (lf 999883785980035094) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 8043735262827291246616) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 8265123246295321624660) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 7453340364479616499720) (lf 15906676901) (lf 15906676901)) (node (lf 3244383) (lf 828753601236353050) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 747682206444732442) (lf 90117)) (node (lf 15235080355) (lf 9150566928849641881624) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 8486529211176512684116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219142) (lf 882780299124572168) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7379382255801213173892) (lf 819738704393715736) (lf 7453367399271520305184) (lf 7379382255801213173892)) (node (lf 11068532859376786292772) (lf 126455380754476) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981897982156300426) (lf 134701180551190) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974931) (lf 7453223273088327909388) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 14630871130) (lf 891813892429758502) (lf 9731940489)) (node (lf 12550856883) (lf 125357748158536) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 134702926594110) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 7231844334202947633172) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 981901276328181844) (lf 111063023157322) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 8265123232001670463546) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 6125012661583527231496) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 87966836064278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3359083) (lf 891813891624452122) (lf 1204359)) (node (lf 1026915284114751620) (lf 13422362664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 134699301388296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711999689) (lf 6124985642184786214924) (lf 16711999689) (lf 16711999689))) (node (node (lf 81000834017446539126980612) (lf 100064618266664) (lf 747687703466000420) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 8412634126500250615852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 1103486372645683226) (lf 121509793849485) (lf 121509793849485)) (node (lf 991349) (lf 7305703363693911605260) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 16644104312) (lf 8191264187117543702566) (lf 14161240211)) (node (lf 105015777091751) (lf 136353669906516) (lf 105015777091751) (lf 105015777091751)) (node (lf 14899888326) (lf 134703462678598) (lf 14899888326) (lf 14899888326)) (node (lf 3195157) (lf 6494001592850987663380) (lf 3195157) (lf 3195157))) (node (node (lf 1279072873855746060) (lf 1117015862219309152) (lf 909835981749305414) (lf 1279072873855746060)) (node (lf 12819292335) (lf 8265123235300205346880) (lf 12819292335) (lf 12819292335)) (node (lf 1827035) (lf 720650713075810312) (lf 1827035) (lf 1827035)) (node (lf 3547567) (lf 909820588183601174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 84668301574170) (lf 2483134469)) (node (lf 1035927981531652230) (lf 1008908577555300392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503794375) (lf 666609718516678668) (lf 15503794375) (lf 15503794375)) (node (lf 7315742797) (lf 882782497342144524) (lf 7315742797) (lf 7315742797))) (node (node (lf 385035) (lf 125353654517800) (lf 891813892295540772) (lf 385035)) (node (lf 7449600047) (lf 109963377180726) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1103503965234642976) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 909804096448970764) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 918836587893719098) (lf 909820589123387434) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 7453115184498247565320) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3490077) (lf 792714904183635988) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 105563317338136) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171361) (lf 8486457146985404858440) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025212065) (lf 7453232278088559411208) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342667) (lf 108857020432406) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 3473789) (lf 7453250305681208459296) (lf 188423)) (node (lf 102816082665643) (lf 1008922871206674472) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512069) (lf 134700106694676) (lf 13490512069) (lf 13490512069)) (node (lf 1648378493358686254) (lf 6051252709085342334988) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695879) (lf 12214255627) (lf 8191264186018032074788) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 126456320278586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396576851988690042896) (lf 1103489671985922086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15973728446) (lf 6125012668180596998164) (lf 15973728446) (lf 15973728446))) (node (node (lf 10330573015638421438472) (lf 981894679258415176) (lf 891809488611885104) (lf 10330573015638421438472)) (node (lf 855787295844221082) (lf 9150539923744552026166) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999919527894007962) (lf 666607517547266056) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522857) (lf 1071938082557263892) (lf 3522857) (lf 3522857))) (node (node (lf 864779649745617040) (lf 8486322012608304431128) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15235326147) (lf 8412670172889455689804) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 792708306576998408) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178841) (lf 720660608680460314) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 7010528444612839030810) (lf 155659)) (node (lf 1351717) (lf 11543085096) (lf 1351717) (lf 1351717)) (node (lf 117111478853827) (lf 9150593986731289870426) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007335) (lf 891787498916200456) (lf 15504007335) (lf 15504007335))) (node (node (lf 1138699) (lf 954846692946640920) (lf 891800692518862880) (lf 1138699)) (node (lf 103915728511147) (lf 7822257251347178405932) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 16443179030) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 15033524320) (lf 999900283486847014) (lf 11879456905)) (node (lf 12550824083) (lf 116561923440716) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 16443179088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178765) (lf 720657310145576980) (lf 3178765) (lf 3178765))) (node (node (lf 981886983952621706) (lf 116555346771979) (lf 7453376422963449479230) (lf 981886983952621706)) (node (lf 106115691405487) (lf 7527172407557188288576) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393756454942) (lf 7305604282303086018568) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 882795691481792534) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3506539) (lf 7453340374375221149722) (lf 1335435)) (node (lf 30239724216359) (lf 15033172008) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 1103473177297993736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040009) (lf 7010429357724455305228) (lf 2040009) (lf 2040009))) (node (node (lf 112711552835717) (lf 105562176487464) (lf 7305676355290286866468) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 8412670155297269645356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 1103492969715548186) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007269) (lf 882806691430170636) (lf 2007269) (lf 2007269))) (node (node (lf 5704458261) (lf 900819990092513334) (lf 7231916403891613597738) (lf 5704458261)) (node (lf 101167352135846) (lf 14630600794) (lf 101167352135846) (lf 101167352135846)) (node (lf 14899888326) (lf 134705073340496) (lf 14899888326) (lf 14899888326)) (node (lf 3277079) (lf 7453232284685629177876) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 999907975236354118) (lf 4228128799)) (node (lf 35738356162593) (lf 9150611986836148224064) (lf 35738356162593) (lf 35738356162593)) (node (lf 1827023) (lf 7231862342004387381256) (lf 1827023) (lf 1827023)) (node (lf 3342661) (lf 909823886718533654) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 7231862355198526914592) (lf 9463472261)) (node (lf 26940786663433) (lf 1026926274868150312) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1103466580496564236) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 6051225687487578062860) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 9329000488) (lf 999900283352629284) (lf 647215)) (node (lf 16040468655) (lf 123157516910646) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 134702523777060) (lf 7449862223) (lf 7449862223)) (node (lf 1711434936395595868) (lf 720657306387398676) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10256632915856606773254) (lf 1035930178205564986) (lf 101166881570864) (lf 10256632915856606773254)) (node (lf 11585104751532957909018) (lf 8412616117599299239990) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 666607513118081032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277089) (lf 7453340371076686266388) (lf 3277089) (lf 3277089))) (node (node (lf 4362346521) (lf 119856968712216) (lf 4362346521) (lf 4362346521)) (node (lf 869299194305118368) (lf 8412697192288196706376) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101313184) (lf 828755799051681800) (lf 15101313184) (lf 15101313184)) (node (lf 3178833) (lf 999910174259494934) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 7453277327278972731424) (lf 1368199)) (node (lf 837765199746654346) (lf 123152416636968) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 110514207752328) (lf 1103473178103300116) (lf 110514207752328) (lf 110514207752328)) (node (lf 1958063) (lf 828750301761896460) (lf 1958063) (lf 1958063))) (node (node (lf 7600842271574581133446) (lf 12483387450) (lf 6494019617145101828134) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 112163071557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 1103512761730449446) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349897) (lf 1035937874518523976) (lf 8191264192615101841456) (lf 101715631349897)) (node (lf 12953559227) (lf 9150593966940080570422) (lf 12953559227) (lf 12953559227)) (node (lf 6241869901) (lf 747672307484508168) (lf 6241869901) (lf 6241869901)) (node (lf 3260715) (lf 792718200033984534) (lf 3260715) (lf 3260715))) (node (node (lf 8265006124671624741008) (lf 7822320290746845429784) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161633475) (lf 8412724216084984234060) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 909828288926007304) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359067) (lf 828752501724708890) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 765696604954247194) (lf 548883)) (node (lf 88255274378863047984037892) (lf 954857684640038952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182403) (lf 9150612004428334268512) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 8781559980984648679432) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 1026904286984699928) (lf 8191264183819008819232) (lf 614411)) (node (lf 103915460059277) (lf 7822320301741961707564) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 16442327062) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 6494019602851450667020) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 15301959780) (lf 855775194571587622) (lf 1543675923)) (node (lf 34638307581975) (lf 126457528238156) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 1103492972131467326) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326221) (lf 828752501322055700) (lf 3326221) (lf 3326221))) (node (node (lf 2214813709) (lf 1035947770123173978) (lf 909831584239665214) (lf 2214813709)) (node (lf 12953575607) (lf 8412616123096857378880) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195727) (lf 8781343808202534502408) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277119) (lf 101166210138134) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3285391) (lf 7453367395972985421850) (lf 1597603)) (node (lf 56628540203047) (lf 16643981352) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 1103486371437723656) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930564976683) (lf 666609716033650700) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 918828891648401546) (lf 112159514787880) (lf 828759099465662500) (lf 918828891648401546)) (node (lf 3288719399) (lf 8486511174787770613804) (lf 3288719399) (lf 3288719399)) (node (lf 8707854107422429315212) (lf 738678307671015456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 855760900383555596) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235077) (lf 954863185889493046) (lf 909828291207708714) (lf 117108257235077)) (node (lf 136902151184567) (lf 15033253984) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 630578716099051528) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522841) (lf 828755799856988180) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 864774695634141208) (lf 130849266401360) (lf 6375596059)) (node (lf 175926222913568) (lf 8265060189303468556360) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 738665111585325064) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 12348751894) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 6272640670563140157472) (lf 10000375941)) (node (lf 1333091880732491784) (lf 954873077803057192) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48933703852103) (lf 134702523580428) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 828747003226963980) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 837764098019508268) (lf 7305793448880598712356) (lf 1302673)) (node (lf 12819226791) (lf 136351656640566) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1103492970386636836) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 792714901499068436) (lf 1941725) (lf 1941725))) (node (node (lf 48929945346069) (lf 900825483422728199) (lf 7305766433879904206896) (lf 48929945346069)) (node (lf 105016045559963) (lf 8043699250522946633782) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 6124985639985762959368) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 882786896731209748) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919787536) (lf 10201415704) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 8486511190180933402696) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 765686708812726280) (lf 7181475939) (lf 7181475939)) (node (lf 3293521) (lf 6125039693076896153626) (lf 3293521) (lf 3293521)))) (node (node (node (lf 40134926082057) (lf 102263909990407) (lf 891813892027105312) (lf 40134926082057)) (node (lf 26941055131685) (lf 102266124582956) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1103486372243030036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960177) (lf 7453205258689818394636) (lf 16040960177) (lf 16040960177))) (node (node (lf 3288473613) (lf 13422878792) (lf 765703201487142950) (lf 3288473613)) (node (lf 12953460909) (lf 125357211287616) (lf 12953460909) (lf 12953460909)) (node (lf 1745107) (lf 134701583564842) (lf 1745107) (lf 1745107)) (node (lf 3318163) (lf 693635711844433940) (lf 3318163) (lf 3318163))) (node (node (lf 101165338624136) (lf 981896878281670732) (lf 104465953390654) (lf 101165338624136)) (node (lf 1564735) (lf 8043681238323460374586) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 882780298318888968) (lf 794717) (lf 794717)) (node (lf 3178801) (lf 909811792090447894) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 8043699234030272217112) (lf 2885984291) (lf 2885984291)) (node (lf 42336097181763) (lf 1026932872340865100) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789605) (lf 1071957875511640072) (lf 15369789605) (lf 15369789605)) (node (lf 3490139) (lf 738675007189975066) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 7453277323980437848090) (lf 1138821)) (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377247941) (lf 134701181263908) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999717) (lf 666609712141336588) (lf 16711999717) (lf 16711999717))) (node (node (lf 1663115) (lf 327687) (lf 828753601907441700) (lf 1663115)) (node (lf 103915728511117) (lf 900814490588217388) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1103469879971020826) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859763) (lf 765688907835981836) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 868359) (lf 891803991053746214) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 123159530176596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098995421161226388) (lf 134703328395332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260687) (lf 7453223277486374420500) (lf 3260687) (lf 3260687))) (node (node (lf 6241394709) (lf 1035951068658057312) (lf 891820484265033796) (lf 6241394709)) (node (lf 105015911309471) (lf 8265060184905422045248) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321375) (lf 7231844327605877866504) (lf 15101321375) (lf 15101321375)) (node (lf 3408193) (lf 91265370996758) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 909811792493494298) (lf 1409359877)) (node (lf 127005875298467) (lf 1116992771199516712) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106405347334) (lf 134699301863432) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288176133265261609002) (lf 693631310174011404) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 253969) (lf 119856096297000) (lf 7453277329477995986980) (lf 253969)) (node (lf 4228243499) (lf 9150611975841031946284) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 1103490771094913056) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583256) (lf 7453376395475658784780) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954846693886673028) (lf 1026920777309929483) (lf 882798991359115306) (lf 954846693886673028)) (node (lf 136352328261814) (lf 136354743648356) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 6272523563778688778248) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375389) (lf 765693306419363860) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 94568200896536) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 9150503904843137646664) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 6494001586253917896712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162443) (lf 909834881834975254) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 747685504442744864) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 954875276826345512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 134699570298892) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 7453178237092054122508) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 94567328989228) (lf 891802892078989348) (lf 1433739)) (node (lf 26941189365801) (lf 116560715481146) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412361) (lf 1103512761596231716) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040845503) (lf 81369229344788) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143619751945) (lf 918844280247222279) (lf 7453367408067613327408) (lf 18143619751945)) (node (lf 105015911276699) (lf 8043735279319965663286) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 7231790284410349322248) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 909808494495481876) (lf 3309863) (lf 3309863))) (node (node (lf 106113677861009) (lf 7822239225953552613400) (lf 106113677861009) (lf 106113677861009)) (node (lf 6644359235) (lf 1026930673317609544) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 7010555456314998652936) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 7231844337501482516506) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605869319544422404) (lf 10201653272) (lf 7305766425083811184672) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 116559775957036) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410416455883) (lf 134700107235348) (lf 120410416455883) (lf 120410416455883)) (node (lf 958547) (lf 828752500785184780) (lf 958547) (lf 958547))) (node (node (lf 5435957257) (lf 14227767307) (lf 7453277330577507614758) (lf 5435957257)) (node (lf 1466419) (lf 112163608428616) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 1103489672657010736) (lf 1794259) (lf 1794259)) (node (lf 3547567) (lf 6272613642368306118676) (lf 3547567) (lf 3547567))) (node (node (lf 6107389979) (lf 1117004865827602439) (lf 909835988728627270) (lf 6107389979)) (node (lf 35738356211759) (lf 900822187169611834) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 74772696449032) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 101165807435798) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 8265096191712208519192) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 8486484175180238897236) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 855758701360300040) (lf 15369543845) (lf 15369543845)) (node (lf 3277151) (lf 7231871359099246788634) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 8781397861293667696666) (lf 155653)) (node (lf 12013887651) (lf 8412724187497681911832) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1026937270387376212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 882780299661443080) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 900799099506311300) (lf 864774695634010119) (lf 882793493264105504) (lf 900799099506311300)) (node (lf 11068532859376786292748) (lf 11543593004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 981896882577490058) (lf 134701314785302) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 738667310071709708) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 15033171975) (lf 909828290939273254) (lf 10805715085)) (node (lf 12282388643) (lf 126457259802696) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 134703329247300) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 7305631310497920057364) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 1008922873824018516) (lf 999910180299456586) (lf 120409073868947)) (node (lf 11732417495893935505438) (lf 8486484160886587736122) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832804045) (lf 6272586614173472079880) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 765702099425329174) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3391851) (lf 909828290133966874) (lf 1335431)) (node (lf 125355869642884) (lf 13690830888) (lf 125355869642884) (lf 125355869642884)) (node (lf 7822338331541218279556) (lf 1103466580228128776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040037) (lf 6272559594774731063308) (lf 2040037) (lf 2040037))) (node (node (lf 95117487743109) (lf 100059182333963) (lf 747687704002871332) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 918828889097732140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 1103489671180615706) (lf 130305886871693) (lf 130305886871693)) (node (lf 958565) (lf 7453277316283856453644) (lf 958565) (lf 958565))) (node (node (lf 945853788618653843) (lf 16643981323) (lf 8781559997477323096102) (lf 945853788618653843)) (node (lf 105015642841255) (lf 123159932829786) (lf 105015642841255) (lf 105015642841255)) (node (lf 1818834) (lf 134703731048522) (lf 1818834) (lf 1818834)) (node (lf 3162391) (lf 828753600833699860) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1035953267949748324) (lf 909835982286176326) (lf 1302559)) (node (lf 12819292319) (lf 8486484164185122619456) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 6272631650169745866760) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 93463857414166) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3539315) (lf 1071941381092147226) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 102261695397928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777987) (lf 1103463281961631756) (lf 15503777987) (lf 15503777987)) (node (lf 7315742765) (lf 909804095509020684) (lf 7315742765) (lf 7315742765))) (node (node (lf 385031) (lf 126452897726504) (lf 909828290805055524) (lf 385031)) (node (lf 11879702699) (lf 112162400469046) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1103473179177041956) (lf 7449731147) (lf 7449731147)) (node (lf 1007675) (lf 8781559983183671934988) (lf 1007675) (lf 1007675))) (node (node (lf 10256524826167014998022) (lf 954865384644313146) (lf 8191264189316566958122) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 7527172402059630149686) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 630578719991365640) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 8781442893991406600212) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 954873079279550536) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101313244) (lf 747672310303211528) (lf 15101313244) (lf 15101313244)) (node (lf 3391821) (lf 108857557303318) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 3506557) (lf 828759099197227040) (lf 319495)) (node (lf 102815948431523) (lf 1026937269984591912) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 1103466581033435156) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 6125039685380314759180) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 12214951990) (lf 8781559996377811468324) (lf 1433759)) (node (lf 11215841098488869093392) (lf 12483117114) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502292496) (lf 1103492970520854566) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15973728446) (lf 6272586620770541846548) (lf 15973728446) (lf 15973728446))) (node (node (lf 88520954912905) (lf 1008916276754251848) (lf 891809489148756016) (lf 88520954912905)) (node (lf 855787295844155546) (lf 8486484158687564480566) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 693629111150755848) (lf 1810525) (lf 1810525)) (node (lf 3162411) (lf 999880487445659668) (lf 3162411) (lf 3162411))) (node (node (lf 1008894837821472912) (lf 7379562404179991855128) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624729795) (lf 8486457149184428113996) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 792708307113869320) (lf 1876069) (lf 1876069)) (node (lf 3227993) (lf 6125057707475405668378) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 7305676349792728727578) (lf 286731)) (node (lf 55528357437477) (lf 819749693805658152) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571876035) (lf 8486529214475047567450) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911047) (lf 909801896888844296) (lf 16040911047) (lf 16040911047))) (node (node (lf 106507) (lf 954846689523597323) (lf 891800693055733792) (lf 106507)) (node (lf 97318390292621) (lf 8264979109117012951084) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162635) (lf 134702925594646) (lf 59928820162635) (lf 59928820162635)) (node (lf 811059) (lf 7305658327697637818380) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 15301640199) (lf 1071957877524906022) (lf 11879587985)) (node (lf 837769598262853778) (lf 119860458373196) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632852) (lf 16443179096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149))) (node (node (lf 981886983751221386) (lf 116557561544788) (lf 891817185193279550) (lf 981886983751221386)) (node (lf 12953575611) (lf 7822320312737077985344) (lf 12953575611) (lf 12953575611)) (node (lf 1576312652513787934) (lf 7453178234893030866952) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162431) (lf 891802890870751254) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597579) (lf 3539307) (lf 855768597501820954) (lf 1597579)) (node (lf 56628003282983) (lf 15301640232) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670172896167501956) (lf 1103475376321282056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136354878750920) (lf 7231790286609372577804) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 774698310208405636) (lf 109960223064104) (lf 7453250307880231714852) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 954857686116761644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990904631520952460) (lf 909811795379175450) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 909828289194442764) (lf 2007253) (lf 2007253))) (node (node (lf 5704425477) (lf 900819990360948790) (lf 7305703380186586021930) (lf 5704425477)) (node (lf 104465954168998) (lf 136354072559706) (lf 104465954168998) (lf 104465954168998)) (node (lf 53332287332425) (lf 134706147213392) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293463) (lf 747678907372978196) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 136348770959466) (lf 111056580640842) (lf 6375612447)) (node (lf 175926223028272) (lf 1116998268758081600) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826975) (lf 7305649318299359805448) (lf 1826975) (lf 1826975)) (node (lf 3162439) (lf 96762392346646) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 7305649331493499338784) (lf 10000343173)) (node (lf 26940786647049) (lf 105560230330408) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 1103469879031496716) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 6125012663782550487052) (lf 1941733) (lf 1941733))) (node (node (lf 81605370723245044590002182) (lf 136348502523944) (lf 1071957877390688292) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 125356540198966) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 101166076616740) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 738671705165316116) (lf 2007277) (lf 2007277))) (node (node (lf 1253401) (lf 102261695397899) (lf 999900284157935664) (lf 1253401)) (node (lf 11585104751532957843482) (lf 8486403093894271664182) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 5682263782215928414216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326241) (lf 855765298966937620) (lf 3326241) (lf 3326241))) (node (node (lf 6509830169) (lf 123155503644696) (lf 6509830169) (lf 6509830169)) (node (lf 869299194305052832) (lf 8486484168583169130568) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101296800) (lf 7231889363602151653384) (lf 15101296800) (lf 15101296800)) (node (lf 3211601) (lf 1071967769371164694) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 792721500716531744) (lf 1630343)) (node (lf 837764100167843978) (lf 1117015860944044072) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663051) (lf 1103475377126588436) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7010483400919983849484) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 12886007872) (lf 828755801064947750) (lf 1187857)) (node (lf 11879702701) (lf 116561118134336) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 134702523826218) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 7231817312605183361044) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635262088) (lf 109960491778120) (lf 8781560002974881234992) (lf 828750302635262088)) (node (lf 12685107373) (lf 8486529194683838267446) (lf 12685107373) (lf 12685107373)) (node (lf 761947) (lf 792708304429301768) (lf 761947) (lf 761947)) (node (lf 3309867) (lf 101165404733462) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880453030032) (lf 8265042148516679974936) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15235375299) (lf 1008918473831350348) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 101164197216264) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 7231862351899992031258) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 8781415875692177211418) (lf 548899)) (node (lf 10773348923200854310916) (lf 1008900880973791272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 9150621011627589025888) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 74772696924168) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 1035911486239457304) (lf 8781559994178788212768) (lf 1155211)) (node (lf 103915728511141) (lf 8043681230626878980140) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710733) (lf 16442392598) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007251) (lf 828755799320117260) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 15436144742) (lf 7305793449980110340134) (lf 1812111379)) (node (lf 65425170161687) (lf 13691076684) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510330671253) (lf 134702925807678) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 7010501419716539875348) (lf 3162383) (lf 3162383))) (node (node (lf 6241394715) (lf 1035947770391609434) (lf 8191264200311683235902) (lf 6241394715)) (node (lf 12953575599) (lf 8486403099391829803072) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 6125039683181291503624) (lf 15101321435) (lf 15101321435)) (node (lf 3309887) (lf 882796790993436694) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7453376403172240179226) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 837769590141796392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027628456416746422278) (lf 1103489669972656136) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076801099) (lf 666609716570521612) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 918828891447050372) (lf 116557292929064) (lf 7010555471708161441828) (lf 918828891447050372)) (node (lf 4228259887) (lf 1008900881645305900) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097415308) (lf 1103472079396962336) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929))) (node (node (lf 83572884127876) (lf 981884783653765174) (lf 101166478983210) (lf 83572884127876)) (node (lf 136901614297241) (lf 136354475212896) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 5682227753418909384712) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 7010528441314304147476) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1008889885857480728) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 8412634141893413404744) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 8191093033839028895752) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 909831583300042774) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 828753601639006240) (lf 11074117765)) (node (lf 1400875) (lf 1008916274136809512) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1103489670241091596) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 7010456379322219577356) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 900814492802809900) (lf 882795692287361060) (lf 1433745)) (node (lf 16040452263) (lf 105565599039546) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 134701180911652) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 101165002047508) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768329) (lf 900825487650652224) (lf 7453340386469849055280) (lf 18143619768329)) (node (lf 103916399648923) (lf 8265060179407863906358) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 6493920521460625080328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 891794095449096212) (lf 3211559) (lf 3211559))) (node (node (lf 106113677910169) (lf 136349643374616) (lf 106113677910169) (lf 106113677910169)) (node (lf 4765294659) (lf 1008916274808094792) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 765686709349597192) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 6272613645666841002010) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79790579942186610048679940) (lf 126452897726475) (lf 909828290536620064) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1103489670777962516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958065) (lf 720652911562194956) (lf 1958065) (lf 1958065))) (node (node (lf 5435957261) (lf 13690830859) (lf 828759099599880230) (lf 5435957261)) (node (lf 11879686289) (lf 126456722931776) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 134701583630378) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 693635712381304852) (lf 3350935) (lf 3350935))) (node (node (lf 101165808427144) (lf 1008918476045942860) (lf 891820490707484740) (lf 101165808427144)) (node (lf 35738356244535) (lf 8265042167208377647162) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 891787497707847688) (lf 6241820749) (lf 6241820749)) (node (lf 3211569) (lf 84667764260886) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 8412634115505134338072) (lf 2886000675) (lf 2886000675)) (node (lf 46734143692867) (lf 9150611993433217990732) (lf 46734143692867) (lf 46734143692867)) (node (lf 125909316706469) (lf 7231979435594699227144) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539291) (lf 6272640667264605274138) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 792718202181648410) (lf 1204357)) (node (lf 125355869642914) (lf 12214255656) (lf 125355869642914) (lf 125355869642914)) (node (lf 117111747289221) (lf 134703328747588) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023753) (lf 5682263784414951669772) (lf 15504023753) (lf 15504023753))) (node (node (lf 1155085) (lf 1105960) (lf 7231871364596804927524) (lf 1155085)) (node (lf 130304007577741) (lf 9150485875051465343020) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 1103472078994309146) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1728691) (lf 765688908372852748) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1106026) (lf 891803991590617126) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 125358553464916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002017000365523092) (lf 134703328460868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 738671708118220820) (lf 3293455) (lf 3293455))) (node (node (lf 1279072873855795220) (lf 123152416636939) (lf 909834882237677636) (lf 1279072873855795220)) (node (lf 12819325111) (lf 9150503900445091135552) (lf 12819325111) (lf 12819325111)) (node (lf 15101321423) (lf 7305631303900850290696) (lf 15101321423) (lf 15101321423)) (node (lf 3440961) (lf 792726996127137814) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 909811793030365210) (lf 2483101701)) (node (lf 819750800901554310) (lf 864793387331960872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106338197510) (lf 134699301928968) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288167125515646877738) (lf 738667307118805004) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 385041) (lf 123154362794024) (lf 792723699739787300) (lf 385041)) (node (lf 7449468971) (lf 1116987273641803820) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 1103492970118201376) (lf 6376005711) (lf 6376005711)) (node (lf 206716307144792) (lf 891789697402585100) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 116558232961156) (lf 1026920779927552054) (lf 891806190077001770) (lf 116558232961156)) (node (lf 136351858475160) (lf 15435907174) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769369) (lf 6493884492663606050824) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391773) (lf 8781415872393642328084) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 7527046284777389129752) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 8043735289215570313288) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517664) (lf 828753600028393480) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195211) (lf 107757508788246) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 747685504979615776) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1008918473160097832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 134699570364428) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833839) (lf 693631313797922828) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 8191246171619522560036) (lf 1695883)) (node (lf 35737416622121) (lf 119859250413626) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 1103478676869480486) (lf 53331750395977) (lf 53331750395977)) (node (lf 1949918) (lf 81369766215700) (lf 1949918) (lf 1949918))) (node (node (lf 48930482233365) (lf 918844284475113544) (lf 882802289357127728) (lf 48930482233365)) (node (lf 105015911211163) (lf 8265096208204882935862) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 7305577260705321746440) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326247) (lf 8191264177221939052564) (lf 3326247) (lf 3326247))) (node (node (lf 123705863905425) (lf 8043600154838469885976) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 9150611991234194735176) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 7231916385199915925512) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 7305631313796454940698) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605869320014209030) (lf 10200743947) (lf 7453340377673756033056) (lf 79791760605869320014209030)) (node (lf 59926403964941) (lf 119858310889516) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410282221763) (lf 1103512760522489876) (lf 120410282221763) (lf 120410282221763)) (node (lf 958515) (lf 7010501415318493364236) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 14228217940) (lf 792724799788285990) (lf 3288604689)) (node (lf 3959873587) (lf 116561655005256) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 1103492971191943216) (lf 1728707) (lf 1728707)) (node (lf 3383707) (lf 6493974571253223391252) (lf 3383707) (lf 3383707))) (node (node (lf 50029859659795) (lf 1117004866834595916) (lf 108863999836230) (lf 50029859659795)) (node (lf 35738356211743) (lf 9150485882748046737466) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853205) (lf 1071931485487022088) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 855771894291628054) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 8412670144302153367576) (lf 15235063971) (lf 15235063971)) (node (lf 46734143692805) (lf 8412724220483030745172) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003074083391570215076) (lf 855758701897170952) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 7305658335394219212826) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 6494019610548032061466) (lf 286725)) (node (lf 15235113123) (lf 9150593950447406153752) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943860034904068) (lf 9150611997831264501844) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13208400238163494748198) (lf 7453376393276635529224) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 900803497552822404) (lf 900803497418096664) (lf 882793493800976416) (lf 900803497552822404)) (node (lf 11068532859376786243596) (lf 136350985551916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 981897982089117834) (lf 134701583253526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 738667310608580620) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 15033491552) (lf 101166210482214) (lf 11879456909)) (node (lf 12282388627) (lf 13422641224) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 134703463465030) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293449) (lf 7453205263087864905748) (lf 3293449) (lf 3293449))) (node (node (lf 837756402512576650) (lf 1008922874092453972) (lf 1071967774337515594) (lf 837756402512576650)) (node (lf 11732412989545260630046) (lf 981886980462428218) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008927827197329612) (lf 6493947543058389352456) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3440955) (lf 792723697592205334) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3441003) (lf 101165405175834) (lf 1597575)) (node (lf 1368103) (lf 14227767336) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1103469878763061256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876169) (lf 6493920523659648335884) (lf 1876169) (lf 1876169))) (node (node (lf 112709673787525) (lf 100064886702120) (lf 6494019616045590200356) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 9150503889449974857772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 1103490770692259866) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 792710505600253964) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 16644137080) (lf 91265371340838) (lf 1220629)) (node (lf 855785096552530086) (lf 125358956118106) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1720518) (lf 134703731114058) (lf 1720518) (lf 1720518)) (node (lf 3211543) (lf 7231871355800711905300) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 125353654567012) (lf 8191264204709729747014) (lf 2214846491)) (node (lf 7084410014100092207262) (lf 8412724209487914467392) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070927) (lf 6493992579054663139336) (lf 14967070927) (lf 14967070927)) (node (lf 3195205) (lf 882802288551657494) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 6272631663363885400096) (lf 4630683653)) (node (lf 26940786663461) (lf 1116994970222805032) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 666609718919331852) (lf 15503843527) (lf 15503843527)) (node (lf 7315693645) (lf 76971182833676) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 126453166161960) (lf 101166076264484) (lf 385055)) (node (lf 11879702695) (lf 116560447045686) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1103475378200330276) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 76971720179724) (lf 1007725) (lf 1007725))) (node (node (lf 10256632912558071889926) (lf 981886982677020730) (lf 8781559999676346351658) (lf 10256632912558071889926)) (node (lf 32439015923739) (lf 7822320307239519846454) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 630578720528236552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 909828289731313684) (lf 3178785) (lf 3178785))) (node (node (lf 999903581619609754) (lf 112160387203096) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115288670369) (lf 9150539933640156676168) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709958095008) (lf 747672310840082440) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440973) (lf 111056043720726) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 3539325) (lf 7231916398394055458848) (lf 581639)) (node (lf 6862972516324592599178) (lf 1117012562409111592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 1103469879568367636) (lf 13490512009) (lf 13490512009)) (node (lf 1958119) (lf 6272613637970259607564) (lf 1958119) (lf 1958119))) (node (node (lf 1695903) (lf 12483354682) (lf 90165859713060) (lf 1695903)) (node (lf 11215908654132681342992) (lf 136351925076026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502259728) (lf 134701315129382) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162371) (lf 6493947549655459119124) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349909) (lf 1008916277022687304) (lf 909823887121399856) (lf 101715631349909)) (node (lf 846779546229620890) (lf 8412724203990356328502) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321755) (lf 720650709317632008) (lf 6510321755) (lf 6510321755)) (node (lf 3195179) (lf 720660604922314774) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079192) (lf 8412580072309605793816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14161600707) (lf 9150539935839179931724) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426180) (lf 882806691161735176) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277145) (lf 6272631660065350516762) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 7453250302382673575962) (lf 548875)) (node (lf 55528088969221) (lf 837764092583575592) (lf 55528088969221) (lf 55528088969221)) (node (lf 117111747289283) (lf 1035947768177016922) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911015) (lf 909801897425715208) (lf 16040911015) (lf 16040911015))) (node (node (lf 221195) (lf 954846693215076376) (lf 909815091028377632) (lf 221195)) (node (lf 103915460059301) (lf 7527136367765052981292) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 134703328296982) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 7453232280287582666764) (lf 679987) (lf 679987))) (node (node (lf 792721505079361672) (lf 15301927012) (lf 7231979452087373643814) (lf 792721505079361672)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 134705074077790) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3244301) (lf 6272631656766815633428) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 1117009264881107028) (lf 891817185730150462) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 8043681241621995257920) (lf 106115691372719) (lf 106115691372719)) (node (lf 1576312102422429726) (lf 693629114774667272) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211583) (lf 909817289648668694) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335443) (lf 3162479) (lf 8191210137324945391642) (lf 1335443)) (node (lf 56628540153895) (lf 15435874344) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 1103478674856214536) (lf 1630279) (lf 1630279)) (node (lf 61030211084363) (lf 7305577262904345001996) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 918813498284261508) (lf 109960491499560) (lf 765702102512386084) (lf 918813498284261508)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 134700509823002) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147495) (lf 101164465651724) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981044251920580612) (lf 918834388870463542) (lf 7453277332776530870314) (lf 10182981044251920580612)) (node (lf 104465887019174) (lf 125359358771296) (lf 104465887019174) (lf 104465887019174)) (node (lf 66526963769429) (lf 134705073340504) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 747678907909849108) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 10200875032) (lf 999910174259544138) (lf 2080595991)) (node (lf 175926223028256) (lf 7822338331533634011208) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 7453223270889304653832) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 96762929217558) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 7453223284083444187168) (lf 11074084997)) (node (lf 1333091880732508196) (lf 1116998268757737512) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933166964805) (lf 1103472078054785036) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941709) (lf 6272586616372495335436) (lf 1941709) (lf 1941709))) (node (node (lf 1187979) (lf 11543085067) (lf 7305766427282834440228) (lf 1187979)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1103489671851704356) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 747678904554274836) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768341) (lf 102263910383674) (lf 1071957878195994672) (lf 18143619768341)) (node (lf 11585104749883086422042) (lf 9150485880549023481910) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 5903624711100845686792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195173) (lf 7453367392674450538516) (lf 3195173) (lf 3195173))) (node (node (lf 6510092321) (lf 125354526933016) (lf 6510092321) (lf 6510092321)) (node (lf 869299194036617376) (lf 981894677043822664) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859683) (lf 7305676339897124077576) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 5906235414) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 100064886702087) (lf 792721501253402656) (lf 1122313)) (node (lf 837765199679471754) (lf 136347495776296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50032947060803) (lf 1103478675661520916) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911023) (lf 7231844329804901122060) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 12885426187) (lf 7231889380094826070054) (lf 1140957193)) (node (lf 12953460911) (lf 119859653066816) (lf 12953460911) (lf 12953460911)) (node (lf 6107586627) (lf 1103489672254357546) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619))) (node (node (lf 87971199090824) (lf 1117002668079775816) (lf 96762929479728) (lf 87971199090824)) (node (lf 12953559213) (lf 7527172404258653405242) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 101164196741128) (lf 6510321749) (lf 6510321749)) (node (lf 3326251) (lf 855768595756695574) (lf 3326251) (lf 3326251))) (node (node (lf 1335331) (lf 8412616101106624823320) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 9150593979034708475980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382180388) (lf 101164197281800) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440987) (lf 7305649328194964455450) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 7231916395095520575514) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1026915279751708712) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 1117015860944126048) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071983720075411622) (lf 999873890375893000) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 83571944275992) (lf 87966836457504) (lf 1269899)) (node (lf 97318390243469) (lf 8265042159511796252716) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 134706147213334) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 7010528436916257636364) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 15435874315) (lf 882796791798988838) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 136353133035596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098999269653364932) (lf 1103490773510832196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3211535) (lf 7231862348601457147924) (lf 3211535) (lf 3211535))) (node (node (lf 1812111373) (lf 119853881704459) (lf 104459510874174) (lf 1812111373)) (node (lf 12953575583) (lf 9150485886046581620800) (lf 12953575583) (lf 12953575583)) (node (lf 15101321423) (lf 6272613635771236352008) (lf 15101321423) (lf 15101321423)) (node (lf 3350935) (lf 909818389160312854) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3342703) (lf 891797393983979546) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 954863182198259752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 1103490769484300296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 116557561364520) (lf 7231916400593078714404) (lf 139275)) (node (lf 7449485359) (lf 9150593961442522431532) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 134702523744288) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 7453367388276404027404) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954846693886673028) (lf 1008906381149601846) (lf 7453340383171314171946) (lf 954846693886673028)) (node (lf 136902151184537) (lf 126459138850916) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426865689) (lf 5903588682303826657288) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 7453250299084138692628) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 83569997578264) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 8486421118188385828936) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332555735073) (lf 8781388844198808289288) (lf 53332555735073) (lf 53332555735073)) (node (lf 3342663) (lf 104459510726678) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7305658338692754096160) (lf 13221601413)) (node (lf 32438613270563) (lf 1026930672914726952) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166964745) (lf 1103490769752735756) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 7231817308207136849932) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 918828891312324652) (lf 882795692824231972) (lf 1695889)) (node (lf 16040583343) (lf 109963645616186) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 134701180977188) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 855765297221779476) (lf 1810621) (lf 1810621))) (node (node (lf 48930482233367) (lf 900825487919087680) (lf 855780692129726512) (lf 48930482233367)) (node (lf 103916399583387) (lf 8412634131997808754742) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 828743704423596040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 891794095985967124) (lf 3227943) (lf 3227943))) (node (node (lf 123705863954585) (lf 7379517368183718068248) (lf 123705863954585) (lf 123705863954585)) (node (lf 5033730115) (lf 9150593976835685220424) (lf 5033730115) (lf 5033730115)) (node (lf 7181459491) (lf 8781415865796572561416) (lf 7181459491) (lf 7181459491)) (node (lf 3375445) (lf 828750302701420570) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943735320) (lf 101165807829024) (lf 79791760533807327459983364)) (node (lf 59926672416811) (lf 109962706092076) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291233317385788735498) (lf 1103492969312894996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941681) (lf 720652912099065868) (lf 1941681) (lf 1941681))) (node (node (lf 2214731785) (lf 13691347020) (lf 7231916401692590342182) (lf 2214731785)) (node (lf 12953460881) (lf 12885770304) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 1103512761998884906) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 6051252713483388846100) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 112157300195339) (lf 909834889216999492) (lf 1269787)) (node (lf 35738356244527) (lf 8412616119798322495546) (lf 35738356244527) (lf 35738356244527)) (node (lf 761941) (lf 909801896485765128) (lf 761941) (lf 761941)) (node (lf 3244337) (lf 84668301131798) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 9150503878454858579992) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 1117004865827848268) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 7305766411889671651336) (lf 15906676933) (lf 15906676933)) (node (lf 3162463) (lf 6494001596149522546714) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 792718202718519322) (lf 1335429)) (node (lf 1026915284114751620) (lf 12482723880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 1103458883646619656) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040039) (lf 5903624713299868942348) (lf 2040039) (lf 2040039))) (node (node (lf 3020038157) (lf 327691) (lf 7305658340891777351716) (lf 3020038157)) (node (lf 103915460010125) (lf 7822338316140471222316) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 765696606900404250) (lf 121509793849541) (lf 121509793849541)) (node (lf 134155586912434) (lf 8781415867995595816972) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 14161191059) (lf 868363) (lf 909818389563260966) (lf 14161191059)) (node (lf 105015777091763) (lf 126458065109076) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098999269653250196) (lf 1103512763743715396) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326223) (lf 738671708655091732) (lf 3326223) (lf 3326223))) (node (node (lf 1279072873855795212) (lf 123154631311456) (lf 909834882774548548) (lf 1279072873855795212)) (node (lf 12819325103) (lf 8265096213702441074752) (lf 12819325103) (lf 12819325103)) (node (lf 15101321375) (lf 7453205256490795139080) (lf 15101321375) (lf 15101321375)) (node (lf 3506497) (lf 101166478606358) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 8191264180520473935898) (lf 4630585349)) (node (lf 1035923583015338118) (lf 954865381221548072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512067) (lf 1103503963624030216) (lf 13490512067) (lf 13490512067)) (node (lf 1941613) (lf 765688905285681164) (lf 1941613) (lf 1941613))) (node (node (lf 647185) (lf 123154631229480) (lf 792723700276658212) (lf 647185)) (node (lf 4228243495) (lf 102266795671606) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 134700912476192) (lf 7449747535) (lf 7449747535)) (node (lf 16712106168) (lf 891789697939456012) (lf 16712106168) (lf 16712106168))) (node (node (lf 116558434312324) (lf 1035927979182309430) (lf 891806190613872682) (lf 116558434312324)) (node (lf 1116998273120780440) (lf 136354877866086) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526426767385) (lf 7231754255613330292744) (lf 66526426767385) (lf 66526426767385)) (node (lf 3440925) (lf 7453277320681902964756) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 8265096218100487585864) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600452128) (lf 7231871349203642138632) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244363) (lf 107758045659158) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 3416479) (lf 828755800662294560) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 1026932871938015272) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852041) (lf 1103503963892465676) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 693631314334793740) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 12214255623) (lf 909817290051633188) (lf 1302663)) (node (lf 35737416605737) (lf 123157785346106) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750363153) (lf 134702523793446) (lf 53331750363153) (lf 53331750363153)) (node (lf 1949886) (lf 5903651739295679725588) (lf 1949886) (lf 1949886))) (node (node (lf 48929945329673) (lf 954873081225707592) (lf 882802289893998640) (lf 48929945329673)) (node (lf 102816351084699) (lf 8412670160794827784246) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 7453151213295266594824) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408169) (lf 8781559987581718446100) (lf 3408169) (lf 3408169))) (node (node (lf 123708011454617) (lf 8264961083723387158552) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713411) (lf 1035937872572366920) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7305703361494888349704) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 7453205266386399789082) (lf 3490133) (lf 3490133)))) (node (node (node (lf 110511187435657) (lf 10201686040) (lf 8191210140623480274976) (lf 110511187435657)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 134700509380630) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007735) (lf 7231862344203410636812) (lf 1007735) (lf 1007735))) (node (node (lf 5436088337) (lf 14630838362) (lf 855785095410728998) (lf 5436088337)) (node (lf 3691405347) (lf 119860189937736) (lf 3691405347) (lf 3691405347)) (node (lf 1728659) (lf 134701986218032) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 828750302298767380) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 108863999901766) (lf 50031738740763)) (node (lf 34638576148527) (lf 8265096210403906191418) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 5903651732698609958920) (lf 14832853197) (lf 14832853197)) (node (lf 3424567) (lf 891800691847462934) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 954846691000483864) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715013) (lf 1008922871877861460) (lf 55530236715013) (lf 55530236715013)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 7453232287984164061210) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p40131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c273532780d60b1c075532588b613823a4c74903a54c860d8808f26414c8e189926aa643045c189929ea63f00e4051471d819a1c7498ec7fd106a198a98dd2b70ed14c5e25c806107b24c5a98cc061262f115421b5311a622033298ac8570f96138a989c06108aa10ea932d26501994c4638c92b700f11c7e38f80cca61f1da44238729261b01840aa814488ef18dc23b52e98b6a4ba218ad2b70f9d0c4618a8311239d4c2e38a80cca613186410e530784e20b9292ed25d046d20f642f883d0d211d6e11a875b0ffa1cb40a5530585660ba2981c061049200f403a5301868a0e0a97fd2b70eed4bf6030807725134a2437f52fb82aa03dc12582b324d54be61d582e8a5ef16d4273526b80c24aa43fe875b046a0044003926aa5530184383872d25514bd6030815502911e4e41987928e8f03343a381d2a5e709c417c52f187aa12ec93dc017019a49ec37552ef8ffa1db2940c09925011ea642387a8a5db07e415447b78f2e1eda3a9c75301994bae38b80cca3b303348ec84e0a5d3033427391d9a3b21c52973d2d107654b9608382f8a51f07dc94752e382ce0d02970d2b70e1d4b7e08b814284b70d1412d525180d6494296ec09104b54b6e16f83b28f0b217c3c252d98faa1e5c38952d7820e0a5c17c52d584e20b9a969c095020e0a5c93852d1909a1e72967c6b9259b1b2c425885f10b91d8641c8760a4af033492b8076a4a30b1c92852cba43216f2939c25d0fdb49cc3b4478390be1fb237ec6fd0f052136427884ca4131c7406647d990be1f623b2c76524120b8a955c1f52556496a964c10524a94b1e2639258a58b040c37a52b982d64ae2926c16b24994b0e12e92c1819a49ec3b352bf90ae1d9295ec3a905d14aee4238756a5730ef408481e28e931d2495bc8470e054ac6032824b25614ad60318144a53f018c94f52b390d21e0a953c767254e0b92900c04d24014ac601d80748e1b21643865259a4b20b928e7c6910d96473c41d52ab84ba1d5494ec8590ecd4a6603292aa8ea71c5442b870a8deb025494c46f38f6e033437a871e8dd31d4c3ad86e90de61bfc3da929ca55f1c64066529da53a01e2956c8470f614aae0fa8236a55301d40028142a54f21643ba52a3a5460332950d2a101994a964238728a5471ca44238718a5431c6c8fe8142a53f033438c86ef8dde1ca40a547798de61de294ec009086d495604a9254a537215c3925299809602b293bc06324ed4a5e0a68080a52b018c01e80f702aa4a4e03a9291819a495e92b86fea51f0b4c035832304794a362338526a4cf499c3a9528b835e050a944c6e90e4a0512943c8570ea54a1603480808e6b216439a528381320b3c940c1f904dd49fe42b87aca4fb033438c86ef0f6210d293dc8590e2d4996932871c8e8f495c3a3527981a60be293bc11724eb033438c92738dde1ca40a2527180aa02b2937c169010149b639588330eb149ae0a1807524d31c94933c8570dfd1c8e42c8722844b026411251f1813647c2932c23524c71bcc3ad5261a41a14aa92fc04b0101209642f8824a4bb1d6c06686f30e390896167826a843b087400f82248317025c0c5525b83ea08d292cc0cd0ee6495e42b8714a4ab014c056525380d60b4c928c1f70479021e0348086a49f0084019821a90b7216c365524d821202020c7c097031d492e33386dea4930cc418283288f031ab420a85850a2d1bee37d8780a48f0804101869ea46f15cc91b52458d5e1ada921c17b03391bde42686f70f3a0eb291ec6cb0b7e48f442e46bf8d520ccc35f524183fa00d23ccc1f900aa087a37ec6fd0f320eba91fc7990ef721a43bd523d90be200a91dc1cf075d48e635186b10d7148de0e685bca46b193c36c47eb8e7e1f6e42787da8e631fac434873a8df31be4398523380b2087a918c7d7245f21a43f5522d821a0be241fc54b0d221fbc427883ea4570d8c1b2830904d148a6911869ea44f0bdc17780eaa44b19c436c5223805e00c42f15221840e0b44134521f859e099a90ec2cd04d11b9e2c28653083612aa278c4ed09e2100c00b87a510ae1b9a90dc5bb243321344278804a42f3ae413f915ea42b07ec0fc8366a4270d8c1b3809903f20b3c134428f83f20a3c133521180d2042c040520f823a04d28ebc3e523ad483604d84cd07ca121a905c135005e0882904c8570ee5481e1b683668f1b215c3c6520586de1b62901c0d701ce0792900c0690212059404140018012001400084bb08a610d40a291ff8f6647f6419872aa3f711248fcc6090d3d47de06e80e3006947d635285ef23e71b2c408884f10c107f60fd81fd0d3d47c62678486a3df135c07551ed8b0612c28f5c6990a4947a625c84e4a3cf0424034816b01011fde42b87f6a3cb160c25a41ed81a2037c0f441e783da034c0f351e38d521afa8f0c0e503d1477e034810b0109477603484690109476e27087ad23b3215c3e551d78136133423f51d5837e07942e186d8a3a71b2c1d6885d10be1e6a35dc6b10a7a1aea8e8c56b0d8611c432185490d961fac8e7c86910b54736168826aa3971a8c35c85e92393212c407c85f101d471e2c186d8a38b1b0c2b584710a9d470e30a91b4a383159c2a551bf824606228dec6a30a721af28ddc6a30d621aea8dcc4f709f200d28dbc6c505fa0dd41a451b583fe0b34122424f845e093a35bc6a30d6d) (ReplayFast.packedGroup 6 0x145e35685168a3b1ab428e408580d202128dfc097237d062604b8188830f025c0c3418d812e06328efc04f23bd46d603591b4a71f01a425b80eb05ae4e3689284bf223d1d963b2825ca717367c9c4c1931a854e1e0a29058a70b065c79b53839abe065c6a153819d1e4dfe0cb8f2a8e071c0c423877705d14df60b09120a56303e4958537b820a025405780ad03c64ddc32b937986de0a929bbc105012a02bc05681e526eb195c14f91c6a6e7064c835537183263a629b7c65705494db6233903b097640d29b5c19320e94cfe99f934783260644718533f9ce6065c7835301856a4c0299cc1911e8d4c0607e83ab05c51d9e12e876710b21dd417183a903c549be13a82731d0505160c98e8e81030514040911122aa40ac89b8fb50e5241f4937929783263ac2937d02b022e06bc04792730096040c034929724dd49ce081933ea4df07d4159806524e51ca63948eb124de434402792dfa3ce45c2937c2b3011e07d413a825d0ece21643ba80f3249b091c172472980d2012c92691708103020480d90fb225e3eac04781b1068a045c03282bf03ea0c4c9b84081856a1bd40408729201e3e8c74c81b1022e0c4c3ad90ad24de064c831526f809e4b7a3adc06503e2091c3ad4729856a02440fa87291ee639141a282610ece21643ba8fb124de4b560c98f80a4df09d4079934102d63e3c12382e307520ce2394c1f501220ad43ab87291cb63f7c0798275075609743b388590eea0b9a394c313036a07d404882b5068a09843b48767108e2164394878f0fda4c040a683a90756496e19c90748eaf0c4c0fa809100ca0ad43928e5b04ea09743b488470eae496c1238773a5f2013c7f84725862606d40fa809100ca0ad41a29372810301a47ff8e8f0326065c82c8f2b021201340b280808deb01a4081804b0dde49bc8078fa3252e012c08182b50fda1c9442b877325be418c07e83ab25aa1bd296fd1e7226549be96f926f1ee54cde025810300d24a5a937c313036a07d40258103056a4c3c7ef9337108e49bc81253378122040c3b4933f04b949be03280690e524d549378ef0a61f012c97cc069249a409296fc1f501220ad41a282610ed2211c394804b020601a494b804b020601a43f68fb1268a3e040c8926f1db11fb60d8806506264b7a377c6ef1ffd1db608b871780c61fb2377c04b020601a494b8f97022e018c0d890f1068a040c15a87ed0ed9051637787172222455481591371bf23ed40a281592325051608b81af03ea023c159806524e23d2c97c814520f94be6082925504e249ca955c5fb084d4a2608b81af0dfe215c392930ca4e3045c0d7879181f2019494492b0828b055407c824b00ca46440a291930e4a117c42b93388e2b4d1c25e85b50e2a215c3e584e48e2f1bbc38b90fb21e2370c7ff8f97068a06c408b879120b20644795930f00a6024415a826104be07bc0f98271043642823c8c061056a04143b68769108e1ca49b6476d81220254130825f03e609c493890a08e574d8c0d880f900c20d1404882b525be1c94395872910ae20cc42386ff0eda1dac3c8825f05be4c023b6c06101224aa43fe876d266e098238bc6ef00ca0afc955935b06263dcc7d58d771f46023c0d8824b01f20d140fa82610ed21d9c42388590e061c5c3ba936b1f964dbc97c8f80a6df03e408281bf26de0ea40f1814d02ce4ac476c536f81f2092c15f82e304e24b2476c8fc902be4ac29b5d3471f8d4da60298134a5570afc03292ab1b1a406c8078f7301f2092c04881f5036a4bec92d926b1fbe1d5c0a888471de21da4964827104b94aae15f8065011e06c4955834503ea09843b48767108e216439487570f1e496c980935d07524da47d592df029a0ce29b4c1b100ca4dba955c1b1057e4da489746efa6d61bbc95590fb21e2370c7ff8f971d1e0ad404883450362045c13a825f0ed2211c394806126db05149b1c15922414aae18993631ee51bbe9b592ab26d6023c0d8936d21f643c46e18f971d1e0ad41a28061022e09d4377825ea6db06c40478065057e4db48978fab068a07d49b9c11726e30984377c6ef0ed14db615f80650362023c9b6834503ea09843b488470e521d5c92d936f849635dc08b814aa6db0afc0d893699f4637441259368a6d744448aa902b226e37e475882b3011e07d412580f904ea4a9c12e52ab9ffe363480d8e5b201e019415f824b011a09d4955536981f24d9e935936582b2450a9b1c08f057e0c4c7d58d771f46391412580f9068a07d413a92a704c11e563fe8794a6bf0afc03281b126024d7c92d53618dae0f229afc757108e1e429aed149049637aa9add10526b30c4c7d847c38f2e1f0a9abc04f24214d56089814f02854d4e018842aa6a307dc9a7c2d5269b01ac307823e8e37110c29340cd819a1c6c41987fb0b154b069608260a39b02648e6534b80d2013c04253498c4202129a3c101097a03329a2c04b23cd4d0e38d80cca683013c8f3533f84e21bd299ec025003e1ec623380848ea71d4c0514719819a1c6442387b126254cee93f86fea62b033498a87148de7018404986f3262d4ce637f807c88ef0f6423b5337800e01d299ac2b924b54cce3d787bd90b21ef2998c099058a03aa241c09b09054cbe17a80eaa65b0f1c0f1532b819a1c5438c8857108e1bfc3d88077001210d2243c09b090d1eb63d688572653)) (q (ReplayFast.packedGroup 6 0x136488f539b8eb64dfa953d2a704b94e6636587a1075d4dee03b912126eb117c88f43e38b0607a21f0c3e307c21a7a9b4c1b310114d9e03a9355a4d24a2a986c08119ca1bd46e1930d049a42848829349877a015408281bd015a02bc9ba81e8a61b4c348825325897e138a986c6f51b8603e404081bd19ca4c3479592a982ce4aa2986d30d1f2d4c861de8105263f06f40f153198b321b72986c03b022a06bc0a8930b80ea455637f8725a5364ad237ad34522091bbe3a887688103020437786f50e4a406c8978ea526e645540fa81971e7e0aec1a2830f04c21da495d82350eb64d746f08167049242ec97dd20f065d1d6e084875782ca1ca602692848e4b1bd439287290ead1d6643088070b751d5e74c90630326403a394c7250dde0acc37a81f50e524a743ba875720563f7c72d83ab01e209d417347578dde020418781f505661bd43948769257608d412582470ed61e4c392938b0eb241d43ab91708eb31d643ad918b832641f23add39707520eac99f904f02d2013442f83410c52021a3acce731d621d5e1d593968e5309748c582751cb51c9604086ef0e4a403c37a8e99226e06c4187832d1f46045c3948dd104960c3c07982b30362045c39493671ba11cae3ac91fd02951ca615993410eb642b2392c6ef03ea0acc37a8081061e0cb4392902b1cb63dcc13a875704ba36343b4824b25764cd2392c1f50566462c3b492a5257608d412587250e5237e2392c24b048e06c4392872b1aed1c969a087251f1d462e130825d068a09d475846f58dde020437a918aa3270554945518b861e455480d81b1225e0d1415d81f504c21da4952872b1f551bd637a86ef0102462c8078dd101f2092c1599192a5ef01549bb52a980a64dea8c9d13703620c3c7d1926b029a054479b9369060e0cba8c5c6ef0dea0204187918b232637e483e88471f69464e0fa82b3061e464c1258d9f1b1a0eac1a293970f1f098494e878ea32707d4159830f266a1d5494e8261068a36347ef88471ee5462e0fa82b3061e462c6fc824b266a1d54931929d0e0e097413892c91e964ac40af9192a3170c3c8c5529580aa02b28c5c1f50566462c1258d8d1aee0d140d8811724bf098492ec76924174a940a5518b83ea0acc99a875524c64a74130825d068a09c46c68f73259203e40da92a902a23bc237ad20b0dea41ac80d81911e7e4e4c0b491488deb1bbc159920b0096040c0328081061e1bd47da9137205641f40d78117012203f49c98085029a119c0a19191231647f425d9342a417012c04091e706591bbe040830f1ffe444487890fb068a0aec0d886ef1d1e09d412f8769254a3e5c395c11702951bbe7ff911121e243ec040830f0dde370c3958f968ddf444437790fa8e2b040438a51fb8996198a3b2c2b10ec91d4e046875289e3019492e44ef89de13c28e0c06d23f51bce26086f28dd3019c374486983524a5212dc09104b5219e07d932490cb12f497b4477812611da431c2bf2641217e02c920a90bb06a49aa485980d24d223d8c06d0f61215e085925e909f06a4986484783524bea41cc4bb263120de046931e906b016410d407980c201e203ac06100e901ee030807a80ef018403b407d80c201f231ec6c10c7918ee360863a8c731b0431c454d8d8615322a4c6c30a9117ae35285ea8bdb1a942f6423580ca08d2051c08d01450976048825c8303023c0c0443980ce10e221bc067086d11d60498474886b019c21a443d80ce10f221dc067087508e60328238846f019411b414b80c6052a0a3c063028d052603181488287018c0a14473812611ca288c6a70a21143e353850e8a1b1a9c28642618122098235cc6a30d710d2636283488a9f1b0c2a7454b8d86152a419c6c323810d3e362834e869b1b141a6434b8d8a0d2a35ec6a30d79142e353850a84bf024412f45ef8d4a17ba2f3c6a50bcd17a635285e8903b213c40e477f909e1dfa408c84f102120be42f885c8f8b217c3e2473d90be1cf2376c8470dd91f9642387e48ea3211c3a8480990ae4c2a3ddc857105d1e8e42b87ba8f431e8c3d0478b8f461e2a3b8c7a30ee11d8e3d187628e8b1e8c3a247338f461cca403c809100d1fce40487f28fbf20243ef47c990121f223dcc8090f711d0e4048742905320e4414481f9072207a409c83910251bc643486f0904721a4411481990d220623cbc797106d1ffe3cb87fe8fd31e5c3f447d58f2e1f523d5c7970f551ff63fe88348ff720cc3fd47e790661f9a3a5c8330e951bae42c86ea8f4f21643d3474f90b21d3a365c8670d95218643286ca90bb2174365484590c61b2a421c8610d951a4642286909083210c348483b90821a42378c83b0d21005e37880168ddb1bb400b46eb8dd6005a9cbc34503620aec1c15395859e0e34137533580ca4cd2945c11700c64a2a9c9c10300964a1295cc1bd2571488604c9220a43b026490e521f8132487a907c059241d0a3e04c828ea72301748ee447f813611fa05ac095016902c604a80b0a38701ac8e1423d80d608f2240c09b0901121604d8484848b01ac122424180d6090211fc06b047d090e035824284df026413742678132099a134c09904d109ae04c826a84db026413645198d5a1462224c06d0891020e0348082811301a404440af812a02ba056c095015902ce04a80b28bfb1aac2fe451f8d5a147a28dc6ad0a35) (q (ReplayFast.packedGroup 6 0x24415893bf1ffe40ec03281f5020202148f38fdf1ee606a4939825d253a4bac25d846720694efe15880910096040c0348095010205143b3806503ea03f49c9816927963d760d3929d1eba4baa95ed3c9211303f49db4e138ece0514040908901aa034c0818e0d01fa069c0fa806505620244709920924c64bbc3bc823504c20c3c1a192bd074d384e25e84bf1c221b6c7095391861604d2844c1450ece42240d39391277e05346bb811700a64f240fa82b126fd4f5604a93dea77f05143b39089272203f461c93bf27aa36ba9efc091279b4df490492ef27954df625b84bd097612fc7088e071c260714036937ca723014c9aec169250942269ae908927223c1a9cdc4bf24121ff43305391829a07d4158804b2796069c3b492a503224f0476c4f5d832212dc7ac84bd097e3d747af81c526f94d760818f06a6931de495e9270a1134e4c783c1911abd1d9e0a28081054e091c12587671e0e32f46cf904f20ea013c99f8169241d3c1e12581f5056242243ad935d077a3c1c0b3833904ba35dc1878769035e045c9055089a11249be756917b832e3d1a844d2b927053c1e13a926f2682350a3b3c24b048e07d403282b101221d9c6cf904f20ea040c0259393010a05a49c884671e0e3e048479083211204540d793488ecf1d9c082824703ea0194158809126ba4314025875b010a4e447a38fb108ce46048bb8115035e45ec9a4c101008e4bc2990c16703c51d9e990816b0ecd4bde012821a8ecf091c1258daf18724d22153c14503ea0a9c07c92f70ece4f347394767a5ee0a9c0a280810ece03549cd80f903ea4f7c9e6c27527694e6e07c81f505624f349cd53e180ea00e475653cd837a03e415883bd24e21bfc03a807d00723b0422f8ec2a4e307d494392bf046a09841878343074d1d9e97b82a701f205140fa82b1010249c43b3814d02ce4e6e756827500724e6a3b3c1bd03ea1d9c9e693df9c8a056476153cd83ea06f43b38ead077a39149e6938ea4e34bdc153814527be05347ad82751c6249c47224f5b83ea0ac412e8769256e3d6a9efc081037a4bdc153814503ea1d9c71893df061e4cd493187072562054472253df828a07d41538081037a1d9c97b93c71d591d9e07c82b1012209d43b352f7854e03e40a292f727be05349f08f07276e09c4139939f209d0d1e1a391cea7c703e40fa92a7856202b413892a6a7c3057c84853dfa5ee0a9c07c90911f02423c08b81af08be455403e53d580aa4e7c057813f05420a7c986c5850db14bde153814501024c349ea814d037a03e468493bf25ee43129eec1fd04454f4e95b8078a6ef0f74224530d81f207d4158930d27a64ddc964827104ba1da495b807d27b7460c9e7c45f23014dde98693d326ee015408293cea7af03e422f9324a79f07d41588f47279e4ac29e9d37700aa059c08281f505623d6c9e7c6ff257e4f2e9e4825c9eb703e4958807d1eb6117c7ac5377a4b6431492d81671e3649c47c7530d837a4c8498680551a124dda986d321218a496e07c82b104e64e723b2c1bd27a50a9e0a281f50562024404082a7029a4f5c9868e7304ea03cc12e87650ed20ea495d8235061e496a986c14d261a03cc6a18ead03ea0ac41de934124de09743b492bb279d4c360a681f5056202449868d4304ea4f2a986c14d02124c349ecc04f25094f5e15393d7266e367a9ebc2a701024cdc6f593d5820a06f40a693d3877a078a9e8c3a705ae1b729e7c235279b0c3c19c53cb84ba1d943b483a9257608d418783391bd54f0e1ea8436854f0a9c08093c3211d4a5678392951f014f2613880aca7874f0c0808e0ca78f0ef419c53c38102040495c9180a52b045495a42a7828a07d41588091252a0a9c7398d9f04ea09743b2876907524aec11a830f267e4f0c92d42a783ea0ac41538d4304ea09743b492a51aee4f160d793c1822e4ad2153c75b261a4d04756827503ea0ac4153530d83ea49bc9da42a784ba1da4952930c85470a9c36a82a2a52b051404092952782367c9c993c382d241d29e0c1f5012206f408292c904e21d941d481e302ca059c6f55295828a07d494a8d9f24e64ed29dfc1f526eb0ac413992a6a52b05149ba9294a77b0f742318428a7771f2c27053b980aa041414f80aca52b04149db827104e64a546d753b783ea4ed615892a6a6eb49cc9ba538fa66a49b4945537d85ae03aa9bac14503ea0ac412e8769254a4d14986cf471f62448e08a81af25690516040930d20b24e3c8918dc326fa05148918dc3049a428407e82b100aa4dd413881911e564ece41a821d005e04f437380b4a76317ec21453afa45e15229d2c3a906754dd67cb811722424e9437f9375000e09743b492a5109d4eb623191c0a6eb4dd403b520f90be483c09a85f32757047c34f5123a24605129d3c34307520e9a9c7d30d20b24e3c6e180fd1f2e4e9c89053a98bf608729d3c155274a1bfc9ba807ca74b045c9d1d29b109d4e861ee8428a73f014c09f8135016a00bc3738222a73b07cc01e939b84ba4c6c03a538fa61a4164040814520b2448e04a81032726053407e81a7056202447cb8063022e448c93a537f8e2e0972891d38f038a448c25e911ea61b0ac4040930d1d1e09d4079939b1b8644149ce816726fd4e761de8e8f007201840488f97067206bc187912102b24a2c39391fd0e1a1c149a180a300ee) (ReplayFast.packedGroup 6 0x7d40c990bba0fa0d141308769254a1fb47c050a185960be2844c2b903ea065c7959059a0b23d2c02692dea0b30ae40fa834504c21da495287ed0eb63b627e0c71724e60972783c0810f1a0ae40fa90591e560ae40fa8ec31e0e0ae40fa809100ca4b14138825d253a4bac7e0907d03223d2c8b8906b80d241aa7e0c1f505724b14138825d0ed24a943f6804b1f8e12ec3d88fc0a0d705a442b50598f1a0ae40fa8f2b0f1a0ae40fa90591d873b0c7585059857207d4962804b04e209743b492a523ce45c43f68fb09e7f06c40d78fb49e5737e41a282610ed24a943f68d769e0f06c40d3907c9d870d141308e451d6f1da4752d2a50fd93a3e96280ad1b3e014c783478d81023ffc7528e8f0f1a064c0cb90591e5604341df81bd03c6059c882478d9ffe43c40a28dc31d4a3a3c077803901024dec0c99059021a44440d88345057603bc030808f0dfe4afc3c6880904be09c475b82f91d770ea41e3935b272d3ade165938c9d4b020408381451b8601847ff808f21e24b4c85081f31d4a41640d380f703223cac02980ad04e219d4892911f057a12fc9614ea5828a370c04092d32142441487881f3020e3ffc1e3911f01f63a9488882c905f23e5c33a8271035e045c89282bd26fd3a9696990a103e60aec1a282610ed24adc96990a1007a4dea741c4bf10111bd60e283a6828b3ffc0a293870eb64e020a2c0811ffe1bd482c81452209384e0e2819a8ddf07cc12e86ef042537862798780936f16e4270476d87aa10d20a2c06910ae05a40c88f2a810302040a291488ecf17fc224414581020514899472587c210a20cdc2d723dd05160409025028a064c3b34145810240940408ead0ece0514040819b1bd61c940b091828e4b1c947d84765a33a4ddc8d14725a306092c07e9289279e01f20cdd33701023ec40a2876724e6069c15981f50eda0972040c08103361c9487d901b1d4a4dcc80d8ea5257237840778039032e3cfc7d581af0eca384c0ac91688ecb059c67e82492176016490747258336051403282b30e4a03f43b2900f1cb602440fa827504ba1da494e92b71ee606a497589b71b1a092c01c815500e926de72d81991de201340b4936d010d1d963b293710326092c07e8e45022e055492d8e83136e00fc75b85fb043a09c484449b782aa4af403a4765a6e21d940c98e450326055c76147658eca26dc0c98e44936f019415981f5048e26dc00281a727123aec13a937e9d7700dc0d38ec1268e05a404384671d86000475d4f5b8b0a14624dbc0fd0326350c7418e451d82013c0d3808f0392045c4db808702d24cfa4dbc46908ce3adc9788eba8ecb07240c98d43267e05a44db4725828a066c0408725201e396c7ef81f504ea03cc95c8d8d04964ed2392c145033602043b38e9920c64ae46e8872526ca3e8a392d2b91ba2092c0798fa3007201d4153c6ff25364f120a2cfff028a43c20cdc08122da066c87d901b225e37843b2906b0e4a0a9c8b34e13822e4c2a392c1551f550a9e07b81a71f560ae40fa81170e4a092485d82a725fa00fc8ad85fb043a32b6138937e8f2307f41104725822e1c9437f82a700f91d9680d808f225e33f43b28fab1e7e06bc0a8803b0f21005e8fe80168f23041415c8065012a459c07d879100ee1bfc404916b097601b48b04791a2ce0a9e22f9168833745b4040819b21e233c46e880650566092c07c82a71e6e1d948318791228132a68aa93028f233e8c80781af011e1e4425f84bd228e1b6c8a2479182aa202437f807d08be450a3b2c1bd25511c560c89062854f403c08a8fa3035e05443c842a185420a7c36c4277a566216a0cdd3bf03ea45b43b281050336091c1258daf187236346cf8055034e06446af8d77022e09dc0a6920e84ef35dc02a82b10e2e09dc12e419b8eca041407693bf03ea45b404082a70e2a32a46568d8d03363bc40298f7302aa496c9da8ff104ef09c49d9419b83ea0ac41b9815b25621bfc94392bf046a0974130827705fa0d2c959819b10b51c563b28105054e03b406980d5277e0ac40408e130e2a053492d908904e24dd47ad807500fa00fc22f919f275243829bad08904e2496c86f8fc7043a17ec8ce803f251201d295ed3a30dfd1c5607681f5257a1c540aa93751f1e4edc138939e8e2b4af492d9089279609c402981a701da01941588091016a122438a939f21c61b6c9cd90e4a7974224138925b273e437a9a4c033084d4af69f489b6a54f202438f86ff0f6e4f9a7adc6ff26921c1a153c2a71fbd1d969df81f500ca0ac48b680810eca091c1258daf1b1a383402a8767034e04049ea47658eca4efc0fa916d1eb603f495e8d8d27963bc402992a6a57b1d947ad814d277e384c95e805300aa4f929e6c45f00f93d6e0a693bf22da0a9c6c68fdf24b6059c7f88f5b00aa4f223b2d3bf03ea0194158809122da02540408765048e092c6d78d8d1c1a01543b381a702024f323b2d16d0eca4f8c6c68f7302aa26da9e5c1f50562056c958925b0dfe3fc495f805527954f8e3b293bf1c264f8c029805527ca4fa60ad81551db14f9e03c800908694f9692d81911e351d9604082a70eca3f7a9dfc1451ffd45b69df901b272605ac0b4906b03223cfa8b5c4bd22da07148b5516d896e12fc07582d722d94efe9df900f272605ac0b4906327bf064479b46918f161a429dfc04b0206)))) (q (q (ReplayFast.packedGroup 6 0x64c831810d195306f499047739f46045c0d783bb05924b5c65490ac8e2b403c7d1803b00ea1bfc94d91228dd70a648998299201e1e3420380810e2a092485692d31d321dcc0c986eb20c51dce85692d31d324e148074715a01e44dc0d882bf26463e8a26cc1f12606499c11a4431832e064c79b875b20c5101e14c80811ba244cc807915b1e6e101c0cb8e98880f456c79b804b23ce1c5214cc78d00ca020404881f505721dcc20382c9053210c472d8039204a0eec26c8fdf207640cc03b86ff0cea3dcc82081a91d05136672d8039021a0be4138903304ba4c6c03b443185320b2421882491fe240941dd92d688630a6481282c905720eec96b8ff1260610c437f81a524e110c616482b90122019498186ff101249c48bd81c5207d0a661648431034a069c0d98ec50492136468490c520ea461408683bf05f20a5414c86d90b8607a226cc4311eba0eec21881af1d8a092426c82c9021a0be413881f5057209743b492b72125136626c8e8e9d8b10c47ae90951d8a10c40d282c905720efc81e50959d8a10c484a8e8ea1cb4b4c86f5095834e069416482b926061bfc93883bf20e93b1621881af034a0b2415c83bb24e21bfc98180750072391426cc3bb05924b5c7c74431857207d4032843109b23ab4762810d26d53f3623184489d8b0b240488ec524124bbc12e827105f20efc9b54ec58cea460425f918689b313640698fcd1d8a064c84a4fcd87760b240489209255e4bbc3fe92a504c20d0c1d3830f2516198433a8fcca12b043484784bf0cea425226cc3bb0592024417c827104ba1da494e92ef256e4bac3888ec5007220dc03b84d9032e43940c9908ea1cb0eec0de81e302ce3d62762c6751d8212fc76250d1897a202281ed2710dfe4f82218d03d057210c437f81f5257e097413890d120ea4ce40839254a1a310c437f82b903ea4afc12e8271020e0b241dd82f888630b24981843107763a3a81ec2c905720efc0de903d0dfe49c41248430a07b0efc164930308613a3e96990c48863041c15c81f50122019496b82f904e219d412e90df228e4392203ce8f2056101c0da8f72880f1dcc74780810f1a43448158431080d40ce81d845f2079101e7ef916d04923fc472d8039057207d489280770dfe1c0495f87a704ba09c40cc80a11de2016441a821d005e17942fd813d206614142035125a2da09247f882b903ea3dcc189912504ba09c410e85fb2066117481e51459fbe451472d4431a05645b481282491fe2396c01c82b901220194375843100ee1bfc4048675207612fc82046eb878e45aa218ce5b00723bc47b9844b057207d404880650626044c0a187270e5a47f4375926326860f4c2188239096e1d9c81a50d1a056460c8b0918b0dfe4c0c868518b857207d494392bf266a0e041305183a05645848b6c2b926463dca8b3c3c10db1458612490d1a5a63fc279fc5990dc13a3e3c680811d1e041c0868f3f057207d41a282610ed24a943f691669f6b117c03b8eb18e121f542734e8f8ee61e34747824901023ed48b090d122e23ac48c583c7032e3d2c8b5c16725f60ce28b3d2d51c8945863c682b903ea0d141308769254a1fb495b80810ee63a3c1248fb52127391401c80771f92117c7e34fb5a2c20ae40fa834504c21da495287ed25a63e3a747c0810f1a3a3c3b94f3fa3163ac2747c2b903ea3a3c7da834504c21da495b930300ea3e3c01c90929d1f3cfc15c926b06263a3c83e929705723cfc9358313022e32a48b0d2d321a13a3e15c8f3f24d60c4c8b88117195243441878e8f25a63ac40cb8f4b02ce0ce2747c3a9057207d47478fb5068a4d7c13093590ed20f1c95b8f812606064c7c79093a5a63912747c2b924d60c4c8b883c720fa06447a581931d6249541388297273a43423b9c78d01021dcc7478d8d1ee645ac085806905920ae40fa809100ca424c17c827104ba4a7497584b722ce45ec81f81c522c245b28bdc4bd207545b67788fdf01d602540cc8e5aa2cf042c03482c9037a459a8b5c1a922ab45547ef516781d6006c97c5161a04a456e0858f06a2ab4ae4812509387764092747ce8f0216041c086938a9d1f3a3c8498d76a28f4a7425f92eaa12737ac8498d43225e064c6cf512f877606f49909382a1270eec0d782c9057207d404880652126447e88f92eaa12702549be8e0c9d1f3a3c897936b013a424a897d2b90eb645ea7a3c19703c605947a34e8fa25e3a3c7569093a67e3c1e026935c9d1f3c1c7ae82b903ea3a3c138825d0ed24a949e08fb09e0f012c16482b903ea01941dd906b05f202141388f0704b93d760d381af1f013c1e3b787d50896012c04a8069012202bc2448f5d1f02423c0d784e31e0e12f40e29092a25f06f416492b91f620ae40fa8065035e3c1c756511f85f24a74138825c9e0f01a40488095258a03ac13884b725851dce04087730216041c086938b1b191dce3c680811e0e40ac6c68f73223e396c3b98fdf225e45160cc8ef0a25f0c4c88f8e5b0ee63f7c0d5912f1fe24d5c0b49024a25f0ae40fa827904ba44963b492a50291447e3b991119fbe0ae40fa92c504e209743b492a51ee60194189885d1de241ac8124773a61e396c3b98f72a1f70f1c8124773862606d43b9875b1de11dce15c81f50226050c393929d04ba09e43b94f078f1a3c1c84490e0a1e3159c42150e18572) (q (ReplayFast.packedGroup 6 0x41ae2ee85db0069418e34286b6a0b313d42ad504f89f61572820c2ed265d40fe1b686d89f7315a47dc503d8cd603aa81dd2d1075d40ce1b983aea05f168c370502b83f209a27f8c09301223f027efd2cd0d6d3f2e2b9808f011a3f260e7819e9f83174c31e4fb989da153a7d8c095020a03aa7d1c01d04353e0636a86d709553de62bf85609077181440f883a9ebb015c0574f4b8906121c1ef91e49e8f01641104f379e8e06bc79b4f479e8e3dbc0db902e9e8f06d40d881b91ef13cde0d981b11f713cae07d80ef01f23a9a778c437267601e2761c2b507560e0a74cc6ab044139ce01f8451086e37e699d80769ba337448b2845d22b13746228845722bd370e02580ae9b1b008c0c44cad8b4232a627d855a90af195c259478f8aaa46fa3c6c10b0dd701448ee4431836a0c4c0a1429989f615ec2c8855a828b046c0dd8186817b03d40228497014502060c3818b0246156a03dc08100f602f47d1814526ca37420a2d00f028a418c0a6806910ae4dc20a2d00f22664d142188e98817b01ec05e814501f63f1c0ac91ac828b02f403d814d01020a640a28d8d1fbe01a407888571cb50a6614c878d0dd50a663c6829920491e3605e81451b1a4d146564145817a01ec0a68081028a072407f8e730f1e38320a2c0bd00f605340408ec30f1a02f40a28ca901011e3605e807b029a02047618299817a051403d8081053237ac99b8f3685331e3407a80bb029a3bc47958115053206f46e182b903ea37e41a2831324bd19ce33986d8995332a43754f37a30203d47564ca9817603b415c81f522b60f1c6bb8e0d022e03d46a192c9195209c46fc825d06264972795cd77268a3912778cd5f268a38c2761cd9f1ce61e3e0348856853303b40a6932c817b0a6403d878f0179384670884bd098e468a708d1af0976469a3c7c78f02c205547e4478f9f0205648484299828a01ec0a68081053243ec760810d01ca06f40df902b1ee640fc8bd82b903ea019404881b5223d0a66040807b028a04340a68ec305311dae2f1869e853305343c7810d057207d403280911d8203940d281bf05324644708919485330ae40fa8065068a0a641308769254a1dac08b831302951e3e15c81f5078e1e3c8b84ec1821a078a3b5cfc7097a3f2a38ac249266902f60a2807b01021c5405e8d9f0ed6363275dc29b0db11dae6f58e0d0ed637e475d810727113aee0d3938907760b2415c81f500ca024404a937d223d1dae6bb81f505720d14130876b0f260c4c0e59396817b020403d8ebb029a02f275dcebb1fbe3bc40a78f729d774cdc99f4715810204340a282b903ea019403d814d1d821d6c6c68e0d0e2a078c1df8df90f1f0d143c78eba9db316642e24ec18102051403d8ec11bd6020403d81451d824094040807b028a3b0499b926e9d870efc98f4ec1829a3b046e18d8c9d830f1c3c6810d03ea01940a68dc30e2a078a708c4bd223d1c560d281bd037e37e438a8e109b8704349a29357078e078c0f380e5037e0be432882ab0fdb1b5c2e2478d9c1a40ec7ac9181268a065c760471787d20f9c34f414580f605146e193631f2d1c5625e829981220aec1a292c0817b042c394407b853201ec05e8dd101f64502203c3130fda49b411a40bd80f6020405e840722b644ca203d06327be403a05ec07b053202f474c80f5228102f603d9345226501ee14c840701f640ec14c840701de03ec7608299080e03ec07b80bd01da1e3404087171d861c5484782c9077e06f49648ca924e20a5c86286ff007a4f6c03d4ec384923b64964829721bd1c5638b8299080e03ec07b878d03ea02f485d81f5259209c412e8769254a1c548c847178532101c07d878d01023b0c38b824921c93b66969904e8e2f03ec07b908f01f602ec05e8f59022a06f41df82c903ea3f1c9c7830f074e0d0c38b82609d870a642038ec30f193b161e286d89d8702f407d81f523220d141308769254a1c563f68fc6880f0a643c68081080e363438a902b1d86396c07891549d874c3c7ef80ff20751c5638a8cad9cb603d481d4715a61e4442203c29901da1e3404084070e2a32b47618d4301e2367c8978dea9d87456c3ad8ec49d4b13cc28b4cad8e2a32b46f580ed077632a47614cad817a02ec83581f51f62045c7e047158e2a4e0c6568ea51d8939ce73980f101fe3b02739ce7301ea423a762cead01e241d2752ccad037a0efc0768f471d5932b695c933e8e2b02ec05e80ed1d4a357c38a83bf022a0b240fa8d77195a0be2752c0ed1d4a3b1483a80ff23013b1616481f5017602f407683bb05f209c412e8769254a3b1407f93c11f8d3b1695292949d4b06f41df804b03d24b140578583053a477425546eb8eb637aa203c0810f1a0a6405e8407024e1bac76280bd024e1bac8708ea49d8b456c761cd9f01fe3832375d08920b23b0c6f544078f1a0a6405e81f51d8a101c1a282610ed24a943f686ea9d8b42247618ea583ea3a947624ec383ea3b149a28ec29d8b07d47954ea59d5a4b14138825d0ed245c47528fb08e2b357c0c88d9e8dd73e040c88ed8880f3d2c0c8907c85331e340408299080e1bac38a91329d1f19a436e4e83859204341df82f88ee713b42a447158592403c1dd8715049242b496b8e990ee63a0c79b477387760b2438a8249215a4b5c74c8197201d1c5680787151e6e1dcc74c8e838776) (ReplayFast.packedGroup 6 0x4eb42934ec98136025c2be931e81b30cdc44780d911c923f614c8934911f21fc09588fc81b349cc0148337003604d406d802b047a0364067888f266e0792447c8b7066e223c067801b250a025404b8ec91dfa055c0aa8d629dfb3be46a78ecb0626092c78083bb1df949ce4758029066e006c09a80cf250a036404a8097252e21fc99b81e51d9249cc0bd932f132149ce04b8d4d02b249ca764cec91c36064c76553379e7e16641de85caa65f14c40e68f0aa65b11c431e53219c9e09fc8034fe9812a026404b8e4b1fce09d47f4531f89ea158298dc01b0056086a987d2f906263b247b381991c754bf601c8074a5f716242a552f9812a025c7e98ee30332393264fc6c50132025c1a78c9f04ed4bc61b7809500360264015920525bf3a6415552d58ca20aa2966c64504b20d3c31d878990521e22964c8451026179a772c0950132025c7278fd503323b92960c8290c754af62ec869ea5730aac954c01b00560882951c17b13314a5e04d8097252b13ec2d18562a5131b14417501d91a219144904eeb8d8a4072736c095012e39b477551c9812a02641a28e9d032e3cea736d1c91e02065c73652758f0a1df2775ceeb1fb144d61b99134a4e7025404b8ef51fc6066472f52718052006c09e526f8b32171a936c6451281497e014801b0d5a04f292ec4fb0ac1496e01c807725c220da8b9c98d0a5e267a89ac099012e40a489a834522e539760cc81911cb9495e1b782f307a142468488842a26f44dc285520f8b32172a8f7c80f105e1a1c2f44eeb9dd6066472a51c98322064c7154e77832e39da8cec2cd03fe08fa822d26902852996163900494a7299452d83f914a540862798517203f149429384d31f994076322825910b64acc1a4501b840a081c34f501581220ac4904500583ee08fa7e6c3dd1f99400608683c705f13efe04984c310113dd61248f7383e208427b1c15902913d7e2d8858c9e8b07041ae81869e83043479ec1bd01d53ce608681bf01d53b9e0fc82669db704249ec4ed1a3921ae22f6c5d30bd91c9602e87249d4f123c2458e2c9d3f0fe4238919c9bf337e421a4e619c6a056470d4e5b82a2057c7d74e498672478a6c9c06d0a51360e26a86dc863b04147194317862e1a1418e4041877a0c3c02083389afb117c22d8fbe9acb016409d4d4985920be2699c80710c1198631b86608f77026416780ea8eeb04841ad85a3031d097e08981171c390106020825e81630f7402b84a901621954215425f8d3a14941de81bd0b3207a2122c79b075d010634e85250a4e059c0b5814d077a06f418780d501da041408683a70b461b6c1a1835906b60c2412287750082386c71f8d331c8e39241588d93097e1bfc3dd86610c6e483472240419a9201040cb8f74808301040cb8f688083010415882751afa097c3b492b71d4e065c6b24d7d84ea48346c18d7d0c6e35da6c1c0411d4e1c043868837091e065c7b94d499dba3b4476d8d4b08be0ac413a803900ee1bfc95f92dd03ea08f47674775861e1dd46c1808d1a923ce47798f63056206bc08b8fff098a48347ac4d49811a396c7728f3d035e045c15b8d489cb702341588e5b1dea353422f803900ee1bfc3838709257e1de43ea8f45047a3b8a72dc1af022e3ffc25f84b9241a3d7a6c1ce251c7238747198091056206bc08b8d49897e3ffa3bac30f02261dd46a48e9f1d36393c15b84bf011e06bc7ff4d49822602441588d83035e4ad47ff91fd0e0a364c6a284bf1a91364e01d92b11d4e08f47484d83856234d472e8e6100763a9c25f86ff0f76198431b920d1cb51dd61878ee71e82065c6c28d93056209d425f90010ede4a743cb87750cc60b942ff822f047e360a800d2dd03ea08f46c14fff80c649d27a0c1971b1d3b9e7738197208a40447a082b704ea07d49588ff7a6364b727a0c23d20013b9e02081131d4e1bfc3838709257e4a6c3bc87d5256a031c0d78ee71e8a08f47a04f4584963d1480a8ff384ea3dae0fa92dc9e8b4f5c1728489091e09d48eb900e9e8340149eb8489091e475c7ff4ee7a02609d47a082e51fe6092c94790029d4f4ac403b807508be116c126823d214a4464749c05d0ccb17ec11042459dce19941228ea9032e407a332cd87032e34f2122c03b0cca117c03b86ff048a3a4c0cb90068ccb3a9c0cb901c848b09147b5426180ba00d2122c7bb25364afc08992b5018e03240d790211e8a098433281f50bfe09147fb4f458c6e483480d4f4183e609e496e4ee79aaa3d0c7698f411c4e3d147988ee700c2117c0468039097e0af40d79256a3bb177c34f4f6b9c823b4c0cb8f6aa35f0bc41b78657235b02a415451a781d2035c11f801f010945862669160a34706a49518148a32b07041ae82cf074d46461ae921ea3170e241818360a30f17442f45185903220328c1c5810db145ee2c08516827f046c0c34139827e007409c517189ea1e028b6c4f50a2d45ae19b91e2a2c30f9422451558e8a06828a3c811104d10b632686d88847108c010842ca283015c25083df084944de3ef8860a25f15f427a8518a24b19047f8511f8fb2203c2f3868b0a1544462ba8401093943ee20d851ca1cb13cc28d50e1908a20a431e50df89e6146285dc41b0bf942563a18860a127486435b50918fb61432847c4050f4e1f32844c84b0d6d41f640188050fb2213428686830d6d))) (q (ReplayFast.packedGroup 6 0x5ec365885b0e8a48bc7dc83b5125e02842378e4f1c7606840cf8257025a04a400b885c876b160c49e42859d9224d40bd8099012e0ed4804427d81b22344142925f0d46036c04a80990056025c2b6817b05fa1b148048e531eda09f4365878b06960c4c11e8ff8850b234404f80d9050a1bc44208987110615e449e89709107096432282fd193e05ec77289829083096432282fd012a00a400d80990aee327c4208e950326065c82f8f3303be04da420c2fd0c8a09642bb8c9f02f64a5c4c846f1813e242c46880d9050a025404b893d12f202847298ee525450a1606c88d1013e1bc42bd858310820bf435182590c8a15943628eeb0d96327c1b98771050a4042420c8d1013e036437885830af625e495188be8de31594378857f132205ec4cf82fd0c8a411a378c0d912ea028404a8099012e3a5473e8e528d7721042b0c7df0a150dfe3259336813f234435186c501b2026404b85731936027c93689330d963b243a2893502f613cc1bf9013076b09644a0437f8ae614f429c8883125a1e0449780a10342067c09381c902e1027e64d88d101b21a8c2b986c5013e1924365878b05fa1ac42d7837f1d921584951834b226a14e41da45618d8a192442d882305fa09642e98e508703196436f437f8d8a1924365877110b6026c04b898d04b2174c7758c9f0de20dcc0bd84eb13063de42b08971050b4d8405082d90509027e35885730b5e1a8c362809b012a022c04c8097134e2184417880710961aec35b8539076a0bf42b982591dd640247cf8e9522660e041bf809f032649dc25c84c30b7d0ed604a809722e625b476484f325461e041da8e52934f026c04a863f0c96191499b89a7131a161420d84b29937326c4684e67905e212c35e4c9b8a5e15cc35186c5193649b44a0885b105e0964411884b0d6e1a043428e518c763bac6dcc6591b2f0dcc36f4c9b8d461b148dd884b203a20ba4d4ceff1dd2064c71448bf8136025404b8e53204a123c81340d981b222fa4d2c3731e7d24f63278efa91cb1ac446dc6a3259d230e32188da917f229c46848bb8af215b44b948b7812a006c04c802b04420aaa459c09501320aa415186552551229e1b7809501320bcc96a40d981b223aa450c58121bd20d6262871c8c6b1ff490443b5814225e213bcef70326388206cc0d9124e025404c8097076a20d413b86351142399c9388ec90b0a22ec459817b0142393a450c01b078e0ef48f38ea102f622ec2be857b24e222dc45f8e970a5e472231ac02b04e2006c10d88a101b600ac11e8271019e006c04c9099114e429c12586351b49229e04b80991fce036c8008e789143036c015823d04e2025404c88a1114e230c6dc8e89049a43ac800819320a5230e06d8095013209248078d3b2002064c6cb48a7819e006c8f38f071ccd2286067801b0132025c7fa82491b0a18d6313808484ef20d41da80d9124e036c015823d04e2006c10f82770c6a228449e463584e200ac00d821f01b608f431a88a71143228404c80971fce39e41de931e8c6b192404c809b0da6025c1068fe7215a42c464d86350bd2205c3b8828305b219e213bc835076a03644938277118609c4015801b043e026404b88e5041a3f9c85483bd1cf1239649e86b105fa0d243c3877f063208bc33389a4918709c4015801b043e0dcc450801b0132025c7f386751cf2479c79a427784e200ac00d821f01b608f43628099114e230c17e864904ee0d241b988a1263d09de2b286a304ed20d61da80d9124e036c015823d04e2096441a83bb2002159436286a31282326c472812724e216144bc864b0142455436548e5812a025c9878e6c906b09641da80d9124e036c015823d04e2006c4728e7d1ca23fa410f88351282232c97c822f0c3226a273ec259193524fe35886af127d326e2b286c50d46250495186b10afa15ec2bf917312f2192c7ef48e584e2025400d802b077a23941a28c9b043639f2805c57b03c92396138801b005642d21dac8e507693a8606d802b047a026404b8f691fea401c8058d8506263a82807c249048e372279ac0db005608f404c9099214e4c7c6d28ea18496229a74bc09501323cd40cb8e96993709e41398ea091cb0f0c1de80db005608f4472931b04e2006c015821b012a026498f88a10d561b6432988f701423a2471f83131d2d0ed6138801b0056086c1da900f2636326c32688a11cf14c6e12c8920a02305ec4b9500f876a403c12c9010a16b394410d8fe8a02309c404a801b0056025c64d864f0c9a25e4465821f2672269a807c3b501b600ac11e82710136025404c80971c9e3da47fa900f26363f9c13f90070776326c805864f20220c4c247892e876b025404c809707824d141da93211ca3025404b827904e639421dac3b502f64cec85a8e66a68b0ed41e08271003600ac10d8fe902f639e499d90b5868a39b273ece7d04ea42d299dd27124bf3b2448148a191420834489504784b2327a77dc09b012a12c2772c09b012e16542af4e6781323b947338193032e3bea733cee5012a026471281911ccd39e604a80991cf2064c8234c9b8136025c36c869524be15844818095012e05ec6258c650332326a99cc0a1041a392a99bc64512f14cbe2388638a63f42a47c28313213149ce2988f0189da143206cc02b00520c3419b80d90052006c09a80dd005a3bf635484f321ca) (q (ReplayFast.packedGroup 6 0x22646ce858502ce437a4cdc87500d201b47054875889a1154229806910ea38124c4c023003204d24aac3d908e523e60d79276916b037c6c64875804e0064225895f085217ec30c845508a6136c26f861b00d2385c6d9806900d6371c6bd89550db645544c48875135623e435e81a910a6201c45a495580d601a46e381f11af6017c6fe86df036a0c4c15f86751bca091c436926491f301ac0348dc700be38648aa82c10e3923864708d4f1a62064c6a648e191c234dc0cb8d7e91c306640c88d349183228c6f448b58ade16f200ac015000e3bc2456c489085522ae01f8077080a1e9c38048a388aa116c8ba48878dfe49fc21a45f7804e00642fb842891031954902487b8caa1b6230dc881116a21ec44386250c3521ee45a862910f6186e45588a30c3623e40358019004a478c11088ad1cb642941e3824d21f922b6124824b1f220f1c85f48ab910222b2451c8b50c36220447c88a31336037c06881eb0032009472d82491fd63e42451c0df01a207ac011801910ee22ac7c181511181186e44088b511f2037c068806923c6186c0f58da30c56255230dc89d0d7e01ac0348dc71af60064012861b044236cc1238de5077637f418988e0910322d403488f9110201b422591e3236646ac35f806d00d6115485a8fc5223a0ef4862918f00e60c4c45151b381be0344036806b003200940f591cf08aa231488e91b310ed473e225806d00d246ae01380191c161134702862512c942d6036806b08aa2314862911c9c2f01b40348e1708aa46aa462c06d08aa3f140aa908c918342d478548b591f222044af91e3066a231445a8625118222b40368069004e006422583fb0852381422a919aa3934c0c37f823310112316036806b003200948cb88c508aa44748d9c6250492088486d48c580d601a46e3861f118939ce1ea8e72a32f18ac47950f980da01ac0348dc1213f427c12690f8925701b4035806908a6117c6e04881910223e6495895f11f1462e0368526925718ac479852d120d22b631588ac8c37186c314892a918b238411789149103478c4408335118a364a8b9c24704923792462c06b224e006401286250442187c03488c521ce092470a48c5914624c4462515580da01a470c86011c1544d697f82e492cb257c214493180da3f3c8d483130c02465c36d91b2910321ec312888101be03440f5806900320094110896512623e4470a9051849222727c8c0691f2236cc0aa9050a267092c0af8f109263257c3158930a1d735b40a98d5492cb00640118e5b216a259272dc06b00d2371c7cd815520b922068f1806b00d2008c00c83371102396c6e38f9b10f6054479790b592be04ea72dc0230032257c09d89651122222c296899b8c56221a4b2c06b00d225946b5815f1d9d2596035806902b2054c6a94881a3c60ccc19b8e5b1102257e036893789e6149a440c8810c4624c4448888b0a5a221a498c9310a6a14c44b24931930a14ec4af4881910242d449b8531131208bc4984937926e08bc4cd50b5917a14c445a4e5b80d238548f190b506660cdc03680230032149c279813b1dba396c862c61f1101396e0ad8f83078e396c125889ca16b0ccc19b80df01a201b401180190c3e22040a881550a4e13cc09d81e51e15411e3d38402910321dc8238880a16337bc0ab8d6ea15b053c6b750a9a15205540ad8ed4a1533bfc0a88f7a8e571cac11c50a781be03440f248ab917a0744455505f900e15cc2dd495592ca221c0e88954a0a7044c7ff5047845e2252813c28905f140961c6901d86d60f32809c0731b3125ae1258249216524ae495822f12d540461258876a01f006401282209fd718941104fe98da24b7a7dec7050f66115421a8f9f801201da761c1ab1d853db615984f08dd31ba411b4f35a47e0eba799c36d06c53ba61ea844f08693b960f88ea1858208da74bc4e11d2b4f4c3e74e898096040c0414e7d8042009c01680332372146a73cd1f7089139b626a84489ca318448024e47894215561ef847e831f15540c747c188ea197c3fe87c09c87151c0c04e3b80c606dc9044d33820a02b2656c4fd07da1a7a64fc55723ad326e15c8238934f06d40a5499f8afe11ec656498d820602124c3c25d0ede1e5c32f46358c6a197a4c1c1d112e340ec35e494b92861a7a4a4c1e10b91250e26883ed0901250642288290c711fc641487f0927b3d2c8f6493986d6462a49ac9cf02562c72499c06b047e00ac075492f9096203c2f3483f8ada1b0c17e817b107d24b62a587318e62067a494c6710dbd23f61b586d891a7199c36e48d189e61a7a420c647108122fe026808691530fec441c5d30bcd21ce1c986e090df13ec2ad8859a2c214aa420c3f90bcd20d600e93528de3192410682df050d08ae02b80b4825b43b4882863722190366453801781b2005c469892901b6033c04a801b005608f4454812d045608bc4a588590c32252410f820d1b5239ec0778f89012e3fac04d90c5129621cc04581af0cce20d4866412d91a6026c04a801b013200ac8768e8b220a09d413c90f5213619dc10f85fb095e441c880848b1285005e00b812d124d11be35985d5239d0a161b9924a84fb09f4723848b1c8509f624784931f79095e015823c825b03648f1409f9a6616f200bc0d90136234404f827d12720a1447e89330aee49b443786a30d8a02540458099012e) (ReplayFast.packedGroup 6 0x225c0ad80f701be0344036806b004600640cc819102da446c7e18ebd206e06a4056818704e20d0c14992d3051a436489e930303e20ae47fb42938046037c0c3834300da3f0c035911b22c60a7c958824b26461bfc8c692bf1e8a3dac89e416d912e0a6c22d829308be06640368ebf02da0a6c25480d1003202bc056865701be008c0c4857f00da12844c486d88953034400c80af015a195c06f8023031215fc22584ab216a1b6214fc06d00460acc15f82b922a63d1489642938322056c07b806d01a201ac02f8019194e23147fe90231ee240c405781a9094e128425490351d76024c25c901925620acc948416d8536225c03680d100d6006436a86d10dae05b42e48d8b032222f422d88b5118a3ff481880af015a1284149829f206a408c75d900d1fde024c25c8f71131e0ae443448bd80da3af46ba9036916b164445a416d82da37dc44b806d118a37dc36b86d10daa0a6c44b931f1c0e0e1c45e898f22ce34d2703c06d032240da6fbc29b00da01ac6ba8d8b1d7a3a341c38df720be3a8a6fbc06b00da3a3436b86d10daa03840689167117a0be412482951d0105b614d889702b6049c036806922fa05b41c388909b17066444b4d7581be03440118019231e02b269ac0e101a234d24c7d26500da43e44c0c249217125160368019004a3a6466845b780324bda14dc06900da225c14d8de8870f16d42db429b80da01a4705806900da35d422580df01a2009c00c8153128a141429685090a6637fc21283870536160c0f481e5066e26821c3c06900da35d40a9812701be008c0b7933b1122362c8628528853717dc034806d186e1b64034806d1aea044c0358dc101be008c99b92b50e5a1e5414d8d8b030e4c841a18df7057e0c4c1c3429b80d201b46ba801900d63704068808f032e35048a080ad1c0e3824149829b0972377c97c810124ed2516034806d024e037c011898f128a06246c5494580d201b4093898f2672350461b80d1003202bc05693450cae35fc4c0817b207e25129a2c06d00d2129c70484591bfd4cee034806d0322367299cc06900da22d40cb8d8a931f01b489785290b22186c4c2c9850a72263a990c0df00464c8299bc06900da35d406f8023036a06bc6fb8d8b26430d4c0c351b3804e00642c091b2a63f006401282a104354c6e2c2851ea61f023415980f30e3d4be615982b91b914b7e13f80a2a5ab162c3ff872e9d77038406891671d760be2272c71f0faa1392951c1f104694a6612c91b69b27073c2e04897912e16246c9525f81f2092c15991cf90123ffc37f800500e946ae03691ab1e0b3c1422b918988aa4622782d17f1b1b117c8be49899a42116c68b489788963c146c6925f112e115422884571312473c8d04989a4be225c22b84551e0a36344c49188a3ef07d42784edda16a347244bcf051b1a497c225806d004a24ac8fb845d08be46648be8fc3239e3b740ac85cd21b2059c44b51f780da112c8bf91a908b647dc8cd527185724a62936c24909b1499616c824b21f1497e6c68f05089601b403491ab24be382c704845923ee37fa92fd1ab00d2112c92f8e15089a47dc702525fa35601a42258453089e380c8fbd1cf131317340b38988a39f009c00c85152367160c21251ab80da01a46f48def08a637b28c7c36d030d45d60688019015d455606880190159447695d82369edb091c7b650fb89e645ea862c591031142d601380190d5a1aac2144e0d9c1a124c6a24f018ad23c02853c249218d40e681c90e69fd716147524d8d9b1a241a495c06d00d64474495911a9eab436c22f90d89e0b3fac03680691aba3d5422f8f569ddf3bbc78281931c5d417e12588bca073092445e4feb9fd6115c807c4551ec13fae0348feb00d2358a7f5c4531ac1385e3d992ad23fa4abc00592b49b1b16bc30d8e171b1a01a42db8e149fbb174c32085e89cb31a642934d8d8b6e363422b8d4d1cb13e462e885e69de30afc9914edd8bf63d1a72dd0e70492449a72cc61b1245363630d8d8d1c2f14e44914d8d8b6e01b48d44d7f8b0a437a6a6c6bd20be214a4cdc45122f121d60138019276116de036806910ea16dc6f4845f22fd25f69e482e492cb17ec80748c5918a3f740cb8e70918b06640c88e5891274a6c0a145b792fa117c2db814d214e2312216c6ab085922260aa8edc8c2f01b47bf81511e0916de4be845b08be21d426f844b00da009c00c85b70c2e257c444842923352226444845b08be01b48cd488988be17ec444488b86b60c32444c06d00d601a47e2911d1eae05bc86d811326061bfc94d8431231e0ef40f6461788b6117c43a84db09ba137c30d806d1132222435e884b10a2214c407881f100e222c2de86171126266c8cd489589e6161487d461792ca2254333861692cb1abc2e886070bd6225e12488768c2f01b403586170b9e179c320889691171b242b2856f111613cc28e841b1126179c2e988968b6f25f422d845f10ea136c26f844b0c36259444c86bd1096214c3ec88070b6e34de2b985bc8b6f049c2db851112be222a69ac29b05f126ae18982bf2345259603680270032059c8cd908d12ca266e0368fc5035201ac88e80250bca17ec86d8249007a4c0c0f886ff0e024a6c3a7884f0292084c0058117062609c44349039231e0ae48c8913e92fb21d426e861b00da01a44cd85390a5a14ec2dc897d131e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fce19d8d0c9fe314b42978b089fdf14bc29889d4925b15b44964e9781f63a5a3e0c4c50f81260e29e89829cef011c73b4d4d8c9a35324c0c0fb13013fa63668fe89f7b03ec7de4fc589f614927afc4bd1ebd3f0e0e28774880f0afc20346f381f61bca6fbc69b1bed35d60868d748bdb19042f6419b812a066a448c1bb11213e3602192de9eff01949874f758ad249ca721c1b31c8522a632088a89ee31ab44684f6d807a3dd27a0c2c91e81096e15d825a90cb03fc4324477898211da6c5c2011b1524c602e893088e712e42394f6b83860a7a438c10710e12176031885c8f63042c3d8483781de20da0c7c1c3031d1a4e3058692851f0b3c14748c38c96230a4c6c04b13191e3e0e1878e9eab175431e40158c020052782c0d501ae09a401984809dbb135c16880ea9d8f213435c4ebd83ee08f275dc303064d3a8e2c885c490571b4c31f808f01260234327864d123e23d44888ff110561f243f98ea3093a0fc420088fb1d7624042a784eb0a2d3aee369863f123e19344888ff110561f24049808d0c9e23d4751849d080223ec1f8916c9d47193c2bc88f49d430e4c36f4e99841a19248c34e8d858e090a73bc509025d39c6017801d0441397e9958003001e37e2703c02f06d2491c27d81889bef0d8c1b4836d2441370e2148d7f084d362e19082409aeb0f1c0f44d4d8da6193c86f84229a6b07dc1204cbb801e10d2653d26900ed1ba61399300802b00543744c9b83ea326a528c4fb0b46148a4fcc5a3209d268602c813c8bdb10042f641ed83da39dc7f1498f8ada27e24c4c3670512484a4c2c40107f629420c7c123031d066e03481030335260622f85b909cd25f60f882bf046925960818dc292630a24497c5fb03f2087a495c4f50ab904fe0e1813e919b03d425f8752919315b492148bd8d3e0f8445cc5e1006911ce1eb848b08e522d63068e6c916307fc90e4899a03609ba44bd09f04962602448d00b031121de01081348d271a4c34c924710eb0b1c11f4871851a21ae02b80ac8ecb116424b804501ea12ec1ea8ee90f5e4ab43d387cf080614c42704117811e045c0d7927a8e230f5425d80bd0e1e1bde95684348c37014423480828c2f48140f145f78c8e179a26cc6af0ba224bc35c416d8c023a8200cc16d0032136422b84551f9d13660348d7b08a635e2254c5850a390fce2b484ed0a150f8e0f88f6c870f1bdc35e429f8aae0622147c351051d0a4e0d4838681c3086c2fe405f861e465200cc897022646ac0b68127089601ac034801908ae114422a81511dba017c89391a123660a4c0b780e122de03e4958824b05661bfc94d928712ca439c26c81f1046e084c49891b081c3038406f80230cee3aec36c90011d8e0db40c3819720850a4e225805f02da006422a845708a246848d9806b1dba225c0a891ab01c21734149916f0cee1b6443b9001052a396a149c06b224e054480841ed8332064472f405f82da017c00c8457112e054422a91ab024e01a430d889902de07b40359127078e45bc12588cc80bf00640b6845508a2115c225806d234214a42c4895f1a9a01ac8938875207100660b68897024e01a402f8453089e380c14f844b004e0064149895f08490a7e03685990a510a4e6bf861b130a14b429989a080bf0a7c02f8069112e049c0b78da302da112c70a844d0526381444891b30b990e1e07e8ffe80bf01a470a816d00be112c2268e0523663b6202fd1ab02da225c089829f00d2385425d81ed00d601a46e3805f078e0ef46f28dfd0566040418981b5254221ac1988870853f01a40b6829f1c0a113470a429f80d2225c0a78da3029a037c068829f03c90e0e34e832e853f112c44b8127235601a40a78da3187a46cc1c183c3053e1b621c1c069112e05340a78da301be03440f1429fa1be17da14ec1a90537044c95a4213836e4ad20b6c29b00da3c140b6829b112e01b414e821322ca117c8b142138706225c14d80f907c60544109892b04960acc95887070ef20a7a109c3e302a203e401d844b00da24ac12592b10dfe1c0494d870d0e9e25947aa82131d7a117c75f421383e2009c00c838704fe122410985e5084d0e1e03680250146065c96f827104ea0e1c7f7919121550f8e0368fc508be3f0a1c3c06d1f1a433c089843087070a6c0368386853b112c0368677053a049c1c1844b01c601b4013801912560e1c1f88425084e44bc2fd861908fe3d5412488c9116222e4238876508be46921c3c38708be11748cc4387a336116c8d44383878e01b407083830db2400414a892b20a23d521c1c0df01a20f8a14ed0b5131105b614d889700da05b4839838720d20e0c8ba9155053a01b465d8ebb094e420422d908a870701b473880ef1efe044c0359057024e185c01d80e101be034401188c5030e0d0c254907b036a0afc189843126461cb41248795209a0e0c1d482f904e20a241f990608953008c06f818706860384068806d07763d1483092f307e701ac036905703ea0ae4077808d0896017c013801925ba1da497792b70dda1c449818837209a12241f992ab21010e1e44b806d02da3dfc089806b20ae049c14d861701be008c95882b30dfe4afc94d843120f60e1c73888c51e8a061c83083431fe50e1e44b829b02da01b4093861700d6415c95887070ef20acc12580f9053f034400c897c852716bc1c3416d8536) (q (ReplayFast.packedGroup 6 0x2a129ffc4ed10654af627691c4a26f1a0c89b4bed8d564af255acbaf0ae22efa550cab50c8619145504ab597da192c55a4bd797ae27c29fec52f0a6614dc4f653fb8d621abc5b04bd78a6214d45eb53f996d614b45a74b8d971a2e7a9fbc2df07593fc67f88b09166a14b45914ff1a7ee3fc429c8afca7ef2c042998b1a971b14e45c64a0196ba14cc5a449f1940e27c42968a00a7eb4f9c1b053f389064fc626784d10db94fbe36186c116554fb63258b14a7d715c42b38b0ca7d3025c04c8364a7cf0c241858034a7cb177410453e186ca02649f053e3858a09a29f0c38d24560d949efc2d10dbd4f6e1b092210d3d4f6642d922f23894f5e1ef8480a7ab1aac18485dd0d3d4f4e0fe821aa79f0c0c1ce8362a7970c0c1ce8360a6c71b0c9b1521d905e1e6c1d951b18ca617f242cc035061222f21f6d24511a62cf21aac651207d06762b9819c830b009c0c2920d06aa487424243558d5a193c2c28355090e0fac8d84185804e13d40c281830a450d5647e903f07d9061601384f50afa1574356864f0db20d543c08185271a107427a86ad0136257c45e84f510b1302e605856b0ace2fba605cc0b0ae22fa29e0c5e10d3d4efe2b9856d18154ede587856b16494ed60398162a7670d9c1b182cf04d14ec63518e66a75b15cc2b68b24a7531ab4327858511f93f7e3518fdea74716042e2539f86063dc29cec57d09ea145c89783df00b6109a9cdc0a11f914e3e2b98ba8a71b13d42be8516a7170834515538986060e641b053878af215cc5f74beb8ae62faa5cdc5730af22e6a5f5c57917d54e162b98579161d4e0e2bc8b10a70315f427a805d00b21472070c64d01c1417e82f8268a08719448214bf98ada15cc5fc537f8d5e4b3a9bec30306d13b463208ed111054dee324882ea6eb0fec896c8830ac3158440a4027804e44b29b9d1f31105417e2ee905ea6e314b41fd850aa6db20443ce536b80ba10a29b2c1c90b954d8e2769136a68f08348e547c7805e09a21a9c5830b89009e01386cd0da6193c3708e8f0dba12044a183eb0aba0d6c34f4027a68e1f1c2bf86dd0cb2234c013846d14f62c8458f86450baa18e4413881126c60d4c58e536391a62c7c74c8a26a68f1f1c2bf934706a71aac36c89f906a61b829a3c7c7004e15fc81188d3268e2ce45688b3d26c61b84830835313f14d8e2e886b3150a19245a091cb041a28c29a3c5770d4e234c23686dd0cb24d7c4a09346a6bf19043228a80a6bb1abc567535b8a5e2cc29acc20d144d4d4e3d092daa68b18945a0533b89f614aa89bc6a7226d1cce3f0873302c54c060e781cb139948660e592da8f8f009c93993010f8e11b45858b21163a15e43529218a61f1acc35292cea603038499d47c7804e234c236930f0aee2c545428aa516722cf420080a10ba2127498087c6a61f11b455185770d4e234c9a2930f268f1b0459b85d5108a20a497753459622486690c86dc97e715dc5f9533b87da120299cc6590cf14cde36088da9547190455140e18066008407043ed81d2035c1f6532b8c8a190c53c531f81421272987c4010ba61b043538843260320442fb4bf38af22c2a55cc36b06060e241b14aa5957219243238aa495732ae43258bf2954719143218aa287db0be483d40e187da0f7c07044258bfa189c21252f980aa02ba5ccc57917314bde0e79398a5df18e432c86dca5cf1a1435c52df8c4e2b0a968c6430c822faa955c6430c822fd2013c0270306294293bc6af0d71061628181850ab949ce1c686e0a4cb1004867c64709b1408e1ce86e088f7190c811418387ca13342404027830611ec013809b06da1b841d08e8f219d490e320882ea43b0fac29552198cb22502909c6c10ba619048d6d1f30bd1433e82091ad05ae19e280cc20b0bd111ee1b6857f08f6060c04d90cf0dc20e7c81f8695203246b24a0c6c10ba619044a051ada08246b407551b3839e072c50251a58b0a4692849d0930b7946c61ef8516a3570dbc8304ec7904e204444145c78d461a9459d4145828a171a3c3cec70f0d469620d851681c700c4010813a804f009c07151a389fa00d28c7c2d907653f063208fc0a31b4b9c35b51758682332a071c0e3090d45b63ef8814a2cb13441689164a05305ec814516584de00cc24351558a5e14cc5ea515383220eba8a6c84d0d79452e2689141995a121a89ec1771e6541968a590650b6a4532811c5d52045060e0c1912da41a14a287cc0350616438627f869ea19f0e8437050c582024c5285ac1cf07664b4435c4801a45e200284fc021044141ee2688678a0e7110c52850618d521b62827d2190d79060e2bf8183209d417e0fc85fca0af40ec8dd50518d461a9c591504d837603aa821c2f30cf140e602e82aca06f018c8d150238d8243824f3c1cd13cd23ce00c88f288fb1a94811419d839e06720c1c183206211f281ac1ff059a09ba818c0d501a609bc01781869ffb046c09e447d88f611f27fbc1bb03d111f604d90310dc1060e7fb85590afe11ec23e809b06da06141329019030600d425a805d05ea0ab20c1c263030603aa661cffd0b6216e46615031859e3d140e0802301d5408e360864120453d967858f610b6a3d92811c5d321c14066036852aa0233ff46944ff7851a3fdc017818504de0b4433c500d8c822bca805c6c50d822b927feccc10b6a34ba7fbcf450dc1) (ReplayFast.packedGroup 6 0x1552a6dc1ff269953662c581110a8a0622171d2ff05c5535e15a87469edf06ac7b754d5849a01d2a69c7050fce1502a68c03900ed533600e94cca99f0bf41a5422380ba00d420982229c9f02440478e4ea99b00c42135455806600c4a2a47ab8f561c4aa65c1ff059a08f2a64c04d0275531e2798524936f114c4db54c587be50122ddc4cb097e16ea9bcc65126f1530e2bd85950ab9530616a82428b27164c2e254bf8a6e15dc7ef49f98afa27e289ac0f9226a01e2a5ec4b909c5088e02e82228e671ccc28854bb899e11faa5cc69d0a4952de0ea8391079d52d632c9042a96713fc29354438ba6204c41494430bd152c61b782f307993f2617e85731f920dd439d92b30695399e35185791ccd3a7602e8e9ca5831a9496048fd8ca223f2a57c20b05594aae9558c190c8e2fda9e4d3c904b54c460309310a95b491c12054ab8c223f32a54c1b70535529e2638ee8a94b12ec77454a389820f6421a54a187721b62a4fc1b7029552761ea844f29371424201492b8afa24aaa4cc3930679525e3289204a7db0dcc9f6549581f201e2653c0f710ba00ec65354938e0a01daa48c2330c09046608c81130a19523e17e8318a59714e49659244a91b04f40b7548b8ade14bc8495185a30a181aa44c2fd06ea0c62a43c641101e20948c39443a542082c12a82a49f7b12ec7de429d829e0a72708c5891c21507e3209442a5431904a0f4bf98aee2fe2441c641110542ee32990ba833707140cd4f8d81e63e328e4c065239111be360846ea3f70b0c8fd4e078612381a4d5c065135544ce03192a09c2f018c70b44af849244ca256c4af0da612b26fcc45b007e01da427c1551f7a11548fe884f002600146fc5485811e23e29bdc6a526f547be35291ee85d70bc417580eaa90715ac42154818b023b62a3fc6dd05ae1b82337c66f0dbd4f7e36f82d127be0d940908188a07740ec35c503d8cd240f2a3ec59d1d1d1fae2b684ed025614343f588c8a8f70b2c79c4397872e0e54075515583c20f3269bc1cf1a6d2ffe8aa8bc50a722ffaa3ccf491bde05447d9547780a2021a259c095013612caa08c52727d7516c29250e1955e43829dbd3eb276d4d8e2b49362956b2ad42b7857517652d8e1ee8aae940328045b144258bba1092898cb1b07e62c92857c2ab055a0bb4137428384b20a0a856ca230a7228aa854d0a91b3242b46ab4ea9812e02641b344258c9a109274ec09b28213a1e74391311d5209e485f4e879d0e09cc13f8e9c9d0f3a1c13a90aea8eb15bc2e05473819e036c17c426b858a09aaa38c4fb0d3d51be0708480a8d303a4a34546d84b20d22a35c2df04a549e60729278a8d3035c17c516981c2121a890cab906793e8e0178fa29c1f4484707824b22d150461ef80349f073e0c5ba853316fd3e0e2979410884b007c019842491133e0c78588891ac5519e95a800b1011519617982ac9f07518c6bd815b1f05518e0a781511b4538462618e10a8c30bcc15283cd28bf0b3c137525fa4be2a1aa2ec63704b93ede1f5847e9403280429c8fb6a8b7134c2245459865e0ceaa2bc3451361458e6f1915d08a2458a7dbcb47169214bc5a74a5994b229b426e8a609e9b3edc7a64dd9955e1a7a3e0c6370f8125ae6ec8da912d6426aa08c53916e14fe60e28528a4bf2b9c12c8b408ddf00f412486ee95272a5c2978a92955f0c1492f4a9d953a2adc2968aae9bb34fe46ec525f860e00d25dfc2d5047d27b64f689eb0a7a2efa4f6c5370a5e27b2600c06524bd2f5e2b884dd0b8127c65eb89f1282230029fcc24d048e36f25d0c4ff060e1a7a5c8c5250a5213f42244b63a7f22d8a5c6cb8d172e2e842968ba8971b2e34299852f17213ede7db81511bf9376687a896b1bb1515618683e09cbf019c72f545380b604ea9d5c11d2755514627e83eea89f06fc7d8544d89ba513260aca6d045e3052a26c3f70a5a4682a25c50109013d2e29a89d288f347b47a5847923e151261fd9372a88f13b42b492eea88b174c42054438ba618e2a20c39d249550fe1ce8f3e89b30fc426c543d8b32234aa0dc38d1e7d485e90b90d6a6b34d6453d52efa5de216a143d41b050d50ee3de87cc8de33a64a0d86f0a8671004a195439873e50de33586dea86b1674371543387f62ec29efc39f27be0d82930d40b24c11fc631c87f10a994f66360856b27b122e634f85df8bbe22e23a6c7d50e994d1e2e98641268d50c65758de115d150be02e93dca85b193c25a4abd8c92190455e542b8202138a763cec7283d2ab63248641155950a620083fb17654ebe9d7880ca84f049c86f542582a23ebaa11d2eb0f7a11caa10c64f20c1507e2e9863aa83b0cd48f153738d824dcaa0dc771102d506610689aea82f14b41fd83f28f730fec3dc52c1908a174c9605415845e18129bac6df09ae1b823f7c5ab088214a23dcc7ef27fd118640a87b908c1467e0848088954b14b49ba4aa395462a928b6c6a5242517be20083f322da17ba2f6c6c10d4e47cc2f64eb987ee46848cf848f1d71504e029813aa82314ec5e3540f8a6a2c02a06c6590b121b729a9d3530d95502e2678482a81313f434f540788da0fc425552efa45e152a3f7c7ef0fb60fca8e2c471238a1534345858925dd4f861c693e0a80b133c24054038d622b3a9f1c1f927c550061988328a7db1624370521ba4361ada995d32b27da))) (q (ReplayFast.packedGroup 6 0x1aac356844b085230d422c8c3c824b0bcc17a801d2aaa30e4611830f0d5639c4614814d022200c435486ad184e049422584290c5a19d40d48143186a17fc620872d089a498c61b861118560b040f88238824b309c1798c39061e0bd400e9555029a0444092811b184630940d781430e5e1f5414e4c398d520cec618429d853a03fc27485b918790a76018801d0d561ab461c4125984e03fc3558e7118520bd400e80310d5a0a7433a8c41097e04943e684e3187312242158c35092e02bc60f41259882308401886970d2a09c494e8199183e0a3461682bd03e6097431b8c3923e2155c092429d9842309c61f88650f9e4a9414e5555a50a5532aa9d2d909c532f624781991979554635586d10d5a0aac7f4936aaa9f467453282aaaa9b1aa41a08c309fd300cc0108fe8a743015c9d0554b8d9e1aac356842300ba12c41ef8428aa9312d462a8d17030620dc2478d18aa8f1ab40a6813903c60d0465b815b18e1551607d90b11bf2333aaa1c2bd0cc155067ff8e17240f004c21a4a49a40e07041b049b583ae172a4d9c9b3039a072c52449b3936a073c4d9553f8242061aa9ec647152154ee085953980a20212a6ec10b0111154624f855129b94f6632193d8aa6f073c46444b38ca612caa9ac4ed02561432776c1ed1dd925d62b5856712ba0ed44b344b38b0a106c25949478d861b144a34973aa6a25d42b38972aa6b15ac2b88990a43b1a8c90e5533882e3a92a98c2bb22654bde13c82751e213f461b58ea89ddf0e4c79f49418d4a2502732c57325ed09de13b8ee09cc7398c7e881971ded369e95694a29a7b0c0c7544d3b832e3992462c8c51ddd34e669d8da71a7209cc69e4da784ea09e46d3552f8132025c1ce937caa534ab421b4da58132025c1b583649a7734ec6d2827f1b91545601980310619544e3289060aa2304c40b952b18d82190c2bc882e96ff15cc2bb8b7e973f15cc5cf4b838ada15cc5c14ba38ae615b45d15123855633e608380ae99c30d7c34f4ca38b461b72646c573105d32262008882853b165c64a829d1981321e970883694b7296c5914c8588aa3342619c52509a6149a52dc401162d1c8634b86d10056026400d80951d523fa400b4597a316165c09386952a261c8494681728e4354a4a8a87212a2235d2390d5150b2e05aca89814d0d9a1a5429385250882118c52d8679184630d40898e770db61c84619929b2a4131fe220852694b7544c34a852708861b3433c84630a4a5454a8895310b2e053401d930500ee1bfc95f929b191233841878c7f06460b5c7d8952f0d9a1b3c25a86ad192632146478c490496142424b8a5a98ff54542cb814d0d2e1b4419782d5233a08fc8028fb106c200bc0f78187191a54846438c83189231fc13c825a991b32348918ca299c354542cb814d0d520ceca6083a9077a4ac46704c898b2e053464495210db633e2982c0fb01f233fa958c6ff0e0e4a6c3bc95211926321464480fb04964c12670ccf919c203e412592b105661c0aa2cc6970d523d041e3932728b154c622595138d5254a4a89552f8226051aa96d531163954562cb81272a2a05baa95cb3b14660834543482194562cbc1068a7e8df71bec41055158d2a4a3436785cd2a29543e355804f044207e410e86d10d9a26348ef82a8a6b31a542934fef8a4e3b6e36886cd08ce1ec44c682a8911f1b3c2e645978d9e3fbca8785370a7a165c2e6952c8b2f3fbca878537231614f444786ab0da21ab4366952f27263b6c084952b2a5a24d4a88859703c603a49ac82eb05594d663569358aa63083453d552d8d5a2c6aa95c109011254aca96552f9fde057c0a98c22aa5b4a1476d8051199d54ae9c98edb189e119c66a876519a1543e095950e9fdf1aa435689c91fde2734a94c6cf1db1165e367859701d5549e22e845f1a3534ae05482ac9987330c6958cbeaa4b49fc3d251dba3b6528a695c5b30b7234aaa91c4a1085554860da829aaa3f1744964551d81f637e2a8dc4891069156e0c2855aa6e719049b95519a07a4c6281dc6b12075545e2d58e8eaa2b1aa4a89c6ad1fe14e8635586ad2741544634a81bf0a49165e2cb85c4aa1f1aa43568b22911f1ab4447550d8d2a14940df816ea3171a548c5550b83ba1732a4ec04729391fc632184710ad61fc2a0ac6b3282954260df9272aa0f0d7c3c793daaa0b0e341e4511f827e156a844d11f2111540e6d8845721b14d2600f9348a9e353c486f550188b6457a870d0e1006951ee26b947aa9ff16b437054fd89f63edaa47c22f291d53ee5418ae304b22cf2a6ac06101f20ac49a142e3a9aa093417154b7a96e0e4c36f83cf03b640f2a7cc6ad0afa1b62a7ac6d30dae0aa29d7c56909da174c20085f708e24ebaa78c05b0a2d394ea7a94f11ca553de08d811f0ab953d60cc8e529c9b06640c88e4c802b132400a54f381de01e2a44c1ab01fe1c7a781c2d104dd3be6359822f29113bd61cb86e09cdf1a9c2bb882e9caf395c0cb81911cdd395e72b81991fb539ae7358e229ddb38d477a81931e153b8e77681931e0539ae77181931df1394e73581911ca553c60cb8fd6a9df2b341068a70a9db18dc4b6425784ae03aaa6ac03d29a942c601e80769f6742c40b081551f6553ae923823ea9d300bc09a54e7805a109aa72c1fd1e8d538e02d8134a9c3406c13354df899e155c2aa54dd899e) (q (ReplayFast.packedGroup 6 0x10ac2448c5b193b03bc92d47c1993a1c2c14480df0d9e1aac3548651089618b433a85ff02b6316c67984b51a5a114415e87c11a41327606f8c5b05e604943858d1704e203bc64e925a9a2f1aa43568cdb829a0d046b28cd1aaaa057c6864c9d81be327462d4ca18d520d046294c9d8912037c38582891fd20494619cc331a4a124c68d4c338d9e1ab434a80278902501424280e7004e061c2ae470b99aa037c62780390e1603bc1798c4b029a01dc38487d504e2496c24480250d561ab417a848f092e334c66783df186610ac668805b097631a427381970b5e3fdc64e4c4b8d5245d2619c4630e16037c62780ef0d561ab413884230cea122466d8837097e554a385c0df189e03bc04686510da20aac03086cf0d561aa435682f504e2112c316867519aa336c22d8455097e333c66889450846184424484b1198a20dc26682c10e164cc40d2880881bf0a5c62580df1866112c22d93a1199d30ce06f8c4b18660a5c1468ca10156015c6678675198e336c0c184bf19a633be1eb8c849943037c0368c4b18660a5c1468cc70122009403086cf0d561ab417a82ed0ca202bc2448675277a336c25584bf057a133498a81a51f61037e33a8c4b052e334422a84bb18660a3466382f519b6037c64b8cd30c6e0f647ae84891902138a64bc0570d561ab465040df852e0a346638cdb1896334422a84bb1866025401286a905ea0bb41798ccf07aa32146698c9700d6037c66286012a8e39ca64bc6dd099e3ce2642c48b1a0618dc640c7cd0f7a11d2625c29719a930ce14b80fb19a9009617682f3004a03dc0778cb525ae3132012c6ab0d5219446408025089619d43168c33052e333c66a93a1190930ce0ad88ad99aa117c66b415b88961b3c13882892a96346c25a8cef1a3e115415e8d172a9218440c1870b19c6346495f81f528b9009664081250d561ab417682f304e2009466a8d1b197e4b5c144805d02b6316c7f488ad24b5009664081250d5a325ca8d8025197231540cc89a118e900961448fe90d561aa435682f304e201742158489004a3134619925a804b1aac02e8221004a1ab41448fe90856122409282f304e2056c4d0925b188a00ec03b87090faa55140c88c4aaa8b21942718c5f2a4712dc0e18406aa371ab465a8ccf189e06646348cd980b604f264bcc810d561ab414b8ccf00ae325c650c3df2a45325e6408297199e015c1798cb5194204943568cd3192e01dc01d813d18d1325e25c87090faa260466b4c8185da0bcc138803f1902325c14b8cd508b6328403b92b70e121f3c66c93559a06334a66cc29719aa049435687d510ca33642679355090602ac09e8f6b18d2064464e53558aae4d5464e4ca18d5232829aac6ad032231a4652c0530279325e13882f305da320401f83f1024a1b3c3568651096a325c62d8c4f08b60a240ad8fe900ee1c243ea886518be329426b8d0318b211fc2ab8c4b032226846224d03891652f2652cc61097e5014271848b18b1325e09286ab0d520bcc1388c970896116c228862d0cea33546968d210bfe0a2467982bd0f83060c3e08d24992f00fc3548c9719aa02f438792b700ee32860a69174992f00fc356815b00ee1c040cc870d134202f463c415b8d5a05340ad8d652aa9320601f86a9196a32fc96b845b189a02f438792b700ee30ce0a68341196d1f061eb84930f81101e35586d105ea19448209331012a4ae2092c6ab0d520bcc73881251866046c20383410676059c0a6830f1902335c6418c9d196a4a2c39791fd0faa1c1466a80f70d561ab422f85b92a8a546c2744c8198661aa417984070682059c0928d030d5a1aac64b8835003a00c42148c330d520bcc203834102ce112c244833b061e05340928111194242c437f870925361f540a38c81192616e42744c97824a0bcc354840706760c3c6198341029a059c08d8d031942325c6528c8f251647f438295272161340e07d80f7197d325e17986a9080e0cec1878341029a30cc0b381250222328422e90b10dfe1c2494d87d5028e320433a8c93192e12fc4c04ca185e61aa4203833b061e0d040a68c3302360494658955b192a4d54858440798661ab409c8c33024a0bcc17a86ab1ce2332c01e8407004600a48208ca100de05d2650c4b7194205340f48d0d0b5e3ed46854ca18d5a04e2203cc330d5a101c0a68138880f039c619811b19421aac7388ccb024a01bc0118029005e1ab417684071e8205d409c440799161a5c1948d03047a337c12481f1080d30ce17986a92aba0d046198d0caabf188411f555d829a30cc092806f0d5639c408882f319ae00f47f9830f02e63254a86814323fa1c14aad807701f634a2aadc1250062007435586ad089610a468e955988b634a2a86c30f018e02ec0da926d1a2a0c8c6744ff38d523fca619c12500de008c014869505e6165caaa950d18664102aaac6a9068231c27dac0fb1f6930962cb8c70824b007409287b126b10a762cb8c6a824b30ec17982f5003a555461c8031005e1aac34b86ad05da049414e95590851111e0b38c24853b0a7409282f305ea0bb461a801d2aaa30e401786970cea310425f84472ab3188411f832b2aaf059c61fcc3d184b165c6104447803a555461c8c23061e053408886ab0d5218b42ff8447186e0f5421b87b323fa051a223c02300521a5c308832f088e3d0214ec01d0062) (ReplayFast.packedGroup 6 0x37caa68c272aae009461880df81be009c35482f3024a0d040b58c670b2e3302092cd0d184a037e01381250d5a0bd478394c902ca32da013c025024a1ab41798027061e30e414b80de82b716948eb40df85e61aa4013830f067631c42cb8ff2804f0494179802701be0bb435694c902b5101e6128d0c85db072401380df024a1ab40b88297809a04f206fc1c9004a0bcc0ba954c804f009c0e481250da21aa434a82f30ca20d0406f816f052e553c14ec6110a4d0a5e3568ca481bf456c01382f30d520cec14b8c6303520c8c6398341029a01ac092869505ea194429285270292134c3938407253a070c6328193188a0a3402580df18da07bc9e44297a2b61aa41798341029a009c19d832300d609c42cb8c950f8234540d4811310ba0a3414b898d0e4e1cbc67a8cd708964a743ea81f304b632c469480ff10ca1d54a918d2e804f00940138c2b19d2337c8ad829c82b71aa41a0815a804f009c9ac425d897616e422984e6804f009c01286a905e609741a0814d0e2a308c60f808d01e230ec33a8c4105820bb238ac02704ba456c38a489d8042112238ac7c10e2a22742cb8c62913b019413881a90b2e311433a878d0f6231f463a80370582125c46647c198ba066463d471598b6066463c425d83920094367869705ea0bcc328832b1872314c0cc8c71009a021468685cd08ca342c25a8d050b72125c5aa40df80da0254367804b131a119401a83e509562592013c027051a009434b82f30656097461c402781be0a3433a8027004a1aa417983410e2a097612e93588e2b05346118c2d1876024407f82ed897e40da12ec04b1db5037e33a828d004a1a54620804b1fdd009e15c82c119ed009601282f30d52009c1a080df00de04943568ca502dd009617986a9004e0cec1878341029a037c1468095004a049434b82f504e2059c12e81d705da1c541979327096e165c64a950d1a2a34a408980fb19ea1d5604895308e2b16bc1918715113a51f47a04715807a0924674867519ce33ac385c4bf1f690bb63678c6d18c60bb463281890b26462ca2c42ed83e60c3c94587270e5a4a74931825b0e15097601386a905e60d040b3833b061e037c146802505ea09c412e8c7b18da318c0f982ec8e1731cc191871518d50bb66ba8ff7034a06f46328f6318e61c9c94e825a84bb009c35482f306820cec187814d01be0a3401282f504e2165c67a8c9503e6044ca8681430e4e4a746ba8ff7037a32c412d8d14804f037c04a8025024a1ab417682f3004e329412e95551916079c38585af02a200f43678d0b1a1a17147da8f39097601b4683470b8b5e054401e84b71a163ed4686425d8d5a049406f8ca500de05ca013c0df024a1ab417980272826056eaaa85971a19009e65b80f7004a037c1468ced03e601840a680270492337c33a806b1a16344425f815b0dfe42c46fc844b08aa1c2c682415b857a024413892bf101209740d281ad0c6e101c68784cf1a11009e0a68cb701ee009406f803d024a0bd403a87090faa009c244815b1a0a325c6848d0b0972138c22584550e174e84683415b8cea342c688845b2649009e36786ad0d2a3d740578d050042342c22d80271a06342206fc025007a0bcc06f870b01f61d5403b86ff2536056c62987c1188a165c62e47c18d520cec18792e3189230cc626415b8e1603ec06f8025007a1d5403b87010e1a0494138925b017a1224247894505e60bd43aa80df04e21c2c07d8025007a01dc380870d017a496c37f929b0ca21b4410582ab024a1aa4356833b061e056c3e0813d25c6016c65c8c8f186706a40a447c18eaa037c138870b01f6496c2478489004a00f403b87010e1a02f409286cf0d5a1a5463a87c118ed056e24486cf0d5a1a540cc819702b632f43e08cb882b7056c2cb8cb082b702647a281bb1fee056c0c449458d9e1ab434a8d051a121f061ef80268eab0bcc354814d06821ab409c8cd08e171aa4179870b029a0d04685470b81be049435682710e1604f4010805b18b603bc92d848918651c2e63c86510da2009410582ab024a0bd4179809918b606640cb8cbf195e3d140dd81891fee342c0adc6cf0d2e1aa419d832f0b264c9a06fc0250d561aa4138844b0cea18b42ff80df1a5a056c67386111a42115c694415b84923b943aa874f1ed9037e35486ab089618b433a802505e603ec22f845501be056c385814d06823432385c6a90d5618b49818ce90c22348a0adc45f08b6112c35586ad04e21c0438688370912108c68e40df8bfe32846308c57029a184462882492606499c77240258d561aa432880df0e161f04012844b08b619d40ad862c804b1f0407d80df0e160a247f486ab2552009417682f319b632840a68c591a2e31546fc87090faa138c25b84bd0976317c4a28f389a2f037c38582891fd21f0466d82f3194231640a680fb0d561ab402e822103ee314433a8c61097e4ef42718c570f9e180495692b71f3e20e262cc6ab0d5a122462c8cf380ba10aa62cc489029a03ec62a848b1bf2316437f867524fe31840c184bf0eda315a66dc7c101be1c2c1448fe9024a1b3c356869505e619441388cf3096a336c2478497004e346266dc0fb0d521ab466d925a99e703ec35586a90d5a0174215848924b605341a0945319a11f0606f870b05123fa409286ab0d5a0bcc32882711a2e1f04aa8805d0896)))) (q (q (ReplayFast.packedGroup 6 0x389404881a51c72132415e844b04223fcc70f4c7798ee17fc1088e1f0c1e184471c8e2f086e3bc60ab8e34886f034c3758e2d061e084470f8e3309920f5407f844d232210dc71587b3038207148fe825f293e38da63bc0d301ca08fc121801f00660c3c942814d0879132e2648e38887b084470f86eb1a5a38d47168e2f1c6630cc8ff94a480e306940728d3100e2401411f919d048640dc712830f1c72024415e8e1b1c520c8c2658e331c3e3bc407d81bb04be44ca038ce1b0c1e38e43088e2f099234c403880e5047a07dc7108e29087a187c19d443d9a6238a41268e27078e0eec2658e1e80e338bc71c85ff034a0c3c0a4872f0f6e10ec21e8071001e004c89982c3057a31dc7154f7b81ca4d32374cd31034a07dc710803d206e1ba471581bd0382387c70d825f01ee4c2a374cd3103ee40dc0ff8e2504020dcc3748e1f037638741b494568dd307fc7128d3103ee40dc710803d01ee01d438387790dd23dea81bce21049a3dea618c30f2996389415e809101ca08f40fb8e21003e090c0d280d3186202143a7844b1c5e13247f9d54101fe38ca618cd3110d213247f944cb9a6203dc71581a501ca0184265830f1d7a532c1218e211c4a18443078e2f1c72132468a92b7186242c2265cd3101ee38ac0728c45231638841268e270cea38e416191911c5e184411f919d1c4a2e1c0488e37099640da8c8c1a50586132470b90370122003c712843d0bfe46728c5cd3101ee03940fb8e51200a38bc2ff860f1c7213247398e931c5945d68c98e1ca2b7532c0488e24a06303ec9884ff38c2238ba76dc2bd1c720ac4713860f1db531de63b8e249fdf17fc9894fe9a9963892774c25d0faa1cba658c4b907ae11d2657c4bb0f9e4ab47744211996238bc6578e3904223dea7cfc4bb1c6508461088e1a9963119c6584f878e2e11227bdc6751c4d32c60848cb09edb38e425f81010bfe0abc70d8063036a3d6471182cd1c4a4c7480a4f59836a018c189872b255e4a7c95d801104711cae005800d0e553c1e158827305c93b6e0858d31021a387c71980ed01aa3b6c7118f071de208fa7a8d26925e93c1e076810b1a6238cc0868e1f1db6388c06a8f511c5e3c1c11f4f51821a387c0858d311c6603b44274f0781da042c6988e33021a387c76d8e23006605540d480d7188a11242258b871c6a42c471b85b90dfe1fdc2c64ef1988a12ec25e8e2f170e38da76dc09102aa06a415c824910d23bc425e84bf1c5638dc765c6db1c713b060aa8e1a85c70ac413982e3274e4b7274ac4bd25d138f60368e3c9ca738a49478e209c7b134c0e287bb06ba40c2697c04f1c42091c7138e29021602240b58e1f00ca01447168021116a38e41608e331c3606a4044814d1c6a03fc69784590b7212fc71884cd290a38746ba84e10912327ca7e85249aeb1f3c3e592a528cd34be25c809301fe119c37580851c5a3a9c01088b51c7234b47118065058238d470d85b908b206a48ec4d2d88ce18448d384489a4b006c04d80cf1c62021471984671a2238ba68fc069021603aa68bc1ab056a202268ac09105764aba130c3e104c1344664580ff1b4e1f3c12e8e349a1f19d471c4d09855e0ac415982b71c4a388ca6d8e3899ef0acc08084d709a238dc71880930976019c67acc8b29464ab49578ced836e386a675ce27049a040415b919d05ca09cc7124cdb82120c746988c8b049a00f465e4cc1877638a2650c4bf1c711d3e99e80d708ce00cc30884488423328471182b30212019c3758e351c5a0f54714934123ce388401b81f1048e38cc25d8101294a045c3d787b51c3a1d3c9318235061e0c4c7158211077a46547124ca1995e38e416a860f047e007c6504caf9c36336c7138caf1981336e657878d1c5a132471a8ee90f6a498c084935701124a14710801f19b60b1caaf4cdb9c460b0430081f1047238a418983c71c5633460de8ec09983042494281090c3638b42648021011238d42258ee91c664ab408087cf09c6139c24480df0b62501471b4cbf878e38a265ec0fb00f132c60448caf82d638a2650d1e71c51325e08084e69917114c71a4c7d84e64932418cc491c46040441892ad0ffa13240338c790bfe46748028e2505a6314c80a4c7988aa132421d4987857a261a1f5d3f107d613ec2434c77a99631ce1918e2898db1194a9c4c67812247da632c30f18c3389462fd1951c39312630084c90202316c6988e29268238d470f825d08a631243e74c5b82020b04125801588aa0052278c55724190f8e0d48e1a851f0acc03284f107c649640f781f51c4209c4712828f2322487c1ac93b298b31ff43e94c579c3e043c0d58e131c55315670d8e612645314e7158c51836a386a627c24d1c4131361d58e2a98934ab421d4c419c6a114c7194c3188ae38d2108c1f304e60842616c4631169309681e86789847308c70284552341308e22684511c290a5e360829693e327c44f6c9ed27fa14fc29c89fa97fb14dc29e8bfc9353394c4d44c1fa71629a25c3c521248d292683c8d9902b23dea4a2c5d10c0d23360ac815f02c23b2a42eccd5199e125c62747c186da29223aac4bd1f6909e63aa827904e639023aace3d04ea3e1a38ac52f15e10bb64dd812b14f50a5e36186c5170d04967538f5081bf037c7ac84931c65037e24b848b1c61009e07d8e951a0500961798025004e) (q (ReplayFast.packedGroup 6 0x38c21a8c2031c650d16309869e8187030c157802f047a030c1a88e3905860d121a8c0c3055e00bc9a640c59e6622c41b440c3855e008c014802f00e2388c15982b91c4e3894061904104d1030e71182b91c4a0abc017826f058238e42688e3109aa38bc1ec84d71c6e008c71982b91c4a0acc71382bf1c560314061811100620074014834327ce0d741a88e1d0a8e390c39b87390f8611cc71689891c4207c4376803d0f1a34c2640c44b0b6212f43ea8c968eab16c43aa4c7780c216c425e820310121f2c43388f90912475c2a280cc888331145c38e371c6a38e40ff8e25057a024425f82030066007c22084492956119c7168d3100c2386c73081b7252237e262bc4bf1c62037c47c863707ae3202220ce391c4a035c26684411c6218dc62680851a6131362d8845f26322f52623c1ad1d29310e25f8e32988306d495b80630406345471286ff0016202415f8e230c1e4672619c1b502aa1edc7a88c318406290e0d280768f6f06d4031820300060024002803d0286388439792a514ca1edc2ff88391c5e185471c8a41897e0b0c9574a3d80ca389404886ff18a6202251ac24b2929283e717844b1c6a32bc43249b19c5a38bc1ea84bb00ce026c225820300e2133c33a8e391362387c23580690216347c99393310592388c7128e2b0c0206aca948d1493630844235470b8ffe1edc716870b294a38ba385c44b0b72080c3858e37097a06b44bec4e10912256e21d91d68e1738b42dc846712b634c471c803f02c21c2a4adc44b0b72072410184d500da0b64233860d1f9a34c40878e2d02c237e438287090e961f5447c809b18ae384c62681d291f3080c71880df097213823aec4d500e20b2c68f801b0f6113260ab8065012606b425e85b9040601c4159871f11f23ffc3ff94d91c3910ee2a2858a82db388c0f88e2f02da1d743db84c90c02310421d477581ee058403b471999da115410184c900ce0af404893430e3e47f43db87750e3218047118e8d061e386c903949e8e33024415e84c900ce080c38c477580ce080c38f87b71fdd1db68ce823f1c4a07bc374c2bd28b910de70b8434840308041f1c0210f62389c68482111c3e03f41f28e3101260f747168e33095a037c25c8e350b721164270895b0f960f8c4044201a8b608043088e22886301c415782b7086108062698e1b0a42516c2ff8071188a38cc10082030c1a470471c82c1290a3d6470e87751c5510c668f8e26840338cc25f88b51c7107561088ef11c3d01c60ea8d3100e2112c71980d31c6a54e422c8e2c83ab01c471981a588be38d20adcdf91c5901c671a80711c4638cc0d284bd1c6e07147158e1b037e387c0e1825f040238bc25c8e31040616e40ab84310e5e1f54274848902b5069671981a5086e387c0ea8e2b0382071470d825f1c6e3bc495a872f087b1f5443241d59c66080c0ea8e1b00e2388c7198203057e3d6221bce33040601c471181a5042206ec0de8d311c36387412f8e2b011e0afc1898e6122650f9e6878e26840703ec07f820283ab17fc1008e2f03aa34c423382111c3e08047178e3300e2388c07380d30892458401083dd07ce38c4256808301263a9c0a68e1b135638ac0e081c51c3a158c71b85471761075621b80711c460afc119822d1c5610f437481d4886f17fc1008e2f01ce10dc7e68e2c886f398471980711c4601940d2803f1bf210dc37f822f2536202400581431c350f6e226876c8403386c71a8e33097601c471182011c3e08440dd81bd1a62387471580fb10c5080671980ff1dd2055c0388e23186608041ed48d1862625f23a7c14d01111ba6934807c887b06f421ccec11c3d10de73080711c4601940d29293011e38740e08c551c550f6e1898e2a862303f407c82039c3e08446984201834a07041888e1a83ab06f40e08e1f22ea386a0cac4bd1c6501c60388e1b040238e40ca8d310406398461881d4832b386c1088e1f1de206521a2cc731c5506560ca830f040238e470d80d301ca0d1471784370bfe08fc019843c868b03943a7827b8c2208fa101ce1b00e206940728d311cc2075407b8e351ec647f4382807d00ea115c01e8e2f1ca23882100cf7b01a6007c1008203250908061008d311c3607240aa816f0dd108060fb81ff1c4a08040388e1f037606f470e83691c560d1433a8e251c42389c1518273141d075670f81bd1c5606fc71b81bb1c3a03940ea823f047a3dec2ff830f1c724a2c39687fd23f5075670f81bd1c5606ec70e80711886311c10081f703fe38847128369068a26c40eb81d5148628f42b981a30e8a1d0c365879f04f6283c8c782a28623097c95a4203832a084462281710642080c38b8d2c840708440b8814d1c3606541878e1f18661cb43ca85291c5e06541908323061e084470f8071040607fc8ce8f7b0bfe10dc71c4203838638747158e2506d20d149cb81cf0b36290a0cac2111c3e01c40d280d301ca310c6238c45048608f4a658ebd0bfe007c0f7820304021d3c7128e21250a0214717814d0896386c63b81c5038638ac70e825f06d20d1495a8a350e4e1cbc0ca88d10b4a4a743db8a3f1482096c21c84ed04f60f6c1884c7781ca08f43a7852880e3386c7f98c771a6239840384ff381a6039411e801f1fe6053494290379cc234c27f9c0e50486184407282430c1e38bc072823d003e034c03880852996) (ReplayFast.packedGroup 6 0x12fc0f5809b01d60b247308a3d00ed07ae71984bf0406080469880711c62037c62b83d70c6e16bc2dc84751c3e1efc0f592b7029a37e20adc1171c4617fc1008d3100e219d417782f31c7238cc16086011c5e01b41c2844b08c638d4716803f07c64cc40758e2502b6026c62b83bf0b72387a1f1c4d3099a38dc718809303dd0e16101807118860ea41008d3100c205f48b084d31c6238dc0498cc11c5606e49a1871f0f261e5c1c29543068609ac712415b840234c42258e331c6a080c25f8a3d0eea056a0f7c4631c5a38d422582011a6233b463b417d80da03ac0168448822f38cc2ff919d1c4a01c433a8e39057a0244163893307c638bc1008d3114ca388401e823f03de12dc030802304061c6471b84cf0cee38c41ec811728d209c4aa7876d06da1da43b7929d030e1bb43e192eb1c3a05f423b4117840234c45328e21007a0b1c11f81ef1d1a46740308c451272386c08b94eb031e38721f1c2c7040234c45c38e32842330cc0c34201886238e41008e2f08ce0f8c45a42018402389c6848e330406084470f8e1b1c6a003e25d81a902ae114c21b800f2a8110c61008e271a1238cc10182111c3e386c0d48063097e10c47178e3502ae35d412e443782ae114c62a44319c6612fc32c82011c4e34241018e1b08ce38a42188e23086e0244049808f1c4a38c470e91610bfe3d647158e3d0db910de2338e1b086e38dc3958e34886f38cc10184bf1c36018c1008e271a12084470f81a90e3e1ffc71484311c4616d42728489086e256c71844378402389c7198e1b0422387c2648e34886331143088d2d1b161c5a100c2111c3e349421882011c7110c671982111c3e01c43ae8c5f1c5e344471842018f1a38b408582111c3e349471989b1010a1d3c0108e350b7211642188e2f040234b42e58a54886338cc71a8459097e080c1088e1f1c3606a42178d1107aa10dc218852893631e347168e330422387c2338e2f141e344471b89b11c6110c671884cf0861295652a8d2f1c45317e26882cb1a3d31560d48436989312ec22693c282db38bc7118c491c4233dc0b68e3898930acc0338203096e312471c84d109ae38c471b809319e930b671c84d11c62135c71b8c8b07b2024c0338203096e07fc71282b119da49f25c3cb8709aa1106220827a970f30b4038893286a301c42698351058e30b4499435189a631147138b871c3639841a886ff2536090411f830f05a605240da8e2a98670d0c7614c2d9d1a043470f8e33131338a439cc30f0646386c6198e2a8e6f092c18892b71cc201f212fce2d007e117c12580271c621c243ea86ff2536117c1258023099a45847e68e2d190238dc70d8e610e6e4ad47b5825e8e6f03240d788f91c391c7670d81b518a91c2e71a8457251e38ac70d8e61036a5502304cf451c390a3e16a860f126507561ee8c2c82b732fc70f40bb858e02ea0a5c1ad1f7d030e1908e28817f17fc11f4023804652ca05dcc730479008e0ea8d31029617fc05f830f1c36030c0188023005231143858e23062638ac714815b017606dc0d481af028238dc70f8e1d09a60ef40908123232a3d047128e2703ea092c11b92870dfe1cdc03e415b9c3602fc3858e231c520c4c71581d51a62056c0a585ff061e018c0618031003a008c0148071188a1ce41478e27077638cc1d3820327ce1824306869f1c72048c70e808f0e390a3e061831102b6052c2ff81d51a62092c6338e251c3602fc1898e2b061e0a3c4c4808f0752317a4c4c311051e0ba4006911d0eed1ce616482cf1c4e3894188824b18cd1c2e308814a83ab052c22181d5040213fc29241d583aa386a0adc14b0c1a310c71c414b9c6600c40a584490896386c101870b1c6e1ce46988e6102b603240d78e1d08c638b46fc87090faa138c2448c9f01bd23e601f8203004e138c7188489193d056e01887391a6239841018e1b02224ad40ad91fd097e1c1471c8df9185a38b239cc03102961ce2385c2030062052c224844b1c36018c06181b7097a056c698821103aa387c6ba886482b700c40a584490896386c06181111cc24ad47ff91fd0006524a0a5ce1b0186044425b84d3099a38dc7188e33036e024c1018fff1c36075481b40bf9c36030c08880bf096e134c2668e371c6238cc0db809304064a7a05fce33006202fc22485ff1c36030c101814b1c6e38d43958d310e16385c730845f1c4e1cb48fe815b24c61c147118077000e08e2395c2110402055c70f470b9c6a030c70b872d23fa3984931845f0e0a0d447218e228297080c01880bf089217fc27f8e1b0186044462281b7097a4a7c047872b1c3a388c0908344817f052c8fe87050e1634c405f8e2302b6389c7198e6106a30c446fc94ab1c59056e0178351058e262205fc70b1a62052c8fe87050e5a498c22580c31c86056c71380bf06a11c2e0a5872f0faa112c10884651c3e38cc7168e350b7223e43858e2706a21d74650415b88c639840ad8e329c87092c51a80070469052e70d814b0352387c1088d311c2f386c0888e61028d052e70d811102950d4670d80630186044470b82c9058a38ac71281b50122482c1a892ae9c2f386c06181110062008c0148071188a03ac68f80ed021a34c470f81550352050c89991fd011e000c3828e1d00ee048409187369313310c71c8615047d1ce623384488e6f112c8e04613899e))) (q (ReplayFast.packedGroup 6 0x8046988061022e030c71784cd1c62024c38f87ff09a638dc7198f5f1c6907ae7198117018638bc00a806b1c460acc1008d3104960c44030809118ce405495785ff0ffa4adc0b68e2d07ba06548b08e6d1c62198471c4195840234c400a806b1c46112c39b416d807e116c65e41418352387a08bce33032a38dc00a806b1c460acc18882011a62092c38e8e2b018638bc03684bf097238e4718809b1c25036e0a08e1a818738cc217801500d6388c15982011a62092c188807118b605b422a84bb1c72030c712809905a203ac70d811710da036a08bc1b503d638aa061c06b1c46080469880150496316c71c842f02da030c71581171c3607ae16b802300e231140d781b71c3a38dc04b80eb0ce24c8436c817f8aa6062208bc06b1c46024425d82011a62115400a82b304960c4406dc061254d030e0358e23012212ec1008d3108aa0054159824b0622018462892a680d7080469880150622030c15782d51c720b347128e3300d638bc22a81eb1c4212fc048870b1c5101ae0358e3301860b3471282d51c7203a400a8311040234c4a5586111c5a45841778e3080d7030c16a8e39002a38cc1668e2501220b4c71582af01b60c441008d31089607ac710817f089612fc18882011a62045c0fb806b040234c40118037007e00d4716840d044105fe00a80c3055e0b347128e33012207bc717817f040507be1008d310c2207bc1a88e3684070804217846a83d700f412680790e0e1de4783417f840234c41268e2103ee3a4a08bcc512621030e7198015040234c40618e2f0976045c2ff860f1c720adc0bf81eb049a3884418866283d70c441008d3102b600dc004803f007a20e47168e210f6a17ec0fb8779260e087a0bfc2011a621bfc93f8c78822f030c717801505b208046988071200a388401e824d02b61c1c3bc8ceb047e30b449940c38c221104308807109aa24ca00ac2011a62389c00a8e330186388c1638611170d030e7198e27002a01b403881eb018612fc25c8e391c620b2c04d80ea8187389c6878e27022e030c71282b91c66080c1008d3100c2095c04892af2576326c0f5801500da01c40bf8e31013603ac164828b9c560c4c70d417f9c4e045c0618e25057238cc10182011a6201840bf825783d6030c71281f51c52389c00a806d022e01c40648c5305920eec075867505f2026c71c82711c6218dc4c341eb8186389415c82011a6238cc1018e27002a045c03084b709a6133426a8e371c6238e4676817f8c6e024431a40c3840234c40618e290492388471982031c4e0054036806100e24cc40f5893109a6133426a83c7077638b471b8e311c72387c715845b01260b040d58e94818738cc1018e27002a01b408b807102fe4cc406184b709a6133426a8e211c6e38c471c80931dca0b04931828a82ff38cc1018e27002a01b408b80711c4a024415c92712576498c12b817f01d612dc2698e37051738ec70d417f9c4a026c463817f1c61095e712809104060804698806105960b2471c8e2b18a629020bfc60d1c7218dc46540c39c66389c00a806d040234c40389331126213347168e31004f00fc22d8026802b030c7178117040234c40388e330406115425d828b1c624c5c95687cf02fe389404c93271c4619d42718e391d4e0b0400a8931049238820bfce2f022e38cc1c2817f1c460b1470d417f870a09547178117040234c4719828b1c624c5c3d787bd018601c403582c704ae0a3c99389391c72025c15e863708ee3874379817f129d0e161458e311c5e08046988e3308aa030c03883851c460b1c499828f264e1884a768e38870b045c1008d31262e1ebc94e81f505721bcc33a8e3918a61ba416492f2858b12ec1008d310406018471483bb1c56314c1898d152576326a145c0c300e2026c9938e231c6638bc1008d310cea38e416080150492388414582f30b6e489a145c2011a6219d471c8e33058200541248e210cee31140f58e250e3238dc14586d9052a087492785fb096a5012145c2011a620b0400a82491c4207ac71287191c6e12ec10181170aa238b47308e7283d70b1481340c39c5e045c62284b703d61b4c36b828b086e19d471c8e33070a388c3498431099238c41f580c30d3d13261008d3108aa080c0389317255a1f3c27385af1c6a07a412e8e1e870b09c425b82011a620b0400a82491c420a24712871903ea0e1200ac2011a62080c00a443785e60a2a218d4cb24a20aaa1f1c9891c3d0a2e08b86751c7208046988e3308aa080ca3484b700c20f8c711828b1c4238a41e383bb1c3e38ac39c81ab29963b0471290b1256e34521f1c2011a62115425b82c11c520f1c1dd8e1f1c5606ac3798e31099e38dc432931d0fa50a2e9848a6483d738bc622828b28d219dc0f5428b8cee09c408b84b7040234c462286751c7238cc36c828b052a389471081f30e320e164c38e370c6e184a0f5d1671c51056e22a8cbc822f38cc0ad86751c72045c71186011c5e17fc0f591611c62131403682011a6201c41018385058a4cc417c84d3051238dc7108249007a38d422f85b11d6232f21c2c2030cea38e408b8e230c0238bc2ff81eb22c238c41008d311c4a18dc1778e2d07ba516c71b8c4d1c690bbe262845b19dd07ae22581171c46056c33a8e390582118c7198e2d07c601c403693311c4a0804698803f1c66080c71a81171c46) (q (ReplayFast.packedGroup 6 0x12fc0088e371c72388c38e86db1c5500360388e27040234c4125800d1c4503061008071017f043c00a400d80e2389c00582011a62003462740718016310c68740119f3e38bc1008d31097a12fc71b8e390c2a0d42006c1f7002a035411f8e510c1e132c717400b80160034711801100bf31cc70d801501da03541008d310486494c710824d1c4e04343088e331c3e213c7174011801a388c0058e1b040234c4008814d02aa38a470f8323278d004670d80c10282030410887070ef21bfc93f8e1b035e3874005800d1c46004408b8e27004601c419280db1c5e02fc710805f002a03b478340bf802a0c7406a80d1019e008c62281f703de38b405f8c4881b7005418e8e1b036e38dc1008d31188a0d44290834480e3005406082110dfe4afc70d81af1c3a002c0068e230022045c71380ed01aa0804698802300e23d147128e5303e60b8a060c00b001a388c0088e1b002a03b41008d3100c24a4c002803d2266388418782028023008c048808f03d500360058e1b002a03b406a82011a62008c0388011034a38840f8821f0dfe4afc9438235061e38a400681951c4e0b8c71280c1077a387c434808f0c1103061008d3100e2069471081f1002a03b406a800b0022087c37f9287046a0c3c00692bf032a389c1718e25046e386c0609195239206bc70e400d9c36069471081f10022087c37f9287046a38a4005801501da0804698806102aa036c70f8809077a003210fc1a51c420804698803d002200540768e6100e906961008d311cc206920f5ce1d00bf3d14712400d8122023c0068e251c3a017c11a41a58022005407681951c4e06941d487030022005407682011a6201d4108800303d506960ca8e270022002c70d8015040234c406081eb036e06a471b8e1f063a084438487d5034a38bc62d8eca834b005470d81a91c3e0c740db8e37035e387400880d1019e08046988023188a14840d2821f11f238b210fc05d07ba49020d2c0151c3606a470f831d040206946984211802a386c0d48e1f063a03b41008d31034a01f20f5c1951c4e386c1008c011a61030670d801501da08046988091011e03047128e1d00be49aa0cac0110016386c00a80ed040234c40868e1f035249ac714830f0776045c048808f18c1045e70d8015021a387c0d480ed040234c403091ce8023002c70d801501da08046988061049609247138e211c5204341dd8e331c3e05540d4811710121bfc00880051ffd045e70d8015021a387c0d482011a620554048808f18ca045a008c01501da08045218d308017386c00a80ed01ae080469880611c5606d40088e27021a38cc70f81550016388c189926d032a3882005c0111c4e002c71580c3840234c49288e21007a005470d810d1c3e055471981b501da0184a658e251a2a4adc6184011801608046988011049a092c1088e2103ee388a008c01501da080469880611c3638ac0da80c3255e4aec95281eb1c460c4c10f8011134d07ae00582011a6207ac01e8e21040707dc00a80d5047907ae0058e1b1c5606d41008d3100c2005407680c310121bfc0f58e2d01aa4a4c7608e1f1d7a080c71041eb840234c401f81ea8187002c7158e1b002a035406880230122024c001800d1c4a38c40618e2103f23a74716821103d61bfc943821f1d7a388a10fc3130469084600a80d5040234c4125823d1c4507ae00a80ed040234c40b68075063a10e2061c00b1c3638ac1008d31049a030c71183131149030e8ad800b9c56030c711821f042238b47198023012238940ff80931c6200540688e9d1c42002c1878e1b040207ac713810f04061bfc94d89a68407005406b82028423087c0058003061e386c0da801501da080469882111c4e04347198e1f08b6055482280768423087c0478e1d012638c40488e2500160c3c70d81b5002a0804698802300e208e418e8e1f02aa050c3968795042108e612b927f03fe005406a919d04f608e212bc2011a62116c00a80d7188a1f2c8ce8e290c160c8434f942b0ab212247db421f9c3606d400a80ed01aa0804698806110124abc37f92ad1c6607ac10f8e271c5a05b41268e211ca2401411cce2f0bfe312210fce1b036a08046988061002a03b440486ff01ae03440678023188a07ac713810f1c520c840f78e210407336ca558e2e83df07dc13041eb802a0804698810d07c5065608b8809255e44cc37f92bb000a00446fc8077047238b422a85ff1f9a38ba08bc0151c66386c07682011a6202440058e25028624c48fe8e2d0e0a37e2061c0151c36089c71580ed004601c4431832f1c3a0c0c0c3406b8b6a163200ac0c31c5e045c00a84d319da38da00ace33018638bc03682011a6200540358e2304960c4403881951c561eec71281eb0bfe49c494386ff1c6a39849e641eb9c66030c71782011a6200540358e2304960c4471a8e6108be01f47e6825e832b314408bce33022e030c717806d002a01ac71182b3040234c4125831100e207ac71281951c5a00fc22d816d26221bfc049800d250e38c411a84cd0f760a2a0cac1eb1c4a02647198117018638bc036801500d6388c15982011a620c44030807107ba065495780931c6213343dd80eb1c560b447b680c31c5e024c71884cd1f9906560f58e25013238cc0618e2f00da0054038819503de11243dd80eb1c560b447b641ef802a01ac71182b30622) (ReplayFast.packedGroup 6 0x1624439927304621b8211dc2f702f22ce430c8b3d0c4e2c1c45883ed16664914424877b10a2207c42587830d5e076c11d833115a25054117868b0d1a0c641b986e1079a16242d1836b16562b940bd88328477248448e81791672186459e8613296e0f3c118cae515a20dcca474179909e0fb459986a502f222c4583862b168214bc5908de1162a191c118882f109608ec3339277167908ee42786a507da2ccc0bc88b1160e18ac5a0852f1642378458a86470462216c95986df1d42328c1b9838d15a22cac3498ae482f308ec5a0884f046205e4542937b1096491459e86671d4246ec5684179aa2e247449084610b5a489c1b7817903920f3436d904288c308c4a8b823b1682213c48e892110e6234c93986e11dea2b4459e8ae506e61ac492288c705fa3f7c4258a850c8e1e1458a834904aa46ba118d3ef0c2a402a0bcc23b1682118456886b107da2ccc427827102f21b742c4909282f308ec5a0846115a21ac4a8b83ed1666213c48d891d1242196433385e9167a03b42e89245109621444298785103e201c30286030b7a08cc11884c70b1249cc3708ae506e6533c17e817909960d22230c3ed166608ec5a0884f10e63a842c486670b7a2cf4402884d248908ee8b58a310c3e2cf42e8823b109e0fb459989d3039a18ac583807308c22c549d4887b164108ee30f8b3d2016213c3158b0704761e5458a423b95ca402c4988b2111f208ea498ca310d4a213c162836f150a19248f98e9891f30fb459981cd0c9e18ac5838a31109e1fac1fd812b165614442bf87dd2356204c74c8a8488c3137423048cb8cce3a82463c6491fbd169e2d38e8e917b1944179860d28c9118642083f908c122c61f68b330a7214ec11d8b40914b15cc42148938266106428d487b87f604ac39948779d324db496d486da96a5052431c78f0a4d0d8612b8360909f0fb42b98b32847745ac4e942098476082241cc56d02f64bba418c4430a4713cc29147c38cae40fa3dfc6ab10f51dbe4b88af687db247449085990ede2c1c1f98b1507da2d0474786e128fe1b7431285c50b9616042bd81bd00462c8421193f31f6207747a58eb88f6f189430f8b390f2a2cf23dac62516711e5635285d10c8e47cc42047938eba075c0ee903d0db91e2602b8d3287e716641a943ed9db21dbc58385990b02160c2bd8b21162a2cac29983f707e61f7c42983ec8edf16642e2858116420d4c58a862b168218843138b3d24ca2ce23b6c6ad23051da63138b388ebb160c2e447599f9a149a3a7c0a908f11ce6458832e81a303448d44737a7024f7206dc36f01b51cae211842900ae47b238ec6a50d4e2f0238cc5850a2d132e04892c284f3132c13c8e3e8e1713d4381c5910a491beea8a87168de7294465181d527191ba625f90c482ab41547c981551b791a4e0bd94ce87970f2c370468789e6437c28b805b084e0f74293466da47e0c62330c38d079649ca31ac5a31f8918562d192728c270daca82460f8d8a0bf441e460d843a088432892ec8c1712ec42746098c8251222f4c39729fe40f22dbc60f298116362ce85598cda1b721e5c3cb079251ec36f41f1899e07c22a8ce03091e3802264c27d1f7512de25b84c914bd132e04e82791f0a09fc7ce44c994a612dc1fb8a56896f26145294491963e04ac4e84477820a02ca220c4b50afe121c2564439a7a21b8221bc48b09221d620fac1f51d6e096a1d3c1bd03d203541d3440d90861a1c2f3411f823e468a1f5d48f0df650521f3c63b0f120d221f1c36f0ca253e21c2d11f24b90d4684a88c8864b046c0dd81888643041418ec053015d0c462978fde85df0d740c742e3809e021a143c2870bd10b563628fde859b071492542c58b0a5082147c64f238d0a2e32092c084f72c9c5148a7d1d322ca2130c38d26e9097e49c838904af4674197423d86ea072c81d42398d0e472a11bc4f321be24dc28b81330262111455788bc846b2c940f5c1eb2631087e0e5897084231a0c33f8577212107ae33381ea8407195c15182ad0dae0db48b284b0840312d425881f187be121a0f7c1dd0b9507ae3578c09181e1abc3588b650b3221cc5d29023170a3cfc1d282d706e652045fd8993132a1a1434186a30cd254642bb8eeb15620bd40f58bcd0a661af442588550f0a1f643d0834b22a614320f5c6511326171431385cb0dae30347d894af242506960188876832b04ac58c41418daa0f2208bd479022e3b540af8d6e822f05640a98d5681b70bcc1e440d19846116c70540cba8fa542c07540c39f662922060c4f3234902fe20a931a81771a9ca23405f897a06e4404402385ae3cf200ac11b0311004607f90d0801b27c47a4400b80220c3c02f8e231c36002c00a800d24a2388476d8fe8801b080400680be802308040068015021e017c711800b1c3600540608e2b0022389476d8e2103ee02ea008c0c11c56017c71180111c360804698800d1c3e055400a80ed004607fc7a28e1d26ce00dc01e8e210512086a060c0151c66017c71180111c360804698800d1c3e055400580cb018e03b416187b71c7201d437f8c41112501c60b7833880bf017c005401180160044711805f85660b041f34011801a387c00580cb040234c40088e2b056a389c71989890185004600580cb00bd00360058015021a3424713400b802a03b41008d3100160034060831d097a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc41a586af0d1a180a24cc6a30a5e2bb461983730dbe1b8432c849909d61a2c3418bfb0a4e1c6c428842f163e207c30144998b12073c0bd86c50a9620e44968783013a200c2df849917062c2a619c1cf02f60ebc3cd879d0f0a2134973834a98632c942978b18984728f43f6863518622c6c6118b24986328f43f68635275a0dbc6188c23185a2bb2618c7ed0c6a4eb41b78aef185b073c5d24c238fda18d49d6863102f6303e27686c527621af442587850f06152c7dc85890dc20dcc1a68c0d8c6605e2604c60f147a2b1c31a836f0fda2b0456581cf0a5e4eb45d24a3d824e1b5c86f495b92b6062c07381c30a56070451e84489803006ca734bfb8d061ae25d2c6bd10a6201c4b893ed0b792e0e25a81f109612bde07a8af68c63049c36b90df0c61260e402884d23790bfe1b686350fda2e0c56f89c106da260c57182ff17471624469498386da073c56b92cb27da260a5cfd0330dc118c61b6836f15aa1fb456f81cf0c6a18c45c18b9f15c2186457186af21264fb44b84b9f86da18d43f68b8306de2b543188adf15ba2b6c0e789d30d861a8c9b18843013e0fec426858915ae4914294844315c518c636b836d0fda049c86f8ba315b5183e3f6836d0c1e2e7c3188ba38a5e2b7a318c36f06da183c56a87ed0c622b7a5cfc6d706da183c09390df15b51c562ea94148c63073c18791bb20ae214c1b9880729fe34dc2c484388c1f1fb41b78b9f024e1b5c30790df0e2a2bb2307c7ed0c6a0dbc5cf8ba517462bbc0bd84ed05fa1b1435886a31fbe1adc42587850c1e0d3c3188178974b1b5c1b78b9f024e437c5764b9f86ea40ec1ba8b9f0f0a0644a674b9f909648e25c3c1bd08712e166ac81591dad2d960ab8d4a96c705ec5964b4191922cb259ec17b03292ce6018802102792ccea2d8e58965724dc5b18f70964301742fd93bc962b03bc97e4195832a272a583caef13861fac5764af7891e12e43a947ed8b321fb2572cf0102f61f5c3ef92b310a6418c1a54ad193aa04ac5914ab18a7a027a552c6c506ea4e62542d247065d295e04e82d90545292e0e78a4a94ab0dd4a67470389f61c0a529c577173d29268038fd51fea3da44238d8493ff27f432089fe94871ad43164a41965e073c5794a3d8da20d141974a318c4e2802507c59106a5274e32081789363117c64e49a7815604d215fd4cd0a390aee15f82bb21d9267e86f895f92be25524cac0872151264e32181789313118c29441458b220512377c6970d3a226203dc64b0c8e190c03d8495091a3a6c7598d451d223a1415f86ee930f2b34570837515e526162d58d8292b704840c64955826204cc01a494fa7d248aa2b4c5692a69097e183825e801f03fc007494983524bd212ec0ff04b90a0e322828292670244a6a45938af6164a498c4c112a924862458cb087b712ec1ed41eb8b5e07aa3ccc2910f31247e07794d0923b0bcc9bc491b807253ca47cc15329511da63288768918f160c4a448c18afa4162458c08d1c9d21ee1cf93de90df1944a30484f8ad64712388c44d0e211ede32890ae8adf15bc55245ed8c8e17b23dac641225907fe0ff8e068bdf191c2f7476f82a6518a3b4c36f28c91d662c185cc8d771904763469386d64f822f5c30527810a6e96a829a8b77087411081f929e9132e0828f5c88c31a8c596443780b249020bfc1c3023605fa219c2d1205503460688c2308ae114c2278e0281a30344219845d08b23822219d19908be37fa068c0d123350fb6460917c85a70b4c12143018ae21004297908884771a8c297823a85ff14f48279236847713b443093630fe610dc2a441798476083c5a083ed166605e457b830106e60bfc583853912e10bfe1078b4107da2ccc17f8b210a5e0c041b9823b02f21dba17fc30106e608ec1078b410d460fb4599817915ee37842798b15030615c49f78b2b20762b44292839d0b122b940bd82ff0d9620e43c583118d1e0d2a180c23b041e2d0435183ed1666492c3708b3d0b12168c35793ef1656159c9658b07212614bc5908de1259e0bfe58a86470ed10b862b79137062108ee0bc8af707da073c59941838b4615f4528818320b1083e1f68b33041e2c5411d84dd05c108ee11d82e18c562c1a11dc23b041e2c541708b2105fe0fb459985710f6d0bfe1fb83ed166615c40bc8af70d12142c3ec88031b250b861f68b33041e2c542b8862b160e18943db86870afa4fba16ec5a310dd083e3da817907da083c0f38a310c562c1c4e9864f02f22bdc1f68b33039e08ec0398da301122634043805101ae0084220420f8d4a05e457b83ed1666073c2b9823b0d52246c48f862b283a478c583861f15a22cf451886b3045e17442308b2107f6132c27584fb26e24fbc3ee87e10fb21aec409881f0f42200c17f83010bd6505430383b3075e16ec107843305ba0b841be927a899752b480f911888c313cc6bf94ad02ce417211dc3ed166608ec9f78b2b0ace18ac312861f160e2ce459e852d164213cc3ca8b150e32103ca08423b8c560fb45998b070a5a2c849c6857d09f6189430f8687133e1d62118c6b3291d05e60bc8b390c322cf411886251d422d045688a310d5e1ae4424877b0dbe0dcc1c6948f15c908c63348659124224740bc8b390bd24d1451881791672186459e8627160e22c41f68b33248a214c40388490ef61abc11d89d3246e) (q (ReplayFast.packedGroup 6 0x152c0bc81e7039e326431589c5275a04e44e48edf0c12189449a454b83ce1b5c3158589024607b40e886251fc607a4295c53b0a622bf20f6caf115be2cc429581e7139a072c3158b010c4a3f8c0f48535163502ee097868b0fda18d41b6836f0dae02ec0f68af115be2cc40e589cd0a5750745658a2b14aa49d477c41ed8c5618940f481ed039e2bbc5748aed0a5a1ee20f6cb2f164e07a45798b03163a14b40f64123831a062c091803101ce112429540bb8dae04bc1b7836d0c6a1fb405d450f95b62bb42878ac687632b5c574850f15850d46a0e89c483d313cc75285270d0e103c9f540bb8c564eb414b817901762b7c5928b0103d20d2e3128b2e83d31a94320860906a2509c58d40bb82f20a5c31580bb15fe189459386a50c8248f404f845926e502ee31581e9100616fc2de8625069602ec579854b160502ee352864126e602ec1f884591d4a2bf21a5cad715c21164122c6a526e507a63c2878327fe20cc2a6867b0d1e11c441786410c660d3c56d8ad901822b82097c7ed0c6a04bc1b6836f0dae2cd457c8b2d15ce073c0bd824503d21cf43c18b4127fe049c86f8b2283d31a2c0978b3f0c6a0db45738b2d02f609140bc85d5124e248ca8b81e906e61b7ca7f8659207a1fc458b80a9040107a609786d506de0db431a87ed048a1a2c59f93ad15f22b9c59a81cf165a05ec0bc9517100616fc69b879b0baa249c491827107620b6433c86590cd61fc458b81e9040202740548fc9184a0e9456942018dae1b5410041e98bd653fc0f381e91f6204240c5814d1caa26c46c4424586de1fb42c4812f0c6a2cb459a86e106e62be40e793ad0696091237ec0c11fe10d2e1b68ae702f61e143c1834b069a19f43479289181a153a345cba3025e187c1b68ae70c6a2cb40bd836f15f21fb459a81cf050a09143c2878306961a3c41945eb9fb241fc0e1818a8b67270c0e68b068a9714ec28789cf283a2b32287c3750dfa2952283c53b27691256279849489370f744c28448892b145c1bcc937298e0f74a2d437789e6437c49b895507ba145a17fc2030cf104be09786a30fda18d41b6836f0dae1b449d682ff06ee2b7c56a88e715ba23ac0e786c306f22b6c27990df0262145c24a853915ae3784a99840b15b22b844aa8647105e1b2c3cd87450766068c21b901b14ad12560e7849b075e1e7c4038495298d126e47588e706e616cc55f91bb0933214c3708807092b162469b4379839e14bc24c907d1a6e1f842c487a1173d0dde3f68635275a04bc35186d70daa1b141bb8b2502f60de458d84ed0a0e125439d87d710b60684287809d093612d458744958daa1b5c31a87ed025e0ddc1bc8507164a2c6c276817b275a1a8c9178fb90a9611b42c485eb10961cf494481a1013a125442b8b0e8bd71a2c2f585288d171ad47f8924511a62cc22f5c4430bd5141e5928b1b09da05ec36293ad0d460fc428787d70fc21f7c917874510c23ee40d0846d092a02742588b0e86f31fb431a8377164a05ec485836f15e2241c17f93ad0dae1b4427990df0262145c09983790a0e212c3458b2b24722b2a345c90b120e177c2f5d2771661141e3c2878306961a3c97d852486f3242c483837306ea16cc565437785fe1fb431a93ad06de1b5c368837715de073c1bc850715fe14e4345450789e6145c1f890df120623fc36286a31bc254cc2058b0d164e2554867864716524e642f5837515910de631a836f06ee2bbc0e787ed275a30c45d243778fda18d49d6836f025e05ec1bb81cf06f2141c576852f1e0248c49ff450786de04bc3f68635275a0ddc0e784f30a0e149c27986d70a2e0dcc0ea86de8b6704cc279893716560f7434d8a8512a9141e36b82ff06de23c447686d10a0e2b0411b90208a0f05ec3588787299d0de60e785890b661b841b98ae5298e2bb21bbc17b0d8a1a8c46483510e7e1cec3a28743109a1f6c917880b0f3e12641bb8aed06f21624a6343798b7a15342df8539091a50c21bbc17b075e0dcc370858917f6152a17fc7ed0c6a4eb41b7812f0d460db417f89c110f221f44e589cd13861b140bd81cf033a0d4439d87450e8648bc405879f075e0ecc1b9837906ee1b842c48d370a9a16fc29c848d0972431217fc36f0fda0db42838adf15aa072c29e82ff0f3a20141d793ed246d0bfe1b687ed0a0e2b7c29e836f15aa18d456e812f109a1f6c35b8f7505fe1abc56d8ae30c6313cc38d45078fda18d49d6836f025e1a8c362850715e22c940e5817b11920d4439d8743245e4acc3cf83af06e61b842c4854b0a9a1a3c606834e8a0f1fb431a93ad06de04bc29e81cd0a0e2e94577460f8d5e2ca2283c1cd0a7a23248a6873e893314bc78041eda7fe200469b414782124d2a097cc09147a1fb431a86310d6a0db41b784991fe2051c09781e70a0e2cf47f181cd039e270a097c36d0c6a302424c81470fda1ad451e8ff1024e04bc0e4816f131a07b2097cc0906da18d40a387ed0d6a28f47f8836f0c62183c9d6868b025e40a20a3c18d024600c44ad412f82f605347f18f7702d6044c0a38d910e4e00ec3918c0f025d1a2e9d68aef185a2c92283cb1b0256273224cca3d0fda18d49d6836f0c621a8c36b86d5184630c424c8b1b0a0e14240bd868b24ee2cc430e8b2f26e605e2345c84b10a21e143c1881f0a96162429486e10dba10bc22183730cb2) (ReplayFast.packedGroup 6 0x1c74581857713a62fec421882f109a200c8dd92450ac2162469b8b4928822f4a2b0c8d320462d32288c51103da1f742cc875d0ac2006436e86e1074217142e5857b03ba40f44ae8963185625b24b4c81b28291f760f6851112d220ec2b0c59920463922288c1ed0ac22e4c5cb85110ebb006432795170b323cfca1c875d07423ec40c291ec8a23255c288883b13c914465c5840106a215dc29b812b0a221f74409943d1f222e522b0c1ed13de15844b7883b803220ea2b0c71d0ac20fcc5fd857706a220bc425943d14ab49dc58249ef938a07b458485370396166479f902306e6415c5614561803207b44b48bdd0ac227bc41dc5991e7e4c641d081ef2079158629b81cb0b323cfc81183730ac120e609589c48fe7082c8b6455f8b2a530ca25855e8bef1924a9e4561a0ae2d2a0f6c63503d90d46323864117710206040855e8603168c439423b8aea100418086810d0615842fb41ed95fa2b5c11d87f306a21a4438e81ed16051a4600c8333072621cc75093750cd619d41e483cf289e08020f6c61f15fe0fcc0f68a2309da2fec41d8b0483db2d240f6916b13ad0d4657e87f310722b5c3488aff160207b41a846918fe62b5c30f8aff15d213b438e8bfb160605ec5618b050ba21a4241dc5d105fa1acc117883f281a20ea348c2fd0d661a4452a483980321fcc354823b0c9e160c36c947d06e21d3ca3f86e10eba20e41d28fb104011d3e00c83b50c9e167c82086790e9e40f241cc6e1170e1d72188c56d10b64acc0bd88d3249616241b9831117c91fce57e883915ae2c0c57f8ff10e3a274c3f942cf84de3c0c16786de91cf17ac47380ac8b9b160c32783530b9a11e40828d330bd6239e01091f090c319243208a9a90730fcc11d47f389da2fec5848e6f1072212c2c4924511a62c1223dc47b1fb908ee11d8afa8a933a6410682df08f7239c40b423b95fa08ec38e8b0308f630645e7447b8802191c2ba8c2b181a187c5ef423b8e3a08ec5d78bb109da2ed45b78bfb0c5a234c2c48bb90c8220e21a3c2f50cf108ee38e823b17962ef4a19857526e62f3a170c52f05c108ee38e8bfb0ad60d1c323823b178a2f1c23888610fe611ec5e188d30b12152434188da84772dc446985890c8e4ebc46985890ad62fec5f0823b287a2f525b8c71d0802191c2b58c2317f6547c5ef494188e224b223dcbfb26fd0d1e2b589410e3a2fec5e08bdd09da2f6c321847127b247442c488d317b21abc2ea834708f525065bb8b7d16e62dc420085750c8e2dec2389363181e2502615c401184711c49d7940d12593066200857526e5303e32c93191f0530365fd951e87a30dbc1e84c098d5e236a5fdc6c102f12fc62ca86dc97cb15b49774bb78c9e47925d2c40f0e312e8e1ae818a8aa30efc66840698aa234fa00cc0690032465a5cfc451222d0f561ea84029707193c3dc4b418af610b259ec643265d2cae1238c2a960f36646f885b51bd928d67918d5504923c42491d4251e8524566b582471ad1243e0af81591da523ce94386ff14690a0625d843480db0a049cc4069924601b4357806880db2c1c48a406991e601b4034846b07e22cac4878b339da205e2595c62711e52c1e31088f295cb1b0ca414ad5854e247a55ed3ed20ad0c06323830095770dd41d74601a186426c30090cc952f09346e34a858d3e0d7ca70466186d60e349f4866094f70b3c3774a5785fa2b2a51ed19d1d7526c608495390a3d261e24d852692b70e94a7f45e98bd20e5c36f4955891e20da496c883120f451ca0f48eb809a021213bc8eb04ed240e481819703263c22481c00b032239d247fc637229123b604b904c91d7398c0cc81911c95239e3b88282919329ec53b852d14fd052e2da814a918320cc62c8663897e0adc331487d8972123c27092d90145140ea0490e08a03255428d44c98d3e140c280803484fb09f42648e45092e3f1a43cc0910126450a419c4bf09cd202e30f81e8900b129c7ae480180aa08820d8c1dd021d069e0d381af035206d47ec41a79002069c0d88f7c90033dbc7b347f183120da23f6c4d109011fae04c8edc8fc3023c9b4414b897203fc0a593ba8fbf07041ad953e8faf2edc5f283fb17e11ee6356930c8f0f0614460473f966647aa36ac5330a5e2a5a347d2f700151a2e36f947b0dc119ee8ff93c48cdb024415892ae8c6724c499994a2833b06742b990948bd712c443584aa8b6f16dc5fa864b157516de3248647154d16ce55e8abb0c8a30622a5c4d10aa914c62e888408a571654370450f8b1247421d8d1a50d3242ea1d3c66d075d07b60e685310fd504be097852b281e2c6a097c9c5139a14b44e440bb8dae1a2c09781e906da18d43f693ad01762b6c3158ad70d4e1894570860902f102ee36b868b025e07a41b7836d0c6a02ec09187ed02f62ca459281cf163207b4a0e8ac914520dd479a8ef883d318ac31281e883db18d4097862b017605ec57f87ed164a272c29d836f03ce0db409181cf0a0a04ac09c8f0a82472bbc0bd8ad4817704bc315868b0fda18d41b6836f0dae02ec2c4812303da531c1d38ae915ea2b54576852d0dba16cca0e8ac10b6e28841179002874f1b5c2c494c70c56048c0f693ad0a965074312850f076214b42f586a7074e40b40bc8609130d0ec60e783b08a1f073c28745eb839e3f8a2a5c6d70b12531c315812303da))) (q (ReplayFast.packedGroup 6 0x2abc7b847358bb61cfa2cfd22327550b561d2859f0dc107469118ba0834734dc9f6923a830314f435b88550f42214c403884b0e7a21340e886a30ae648dc2e0918d075e12f408081b9056a496498a92eb0c9602849cd873505aa2b940d18115030127f6502852f13f90d86181836092c715ec36c4929a33a401415248fd8af22f8a45ec4f50afa0e1244cc36f1179218635684f50d3d216e0bd93d890030e8c075439987320e6c075475d81760aaa28cc5850eba146428b840f12bd1d762c284f70eba257c20e851e8e9f0a9440082a88e6f009493c46e3a6be05e22b1c5370a6627121c8c4f507210846095821087cf21cc26b8ea08047077401143918d5a1cda15fc37307cd09861c880ea826f046c09b420f8c82510a0f4cb470a6e275a0cec2bf03d21afc0ce82bf03d2083c1c6924b04c20c2e2be82dc84c30e3436f943924e609841b5916b0d5a53fc4948675079a27942b1830b129d158e15688bd10be0174872420f8c6a158c15f81e9043a03640ce86ad0c3e13cc2b094ad041e034c511818b15862b5c57f8a7702f62ad47f38fe5045e53ea2b1c1e901b20674356865106de0bcc279856101aa226448e8285855207f4400420fa03609b2062c3030386031419741e9857e067430f948103d21b5c142820f16062c042b18ae88ce71a94964420f833a0afc30f81e90dae0a142b286d329022c0c57486a517f62c04732884506e61b7c32c86752886083a2b1c5730d4a2fec0e786cb0f420ecc51182df14ed0d261c6836b10e60d2475042bf857e2c221a8c2f70cf10d26a838938857f05141a4819d27520dac142838d24960d4415f8bcf17f61a8c421884d14a90afe9d486ad0b0211bc3498563237e062400a82be8ac70e341b5859f2a121b8c33983cc86a306740a28349071a1ab447e856506d6158c925828517f623943518bfb26fe2d321a4cb030692192453b814516060d240ce836f17060d421a4c3490c6a2bfa2fbc56511c90d260a283490ac70e4c2b1434995ae2c0c3518bfb02f615b4561885b2566533c1b9924b261e2c120f6d275069105165848ae9028a07b4142836d10c205140f6828506da2a643228bda850b18fc0ce87b906a2067431f87b9176a190c5ed41ed83da1a8c1428bfb0d5e2c04188c57311b50a165fd8b01050a2c120a2cae9033a2c0c0a2863f062230342fb43118c8e18fc5f28afa828b06743a781450d5a0dc45e986a317f620bc42592770d46258c31a8310828b1d3c0ce86a30d5a2fec1b88145051e2ec4417884b24ee0c4456b474f833a1d3c5ea8651156202eca7c4ab18d462fec417884b24ee258c188cbfb0621258e5fd8b7516f20a161428e648e9f06745588145181e258c5d887930b3b16743a74c0f97f61a8c417884b033a051493b8ad706232bfc1888b04981b0dc43dc4ab1956227125f2c0bb0f712f4e2b29235179d2ac658481ed17aa07b40ce8b0315d2072c5e9865101762ac43dc835097a7072c4308ab18d462fec417939910960dcc93b924b0dc22f4c2c48ab08f0f16543c347318e62153a4bac2592541258e764897512c52f7e4068823254122e627988b897bb1d7428c41458b0213d4897814529852ec62b6857917612f669ed86de97ab15cc5804bcf8af215cc5d94bcb81aa47825e3c0d701ce078a5e0c5ab01d52ad61068b0290ef0efc345471d8e3a21dc247848b1d5521de8bb84971d5901a60348e0d0916125c6a1471d9d5e460424991788ab316ac2ac466fa8aa109a2f4c3a30cdd07b6a40819d833a07b41b5838d0bd21b7c37086a90e3a207634988038386168c185471d86d60e346d286df0dc2144413094390d52194447e94b1037e27943b488bd0042017422085a30b0d14462cf851122aa2dda2f4c1ed033a0e342b1d24b0c59144617b85108ac3545c2f445118fba2ddca1a430b8f1e062418593da88df1654939419d833a2bf2059c1070165067657485110ac2200c2b181ed0ab61c740f68b0323c6187c5808a230aee2fec582812f15fe0cd40e784ed158621dc464820f0c824dcc732846f0a120dcc17d913d0339200e2b185610a2207b4401855b8b4615fc27d855a90071c7458188030c82083a401c57717f6210c41787db103a200c5808aff041e288c30f8f010ba634dc58288390b12507436e8ac30fd71964a0a45638a222ad42b081ed0e3a2fec58185630bee210c4088bc70b461b84469837317821faa2b1d517156a1aa45fd836d0ca2544c2c383510b464a5c27d88430dc206142b1881107421f7c1ae89ef0d3e0a942e79018978f2bec57f8bc5985605e25e0cbfb1cc91faea148f9117a515862888ff10ac1006600c87ea91db006447644c980321322330c0190cc1140e00c85028a030064280437780320dda21bc019086d1a2e00c868a879700641e5479380321e4a11bc019046d047e00c811e8bbf00642ef48b9803222e2065c019019517a600c85e8977b006474e40238032008a5cbc01918492e5600c8dd8972700648354b8b803243e25c3c019296d2df600c8ef4844700641114b7b80324fd2175c01905d50e5e00c839696ef006481e4b73803251ea557c019155d2dc600c93e690b3006442c4b6f80323ce23ddc0190f752d2e00c8f4093df006482049e580323ec24b6c0191c251f7600c922681d700640754035803200d23aec0192371158658481ed0a22) (q (ReplayFast.packedGroup 6 0x15942c188e50c862c2a05fc507030214fc3608581017e54cc060870b17622ee447240bf8d621ae4425880f0d4643ec1f88883160602fc62d4507830214f429b8b1b030214f4360821f0a0e15942c288e50c862c3a10fc53d0d82087c2b2858525a223923c3c9c90edb14bc4e645938d621ae4425880f139a14e427989c50a2e105c2b4c3f11106273a283c53d0a7e54cc580421f8a7a1ac435c884b101e13cc28b83f111062cba0c0c179030226fc2b48181043e164c28386bd10aa1e8490c8a708a0f1af442586c1141a19149d8876d16a6141a2c9c6bd1096203c50e94ef1fba2b3210fc1810d6a0cfc10f813918f22b1a283ce6f146d087e10f83818ca20e0210fc21f030215a435e88530df21b0435a833f03ce164c9d886430396189c50e8acb158a2b0c44a81270a0d164e60c9078843f1ab40c085690d821e1c2c08355159a087c1b9924b0c821ad49d8856d1592164c316478783021e1c452c64115991e1e35e884d0d821a8c452476d98fa28e22b4c181158108f673789c88303317c35886b710961b043518c9b030208f42b48787137619149588e6f138e1db44e447878d621adc42589b310aa1e8442986f90d46072c95892db14f229dc039816305da1db6326876d06e21e1c37380e113cf47c40c249b38f0a1b045058c990c8a39bc4728a270ada1e1c5144569847a060435886b710961b0435a833f1442270c53a8ae90c8a01cc2b48e6f15d915a645088bf1bdd08f60c0864d0d561ac435b88490ef6212c3518569047a26cc95889c70b0640fc4e086191df2279a4d9c9a5043d08f635886b710961a8c4d792b1047a289450f836d17b515a635886b710961f644e1889b15da15a405d8b4115dd226e326838181761db20c0c6b10d6e21543d08851103e212c0c0889b13664c0496d83af0c322a0c1b985d5070250524d9c6c10d46282c5c38a2a91371b045788a750c8a31f20c0c1e70d6a0cfc640818105c61ad419f8a2103ce2bc44e18ae9039a404a0c0c1e70c9a1ac435b8851103e1ad419f8619030204e47a49079092226cc2ea822f282a442432c8e8d0cf106060f3864d0d621adc42a87a10d6a0cfc64f8181260202ec1d9904905b2091c15294cb20a9060613886b10d6e21543d08853100e26cc515889f135e226c10f81810765327e35886b70176214c4038b8315e2270c5748aeb039a2f5a64dc62718bd32665059299143d322e74694c10cf1321616c86751b2e0eb2626c24b189931ce222862c98e3194406a82f50dde0a92632c9ef0549317e35886c10d6a0cfc35186b710961f646398c5f190a04e449a8c71163a316c4e78c651e0208f45938ae10afe0d52642c6b10d6e21543d0884b0d461ab45168c5b139e161411e81cb15c24b6c1aa8a8098bf31cc35886b710961b0435a833f0c8232147378c5e990b1ac435b884b101e220c1f890fb03ce3206980907898fb15cc9d84c738d6a0cfc639813913862bb463cc12b1e9131ce35886b71096203c63980bb0ca21db40f389c315e2073483c4c778d824ec2639caf31fba1706510820d14e9060615a81cb1a6e15cc0c081b90b812d4e060870b16a52a3e3228643151d319e9c288e498cb1ac435b884b0dc639ba630c46d1569317e36086b10d6e212c35189c9043e32341b98f3f1635316e9588b10978316b45e04a898c8a190c54449dda71a2772452c8a515952e1e3228c8c8cbb175432e949093cf2bd44e8823d15c51cd68d989e7174d17661988b868737176439a43518c9e0d42062c39b018908ee297823a8b3b16542ce4833820220ca11cc67f047101ae25e806a936f03fc4db460b81ee182a5d1c1c1174531662cd89b494f70d6453d4c5786ba541a62ac6ad046d1036352840c87d71acc1f5487b89723212143c649050d1ba615b86e890df039443d484f86de21ba363c643109d0a2e360828a84731b1c11c40fd81fa345a008c1ad002101ae0d6806a98a70ac463e49b7897626da54ec6d5153915be320856e8bdb15d42f64b7ba7d22dea60cc57318312a4e2b68b0c8dab2a4c36a853915513146328876c96a30fec5a84b5b8aee15b45ad4c4f91ca2d9a4efc5390a7e2732108c6a3042252fa4d3c5891061164e9c691710b2622f420584808f0328ac2978a2689f3277c297853d13b51056565852f158d02fe20a85850cae1e0405f84f9134e12d24fac57913e931361599134989316b436e4c45965e14bc58e4b6d8d621abc5b64a5586de194452a891c988703ac2d68524988330ac0c44c3383b60bdc03f810e986339ac7268d3b1fa530b6a7f8b770dbd291636286c1148923f62bb88fc98570e84a7f4b5d8d624d72288c6db0a21277e4ef853716b92ff69ad8b1e96c32da42978b6093fb2ff44fe4c258ae615e45aa4b998aee2e62611c57713b529762bc857314b9230608088c09833072c4ef4c0f80b200d2556caad155619146024c0d8aee15e45a84bb98c862bea54dc105055122f645e912e95232ee4548864315352ee6322864b17712f9632b87b88b83170426f84db24b122e635688b896a715e42b68b5297b71aac32991c6918f3cfc2cc88c7072d1a26344850a97a729541524bcf873a1fc25dac10706392ac68ce8ab096f315dc2b98b1a96eb00d45a6cb9328112d1e27f941095af0e8ca1b4ab58b4632a2558c23f058e0a9254cd4050309295697c82a8940b) (ReplayFast.packedGroup 6 0x214c42a87d9103e201c3d08ac111be238c56381cf1a6e189c0d18971076612f456184df056a06e438f92590ffe163c285850d07fa0fd422681290c3249ec56785d704521abc303458f89da163a34cc0c1030a105438c40c18d32030434c81850e321db45b3824507e23faa3b6c5391bc2067238cc1850d8222949d84699830a30940c286990e322b2c29c92de8e33061436093b10d93190c5624699830a30940c286c10b264ec436486a30d82210c42686b90d5e1ad434c81448d931b043518593108a204c29c8c4f288a2d5234cc621159d164e320864316ad06160c281788a0f20ec79f8599136a4f42206c6b910962134407840c86fb1b144724375931a0ab21b3c5fd0d32146a0d1c52f28e9061635883670d7221543d0859306fa03040c281a30b9a0dd428386b10d7221243bd86190d922a345598ef91429141e5548a8b039e2aea1bac6b10d72212c3c286c10c8a4a645bf88e48347164c1b3837d030a068c05d8bdb0c321ac435c88490ef61b2456f8b311df228aa0d1c0bb01821ac435c8851103e2f6c30c81a32076073c58d41a386e60dd436f8b810eda28fa0c2c37d0b260d9c28381a30b9a030435886b910a6201c360818511b6191438c8a7e834703042e686b10c4e1ae442a87a110a6201c360818511b6191436a81a3155106162b28bf9156a168c0c245078b260df428386ab01760a3c32786b10d72214440f86192a2e30ac5158b31121617544f793392829141e2c983670a0e0df2364c6b10d72214c40387188c5f02ec327862f0557026404a82aa8c5f02ec3279517185650e44f78d2b01d5141e28386c90c5d1d664c68dbc8c5f1aac05d828f01821ac435c88550f42214c40386b5039e0ebc1b986e10b12189c7f885bc8a0f1aac05d828f0182141a1bec59306fa173435886c10c5e2de437188da8c5f1ac435c884b0d463fac1f88ed11502087c597437d817e22541be85930c5e0d9a38cc52f039e2af469b462f8d621b043178b7911b619045708375148240ea317c6b10d7221543d08feb07e23b445708a4115750df605f88950b260d9c3178b790e321d6432080bb113609c432786b10d7221543d08851103e545c615943913de03ac33c80ed0cb2199c520890d12222cbc59b83af0766522c2ea94150cba180c1be92c68eb318bc283cb790a0d1c6636088e50c822c72317c6ad0b0a0d521b3c5930c5e0d9c06086270e32173650785cc8e331ad45c68a530d8229d423cc64527610d9e31785930c9e02fc1b385830eb2283c1a981dd11ce11e2317c59301761c64355828f0e32164c3f580c10d6a1ac430c862f0ee61adc3138b8c8ee7214440f8af50e2a2882317ca530cb21b742c48aed0d821ac435c88db109618bc3c1877315dd1fae38c80bb0b2615fc2164719817e22541b3c36714a61b04358900d11b5164e2c988b70e322a3c36087eb11c91c6638c8593116f166479f837326ca40ea44dc651116d225662c865101764c642cc8f3f28fa10e433585cb03de1eec41d89e525711c6644a8b990d821ac438c88da912b164c44d83668fd715e457545938d824e144728643161e1b042c9938511ca190c29c87eb0c4e2bea3f5c6c10d621ae4425938511ca19043518c5a8edb17543f54593912a1db48dd8851103e164c30c8b0f144a2c4c0e785d5282a36e44b84895a376212c3518c5b0d821904633476d97361b043588fdf0e33190c57546379e0629ec36f45f79d9225ca2c9c6b10d72212c35192b08ad337ac6f986371b9513e607d807683030db4754818112bd13661b6818086cf1ac435c884b0d821a8c57986411da220bc1f8856d271a2bba10fc6c1170d07a636086a324850606184826506ce1f0400a40bf82f2060405f81e9043e13644f089db0a66189c4eb44d983d202fc0c0821f13b613e4611824508020fcc4ec421f817e07a43608181043e03044ec86430af2136446d421f817e07a40c089e1043e136635789e32902277c31889d6847b0fc4122421f8c821b0476888db07e215b44ee41e9817e060429f8537043e2d0c27c81e9039608f4320862716bd08f636085630d4626949cc421f830214f429f80bf043e520406086c1169230945aa86430479087e0c0853d0a7e02fca4086c116ce2d2410f86410aca08f646d86af0c622da210fcb67169219043188ea509b22da205fc6c10d461ac405f821f047a1ae442589bb0c8a236c2bb85650c8a1b044c78c8d1d4627ea283c6b1266d08f610f80bf0d621b040c08537047a1ae442585070b2619142b445938d463b649588583153d15a646d85638aca3b62283c6b10d7221543d085370a7a2aa40e592db14c508f60c0853715da087e05f86b10d821a8c10f85070d72212c060856311ca060c11e45638c8a190c4de4507843e02fc35886b91096203c27985070ad21c62283c6b10d822a8c47286b910961a8c4fa8ed107e24e3411ed2b10ada27ca10fc0bf0d621b040c0853f0a7a087c11e8581018254cc548870b1762236a11ec6b10d72212c36086a301822a8411e92b1176508f62fb9532843f520410f8180817f1ac43608181017e141c2c986b9109608f44e486410ac6189c4e745938d621a8c35c884b101e4ac44e390fb018215a2283c0bf0302141c4f6876d0d8227ec2b988e50c4e27fa283c6c10b2615942c288e50c86271a05fc6c1030214dc28380bf1db2)))) (q (q (ReplayFast.packedGroup 6 0x9b403d86d7042901ee439839315ae19343558331065a0d24a7c83cd052e27d423b91d509e60424a758e87121a1ffc03d8a108693473433c421589e6085486f432d86922ae2136ca8d066208ac02142658c9a41eca37422b914213cc10ac1a5282103ce1c4945e81cb09940724043957a2a3455880430caa0dbc15280f301cb0cc4212884f01ca09ba021ca8d157a2ac402180f3884a193435583010b0e03cc1c983ce81e752841968bbf0cf1010e546833107521094136804315ae3a84962822b016a08fc01087ff116a034451140438272179474382ed00163c7c79d8f43008607cc15880f305ce1ddc3a8821495632b04132c93904ca19541b5838906062ac41974ac192720e241818738957b3bbc54643cb87260f2a55bc2fd069d2a3630c8a8d084a090405f8ab7157a2b04995817905e61da432189650ffe289255bca8d157a2b045f98ab695831ad43138ff0957b02fc546842528364c643358abb04de247255dc5992632506c00b8ab38e3e172a555c52f18f92a363138a8c951f042c156436789960c841b34a8d956602fc5559481151a2b2c561853915752a36a4080bf15561ac435c884b104a2af45498619123a0f8c5478255151a05e432184711ea92af655980bf15562aee3b4891d05e62634a6587fe9567520452e8aab017e1aac8568a2b1446287451286b109ba486c2c4891d24e613cc5184aaba9022acc55d4aa995262aa4547864b15552aeea40938526562ade5fd93b095674cac30c8a8f15571abc9c28aa0955329dc29c8a7e95432fec46d471f83b21c7a54fc65505592a5e0d188da90070e3493988030dbd2a4e587853915f52a3e582853916612a36592853915fd2a2e6438b1482e354e408481708d131a244174a8984fe3afa53ac951063a035413742118a6e0842537c6470c922842533ca170c96297a14dc1b70535298e9c984ac94a715fc91a4a3f8cea28fa400c3a51001243674387ff1219280e501847113ed286e8df8524814329840508a1a9483225c6e082471bbd28fe0878b76941b28345d64a3997be3f723e0c7c1031105fe799817f0dc11dae0fe876a8efb20bc3be8ef893c327849d84a378d6608bc8c28e989463406c16749e193c2236a510c5790ada2fa24b4c5d3290e25a2507cc13039e2eaa506c1cf182d177e07283cc824b458c09285de940f15cc55b41c781d62f041d281c6850f17441434a0589fe48a24ffce571dc6002a4fdc6c50d822e22112d1cd044a1b7a4f8c9f1111127d60c581c18382070c370411f823e14920adc03d02b527ce3478f0e93db16645c849e9a58a12c24f1c6811365278635786b116c122f69ce88bc93bf1a94a8f49dd97c22eec2388bd093b709e40a88d3888b7421c84b845b1b450fbe34e83ee89930084019809b0992120a461c8c30c8e192454f49d987f22d7a4a8d1230549235e4a889d9180d230e555864b17c50dfe1bf88c311ad27661fb83fb17e925461fc83fb17cd237646e825912a1275e0e681cb175126f650381cf13d126ce35291ac85830b046cc49a58c9a17f24cdc7170a4d257604d80950e3a2572451c105095915a62b4812c8a1b228c28646998d32266c22e845f22b9266e6f184591bb91a6634c8de4931f070c2944895912a23822c7c58f14dd049622d845522b1037e06f81251e9d260e6a882471aa525ce0188428927f31f453449238a2e1b4c2fe490d942a31f450d490782e23a2247fcfcf1afa35ea473c64d0bba17f244ac277049230c22cac5951129237e068819c916f44240ac8f92914b40c498880ef1d5d228e4518dc508ba445a451c45f08b236fa44ad17f231237ba41dcb5116ad1ffe3ff91731b66092c85f47ffa1fa2a5c85247eb9b66439c22a90da8ee7396c124876d88b6435a3a3c05b08511c7e0f08b768e331c6412589228e333cbc0a88f9a8d9317ec06842e985660ba234cd50122dd14362868dc68c3b430c22a90c68a1b446422d91268583143483b40f181e21d1a15cc2b90582375a2b4c61d049615a230ed12911fe453a174c0f9049601d617492ff00e91826304861c81cb035407281e48ca70a249f1461d8c3a371231cc9071fb918766df844d1b811826304845b08aa4452304cb9f2235181e01d80390015177e6ee844d1bbd175e07b81d28a57117422b8dd1049a434a1f6c3ed0a56266c6f645958b2a37b42298de88b2b115c6c645938ca61ee21f7c69b07dd163e530847114cd157e2bd855e8a57228c2268de68a1b116c838450b8d4a1822283cb9314090fce2ce85c88767271c2b589ca8197160c16a83b515ae032a0d1c5791525020616a857b034616545f8808109a212042af8031030d0a3e2bb856d1631068e1ce852a830b203c4128883280e507a094d1dd0bbe2e52060c53913062f5a05fc179018204a40c280bf07e6303205fc0bf0182068c0c2828f0b9a2a2436083b2851f068c06086ab01760a3c05f81850182068c36086c90767186446d893f0a0d068e0c280c1034652041d983f3941e2d6a1d9c1850182068ca408c0c8347061406081a307e603020d1c5930d821a8c46d88450d0220a498c87030cb207ac31c8471158904a6a4080c1818206142b98aca8183061456580c10d32061436086b50252068c9d888db140214bc30e93fa834706143228a708253030434c81850d6a28c413880c10d32061435e884b10a2) (q (ReplayFast.packedGroup 6 0x4e049e944118822107c55746a78d4e2c723c3c1f70f0d1a26a20868892bb15cc536492d841a29da087c0a9021d0f2e1b783ca924728a41068a7c8d1f002c347827f1e61244ea0c89ba91fb3d6c213851a91ef2794154485b8bca1f5c2008a5c9007406c4a84245848a05e21ead52507a91fbe04c8095055105c60b88172892b37842c284948f0f2efc532867884bf495c0ed825e8e8b11b41f8892c8d0345b40bc45cd873a3aea29ec051085114de19e83ec8953108421b446f8f0e14dc29e8b1a884300cc84f43a3843a01ea188c311017d0e1605d8be486870fec58c431187460c4432b83430b0a1ab4902431186861ab4188836b10061a4a188c421068605e432086c10746179418886b11bc22b2c0ce853918f90c460bc864108420d0c1d183110b0a190436088db0d723b449d6884b07e213d441284a91f8211b41c243118d820c444ae8a7e884352041a14415923a248c3b4434382f21b0432084150b9a0d0c0bc86410d821084237828f11b518fe32c81848b9b17340bc86410d8210565bc88e5082a31f456545cd8b9a1a041d145cd82f2173432086c116f2239431f45cd8b9a0e8a340c6570b064bc41f9871f208518fe5388415157e2b2c32486c518f915e614b882e8ac70dbc32b89e28a1f1e8c9dd4507806206221d1c3a3158a1ac4040820b0d72212c4078fdd02f11086358941b157d0e8e2bc86470102082c11c4265a70a236a040c2110086020458842118422020402193831326520459781790d822a3473385390c622c0a108c2110102010c47e83a302f2311463b42118102010c1d18913163a05e421086c11606084479f826526310e8e0408043132509963f7826484232c7410889ce84cb008c90741ef81760dc2091c265215d02064e9812303de02043409385081a0fc40bf4123824607bc1d18ad9270a2c3c36288db27621abc5398b128747020435681230d02010c31f8641154625e427980bb12b6545c28341efa90202020e3c3f1271902060918081161605e458786c10c822aaa040c5630d02048c47b8b0b02f2142c16a80810d82190457d8211138e3cfc98c85990fde286c01181ef0746071a0a2c5890b95048e2bc86470d0210341f88145024605fe1ce83031d4a143c0bf90e48a1f1ab41ce830309e63a9436b8bd8828b2fcc0918681073a191c20681790d82236c357924b13d9048e340807b008605e480581230a1e05149c280810345051632386b50d46091446d86cb07e20fe434186af0e8a05149c6885b290218c453c485b95ba2b8c4d391d08a1f191c3518bf3048a236c20089a50d061abc56d89ed20e6216c58c412382f2402c340807b008615e40918aed0c8e1ad4351824511b60fc41fc86830d5e051457a938d1062143c577412382f2322411d880d15e248bc040812294f34e343578b311652439409395368d0301ec05f467f96364e34592440d8d461034340867f259129ce549852f0c622c2a430c30310c10d861c483609327264c5884a678d8a26ca52ec3f9178529564b28f5d08d505060a08678934b17944d24a378ba228da522c6a928110fce2c183f28c6f081431b465d8d6619724d8c031168d08262f0820889ef13dc5d24793876a1e4a1abc35718ad1cc62b68730868b1ab41a2487b81fe311a288c3d710f5097e1798a54841f48044d8407b84be1da4107839310e60f9c56b807b2961083e021825f123a1da428882f3148a19441b78a5d0cb2199c0bc820f10a21ae493b940294bb410c12f4a45a70a248c5708b11159a1b14358899311b51446453836f208614445594923871a098ca58950913ca0df6334904284bf010c53c837d14ce232c551825f124629745228c09145d248e55188cb270a402c550892292bb096456f492398122a0a12fc8cb10e63a841b58d3d12722ae4062825f16ee315c78281890d9e2ad21bec043157629d49c2895d1246287c1be8a1c92bb2aec9c28a7914ea25745398aa1841a08e2539ca710d62236c11c86c5041a29ca53cc04314ce29e44658beb15462a3655086af166d29e65338a7500862fac5408b11159a2b84325837c94eb1ad4537c38d1b4a0daca8b8561185619843ee833d03b60f32533ceef157528f661e8d01049a335a4fac3310712036a4f1c2f32672083a11cc23913c6236a4f6cb1308022c7a4d2c3f903391d363a6886492bb19243238a78836301fc0d8492394de299a486d5151959225e1f6895c884315d429983f70841010e30c804290fb03d443e426580a629d2021c0430c4e09921a4c6270691213e27985008d130db41ce8a3d2795048e5758123257a2bba210c6a30842212c35b867f226d10863ec86888087010c05d8421085a18d42c344218086109405d8a8d0caa256ca1f9319059e1082283ca3118c910863db8951012a02945bb40438c4e010c2108425151a2b5c13486ab12b618d41cd8587134a2e84216898706e21a745e74421a8fa27b21b3c897148236b2072d0350dde0c9a021c627157a2a341c980430c32193448e80db29621da41b380e48087186455e8aa900850d262798413282109b621084130a0d099627994c7126e516c1cd84131245010e0218a8d0cea3a82021c61900850826182820880872a34021865506de0a9415683931d4221cc1f383cd05a201ee0df89e4808701ec0218a8d07264d8424a407b951a0cc402186b504ca) (ReplayFast.packedGroup 6 0x31c6de810b021243d482a82b70562443487687ed091248347c681990afe426c79294f703f2303a063c547220a441c25e87e121ea043406347e187ca139415b87ad221a1f3c3f692b70912246c16d8836818f151c88280c7220e12f427280ed0fc21bfc38487f70faa25f23f0d055007213944bd4547a20e12f427287e10f9e1f3495b87bd0a8e43d4083810d02163a2c82a8dbd007225ee3ba91088a8f441c15a82b7056243fc88690ed0f3211cc2a2854717463fe23f0c4e5220e03b4270848f1d16041c64b90f4819b441c88584bd019a3a2c08181050f5a36f482a910709ca03b43f0816122111f8603087cf0f964adc008800300ed1eb6272910701da139a066d107221612f427280ed011a3e4c03181b701991e660ea910080bf36f401c806121ea023488384bd09ca03b406a848f10fa138474b827104ea1f2c4b590ed0fc2017c7738ff906ba43fa066c809019a1f2c2a284e10912123c3cc44e5a20e442422f845908a636f488091030216040c08481d521ea3a2c82a910d0b720adc272910b035a1eb4448c0631f251396883910908be36f408590f508a6440c22c910103aa443415b84bf021241542dc81031d16023407680d31f26018c0d484e50332123c41ccf25106b0a7c88247ada20e12f404680ed09ca0334244848f0a8a1e668eb91048deb117422b91010c6f0754881429f83263fe408d829e8c0f32747c6827104ea426c2f7c43321d917160c98ff88af70664792454b8dba1bd436f44d58f962602268d36d1d31131e3c2946c88ff2b5c075447790722bf21a9c151151509f6276856e83bf40d431b832e83b324d41888ad0828718940ce4117889617f406885db1169037e893916f04963852050c0690a5222d427e852480d3050c06f83530b8a15ec034854b0b96132c050814d0f32020436b86d3274616bc08b8627055a20d431581d508d23364a958db521c64374874860709823ed208bc5cb014207740ef81172141050e2e585c506a601a426587990af61b5c36993a30cea020431382ad0c5654ac2f740df86a617142bd80690a96172c26580a1029a1e6404086d70da64e8c06f8117010216bc31388350c5607542348cd92a5638446d68b5721b1045e2e585c506a601a426587990dae1b4c08b40df829a112c2d785430fc649fc55094a301be045e33a82ac81bf189c315952b1f1d01a62e580a103ba26d40a685c506a61e64040857b0aca1b5c36985af0c4e01a4315846b14aa05ac33a82ad2a56430c86590c113e64322034c62703ba020426a8069055627bc07582d113d901a68eb84d503ba077c2258477214218ac233952b124e008c07582d1022e1c740b3806901bd045e5fa916d17ed01a60a680690e3a3cac19d8b4104fa0c3c9c486ff0226062c94d8f37028502862e58353274617143cc84c709a204e4040857b0dae1b4c23f80a10cea0ab44f6862b0c42119c168919d13ca07641a08117137102862e2857b06a6172c9d18799098e11fc8eb867508ee189c09c80810b5e18ac2338ad12a56002c06f8f131e223c747908d511e363c5c04680a112f62a9c1a083bd01f22ac416d8f1500be1f2a23fc4d10c4e04e404086d70da618ac2358ad1021225949428675003a0084156889108fe54ac77080df1e421eb478d44d18c4e04e4040865901ae13542688bc70c5629543b48ad10cea037c005952b17ea2a9c5fb8f1104ea28e23d6c54717d1131e1a985c50af6152c2e584cb274604e43cc808108961b5c36985af0cea189c156862b159e0754568952b1e323c4478e8f211aa23c6c26380f90f5a528a3ccc6750b8a1b5c36993a306a6172c31392a91ce2108410e862b134233cc4f681f90fda1e64110804f13ee26d40ee8b7693ef3c0ca0d943f068202fc38e811713ed2d5e3038fb496ab00ec7da49f3889e529c3d987e70a85276e2ab94ba8d4f1a94353468f93b61a3c4f94b53803e53a25a8cb5116a636842298da296a7115422b909696a3422c6ce845f211917be58b8b23165a17bc59d4b498d562dd23f5c7eb2a06117c2298dac968f403c7ab46eb82121baa4dcc96b13712d0e10c821700692d063038076962b1a7c0fe812117792c4e07b807c9617189c3268b0b0bfa1e3433c4b0ba3be19e2582c6e10b46502a575d4b106de27b2574c10525f12b8e30c862722c12b6e2458d0307ae423a56cc2b3048e4a8a2e0c5c115e52b3e2349476958b455c889824b1bf92b0629091c08c7f160c327863f0cf12afe29081fc957b2ac4a1d847295774d247494ab3873646c2558c4b90916219a555cd7f1eb92aa608184ac95434a6c93f84c7240e084a466c03f00ee547407b905a911306f40df86e0895f057c257876f82b23b3a0aec889119a2a843b7815d1acd2a864668b651a9d2a6e54d8fa91f5a39043b28fa69537055c8368e6920ce1d948344a939baa44fc228913a948314ac520844f1bb92a363288a8c951f3d345c2815f02a635c2151d4cb1d1a0a8a4b9c01d12e52a369c98a8f0111290652090b894f30b4ca6086de91c323844818455118926b6183922891bb23744d6490392063f844818e5d1de529ce4ff8eed089e2312455c48b115529764f282ac8bbb19542ee82170bf9286e0d28e7c93db2a6c5e949e3931a12b211bc2372041269e0fe8802934b0c0c28149938c9a1aac76245cd8b9a0dc24bcc4f50d5a))) (q (ReplayFast.packedGroup 6 0x43487a80f100b2016c4b5909b055a440413f8497142103c600880c91ff2033474581971e4a0474001892b027903360018011019224ac7fc810520aa0644792811d194903268838003221612f400880d302421f7c0c390ff06be06e487680c91d16040c08381051b7a43d482a89330b6a0eac3a581550bad032600887df21fe0484069818706be43b4001910b0372441c25e80ed019243d4086810b20aa36f4030814b1a290326008812101a6061c1af90ed01221f7c87f82bb0006442c0dc910701da0b6413a80cd1b7a042482a85b501920eac0cc81d31e4a05340269390819b441c001910b097a004434d869d09ca03b466f806f00c200e48188af70ea625ac8828497162a4402064c0032216441c272874c818f004434d869d01aa337c1388275018d000e00891070006440406680f11b7a547437f870925361e8c3ea91091f2603249e290ff1ff254840908f250362415414fc3250a8a155c2399104836316e45588f6b220903c6066800322021394883810b0206042487a8e8b20aa023424b91091f2616e403181a903321ba4792910d009a03c438792a50fca4f142a08ff90a0a3ff2078d10719be02f40c9827104ea3fe48768357027d0336219810920aa03348844003a20e000c25f84bb0c6e4432063ca8521d9000e884800301e236f445b80c681e3004434e84e5220e042c08490f520aa16e429383dd08ca516c2ff86db11824432063c0031b7a3e4c88380c720aa032439787d51301032600893c51f863fe2063c01109ca035c06980d513ca3a2c48f86ff25363e4c9e287df1ff1000e06b80d5019e43fc0018e8b018e41540848b6f21ea0ad406481b51f2503266de8039011a004427280ed262225ac0fd8e92818f43fc0e480c71b7a042c1e79109018e36f408590f507560ad40d580031d16139488385b9019203360ab8f9281930234078895912a606c444240c78356000c745808d09ca441c07680610072442406387750dfe4a6c404837b1ec63e4a001c4e5220e03b40818107020a36f487a9055075606ac88480c7000603f2063c5b902c21d243ba4011a20e00440668e8b019244040638cdf097e12ec25c910d2206441429084a11295031e0668e8b2212031c6de810520aa058488385b91f6a0334745810520aa031c6de9107053e443424091030c163e4a240c0c90f310a7e00280032212031c6de80cd1d16041482a8161020e43d415b82931f2503f603080fd09a9032688480c71b7a0334745810520aa058488385b9020e43d400884e5119a1c14384874b0faa20cc88687ad0192175c1d586db21fd03360638dbd116e0a7c06780d700220354066905516de43d40638dbd09ca3274138827f04ea426c81590ec887712e48824433916e36f214fc011220e12242478497220a531488040cd818e36f401c91090022139488385b90eea1c243ea81931ff20a7c88084330912123c066443389ca441c07680d30332138479284b910690a7e0638dbd221200e427287750e121f5488385b90022034c55881991071031e884801109ca441c07680d30206042474590550b72031c88084970332064c7928ff9053e00540add1050a8a12e42878472818f031c881801101ae337c1ee84651581031e0818e8b021241548848011220e056c88080c70912123c88283df13b61712063d107021241548848011136e1f343de81031d16042482a81991e4a034c06381930a8a0b6e00a8ff882b7042482a81031d16441c24b8caf136d0336a6f9104818f034c0cc89311071017e93f83da8023441c88580110b624422008d107221612f427280c722060044745815b20aa04240868dbd21ea00e40669105091e017c43e82db1d2d03360848dbd0072043487a80cd220e12f427280ed0866138474b87cd12d61c3441b827104ea17ba219d10701ae122424b93d72201056e0468067220e139443d80cd220e12f4272815b1b7a042c87a82b5056243fc87687ad0f9e1f34956870d0866528c8824433a20e05b47c6909b03f23c0c1ae85c482db122424b87ed07be44020adc1ad220e12f427280ed01ae052c3e787f909c212242478497220a440421d8554829700e427292b712f5033688680cd21ea043482a84e5220e21943e587f700d503360468067220e12f427280ed056e20cc3e58809036e3e4a008c0c72206019c88584e5220e041c08290f520aa00448828093019a443415b887a819b44141ec810520aa041c87a81031b7a019c883910b09ca19640a580cd2201052e25e803f1562122c74b87cf0f9a052c12687a90f7a0ac42028a391241033688283d9020a41540d6810721ea019c88384bd09ca03b406690ed0dee19b2066c057220a041c0819107019a056c148892e82b736f44b5815b213503361ec9107097a13944434011820e43d488384bd09ca03b400886ff0e1249fc3ea80cd09c220cc1e984890fda4432008d107097a1394076801109cd03362729107097a10d2008c10520aa019c88384bd09ca1f3c3e592ad019a32ec00840cd820e43d406b8cdf056e4434066848112861322066c10721ea0ac487682b7221a040c6de816d220d031e883910b097a03342a3910507ca031c7458103020e36f487a82b705621eb488690ed0f9e1fb495b816d81521284219910112d605b2063d10b220e12f406387130faa1eb2063d10b019a151c88283e5019e) (q (ReplayFast.packedGroup 6 0xc1ef80e3220a01f43e780831b7a54e40b2840920aa3d7409b89b6810700042d780fb02be04dc270407da212114c6d34039a206442422984bb000216bc001803907be13dc8828f5d1d1603d406640398a0a440c8848453097600042d780c70a821f8c3f2927f0f9e528c88285290b22133ca5d8e4709123a2c07a84e08013016c88480010b5e031c0018111001236f42328083240233642828f93220e172c0d885410fc631642c8929b002a052a004d10700123a2c01c8111221200042d780c700fa1224247910523ae3ed425e8591221501f6063910908be247c38487d50e021c3407780010b5e138425e84bf0972442c88691051ed6026c3038ff921ea064c051905480134424063800324aa0c742508489220e441425c815b1b7a03ec22f815f0f9e1f3495b87bd216201dc03e909b00124b4c148847503aa15a20adc05b000611940424111818e000c088811b1f263fe40d7815b1d16118c95a872f0faa057ca9c8dbc82bf441c001831d221200042d780fb08be03c20adcf9302363fe4063815b0896119456a8dbc82b73e4c08d8ff9035e044488480c7256a47f4382819320aa48046de891f02ab117c88340fd800216bc06382b081e31224250843b09c101ae244849312ca3a2a000cf93220e442400085b920aa056c885806b220206cc22580c701fa440c2348dbd02aa3ef42a291fd278a3fe42ab91050c6603c4244815e823b135c075400180d6440488381b31f26000425d800f88c6440a000c06b2202016c00780fd220600040d7811c826f123c74540fd80d6440423181b28003442488381b30896031c00080130dfe03f427c8dbc81fb1d6c03591012212441c0d9844b018e415407e846522063e4c25d81a900261f2c12e4013a4fe4a6c21a8013256903f6883905502b6442c035910100b644240d9844b1b7a03f47458175026d03f607f80c70006025492a831d091212848828093097213843e787cd256e1ef43ba90b10012426c23a92d3052204b487a896d01fa43fa0adc58900d644044c481b2826f003c09b85c480d7442488381b30896056c885829f00d64152158d51d0e121f540dc886680d712f42d8806b01fe1fec3e881b909c10a7e883815b221612f488485b1018e000c7c9829f036e3fe419281bb0a8a07942c581650ff236f495b951c853f441c7c981b3018e4f140e991fd22061c14a8e84671b79056e0ad90550eb6056c82a8f93220e031c6de951d0dfe4a6c3d1829f0295056e7c99107221216e407f81b3089606e41588ff90236070c7b5815b03110ac688381b9036644242dc80ff0896081606393c50e5e1f5427441d38cf60f6a0dcc0030912125c18e8e8a836b25844b7852f12cd06ce00791e31fe2442209fc8eb1b7904767fe8ff8808b247c6528e8a801f441c884804503622c040079103023a0f7428a8513220e06cc6de80fb221201147c981b1018e000c66f85b90b62415488581bf28b604fc7fc93c523fa1c1448f90b11d16426c04a8abf133e079209fc05b012e046c42c813e823b06cc6de9107221201147c981b10a0a031c880938d2a3a1bfc94d81b50b7204720dac0c729a654720d9c045000623aa0d8c00308b2117c8808dbd00b60212007c00f2212441c22980451f2605546de920120aa16e45804155818e3ef430591fd023b41549e283251ff1003e884910708a612ec2178045018e000c7648f930a5216942d080eb055e003c82a92011b7a03ec72f9485036a3fe487f813f07163fda022c155220637842259109220e14140638003063a3a2c0229101081611a46de8fbd023a47f43f391050a8216c488589db1ff24f147c9404587b6011424b83d482ab378422591070a0a031c001846708c636f4880938d007e54748eb831d0e02441438e87a702a905b6a8e848b07ae411c380415f86423a2a0aac3d70805052e9e28ff8823b115c078c3d90982221c48f40c7a20e031c0a693930865031e21980c722020534001861a819b123c8ed40c9a55212a2063c433018e3a2a02fc05f0f49031e0a680030112119c88487652205028e25f84bd221a2dcc8854011826a014c0c98e8a8007028c0638e8b020605540638e8b020636f408390f50006442c0519055220e139406490ed00220a444b58b13087a1c22064c06101220ac443d4011818e3a2c0818dbd00c2041c87a80032216028c82a81ad220e16d425e80110d361a7407680d519be08141338a8506b23fe487f808f0756535a063c0c71e4a028c82a80c901a6064c16d40c7814602f60cc90548147035c06980d513ca043474590f5019a3c9405180c7032e3fe2051c0f10e1e034c06a80d713ca3a2c0848dbd0072032488380ed017a25540519101220a12242aa40f1819a3c9406980d501ae279474581091b7a139495b891f02be4422066c0d301aa035c4f28e8b021236f401c80c90006442c008869d09ca441c0678cdf023a0c947fc81b3019a03c40fd843707a6088410d85e50bf609c48808497017a1eac20240f181a6035406b89e51d1602340848dbd0072043487a91070006442c25e84e501da25ac84d891b114a09fc38082b70e1a44344aa80a302da4412066c10d21ea034c06a80d713ca3a2c0848dbd09ca441c02c805b12d6426c880891b04fe4b8405e40c98006004434e910701923fe42ae86d30dae15fc0668e8b0326065c82a8f250212) (ReplayFast.packedGroup 6 0xc88585b10021000e01c8045001e41540008003037e05cc0f240458b5e00e46de910700be441400981d5221a13140008f250076031c7da91088073004c066801308ce0004792910100be4414883848b2212142422c803913c62eba01cc00121c90046007905500be44140008f25018e00ec07d801100ee440438487d509c2122400cc48f09963a2a009d10300be44147c980130032528c022910680330004792811300be44141ec84c1018e000c66f87af0f661ef48fe847504264f14a90910b1ff243fc04b896d025a0bbc1ae8a308027441c244805f220a003c82a848f09163a2c2659100801f000c0268e8b001e440400984891eb9004e00c910701fe017c8828013098606b404980011e4a031c8298f9280330134745800f2202006401c81d5221a0adc15e90f510e243b201cd107220600e4022c453221100e602f910507b24ab414091068033004c88385b501fe017c88287cf23d1003e007804d1d16004c88385b500be441406380110eb1003e00991070b6a03fc02f910509860004792844b001e440402383d7091613843e787a929364422007c00f089601347458013220e16d407f805f220a000c1ec803922020a0495680188073017c88283d90026441c2da80ff0986122c27087cf255a0a0200cc7cf00f9004e02f9105002612e488340138072443488480130dea36f405c8062802700e4886808321fe06ac884910b00be441404980011e4a000c0098dbd007603dc03082bb008a0062009c039221a020c87f910b00023c9400180a31122012c15d80190386004a025d10b0072443426b808321fe06ac02f910501260004792800324121de40268e8b012a012c0c880ad1ff209c40e180eb059643d41d582e680c30184033403980c644240e4803902aa02dc6de4039810643fc16181ab2212017c882809300023c9401c8dbd00c200ec07b8067a5221dd201cc0392202020c87f82c322120724000806b2206019c883805f220a024c00180ff0b7252243ea807d81e23d72035c465120d00e6448805f220a024c884808321fe06ac16180391b7a0004792806b00fa02e6225898c80d7442404190ff00d6028e07f910680d7017c882809303560b0c01c8dbd07ae00047928509008e4abc3d4806b080500e6030845d01ee4a4401c4083a212000479280c7220e16e40418b551b79020e0268e8b2212441c2dc80ff2216072402f910500023c9405b80a32206020c880848b017202f2041c469010502f6245949c8107013404140a3800602544b6910d038a017c88284d3014603ac3dd82af059243b487a88330fa614443fe91010cbe0f742328766816f000422589068147017c001819b038a1eec0964083931a3a2a03ec1991d15018e0268e8a80bf01f474580630096017c885910900023c940638003015e1284883910108b216c4284854100023c943f1929b016d018e02f80832215017e0008f2501463fe403e8e8b0006337c05e84a3094a038c02f819120aa06fc0b9861680bf02f403e8e8b09424404883848922120004792806300be440a031c0bd00fa3a2c07180ab0942028c7fc83e52202442488384590912023c7c98063035e119c3d888b521ea1ba488640e380023c9403e8e8b017a1284880910701463fe408a8003015a00047929109018e012c6de951d0e021c8c73b40bd817a0084a0240bd80fa3a2c00180ae80bf017ca4e40a3814602f205cc7a90f9e26da051c07d1d16441c04191090b6212f40008f2512ca1224250910108b2028c27087cf254a02de47c8f928147441c884807d1d1611b404189650942440422c80011e4a011c24492c50b6212f40bb80c7017202dc07f810121ea0a349698f9321da426c0f9829b09de1cc203ec0a3099a00047929107032e3fe47c9807d09e2442a03ec0f5097a01f2066c00318d9028e8849103220e114c881910900023c94063910701ea065c7fc8f9310c6442c2d880a2817b442c2ab8f6b006247c2051c4bb15424ca2041d10900023c946de803b018e1d54883407d811a000479280c70006044c0db8fff055e23b405e404d800215ea022c0011e4a06fc0e19055002706447fc4011aa3a0c545584009812612e424591d880033e4c88380011b7a004408d8ff90012440406382a72a390006008800300020024394816520aa441c07f91010372004c08d8ff90b5e0812009c0092202442422c910680230024880910900060044225845d027d0046004800100263fe402280111b7a013487d813c802341540378175002101160098ff9221200042d780c700064f1439791fd0fd21c142a08505008a1d5c6de4045818e0112009c0092202004c885807d064a4e3409c81651b7a441c25e80fc80fb004c2e580008027025c03180132206002488080010006134c0e18f6b0f1e0054075910522f615141578093027201f482a81a9220e12e407f942280fb002488080010b5e05948838abd1b7900e601f877480273e4c21780092202000406385290b22166c00a8ff903a6441a004d1070012440c88480c7000612ec22980390f9e1f2c95b807d220a020c745891f1b7a1ca40b28f9320aa06a4009408389420c7201cc009220600e4041910908a612ec02d80010b5e031c0518dbd01f6057c2708e8b0912247c21587050fce17ec040854281470024881910900061ca40b2825d20a9020e88484530976))))) (q (q (q (ReplayFast.packedGroup 6 0x20640788ea1159502e653f8155166202e4597864902f203d436086af0296236a0a3c64b11b502e60aa8b310d5e29fc0bc86c10c8a056c0a388db0aca4eb405c842c828f056c0bc815516621abc35a8a7f0c4e057c0a3884b0dfa1ada0afc6ab0d6a0cb45374147904a1e142ea86450d821abc3518adf028e295c12c834f107a18f40bb817b09d611b47bc8b2482b729fc0bc86450d82055459886af04c9055630c8b2f062218645978a7f14562084465924b15e20e7416f8adf08f605e207ac6a314fe05e456f86450d822cbc0aa86cb108a236c3c588290d0a03d20aacb79275a2cbc0bc85d314fe2b7c12c86450afa05544138c610c7905560bc8811038e220a0a5d3850ab64eb20a3cadf003229fc75086590d5e242c0bc82590baa18ec413882d109a1dc435b814104160a0c16c85d9007614fc3138b0082831ad4021862707623fc209fcadf0bca3a8432c801914fe05e412c8821147104de5878b3502f23a844658659166204dc1f884010422082c31c84710cfd04de59a86af166504b630f862b0afe0b7208acb0f270a1fcc108411396d6194430c8a6d06762cfc1178c8b00010446355888081ef1e3c67040f592ea36e4a3640f1a82a36e411840c180ae1eda026c55b13cd00ee01d89c7009a273c07a89d501e227342b8862b02262712026c9c7004618644e689d10ae2189431389d5138a010c35780f709ba486c2c480c110e634d402640c18046273431289d50c4e271406093011385000e19c8a79000503fe1ce80c6809b26bc02689be81ef03d429c89cf0046273207ac6b501e903c607880ff138a18ac4e386470d4a275408a90cf109a100457280f7139103fe4e385311026214408a8111137603fc0bc4115a4ee2752089c3f9048904464e38531022220543e483f90e06272c0bc864708e24c7a088c9c70ae20ecc2ba89cd0e16272207fc87f00761944315947d138e27141fc87031396250432c86790dba1b7c0e289ee81fb160c3e140f78e16272a07ac0f513a2199c98c81790d46273407b884b0d721af4341853908de27144188de120e616244e391d1139503de07b80fb83d205e207bc5732632273207ac9d502f2174c32086af2396082c01d808081e3187c4e840ef8c324d442128bbe81cb280c50440238b32008c2e540c786060cba05ed1df0d91025e07091f08047193435580230bf6025c2c18bb727721b6204bc0970b8602de05086dc812f025c4c9842d0786031a04bc0970d56193405d86d8812f008c32680970cf24d4431381470bf6189435586690db2493ca3793b9116a02dc1a080bd0e3a2eec2e680be816f19ac33481c903ba075c06888ed16ee2fec4578a9112ae23542af896f11760b7c90e409781ca008c329842d052a3a0c086862506e210b414a946924f251cc33a86190c4e3e8c92781890892025c05f80b681cb0a64011842d052a51a4a3740238c4a008a071c371085902e62ad8370816f193433c94730c4e0da404b869b06762c2c05b40238b3202e43c980430dc21b747478927004503362ed85fc817302e40718551021a03340f181bf0dc9038e33a80b8819b02e41df83c50d561934086867523aa1b92063c613018e1c7c77780d8818f193433c40b98c9a19e405c8ed8817b17ec1a083ec8173170c05040b78b2a2c22051c20b0101025e1cc937c801b11dc0064083a9de287203ec913139d01ae41081cf0b81019e2cb8cd680c7082c51c405f82562b1a026c33d0089012e0e789710d7a0dcc24c403b8076012c0bc80470cb2199c02686a90c56271431289cf12b6074402f9421017626ec4898a390c72095412c846d13822ad4030c39d06061fc202fc5850afe160c4e489cb04fa2732026c03b008e199c4e889d50d5e012c56b803b0c9e21fc4ad8b9713aa01344e186b910aa1e84425805f139a1a8c0bc9301043e0ebc4dd8373017602a415483410d12039202fc04d009600ec0bc864f0cf2199c4e886af0d72212c31f943f139e07bc5ed404d809621fc1f388c70096232c4e886af02f21ae44258851009a271431389af139e4d1c2b189ba809b273446589d110e616241c986a306024eb4965821f039252c44dd404b8076012c4ea8311139e186402689d1137e26bc19e822f00020b4ca608140809b012c05f89d4809726fc327861f13a21acc01d862b138a18944d789cf045e174402386590c0a05e440d880f030a22a42c289c8808f193c33c403b8cea00ec4df80470c3e1b7c4e889af14f208bc00083bb0671011e01d89bf13aa0c444e78619135e3a3419e89d1008b08bc000403b8cea0b6401d80451d421b7c4e689d513860dcc1c3853908de37844e240458076273416c887f0cea189475086df0ae6273c4e18373073a0e944e083ad0d8a1e6c9bd89bb2a2e27ba01dcad710fe160c16a947d01d604349374039a962036c19e81db0ac10066179865106de0e4c1f3887315ae52c40df81df11ed004e22f90bc8023160c040400f81762a7a000c00f20aa000424480112202441c02f80192209000606380391b7a000c22580011e4a00ec88380fb00ee1c243ea805f297a4412008d1090006112c0008f25007236f401d805f220a031c284816d220d000e01c8dbd00064404008845d221100460638001000643947929101221214244f5803902e5000e883805f220a004c0ea910d098a00e46de910908be) (q (ReplayFast.packedGroup 6 0xcdc12e86a90a5200ec0ae8105023d078e08491e3066e097406e81df020e478c1e082f30c4a19dc830886b0aca0344581892d0d0104268f1833704ba037408483c703c608a44c788948453149c27d91bf1129078e31282f3043904268f1833704ba0374354810882af17e4328821c825f057401d411f87864752084c25d03be002c293869d09e6042401d81e30496356c6ae8d630eca3582084c5fb0e490376a6e94771d12022417181090076053c1238ef71e3e055c766405ba3c60cdc058825900b502c60d2813928b6531a02dc05b21ca084c8f183370d7e1aa4058815d077a0f1c54781df03c6092c6b18d4b0626037402a8d3315d20a842c1812e81bb45846af8d5b0016124c2568d6108b22d12058d1e3066e00ea02dd1e3066e3f3406e80d701ce134c02d85251f8a13cc8df8b2103be0f041e38895100a02c4830405b96a6016c08f4213a3c60cdc3548229045a0f74118821329c508c68f1833728ee08c2116d1e3066e51dc11642319aa63cbc3b7803a8453478c19b8231045208b601d822d04bb24dc09c4229a9ba3a2445f82e31e46002c114827f1e1908c611882598112021c06b889c846300ec118945b045a531c09c4231834a08b66a9876f1e5d07760ee87fe84533cb40058f290e223c9a10fc45d08be435210bc02f003a488c5c542138e7e4eaa108c2ad009e16ea102ce711ac907ce78b8f1f08b23c720ccc199299907b65a5868a83d31a9451641e596ee03ac36f82c90cf1078e0f190eb1bc9078e487871883bb077c25781dd02a624520efca35130609341258f0c83bb12bc87541d7949629a20e9ca4d039e29aa0e3d0a71bd9053e54d906f1f5e053c7a141b9930a3e1a0d9c45b036636820dbcd7f157643920d9c45d210906c65a88fcd08b502de2cc80b6835f091c6d541ad894e48d20d5c6750dbe0b242a5419b959e22fc8724199805e00a428c89728327025428c89648323545c4ad847e82f713449fb417797821b820b6c12b144d030e061803a82a338547e781511ec101360268a9882bf054465341558242222a0a5cd35054504fe5678a62826f17dc5bc412d844e1dca08cc14d13e1045e27e899a822b008c5814101807a23cc56c40f59ce2062203dcc1516d5000e05c800301e22cd403d814d145603cc5658311067a2cbc30c8b31045e0452079c07b029a03c459a8003017203cc59886af01ea2cbc09b813f275205e423786b70ac6214207ac627000602e4a5a80b900060dbc03d814d029603c459a8b010a7e28ac0398e190172000c0788b35160219441b787bf01ea010c3b484a7022d03d605c800306de1efc2b280f100f628ac59a80f3160214fc0398b310d5e1adc4288761109620943ec82f3075209c44828909041617ec9a8825304a208b411480f51636037c702810107fa0fd417388ff0eee046437640f581e62cc405c800306de0f8c2c98b25161e05e42ea8b3c81e7232c001407b939a03c459a807b01e60c4407a40f382da02e203dc0f1166a02e4001807b0c4e0554597407b939a057c51580f1166a2cc4079800306222cbc05c807b159608bc08a812d160217ec0c8800301e22cd40798311165e01ec2fd80b9166228ac565822f025a2c04179865106de05dc154898d0a1905de1b98acb000609541c68adf14ae07b411840f381e22cd405c8003026e0cc403d825f165e036c10b80f282bf02e4001836f139a2c045f2815f165e1efc2bf80f11fe22cd459886af145605dc565812d045e1adc08a884b10a221243ec881f0ef644c41f8817b032352c40b5850c82f708bc1b983190d1a21b20bbc0b9139a05b600182f3121617620afc0f1166a02e4001815586de0c441b0813e82970b8c546412d9a6a46d448e411581b60b4c00040f18172000c328890b0c3e2cc451580f11596189459782f306de05e4a5a896881e30ccc1e5400380062cc407a80f1025a2cd408a817881e304b459a80bf01e22c040bc800316622bc4485814b0c322cbc0aa85851602000c598890b0a7e31544e641558c82161435686c10d7a4ec442593ad101e13d444183f10a3a08dc45f930103ce0d04160414b96022de458d850b01e904b6001815481e3000c3108b308007057c0a5815f0696057c2258003017202ec162812d275a2c6c1fd8b2509da05e43da812f283a2b2c35988a9102e1d8c40688190ef61744515822f01e2251456f84570c5e082c128400382be052c0b68acb02f2175458785ff15e2242c2258177165e2104406922f0ef62064411865d14561c541178ef90cb2196c0018adf0dbe1b74651814d28720dcc5e08b25062e03b4a4286c682ef18940af416d82be1894597815f14562c3c578862b283a4c04580803b03ce0fe4039863502f22c3c59293f308e2420c5678d9e82bf2cd435186af02be2de435c884b02da2c3c0bc86c10c8620ba0b9c643265905b64858af1166a057c5bc86af0d72212c07d8b2f0d5602e43288627017e3fc40b680470176256c5cb80a9001e0aa410b82190be62694781416d8172242c16c82f5070e0dcc6164165874a27ba0afcb350d4649dc425815f161e4ac40bc415f870a02e20adc61d1b5103d630c8b2e817302e459a80f502ab187c598414b8c562c0207ac0f50172189459a40f582f22cbc41080f522da052c56f40f594fe09642f285d51456208474c85491472203457886590ef6) (ReplayFast.packedGroup 6 0x161c071400d800e025c0708b0501be1b842d186df0c4e02f456b862500ca0644326895b0d5617cc5d0811d03122d0c02a804f00b2417c51f937d21ca161c21683710786076c1f6800c81c3001c04b864d07260e740f7842d01c219e436d933b0a46161a070c393073a07bc21680bd012e001c032895b2a2e27bca378fa3030e4a5407b40df8bb65142032c097000e2b5c30c80650c9a17f406f80e1072607bc2168a5101ef24dc2c340e18c9a17f434d8ad70c32019419740df8d360e741974065847e40144734009a0be003c2ee8219059e0c0c4d88b48800f02f430c86272a2e112401980210c9a126c2ed85fd043602ec3df85650d561c5c181895b13de09c43128ad7047e00c404b8ae3032203b42f286791e0653d44c689e5030e4a542c380e1052e531c282929508920f4c18786db1436053400388791c1e037c56284b90012143447f89ab036100264ee93b1091a2bea003c1a701ee001c004814923fa1c140328077007e43dc80b915103ea44aa032cddb1b76361c0fa8dc880133eb46b68fa711563eaa003c1a7000e0464032824b056635cc6b38d771af216e400441199f2a3e646b58f97007e2b6a003c1490e4e1cbc8fe929d0faa1fa438285410232050403b88cd000e3fec887825b21dd05066e285b91b29046612581190b72367c6818d9a81ef069c286869904960acc07b81490e5a1de4173811908b237d41d58d9a8233374c6fd81f51b1d03de6b984591af1038624d830f1446531c36d8a1b0a1a1a640d3814d05660b943bb92a52576052499a88ff1f4a11647d04097817a064430c864d2a2e189c04b849b0892458401980210bb612b42fe80a90435025e4ad80bd0c3218940c88097020e545c56b89e5092a189c4c680e10bb204e408c803a81c31aac4ad80bd0c32064404b81070c9a19e407080a703de10b40d684a301ee0fbc55740f795ae02f430c864d12b6064404b81070cf21aaca8b80e103de06b407b8627065e1b6c5c8411f82f2191453b40f7a00a239c5df40e186060e7419781ff177d033e462890308a63bb204bc0bd12b61934a8b80e10c4a02f456b895b019e025c08f95170c4e1aac20f841b0bf617c42088ba128e204f40c48137150e03dc68f81ed11c103de1128ff11d0d033ea8b86ab0606408c2ad9141040212b49e793cb0be203da04bc11f017a2b5c4ad95170d56033c68f89ef0cea09ac36f8ca30dba025c256841f0bf617c4208850327ca0c8c2ca40cf823e02f44ad86192a2e189c35580cf083e106c2fd85f108222de40078ba128e2089409e8189052e053c0a086d51dd905060bc814108f1053e0e4800f16f214a42c480f302824b2c7438a82823f189405e81912a2e189c5fd811f021a033c1f8841b0bf6003c5848afd01e605e453b864505c104de4f7800e823f02f44ad864d2a2e047c070c441095a033c4f780e0823f1aac05e895b091206440769517083e106c2f88411174251c48a0813d0312231448184bb09c61f3c95694a3267e4512067c64d15ae1aac22084b5095a1b5c65680e106061bbc15440bd817a4a5c06780950c9a545c355813707263a8443986751df608049b083cd0662047a09bc8f1017a04dc312862709663fc402580f2826f189449340bdaa5e4a5c05e86250c3204dc49340bd8c4a0dfc05d88b305b2033c00d8627010a0254a97864d005642bc453802d005217cc30c85fb0cea39e436f8373112e0c7c05e896f12ae0e1c7b881b4826f04dc4a388db0d5e24620a5c10308d504763558ba1155e00d40fb832e82130c444fe40e98a3e01445ee40b1837e0472056c1fb03f21f0490a405f9042073403e405b80b618ac8f1833700be097430f80b080bf478c511805f066e00ec05680e9144e05b429a8d63168e07541ee8b211e3e187c31290431a9a19e4a2d916114161cac1e38f65183d03a65118d7f1142289407884dd0a760542056d1e314460cdc01d90e5144e05b429a8f5307f61894516405fa3c60cdc01d9393159e017c51194dd011222fc04382e30336467c06b802102da187c3b4800b03e61124505827f029d017e8f18337159e4e4c35f8a1d0076188c3148467145e07a4516805f04ba1acc2e890e502da002c05683bd078614a4293858909d61a7427d8363145220fc50f405b8c3e016a06ed3ab026902ce86d90d7089a439a056c8c51dda27fc3b2890280bf218c294405b8c56478c19b86bf00b6049c05680b305c6037402f85fb00ba226410e40dd8166049c02a80dd0bf610846e140dda3c602cc19b82e3015a049c35f805fa1ca124423b805f045e1432059c0b305e6037202fc05f137d03768f1833701ba4e4c056812701d102ce8f1833701ba4e4c0568127016603a60ee803a8167478c19b9393013a049c16c83c7020e02cc4358d7f0922049c6bf82ed02ba2acc03e82871269037609391e3066e03741e394dd025d03763b480ad024e478c19b80e9007607740448087233e035400f826723c60cdc09380dd08ee03a405686a9203a0d741ac8117021251dc04480d7089229ca084c127112903a609391e3066e03741768e8704f2054c01d40dd89e6261c87240ad824e478c19b86bf236a362c1208d3504863a3400f803301aa03a404380ad02963bf4176868f0075016e35f8a7900b502b605680af01764dba02dd1e3066e084c02d825d01ba04240f1815723c6))) (q (ReplayFast.packedGroup 6 0x3922014c06509e602ec01880bf17ca00a4356833d01c900a606f80288063249c01884f30a4a16b42d589ee8063014c05280c90a32060c01880bb09e6044c02285250b5a2f041cf8263023501160298031014a03240898519018213cc3568527008a0f745b88b8b084e2fb439f404589e6014c29380a5019214640c180d7090600c406f80650a0211141208044822702ec279802129e2213c369903881bf02ec939838d0b4616b42d593e910de0bac5e081db204900c60528053012a032428c812919f202bc0829025012a014c05280c90a32060c09480af01ae120c06086ad023a037c018839b1715037e32a80950192146409480af020a034c06a8cf9032652040608065017600d40c48b930826037c2fe8e5105220d9419d867902261b6c0009065160e092c51180e30581047602980a5012a032409480c102460472094c0950042015c427412380620664427411d812a014c05280c9018200d4639811c81df03bc6cd411d80a6029404a80c903261464a4080af006a047436981050182067405d86ad01a22d441f883e10a2a283c0db895104aa0d6436f86590d76283208ec0c10d0d032606084f3003e00bc01993d5061223f40c088b90615029602980bb09e61ab408e80a5003e05044d340a58052019409480c9012a047406080bb09e61ab40c98519026243942808123014a1bec46f4131812a14640c986ad28aa132c4af816e825313cc3568a30819304740608065017613cc356875d055207f48ef80c921ca35fc02e866f0bea0cec7b895110619047632b8128819304cc27986ad03fa0884052c6ad09e6019409881fd061a17cc34f40298182019405d84f30d5a2f945188129240a02943ae94f503fa00a409981310192036408e4029a3be1ab427981fd21ca017433785f51ee20c34014887702dd029605d8be5025202941788bb515564392094c0c100ca13cc35686d30caa53c43378516814b02ec5f28965012a019427986ad13da2f4c15280a503fa1d3c08e813102dd04763568035061a2d32029c065067a014a08dcb7b0a0e0d92029c0bb00a62f9427986ad01cb1984518865105e627b492b4053a902030403280bb09e60cfc0f3805302520e14328811d29f2046c930899501c904a600e811d81761944a7c8c410319014ea4080dd03ce019419f89f91fae04a4029814f0295014e00d801f0176016402987b7185602ec32895170239053e094801b2902079c032833f0ca2545c61589ef172e02944d4414b96c62b9a094c6ad09e627e4a408065018202ec09481418b0a48d2094c0dd03ce0cfc93080e520ea277404390130b1d046697682ac822f02ec32886ad0db1030606084f308c6149a061c28928be177c13740c18c4e439406180c110bd039619f81e7017e039406e90748187030403281171c92019406086311d4a1b4c6f090e501862ed43ae91b5022e4e340d28485176a0204022411785e6030e05d8ea50da63784872806501820ab44b283210186045c02d833d0185045e724833e8183378405d84f30d5a030475290e5271a1b4c09893f3022e1fbc08c884f0bba136436980c90176048a08cc6d3017610fc06f8421055a052c52a411785e613cc4498de119f2030475286d300ca02ec218893708864e349f980bf0c56011619d8b3f0e3a29840228b588183378408b80c109e6224c05d86ad203619444a841178816105c05d81171136267a08bc0c10816105c27988931bc202ec35686d30a2a0aac4a881410e36085c36990af04de035440240c1882e13cc44986ad0f2102f632882f315d5019603280bd00ba016487240bd89e61ab40a9879100cb24dc03284630231019603280bd018202ec27986ad21ca145c09986d30556254408b901b12bd046603280bd298e24dc2698153018202ec2799349299a30041ee837712be00d4a2d86d3068a015c028832f055a2d2c0b7406589e6378432b8feb1eb6107403240bd825202f427981190a2e53c40a84119825202f46f080bb09e61ab4369851502fe048a05ecde102a6030405d84f30d5a437c08c90e51ee21b4c20c80bd055622e40a741418176437c87286d308320aac01a4129825203047b8815309e61ab449b814123f2178a0a0c0c11ee204a42f0873e82530304356811680cb02ec15580c109e6149c29283dd28b613cc35680650251048e0a0812282a7189c060839b1ee105460328134829f178c3b58141803e200a060c0c1028243ec0034149860a0c0c05d8191059e0bd43a7414181820c1c1828303017613cc3568feb21ca145c06486d3024503060608305060e050404a803504da10842078303017631c405741418176030418283030cca1eda060c305060602ec02e80c0823b27bc156411988164392077c45b08be06ca071ca4f039e29b2070cad11dfd019605e806481bb275c4de409f8a76027a032c065006203743a394cd060e1ab4a5984ff0b0a47e410a40dd8d56019400e839b01b902f623194b280cb00bc014803112be52cc23184ff060e25cc5f689b0800f001c528800d012e186403280bb0f7e0d242c34065812e02f400685fb0086193435580e10cf218942f88ba104da03bc03285d9159e514c56880e280cb256c355800d0be22e8404b8ad7017a17ec136842504d2018403240e383be28ca070c097017a0034a8b895b0d561f7433a85f10dbe2e841ce826d00cb) (q (ReplayFast.packedGroup 6 0x33636190f0809f545c35480bb14a6013a02cc11b0046001c05f8625124e193402c811d0826033208ec4f30c32189ca08405989e61aac0fe8fa300b2088c872411b8236105c30c8378823718d4011811b0cd2023c8b48007002e189c37390e509e6008c00386690c321934355862500b217f447380430bb6213c5848449117e14da02cc05927a5046e08d838d0dbd046e75080170c9a545c62487dd0cf1045e1ca943681cb156c072410f9bc20e8a077c5391635039e05b80e70006001c35e86b90d5e14e40ce862117f9039e00386bd09e6019407380030a7206746f0808081cf1ab40fe942f2466146a047c36b24e61a4c1c6861510de16b40c487c7011d00460088292807300444344009801200e206ac3f710750236046861f1246035416c808d008e2ca453e8649230e205c3b18a29049e2b241298073283a00ea06ac05b011a011c2f2861f15de29f410e892304f628a440b82df0ec6035412940e18d5206e206ac013217d031e16688d2811b016c06380e70d52023405d81ac811b0054063808d01c203544448b190006011c1fd852d210e073c57740e7818e023407080d503822224073804701de043c08b834313fd045e328810f16721102087c201058903be063808d01c203540e0888901a6187c023844b0bca126c05d8b8312e63364a9c88e081c3179404a809b1322226c4cc86d70ae608f442b40d5818e011c22585e52a2e013e04680e1009e194406a81e4809f27bc32880eb021e19e405482030402013c30640e193de19445e589e504022e0c156842126d61102046d47d07e6167404683b5111251fc07540c7816e031a014d51729fe30ac01493f8818f005406340c9816e031e05d85872a25011e02380c7033a18ac59640c78c4e050c5e84047808e2bfa004c0090031011e023862701c22c9c188839315ae232c064836f05e60064063865112510386011819d00d34c642cc8068808f03840238aff01de189c59340ef95ba1b14586864701de07ac54b40ef961a191c9db88db0c42183a023c0e101de06743278aef164e0a5c3108b290d5e49dc42588550f4205e432088db0aca061432c8c85008d038607080ef8c4e2bfa070c0ef033a038405f40ef81de02fc593943f0193032453e40ef8c4e008c54a8b8f179218645e686af216a0b7c51140e5843a0202070c36d27960c0c1ce862104ad0376101808081473044534822f16cd024e01192aa812331ec610815918c5023e0c58189003a046a046c651015224f2045c3410272079c06e80e08023045c09580a312ee004442587c5011604744c54011802203ba045c1170256028c4bb864701ca022c1d480bf011e024c0468091101e1e143e2812307e2179c24e85cf0d1a15ac1a7899710c22532091c783024645ec07741238256028c4bb808f012613ac27a89970ad6153a077c1170256028c4bb80e501160ea405f80c9133a236411d8122814704ac08b80e5014603ba095c11702f24494413884d1022220c1f88feb0022024c0488b7908f9048e032898a822f2444072808b075202fc089c023000d0046072808b075202fc35c86af122e1c0c79f82d51db250fc2f4858d0316004494181128117048c072812b011623bc07288cb022d048e045812301c904ae188808b12761ac435c80e48247186408bd277122d022e477808b022d0476049808d0c8e444208bc84b104a244489281788117045c0458a7501c9022e1c489390606022c39c800980462ae41c4864d12720bcc13194b113ea06ec901862713ca1da430c85fb0011045e474884b022e008c425878501e61cf4047808d012215cc0cf834f069a073417d8373280200ea08bc785011e02444718ab711d103be7ee91472249039608b80e5119e2494312889f011a047448b86f11221039600a80ef025603940478093011a2404477800311f613b40e7873081df04ac077856d120103bea40808f012603bc39d922f02463ee447d412382562402077c12b022e2404047808d0246067c07781cb1119048e0478093011a067c0e48123028a1532091c925283a23ec3fa878b10562494354809111c646dc474836d238e23d45e2812282572494072870311de03c47e581cf0e861e7c819902e82534f3c2a99022824703944778fcb1222008c001411d8c3e249208bc0e511dd044e1d2808b01d60c3c0478091116240244f28103020e0c8c52440ef8aee023c04681a1025600ea072c05b1249032632480e5041a032420683f1041603240408feb0f024ec436186c51452156c50f40e58c9208e4064c573000502962db8a61008a2fd45ce8aa70d4a4d4a029c38f04c101165ce81cf17dd00a637d8448802b019405d84f30d5a00a402d81170da6005451881ab0c4a0a1415240158052531c2d686f323c602ec02d94810182019427986ad10de01149f486df02ee1964076805321ca00541b2852704aa470c018816702d218940a182f529ca1a6428680c9014a091c12587ff1b6211646d540a5856609c417287770ea20292064c0ef08b611640d940a584e2074c0eb86bb14720ffc7b94053808a1b7c27981d50a4d0116014862500a601148724053a98e1b6c37980bb01822f9443781170da616ac2798c01068e310a022c06509e600a437980bb17ca149c018813309b201143128f46808b13cc28b86d301760aac4a8884f14f60fa4522403180b6) (ReplayFast.packedGroup 6 0x94052930508961aa4015804900f21bfc94d8039014601b468180bd19ce324c0b0894905d20c3c9d28d0a80db0294225804900f21c1c3bc86ff250e4a6c6488cd319ca05649e2810118a623441748cab061e33c468983a9232900e6052844b004a4c14015804900f21bfc94386a119f6307468d8ce3199e346464784b9056631344688159007201b403a40bd814a112c0129305009201e438487d50dfe4a1c35586a90146340c6738cd519260acc62688d10202056403a8271207654aa052c0c1014a028405e845708be3482060c0a5014202f401286cd0cf20754a9340bd814a028401286cd0cf230ec2298459186e075461a40a5987a01f401286ab0d5a030426980d91a02347421193a107ba4ddc2448c5d0e8e4dac64a8c7b017a029466b40d9aab20282060cd230142115469440bd8c22012203ac0f900e9029613f83528147009467f8c2f004e33f2042c025147901f634a85248093012403e8c290496331203ec24d165501260128c2f1992092466e403d804a332407c807702b2320a015c02b186a0124614402b807e00f46674025805601f4012869706560eec197402b80561a5414e407d814a009604287370d2e009416482c7065d0096355802528d2087491694731a3e223c03e8c2900d6309a03ec025245a1aac10e86a90d5a01f40298cb480fb1a54015871b01421aac10e88ad245a223c355806a805700ac35586a90d2a4a34316402faa5631a2015c02b005e028c35480250d560874625954d068254ac03e80bd021a32dc0b08d0c817b1a5c6a48327017d028e01286ab0d2e1aa417b821d002e1584a9580991fa22374663402f814600bc052c72105ee1582051c02f010b009435586a90d5a087419d8ccb00a7001ca95402f8056009436786ab0d2e1a54195832f043a0cc474182c925ca51a444785271f9a50b43568b790d561aa4040952b18362174052402b804a00bc163869510ea042c00f802b010a484412182f9249231fc029402f94ca0b1c01286ab0d5a1a54121823f061e007c017803301464004292852728b6112c05e813b02ba30fc03e8cb51906057c63440bd8d5a0b1c05190012919028e34b86ad080e04ec0ba8e83065102860a180a1022a17940ce40a197aa2c2405086a317f6028c073884b023e20ba051cb0917f62b0c358811f11b50286050800d1605028658486a317f60c44073884d17aa274c42140078142001c03f80e7017a212a003c0070097044c03f40078142001c001852f0095001e00b807f01ce21543d08851103e001c0508b1b15da3014601923b0baa1abc1b986df0cb218143018227085e0e0c293400781460284003807e81470284310819d01460304025c01700fe03cc0258af2818301fc073884b014202f65bc80fa8173545c09540a38a6603ba050c07f01420b54a3e8ad70c9e160c381926f13ca24f2050c0a10e060a3c051802306222b345938a8116221ac4361814681471c0c14780a101ce212ca1f932b0d4615e2050c07f002e008c050889b2a5e07ba050c65100fe51f416a89ef0cf23cfc36d80a080ff005c05f4069871a40bc03481db071a36941b592730dbe21bc0584069a83601a400a808e80d3016c1c69509011e40bc3308587022203d420a4017802e0024034401780d2044c034862700d2028c03f8017017a18d43559517026e1b9c1478297018218640918b5d0cb21adc428881f017203749d840b9851e4ec406c817901721c5453840dd94160366322817881830a5c35a8bff14022a7432288e4817b2f6c2c185991e7e0ee42e440a380d2008c034863500fe028c30c8113052e4edc99589e08147046c034407f80d20e3436f92730d560dac40e406980d2037431a81410896011c36186a300fe039c00c884b0006159c051407f80fe18d403480df0282112c023831116da02f418886b50212076435b884b0fb2051203fc14100fe02f6060810f028101fe03480dd0c6a050422580470d861a8c5bc807f01ce006442580a38dc620ba03fc0a3010218d4034811701be050412180dd0622036422580470d86158417b8c3300fe02a405e87ff0dc624fa05ecb79000614bc55689e0814718d4034811701be090c06e80d906224a0410e8e71134215848d781db2086161c05e94970db6053c2cb8cc3014631aa0a7d011000501a60348140828b3c0458e40df8c42050206ec08f24e616ac1c68da50b5a0bac1b583cd0c6a21bc5e081050dbe037406f86610d6a03d607a91208283290c0a0866720860e8a0a0c1411486492c1c680d90cce156409141419196290a09bc90d090d048e36f8351072d003e817947106b64a52006c00f0046048c2fd800c82471894004800f0c3234d404bc33b000202fc091404385ea34aa007c0970086189c30c86550d5602eca8b8029001e0aac099c0a903c9003e32a80bb0556545c00781370cea312204bc0430046025a098c5a90dc104ae36f81650cf1010e089862500120cec32a86190c4e322c09580432a76263400740438c4e008c02186250c32000403d8a3300022cfc1178b4f16b213740e3412b8c321774120862500120cec021800102472cfc08eca33045e2b4a057cbd31e06007c0578118801318d44538561002a008c355949705e60dbc32a8587235e02a408c8625272a002205cc1791506191405c802302f21b0446d800716b902e601185730171)))) (q (q (ReplayFast.packedGroup 6 0x4c1e8949905e6004c1e880db06e6002400386590c42046c2e98331204a030405f83eb00c1004e32882f30026076c057401381b606f432882f3114e004c5bb406384aa018a009c2d706de035c0f08105002601a44f681190185036ea5880db024e076c03480190679049ea5882f30ca202be1b78069015d048e0068179000e1614752855b01ca08f2003c00716750476003811c8117001c0454093800e024a071c00701c501160038044823f001c0a5407b800e01ea08dc007167d045e003952a822b001c52c4111800e2cd2087c00724bd0436003895c8217001c52d4109800e4aaa080c007144103f60038a0681f7001c4fd40f9800e4e3a07ac0070b6503ce00388d681df001c2db40e7800e302a072c007277d037e003938681bb001c4bf40d9800e249a06ac007134503360038b168197001c5ce40c9800e2be2060c00715cd02fe0038ad28147001c5914081800e291a03fc007150d01860038a328097001c5274017800e28ea005c39d0dc20314925830306da3ccc00680470f1e04a40308188800f012c03f8007002e002c051858105aa02fc0408381043902fea3e87030c9e01441da820102660dc2051c003000e005405140a5900204c407540a380fe039c42680070d46028c01380cd00b2001c00b8aa30b0a0292051c007002e15f44bc808100b2039405140bd8b0e00da01ec565007902ce32b82fe802706f45a58a5c802302dc078805b0a5a2bb43128b1d016e02fc5bc821d0896232432482df23de1d7c3cd8011190a004a048d517089650748f1861f00523f348b08449005a01cc1f49439000a03ac01386c30166024455488a3167201c2048c61f016e2de410e8091017a02fc078852d163a230c8fa40bf904214b4a9640bd825a435c70282471a3e457a048c44b012208bc3eb885b07ee2c72059c61f14f208740599119214a54b41fd83f716222aa428640b394f208740598083213a116485140b3816e02cc078852d163d02ce22580b701e223242968a371639029e528844b002a02ec44d804f0191029600580a386e20142048c83b01aa2762046c08d0122028c13990d308ae435a051d13908ae2a4a048c08d08ba1144549827321b50236048808d04e637542278dce812336ac1398dcc810b049404280911b5609fc69f4091811a09fc6a3844f1a8102366d6844f1b650216042845d08a22a2486d4085a42e115c869827f1d6901f6059807d21aa113c86c407d88a61164869407982d222fa03bc0d108d60282007c6090ffe0d9c520852b089e06ba002c005001d01d6002859e805300140144073800a1bea036c0052449019e002823680c300144d64053800a258a028c0052469012600291f8808f00141aa403f800a074201ec005240900e60029246806f001436c402b800a1a7a013c02b00462c9c013808d1659009e01b80270102082c0d18b0d0c8e08e2013c037062200ac01380cb007500de0158023164d009e023803d004e049c450802a804f00ac2d78039165a08d429f803715de1adc42986f90396009c0b1403d8072001c5964039805600dc57781cb0896053451480730046187c593822b051e2c640ca83fb0a6a1cca015c02b0c4a0234593402b965a118401b93ad017e05e49f780e7109620bc0158641001a2c9a01bc05b002e2cb2017c00501f900ae0bc864514f9009e0398a28804b19247324011841a51aa005c005000e02fc1ce86e106061b7c92580c5001602040088a05273e00549108060802300142be83550721002e002839d0dc20314a9786df16ee19a492583030c9e156c3dc82012296029c7c0840f000a54bc1818a05273e01841038034800b00440158005004a1b44366802706ea002a013d50f0009002e002898d000a009c0178169007200dc005806700721aac354952a801700946348c6f04fe002a01bc6a9150d00be01c8027000a009435586d10d521ab436682e31d120ab45688037005d00e63568006806f001435681690271009e013802b800a119c9ac40279a1600ac68380271a1900ae68580a100561134682402b800a1b3c35586ad0d9a0144211842907be26342584027800a07542338d0508b20282002c00526b1004601286cd0cf1001605280250d561b4435486ad0d9a0014310867900224d448ce8c29054a014a008c005004a1a5c3688011004e0f341978c38804f009436686790db601f2008c0250d9a19e403e86db0d2e0cbc0028c3d004a1b443548c390792111c19e4005814a01f401286cd0cf2118c21f80051a3a34a401f802b010a009c0088d268057009468080a50c42112c35586cd043a1e1c1388c4d19d1001600280a5087e0094366867900fa004636d902f23e1001601286cd0cf202942318621260a112c35586d10d521ab401c800526a2467401b802b054a1f3c95b80072a5600f2002c597004a0294982844b0d561ab400887cf256e001403b8079029a02441028048800b001401540398d9e1ab476c8b78806f029401284630c421b3433c844b0d561b4435486ad26a2467415280072a5633549aa8cce80230094052930508961aac01c821d04e20014008806d014a112c0128cff1a0633f2008c0a50896009403a40058d9a1b3c2558597004a1aac3688037000a00fc3068cfb1a36338c68c8c8f18ea0c8425c82b302b2004465c407599f63134671406d989a33946818ce68073) (q (ReplayFast.packedGroup 6 0x4d40f38087025d002e08980150036002c52880a10c5a000c08980b70d22004200aca51016e03da009c79501990046a0e821d027e079c006cb5100be1faa005c01b22c2294400d91612a2e044c9f98487093e0084316941d010e01da001c00b0002000c01a862e8007002c0008047016e00542c3902f0016000402380b7002a161c2d3943900060db4006865100360e8400980eb13de18ac01b80a1000a108c068400b801a006c05b81790d82002c08d80070c8200642d3801101be008c9c6810b13bd0046006800701b215fc3288011025602a432c942d0e8a12c2011c3f113bd00660068019016e002c003817901ca45b410580290cea02cc05480228053002c32880d90171006605b865100ca02ec05e400b8c56002c00c800d0ca2006c05b80650176256ca89889b0292013c0708a510b0d008e05d889b032100462d38ad701490016224916107d20012007c189237e04840114009822e45b2001c00d06da226a000c001006200043158039003600a421c80430a4e012c00086250c56006c01480a1007210e402191e3009213f40c7800302d6263429e8a7280070004315801b0052028401c86250872010c053822509fa13ac025821d0b1200f453c91e30092000c01386c3016e01c400781c90852015c00880091d0e34e422f821d0d4e2de47438d3908ae00bc410852d155a48f2025c0010c56006c01480a10072189421c8043014e00f453c91e32a2e012405b816900ea012a007c4eb0a42003c092808d0011012e10e80a1194a2ce466c84490a4e003c04284eb0011012601c8001003618ac27980290872149c021c07328b500f60d5803980b60002011d2230055000e000862b0036000a00bc0390481000e651800314a1004600887fe8013284c50c8a150ade285a001c0731cd9000600d8a790036046c000800900450006001801b023605e42ea80d9023a02fc060807f021e0bf432280010676005c01e86590db64b34817811e807b1b743708659057d005e32786dd0dbe0d440e283bb172d000e066801b002e19346458003002e003431380a100b2089400d811b01460fdc08e810f21de17ec84c40038036046c00b800d00b2082c21282410c4e028411280b70006047408784dd21e500b600d809680470cec02140178036046c00385c70c8e008c08b8009007a005c05f80c101921b143be4017801202dc04080170096038c5524023800e191c00d811b0ba202dc00180c10ae2299a00dc6672496008c30c801b071a00b430f8007022e328c0bc80270ba63f744068823019a043c0b9402d8036187c004401b8cce006c30c802d0ca219e201ec0b701bd00b6016861f01b100be8558e8104ea42e2016c621005a187c10e801b022e42cc33390cd000e008c2ff80b7014200bc037898d1cf619e486381790da612fc08a86631fba1e5c40b876304a23dfc01e86eb041e03cc860403da09206a47c4402f8c3e045c011821d003602dc050861f218e056c08a861112d500b610e924b11a6187c310811706820cec050831f005a05ac3f58521009100b610e861f0676492c1ce801b044a082433386790da602dc08880fb004603bc08b862101420c8c1a085c706e600b403c80e901be00bc01e8423289900b6333801b0cf21b4c30f830f0c42008c03380a1084603cc7c590b7213a36ac423904a803718843338ca32a2e006c30c861f0b8e001c01180b701ce492c01386c301420b641b980c713de1f74077811723ea0fe402e401b8142008c05b801b005a026c94b80270c3e186406a817901ba001c21384dd1d3d008e925804d0592008c32780c711a602dc30f805505ea02ec3dc8b790c32001c44d80eb099e12b411e817880ab492c02680230cce01541db94691946080202ac61f016e193c3dc8b790c32014e00381170d01013632786670cf1008e32786670cf2025492588d30592041c5e04013802a0db4328801300aa0a9416c804d00460dcc0bc800d0212014a02ac04d00460dcc1058179001a0424360800900a901768e980ca80ab001c8288b79005e17b401e404d80aa00d61b6800d1136156c7388421015a013401a80ab00ba12b202ac179001a001c320836d0012156c01386c30046004c9b782d920a22de402a40138026008c0bc800d000e19042ad80e500c100f601e8b1a80270034084801305b205e4011837300a7002436085c701be014a030c009001a171c00982d902f21b0402ac37300a7474c06440458236010e08e8000802705e4360802306e6002400980a10086003400385c70212174c06f802f07f219ca021c023002602841b9855b004e039400481790d82003409180070b8e190442187db0006171c0039417007b3994576402f808a4e6406540138c424674006809900460db40048651008e0e8433c801316ee082c01b8179000e19042e386c106e60e7419d800112d601ec732804a804719441b68053004e1b0c01781010046001c62881790126174c0858672802705e400680070ba6190436089b3002a2de2004c0090026194417986790cce18b2009c01302f100de081821080270024003836f05e6194400986790cb200dc8d78063008500de1be82f30ca219e44538397296200dc16880b116f900de004800700260dbc1798651114e0e5ca5881c90ac61d0448e82a900aa108404e8b7b006e00f42bf811f033d004e82182f301b6) (ReplayFast.packedGroup 5 0x5c0cc818900222d449628169019d0046007800b001a39248f1862b000200241cf8003245a059c0084017a10205ac03b401586e60ebc3ce877f0d66126ca2d80e100660bec0aa804106360e9c7ed82332909004e00786dd0c5602840018625043a006c0058a79000200241cf83a1001a004c24d916109a6516c0be80e1006603b48f18e4902aa0d640a68015258a05ac0b48276802b143400a821f1b5e36046b482b91b6e1314a424015a1ce1db46d94013801e18ac05080030c4a087400d800b14f20034300833900fa02843f5878d02d200466a68678801f002400d800d00160b4c01640098dc2009c36180030016000400d80b7001e004c00886df2872253c36b801502360394004800701ea008c75240158dae19c4a8b8011001a002c001801b0c56202c724821d0142005400b807d085e483422480911f02008459c80b5096e07cc73f81971fd9005e0508fcd084607c44f487ea802b18ac05086d72a2e202c33880110b120034001801b016e20842e081cf002a3f3421181f1096217ac081878916a100560088003016e208400685c1039e1b5c40586a716f218ac050800b1c92009c3618015085e48340488f81154612dc91e824509ba297a00ac0d1258a05ac0b48a728027003c005801b00261a7400b91e30016006c022400982f202dc5bc80030011004e00580010dbe37dc32c9439000602dc1b4802b1ee20954815826909fe2de400f91e3027a05e4009828b000d004e00680b711ce189c0b8808a801f0034005801b0f1e070c00780170c4a00b2008c00d0016189419d400d8006002c04780008017006c089801100161afc316400b8016004c03680110006044c00d83710c5a0c0c00980110006044c00d80b701c20032009c179016e006c001811300221b7436f839d00163a841b880510142004c00c8aa30b120dcc00e86c10052170400a806b0cfa0ebc5408ae1098e1e6a014c6c1043a0284a0e81e70e6a32cc9cc8ba70d8200ec39a809e803b1b0405b80030226004436f839d00163a841b8805100322a8c1b986a5002a45b200ccb79117a4eda00ac8211cca1702009c11b000e03ec06f80128023000c089801b016e18ac08d8179000e045c00886df1d4245b41b980fd01f205ec08640118006044c3158117000e05e4005801b0cb201b451c825500220dc41ce902326fa0314817800e802318ac0bc80030226001c08b86591472002c036836b021d002e00181130aca002c315805280130024003400d814218b402d91e3066a079c00692c50112021c45f80d3003e00749a780ff030e033a006c21d0019002e005801b2a2e11240898021007e02dc316941d0d7e))) (q (ReplayFast.packedGroup 2 0x241b980270d860034001801b016e2cdc35280f11506009457a4011801e18ac00d800900221b6c00994b901c1004e00480110db614a2008c00f0dba162431580a10c4a002c000800907420dcc001800d003602dc0098821010617040358573075e1e7c40385bd0b7e14ec229845909be136c8f18e49002a) (q (ReplayFast.packedGroup 1 0x2400580010036169c0028a508007002c00080090ab6000c006801b016e189c31580ef043a046c06f8007022e0cec2e88ccd13650026008800f0c4a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40131 : (runProg 6 (evenMask 217) (s40131,get4 s40131 0) p40131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h75 h78 h84 h90 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R Z7327 u104 104),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z4866,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5772,Z1729,Z1729⟩,⟨Z2632,Z6857,Z2632,Z2632⟩⟩,⟨⟨(R Z188 u84 84),Z3990,Z7461,(R Z188 u84 84)⟩,⟨Z1089,(R (R Z5202 u26 26) u90 90),Z1089,Z1089⟩,⟨(R Z1920 u117 117),(R Z6174 u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),Z6952,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4283 u26 26) u90 90),(R Z7589 u28 28),(R u7 Z344 7)⟩,⟨(R u57 Z1251 57),(R (R Z5356 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2126 121),(R Z6518 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,Z7073,Z3352,Z3352⟩⟩,⟨⟨Z625,Z4558,(R (R Z7754 u28 28) u104 104),Z625⟩,⟨Z1565,Z5546,Z1565,Z1565⟩,⟨(R u126 Z2386 126),Z6765,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,(R Z7196 u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3792,Z7352,(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1758,Z5958,Z1758,Z1758⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6887,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7495,(R u14 Z267 14)⟩,⟨Z1121,Z5261,Z1121,Z1121⟩,⟨Z1957,(R Z6254 u28 28),Z1957,Z1957⟩,⟨Z2965,Z6983,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7619 u108 108),(R u65 Z430 65)⟩,⟨Z1369,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1369,Z1369⟩,⟨(R u107 Z2226 107),(R Z6634 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3412,Z7092,Z3412,Z3412⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4666,(R (R Z7808 u104 104) u108 108),(R (R u14 Z677 14) u30 30)⟩,⟨(R u127 Z1595 127),Z5615,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u107 Z2438 107),(R Z6788 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3619,(R Z7230 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,Z7387,(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z5107 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1796 107),Z6026,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 Z2777 62),(R Z6906 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4166 u84 84),(R Z7523 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R (R Z5314 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z6334 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7022 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z499,(R Z4356 u117 117),(R Z7673 u104 104),Z499⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),Z6724,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3455,(R Z7123 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4785 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1643,Z5666,Z1643,Z1643⟩,⟨(R Z2480 u64 64),Z6811,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3668,(R Z7272 u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,Z7427,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z5146 u84 84),Z1049,Z1049⟩,⟨(R Z1844 u52 52),Z6098,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6931,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4254 u26 26) u90 90),(R Z7553 u108 108),(R u71 Z328 71)⟩,⟨Z1199,(R (R Z5334 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2052,Z6414,Z2052,Z2052⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7054,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z564,Z4476,Z7712,Z564⟩,⟨(R Z1495 u125 125),Z5468,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2346 u125 125),(R Z6743 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,(R (R Z7163 u104 104) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z804,Z4807,Z804,Z804⟩,⟨(R u65 Z1694 65),(R Z5703 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6833,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,(R Z7302 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7333 u28 28),(R u1 Z7 1)⟩,⟨Z859,(R Z4899 u117 117),Z859,Z859⟩,⟨Z1739,Z5818,Z1739,Z1739⟩,⟨(R u116 Z2642 116),(R Z6864 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R Z192 u84 84),Z4006,Z7468,(R Z192 u84 84)⟩,⟨Z1103,Z5211,Z1103,Z1103⟩,⟨Z1924,(R Z6190 u75 75),Z1924,Z1924⟩,⟨(R u57 Z2943 57),Z6959,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4287 u26 26) u90 90),(R (R Z7593 u28 28) u108 108),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R (R Z5361 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z6546 u28 28),Z2151,Z2151⟩,⟨Z3359,(R Z7077 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z647 u78 78),Z4570,(R (R (R Z7759 u28 28) u104 104) u108 108),(R Z647 u78 78)⟩,⟨Z1580,(R Z5582 u117 117),Z1580,Z1580⟩,⟨Z2401,Z6770,Z2401,Z2401⟩,⟨Z3594,(R (R Z7205 u28 28) u75 75),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R (R Z7358 u28 28) u108 108),(R u65 Z28 65)⟩,⟨Z921,(R (R (R Z5080 u26 26) u84 84) u90 90),Z921,Z921⟩,⟨Z1762,Z5974,Z1762,Z1762⟩,⟨(R u116 Z2706 116),(R Z6891 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z289,(R Z4136 u84 84),Z7503,Z289⟩,⟨Z1126,Z5270,Z1126,Z1126⟩,⟨Z1969,Z6269,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6988 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u14 Z447 14),Z4316,(R Z7633 u28 28),(R u14 Z447 14)⟩,⟨(R (R Z1390 u75 75) u123 123),(R (R Z5392 u26 26) u90 90),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R Z6674 u104 104) u108 108),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3425,Z7100,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4696 u117 117),(R (R Z7823 u104 104) u108 108),(R u7 Z710 7)⟩,⟨Z1606,Z5636,Z1606,Z1606⟩,⟨(R u127 Z2443 127),(R Z6796 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3635,(R Z7241 u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z7401 u28 28),(R u1 Z45 1)⟩,⟨Z973,(R Z5120 u84 84),Z973,Z973⟩,⟨Z1814,(R Z6034 u75 75),Z1814,Z1814⟩,⟨(R u62 Z2790 62),(R Z6916 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4174 u84 84) u117 117),(R (R Z7527 u28 28) u108 108),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R (R Z5319 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z6358,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),(R Z7037 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4400,(R Z7691 u28 28),(R Z518 u43 43)⟩,⟨(R Z1469 u30 30),Z5447,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,Z6730,Z2316,Z2316⟩,⟨Z3471,(R (R Z7133 u28 28) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z758,(R (R Z4789 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1654 u128 128),Z5680,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6818,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3677,(R (R Z7279 u75 75) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,Z7437,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5172 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u116 Z1860 116),Z6114,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6935,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4259 u26 26) u90 90),(R Z7558 u104 104),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R (R Z5340 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2056 u56 56),(R Z6434 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3318,(R Z7058 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z586,Z4492,(R Z7719 u108 108),Z586⟩,⟨(R Z1499 u125 125),Z5489,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2354 62),(R Z6750 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3521,(R Z7176 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R Z808 u78 78),Z4836,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1701 65),Z5730,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u52 52),(R Z6841 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3732,Z7309,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7338 u104 104),(R u1 Z15 1)⟩,⟨(R Z885 u26 26),(R Z5062 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1744,Z5838,Z1744,Z1744⟩,⟨(R u116 Z2649 116),Z6871,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4022,(R Z7475 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨Z1930,(R Z6210 u75 75),Z1930,Z1930⟩,⟨(R u57 Z2948 57),(R Z6966 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,(R (R Z4291 u26 26) u90 90),Z7599,Z387⟩,⟨Z1353,(R (R Z5367 u26 26) u90 90),Z1353,Z1353⟩,⟨Z2162,(R Z6566 u28 28),Z2162,Z2162⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨(R u14 Z653 14),Z4624,(R Z7782 u104 104),(R u14 Z653 14)⟩,⟨Z1585,Z5591,Z1585,Z1585⟩,⟨(R u107 Z2428 107),(R Z6775 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3609,(R (R Z7211 u75 75) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z7370,(R u65 Z32 65)⟩,⟨Z932,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z932,Z932⟩,⟨Z1766,(R Z5990 u28 28),Z1766,Z1766⟩,⟨Z2726,Z6895,Z2726,Z2726⟩⟩,⟨⟨Z296,(R Z4146 u84 84),Z7511,Z296⟩,⟨(R u7 Z1132 7),Z5287,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u104 104),(R Z6278 u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3022 57),Z7003,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z470,Z4330,(R Z7639 u108 108),Z470⟩,⟨Z1426,(R (R Z5398 u26 26) u90 90),Z1426,Z1426⟩,⟨Z2255,Z6713,Z2255,Z2255⟩,⟨Z3437,Z7107,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R Z4754 u84 84),(R (R Z7843 u104 104) u108 108),(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5655,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2459,(R Z6801 u104 104),Z2459,Z2459⟩,⟨Z3645,(R (R Z7251 u28 28) u75 75),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R Z7407 u108 108),(R u65 Z65 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5127 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1822,Z6050,Z1822,Z1822⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6921,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4192 u26 26) u90 90),Z7533,(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6374,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),(R Z7041 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z548,Z4416,Z7697,Z548⟩,⟨Z1475,Z5454,Z1475,Z1475⟩,⟨Z2323,Z6734,Z2323,Z2323⟩,⟨Z3491,(R Z7147 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z777,(R (R Z4794 u26 26) u90 90),Z777,Z777⟩,⟨(R Z1658 u128 128),Z5685,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2509 57),Z6823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3692,Z7293,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z160,Z3915,(R Z7445 u28 28),Z160⟩,⟨Z1076,(R (R Z5193 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1879,(R Z6130 u28 28),Z1879,Z1879⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6939,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4264 u26 26) u90 90),Z7572,(R u7 Z336 7)⟩,⟨Z1222,(R (R Z5345 u26 26) u90 90),Z1222,Z1222⟩,⟨(R u57 Z2102 57),Z6470,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3323,Z7062,Z3323,Z3323⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4516,(R Z7735 u28 28),(R (R Z595 u75 75) u108 108)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5522,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 Z2362 62),(R Z6755 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3534,(R Z7181 u75 75),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),Z4847,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u116 Z2589 116),(R Z6845 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3738,Z7314,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,Z7346,(R u65 Z19 65)⟩,⟨Z909,(R (R Z5069 u84 84) u117 117),Z909,Z909⟩,⟨Z1753,(R Z5858 u117 117),Z1753,Z1753⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6880 u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4042,Z7489,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,Z5252,Z1115,Z1115⟩,⟨Z1940,Z6233,Z1940,Z1940⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4296 u26 26) u90 90),(R Z7608 u108 108),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R (R Z5374 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2185 u108 108),Z6606,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3385,Z7088,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z663 14),(R Z4636 u117 117),(R Z7798 u104 104),(R u14 Z663 14)⟩,⟨Z1590,Z5598,Z1590,Z1590⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6783 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3614,(R (R Z7222 u75 75) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7379 u108 108),(R u1 Z36 1)⟩,⟨Z943,(R Z5095 u84 84),Z943,Z943⟩,⟨(R Z1789 u43 43),Z6006,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2740,Z6900,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z303 7),(R Z4158 u84 84),Z7515,(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),(R Z5299 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z6318,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7012 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4344,Z7660,(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2259,Z6717,Z2259,Z2259⟩,⟨Z3449,(R Z7113 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),(R Z4766 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,(R Z5659 u117 117),Z1635,Z1635⟩,⟨Z2472,Z6806,Z2472,Z2472⟩,⟨Z3658,(R Z7262 u75 75),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7417,(R u65 Z69 65)⟩,⟨Z1032,(R Z5136 u84 84),Z1032,Z1032⟩,⟨Z1829,Z6078,Z1829,Z1829⟩,⟨Z2825,Z6925,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4239 u117 117),(R Z7547 u104 104),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5329 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2031,Z6390,Z2031,Z2031⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7047 u75 75),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z555,Z4441,Z7705,Z555⟩,⟨Z1484,Z5462,Z1484,Z1484⟩,⟨Z2339,Z6739,Z2339,Z2339⟩,⟨Z3503,(R Z7158 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z794,Z4802,Z794,Z794⟩,⟨(R u1 Z1672 1),Z5693,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6829 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z7298,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,(R (R Z3985 u26 26) u90 90),(R (R Z7449 u28 28) u108 108),Z164⟩,⟨Z1082,(R (R Z5197 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1898,(R Z6150 u104 104),Z1898,Z1898⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6947,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4274 u26 26) u90 90),Z7581,(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R (R Z5350 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z6498,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z7069,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z602 14),(R Z4540 u117 117),(R (R Z7743 u28 28) u104 104),(R u14 Z602 14)⟩,⟨Z1556,Z5527,Z1556,Z1556⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z6759 u75 75) u104 104),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3550,(R Z7185 u75 75),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),Z4860,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5761,Z1724,Z1724⟩,⟨(R u116 Z2599 116),Z6850,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3753,(R Z7322 u28 28),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z7328 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4881,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,Z5774,Z1734,Z1734⟩,⟨(R Z2634 u52 52),(R Z6858 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z189,Z3992,Z7462,Z189⟩,⟨(R Z1098 u30 30),(R (R Z5203 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1921 u117 117),(R Z6178 u75 75),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2940 57),Z6953,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4284 u26 26) u90 90),(R Z7590 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R (R Z5357 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z6534 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,Z7074,Z3353,Z3353⟩⟩,⟨⟨Z641,Z4560,(R (R Z7755 u28 28) u108 108),Z641⟩,⟨Z1574,Z5559,Z1574,Z1574⟩,⟨(R u126 Z2388 126),Z6766,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3589,(R (R Z7198 u75 75) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R Z7355 u28 28),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1759,(R Z5962 u75 75),Z1759,Z1759⟩,⟨(R u116 Z2700 116),Z6888,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z270,(R Z4130 u84 84),(R Z7496 u104 104),Z270⟩,⟨Z1123,Z5262,Z1123,Z1123⟩,⟨Z1959,Z6258,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6985,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4306 u26 26) u90 90),Z7620,(R u65 Z431 65)⟩,⟨Z1372,(R (R Z5380 u26 26) u90 90),Z1372,Z1372⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6638 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3413,Z7096,Z3413,Z3413⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4668,(R Z7818 u104 104),(R (R u14 Z678 14) u30 30)⟩,⟨(R u127 Z1597 127),Z5625,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6789 u108 108),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3620,(R Z7232 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R (R Z7388 u104 104) u108 108),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R Z5108 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1799 107),Z6029,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 Z2780 62),(R Z6909 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4168 u84 84),(R Z7524 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R Z5315 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z6338,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7023 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z514,Z4380,(R Z7674 u108 108),Z514⟩,⟨Z1447,Z5433,Z1447,Z1447⟩,⟨(R Z2267 u43 43),Z6725,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3456,(R Z7124 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4786 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1644,Z5667,Z1644,Z1644⟩,⟨Z2484,Z6812,Z2484,Z2484⟩,⟨Z3670,(R (R Z7273 u75 75) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,Z7428,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R Z5150 u84 84),Z1051,Z1051⟩,⟨(R u116 Z1847 116),(R Z6102 u75 75),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6932,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4255 u26 26) u90 90),Z7554,(R u71 Z329 71)⟩,⟨Z1203,(R (R Z5335 u26 26) u90 90),Z1203,Z1203⟩,⟨(R Z2053 u56 56),Z6418,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7055,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z572 u28 28),Z4484,(R Z7713 u104 104),(R Z572 u28 28)⟩,⟨(R Z1496 u125 125),Z5471,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2347 u125 125),(R Z6744 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3515,(R Z7166 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R Z805 u78 78),Z4808,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1695 65),Z5711,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z6834 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3725,(R Z7303 u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,Z7334,(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z5057 u26 26) u84 84) u90 90),Z864,Z864⟩,⟨Z1740,Z5821,Z1740,Z1740⟩,⟨(R u116 Z2643 116),(R Z6865 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z194,Z4010,(R Z7469 u104 104),Z194⟩,⟨Z1104,Z5225,Z1104,Z1104⟩,⟨Z1925,(R (R Z6194 u28 28) u75 75),Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4288 u26 26) u90 90),(R Z7594 u28 28),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R (R Z5363 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2157,(R (R Z6550 u28 28) u104 104),Z2157,Z2157⟩,⟨Z3372,(R Z7078 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z649 u78 78),(R Z4575 u117 117),Z7776,(R Z649 u78 78)⟩,⟨Z1581,Z5587,Z1581,Z1581⟩,⟨(R Z2423 u43 43),Z6772,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3596,(R Z7207 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,Z7364,(R u65 Z29 65)⟩,⟨Z922,(R (R (R Z5081 u26 26) u84 84) u90 90),Z922,Z922⟩,⟨Z1763,Z5978,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6892,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z292,(R Z4138 u84 84),Z7505,Z292⟩,⟨Z1127,Z5271,Z1127,Z1127⟩,⟨(R Z1971 u104 104),Z6270,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),Z4322,Z7635,(R u14 Z453 14)⟩,⟨(R (R Z1391 u75 75) u123 123),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z6678 u104 104),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3427,Z7101,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),Z4702,(R Z7827 u108 108),(R u7 Z713 7)⟩,⟨Z1614,Z5641,Z1614,Z1614⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6798,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3641,(R Z7242 u75 75),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,Z7403,(R u65 Z62 65)⟩,⟨Z976,(R Z5121 u84 84),Z976,Z976⟩,⟨Z1818,Z6038,Z1818,Z1818⟩,⟨(R u62 Z2792 62),Z6918,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4176 u84 84) u117 117),(R Z7528 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R (R Z5320 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z6362 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7038 u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4404,(R (R Z7692 u28 28) u104 104),(R Z519 u43 43)⟩,⟨(R Z1470 u30 30),Z5448,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,(R Z6731 u75 75),Z2318,Z2318⟩,⟨Z3472,Z7139,Z3472,Z3472⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4791 u26 26) u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1655 u128 128),Z5681,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6819 u28 28),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3689,(R Z7280 u75 75),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,Z7438,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z5174 u84 84) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6118,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6936 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4260 u26 26) u90 90),Z7567,(R u71 Z333 71)⟩,⟨Z1210,(R (R Z5341 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩,⟨⟨Z589,Z4494,Z7720,Z589⟩,⟨(R u126 Z1530 126),Z5492,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2356 62),(R Z6751 u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3522,(R Z7177 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z809,Z4839,Z809,Z809⟩,⟨(R u65 Z1703 65),Z5732,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u52 52),(R Z6842 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3733,(R Z7310 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R Z7339 u108 108),(R u1 Z16 1)⟩,⟨Z887,(R Z5063 u84 84),Z887,Z887⟩,⟨Z1746,Z5841,Z1746,Z1746⟩,⟨Z2655,Z6873,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4026,Z7476,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,Z5248,Z1110,Z1110⟩,⟨Z1931,(R (R Z6214 u75 75) u104 104),Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6971,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4292 u26 26) u90 90),(R Z7601 u108 108),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5368 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2171,Z6578,Z2171,Z2171⟩,⟨Z3380,(R Z7085 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u14 Z654 14),Z4630,(R Z7783 u108 108),(R u14 Z654 14)⟩,⟨(R u127 Z1586 127),Z5592,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2429,Z6778,Z2429,Z2429⟩,⟨Z3610,(R (R Z7217 u28 28) u75 75),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7371,(R u65 Z33 65)⟩,⟨Z935,(R (R (R Z5086 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨Z1768,Z5994,Z1768,Z1768⟩,⟨Z2729,(R Z6896 u104 104),Z2729,Z2729⟩⟩,⟨⟨(R Z297 u78 78),(R Z4148 u84 84),(R Z7512 u28 28),(R Z297 u78 78)⟩,⟨(R u7 Z1135 7),Z5293,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1975,Z6293,Z1975,Z1975⟩,⟨(R u57 Z3033 57),(R Z7004 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z481,Z4332,(R Z7646 u28 28),Z481⟩,⟨Z1427,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1427,Z1427⟩,⟨Z2256,(R Z6714 u75 75),Z2256,Z2256⟩,⟨Z3439,(R Z7108 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),(R Z4755 u84 84),(R (R Z7845 u104 104) u108 108),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5656,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6802 u108 108),Z2461,Z2461⟩,⟨Z3647,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7411,(R u65 Z66 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5128 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1823,(R Z6062 u28 28),Z1823,Z1823⟩,⟨(R u126 Z2815 126),(R Z6922 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4200,Z7539,(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5325 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6378,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),(R Z7042 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z550,Z4421,Z7698,Z550⟩,⟨Z1476,Z5456,Z1476,Z1476⟩,⟨Z2325,Z6735,Z2325,Z2325⟩,⟨Z3498,(R Z7148 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z783,(R (R (R Z4795 u26 26) u90 90) u117 117),Z783,Z783⟩,⟨Z1659,Z5688,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z6824 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3694,Z7294,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z161,Z3918,(R Z7446 u28 28),Z161⟩,⟨Z1077,(R (R Z5194 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1893,Z6134,Z1893,Z1893⟩,⟨(R u120 Z2908 120),Z6940,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4266 u26 26) u90 90),(R Z7573 u104 104),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),(R (R Z5346 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6474 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3326,(R Z7063 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4524,(R (R Z7737 u28 28) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1553,Z5524,Z1553,Z1553⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6756 u75 75),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3545,(R Z7182 u75 75),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),Z4851,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1713,(R Z5739 u117 117),Z1713,Z1713⟩,⟨(R u116 Z2590 116),(R Z6847 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3739,(R Z7316 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7347,(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5071 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1755,Z5899,Z1755,Z1755⟩,⟨(R u116 Z2694 116),(R Z6884 u75 75),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4125 u26 26) u84 84) u90 90),(R Z7491 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,(R Z5254 u117 117),Z1116,Z1116⟩,⟨Z1943,Z6234,Z1943,Z1943⟩,⟨(R u121 Z2962 121),(R Z6977 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z7613 u104 104),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z5375 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2186 u108 108),(R Z6610 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3386,Z7089,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z665 14),Z4654,(R Z7799 u108 108),(R u14 Z665 14)⟩,⟨Z1591,Z5601,Z1591,Z1591⟩,⟨(R u107 Z2434 107),Z6785,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3615,(R (R Z7223 u75 75) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R Z7383 u104 104),(R u1 Z37 1)⟩,⟨Z958,(R Z5100 u84 84),Z958,Z958⟩,⟨(R Z1790 u43 43),(R Z6010 u104 104),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2741,(R Z6901 u75 75),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z304 7),(R Z4160 u84 84),Z7516,(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5301,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z6322,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7016,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4347,(R Z7663 u108 108),(R Z490 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5406 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2260,Z6719,Z2260,Z2260⟩,⟨Z3451,(R Z7114 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4768 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,Z5661,Z1637,Z1637⟩,⟨(R Z2475 u64 64),Z6807,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3661,(R Z7266 u75 75),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7418 u104 104),(R u65 Z70 65)⟩,⟨Z1044,(R Z5138 u84 84),Z1044,Z1044⟩,⟨Z1831,(R Z6082 u104 104),Z1831,Z1831⟩,⟨Z2837,Z6926,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),(R Z4240 u117 117),(R Z7548 u108 108),(R u71 Z325 71)⟩,⟨Z1183,(R (R Z5330 u26 26) u90 90),Z1183,Z1183⟩,⟨Z2035,Z6398,Z2035,Z2035⟩,⟨(R u127 Z3257 127),(R (R Z7048 u75 75) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z557,Z4469,Z7706,Z557⟩,⟨Z1485,Z5465,Z1485,Z1485⟩,⟨(R Z2342 u125 125),Z6740,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,(R Z7159 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z801,Z4803,Z801,Z801⟩,⟨(R u1 Z1675 1),(R Z5694 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),Z6830,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z7299,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z165,(R (R Z3986 u26 26) u90 90),Z7454,Z165⟩,⟨Z1083,(R (R Z5198 u26 26) u90 90),Z1083,Z1083⟩,⟨Z1899,(R Z6154 u108 108),Z1899,Z1899⟩,⟨(R u57 Z2936 57),(R Z6949 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4275 u26 26) u90 90),Z7582,(R u7 Z341 7)⟩,⟨Z1235,(R (R Z5352 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6502,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3339,Z7070,Z3339,Z3339⟩⟩,⟨⟨(R u14 Z609 14),Z4545,(R Z7748 u28 28),(R u14 Z609 14)⟩,⟨Z1558,(R Z5528 u117 117),Z1558,Z1558⟩,⟨(R u126 Z2377 126),(R (R Z6760 u75 75) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,(R (R Z7192 u28 28) u75 75),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),Z4861,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z5763,Z1726,Z1726⟩,⟨(R u116 Z2602 116),(R Z6851 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3754,Z7324,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7331,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4883,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5775 u117 117),Z1735,Z1735⟩,⟨(R Z2635 u52 52),(R Z6859 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z190 u84 84),Z3997,(R Z7463 u104 104),(R Z190 u84 84)⟩,⟨(R Z1100 u30 30),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1922 u117 117),(R Z6182 u75 75),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2941 57),(R Z6954 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4285 u26 26) u90 90),(R Z7591 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R (R Z5358 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z6538 u28 28),Z2136,Z2136⟩,⟨Z3355,Z7075,Z3355,Z3355⟩⟩,⟨⟨Z644,Z4562,(R Z7756 u28 28),Z644⟩,⟨(R Z1577 u63 63),Z5561,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2391 126),Z6767,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,(R Z7203 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R Z7356 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5077 u26 26) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1760,Z5966,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6889,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z285,(R Z4131 u84 84),(R Z7497 u108 108),Z285⟩,⟨Z1124,(R Z5264 u117 117),Z1124,Z1124⟩,⟨Z1960,Z6262,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6986,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4307 u26 26) u90 90),Z7622,(R Z436 u75 75)⟩,⟨Z1378,(R (R Z5390 u26 26) u90 90),Z1378,Z1378⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z6654 u104 104),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3422,(R Z7097 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z705,Z4676,(R Z7819 u108 108),Z705⟩,⟨(R u127 Z1598 127),Z5627,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u107 Z2440 107),Z6794,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3632,(R (R Z7233 u75 75) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R Z7391 u104 104),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5111 u84 84) u117 117),Z969,Z969⟩,⟨(R u107 Z1805 107),Z6030,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2781 62),(R Z6911 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4170 u84 84),(R Z7525 u28 28),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z6350,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7026,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4382,Z7675,(R Z515 u43 43)⟩,⟨Z1461,Z5443,Z1461,Z1461⟩,⟨Z2295,(R Z6726 u104 104),Z2295,Z2295⟩,⟨Z3458,Z7127,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4787 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1646,(R Z5668 u117 117),Z1646,Z1646⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6813 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3672,(R (R Z7274 u75 75) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R Z7434 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z5151 u84 84),Z1054,Z1054⟩,⟨Z1848,Z6106,Z1848,Z1848⟩,⟨(R Z2851 u63 63),Z6933,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4256 u26 26) u90 90),Z7556,(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2054 u56 56),Z6426,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7056,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z583,Z4486,(R Z7714 u108 108),Z583⟩,⟨(R Z1497 u125 125),Z5483,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,(R Z6748 u75 75),Z2348,Z2348⟩,⟨Z3517,(R Z7167 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z806 u78 78),Z4826,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1698 65),Z5712,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6835 u108 108),Z2560,Z2560⟩,⟨Z3727,Z7307,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7336,(R u1 Z13 1)⟩,⟨Z877,(R Z5058 u84 84),Z877,Z877⟩,⟨Z1741,Z5823,Z1741,Z1741⟩,⟨(R u116 Z2645 116),(R Z6869 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4011,(R Z7470 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5228,Z1105,Z1105⟩,⟨Z1927,(R Z6198 u75 75),Z1927,Z1927⟩,⟨(R u57 Z2946 57),Z6964,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4289 u26 26) u90 90),(R Z7596 u28 28),(R u71 Z368 71)⟩,⟨(R Z1282 u90 90),(R (R Z5365 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2159,(R (R Z6554 u28 28) u108 108),Z2159,Z2159⟩,⟨Z3373,Z7082,Z3373,Z3373⟩⟩,⟨⟨(R Z650 u78 78),(R Z4576 u117 117),(R Z7777 u104 104),(R Z650 u78 78)⟩,⟨(R u127 Z1583 127),Z5588,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6773,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3606,(R Z7208 u75 75),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R Z7366 u108 108),(R u65 Z30 65)⟩,⟨Z924,(R (R (R Z5082 u26 26) u84 84) u90 90),Z924,Z924⟩,⟨Z1764,Z5982,Z1764,Z1764⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6893,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4142 u84 84),Z7506,(R Z294 u78 78)⟩,⟨Z1128,(R Z5273 u117 117),Z1128,Z1128⟩,⟨(R Z1972 u104 104),Z6271,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u14 Z458 14),Z4324,Z7636,(R u14 Z458 14)⟩,⟨(R (R Z1392 u75 75) u123 123),(R (R Z5395 u26 26) u90 90),(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨Z2253,(R Z6686 u104 104),Z2253,Z2253⟩,⟨Z3428,(R Z7102 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R Z4716 u117 117),(R (R Z7833 u104 104) u108 108),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5648 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6799,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3642,(R (R Z7243 u75 75) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7404,(R u65 Z63 65)⟩,⟨Z982,(R (R Z5123 u84 84) u117 117),Z982,Z982⟩,⟨Z1819,Z6042,Z1819,Z1819⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6919,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4182 u84 84),(R Z7530 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5321 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z6363 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),(R Z7039 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z546,(R Z4407 u117 117),(R Z7694 u28 28),Z546⟩,⟨(R Z1471 u30 30),Z5449,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,Z6732,Z2319,Z2319⟩,⟨Z3475,(R Z7141 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4792 u26 26) u90 90),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R Z1656 u128 128),Z5682,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6821,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3690,(R Z7282 u75 75),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),(R Z7439 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5176 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1871,Z6122,Z1871,Z1871⟩,⟨(R u127 Z2868 127),Z6937,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z334,(R (R Z4262 u26 26) u90 90),(R Z7568 u28 28),Z334⟩,⟨(R u120 Z1212 120),(R (R Z5342 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R Z6454 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7060,Z3321,Z3321⟩⟩,⟨⟨(R Z593 u75 75),(R Z4500 u117 117),Z7722,(R Z593 u75 75)⟩,⟨(R u126 Z1535 126),Z5494,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6753 u75 75),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3524,(R (R Z7178 u28 28) u75 75),Z3524,Z3524⟩⟩,⟨⟨(R Z810 u78 78),Z4842,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1704 65),(R Z5734 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,(R (R Z6843 u28 28) u104 104),Z2585,Z2585⟩,⟨Z3735,Z7312,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,Z7342,(R u1 Z17 1)⟩,⟨(R Z889 u26 26),(R Z5066 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1749,Z5845,Z1749,Z1749⟩,⟨Z2658,(R (R Z6874 u104 104) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4030,Z7478,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,Z5250,Z1113,Z1113⟩,⟨Z1934,(R (R Z6218 u75 75) u108 108),Z1934,Z1934⟩,⟨(R u121 Z2952 121),(R Z6972 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4294 u26 26) u90 90),Z7605,(R u1 Z392 1)⟩,⟨Z1360,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1360,Z1360⟩,⟨Z2180,(R Z6586 u108 108),Z2180,Z2180⟩,⟨Z3382,Z7086,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z656 14),Z4632,Z7784,(R u14 Z656 14)⟩,⟨(R u127 Z1588 127),Z5593,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2430 127),Z6780,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3611,(R Z7219 u75 75),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,Z7377,(R u65 Z34 65)⟩,⟨Z938,(R Z5088 u84 84),Z938,Z938⟩,⟨(R Z1787 u43 43),Z5998,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2731,(R Z6897 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),(R Z4150 u84 84),Z7513,(R Z298 u78 78)⟩,⟨(R u7 Z1137 7),(R Z5294 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u104 104),Z6294,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3071,Z7009,Z3071,Z3071⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4340,(R (R Z7648 u28 28) u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨Z1430,(R (R Z5401 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2257,Z6715,Z2257,Z2257⟩,⟨Z3443,Z7109,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4761 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,Z5657,Z1633,Z1633⟩,⟨Z2463,Z6803,Z2463,Z2463⟩,⟨Z3649,(R Z7259 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R Z7413 u28 28),(R u65 Z67 65)⟩,⟨Z1023,(R Z5131 u84 84),Z1023,Z1023⟩,⟨Z1825,Z6070,Z1825,Z1825⟩,⟨(R u126 Z2816 126),Z6923,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4208,(R Z7541 u104 104),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z5327 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z6382 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R (R Z7043 u28 28) u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z551,Z4422,Z7699,Z551⟩,⟨Z1479,Z5457,Z1479,Z1479⟩,⟨Z2334,Z6737,Z2334,Z2334⟩,⟨Z3500,(R Z7153 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z790,(R (R Z4797 u26 26) u90 90),Z790,Z790⟩,⟨(R u1 Z1663 1),(R Z5689 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z6825 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,Z7295,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z162,Z3955,(R Z7447 u28 28),Z162⟩,⟨Z1079,(R (R Z5195 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1894,Z6138,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6941 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4271 u26 26) u90 90),(R Z7578 u28 28),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),(R (R Z5347 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2115 121),(R Z6478 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,(R Z7064 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4528,(R Z7741 u28 28),(R (R Z597 u75 75) u108 108)⟩,⟨Z1554,Z5525,Z1554,Z1554⟩,⟨(R u62 Z2365 62),(R Z6757 u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3546,(R (R Z7183 u75 75) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z4853,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1714,Z5741,Z1714,Z1714⟩,⟨Z2596,Z6848,Z2596,Z2596⟩,⟨Z3741,Z7320,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R Z7348 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1756,Z5923,Z1756,Z1756⟩,⟨(R u116 Z2695 116),Z6885,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z247,(R (R (R Z4126 u26 26) u84 84) u90 90),Z7493,Z247⟩,⟨Z1118,Z5256,Z1118,Z1118⟩,⟨Z1949,Z6238,Z1949,Z1949⟩,⟨(R u121 Z2963 121),(R Z6978 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7614 u108 108),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R (R Z5376 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2187,(R Z6614 u108 108),Z2187,Z2187⟩,⟨Z3388,(R Z7090 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4659 u117 117),(R Z7803 u104 104),(R (R u14 Z675 14) u30 30)⟩,⟨(R u127 Z1592 127),Z5606,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2435 127),Z6786,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3616,(R Z7227 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z7384 u108 108),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R Z5102 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1791 u43 43),(R Z6014 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2744,(R Z6903 u75 75),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z305 7),(R Z4162 u84 84),(R Z7517 u104 104),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5308 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z6326,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7017 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4348,(R Z7668 u104 104),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5408 u26 26) u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2261,Z6720,Z2261,Z2261⟩,⟨Z3452,Z7117,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),Z4773,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z5664,Z1638,Z1638⟩,⟨(R Z2477 u64 64),(R Z6808 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3663,(R (R Z7267 u75 75) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R Z7419 u108 108),(R u65 Z71 65)⟩,⟨Z1046,(R Z5141 u84 84),Z1046,Z1046⟩,⟨Z1833,(R Z6086 u108 108),Z1833,Z1833⟩,⟨Z2838,(R Z6927 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),Z4248,Z7549,(R u71 Z326 71)⟩,⟨Z1187,(R (R Z5332 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2041,Z6406,Z2041,Z2041⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7049 u75 75) u108 108),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z559,Z4472,(R Z7707 u104 104),Z559⟩,⟨Z1487,Z5466,Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z6741,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3506,Z7160,Z3506,Z3506⟩⟩,⟨⟨Z802,Z4805,Z802,Z802⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6831,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z7300,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z166,(R (R Z3987 u26 26) u90 90),Z7455,Z166⟩,⟨Z1086,(R (R Z5200 u26 26) u90 90),Z1086,Z1086⟩,⟨Z1902,Z6166,Z1902,Z1902⟩,⟨(R u57 Z2937 57),Z6950,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4276 u26 26) u90 90),(R Z7584 u108 108),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z5353 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6510,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3341,Z7071,Z3341,Z3341⟩⟩,⟨⟨Z612,Z4546,(R (R Z7749 u28 28) u104 104),Z612⟩,⟨Z1559,Z5530,Z1559,Z1559⟩,⟨(R u126 Z2380 126),(R Z6763 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,(R Z7193 u75 75),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),Z4862,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1727,Z5768,Z1727,Z1727⟩,⟨Z2611,(R Z6852 u108 108),Z2611,Z2611⟩,⟨Z3756,Z7325,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z7332,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4887,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1738,Z5777,Z1738,Z1738⟩,⟨(R Z2637 u52 52),Z6863,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z191 u84 84),Z4002,(R Z7464 u108 108),(R Z191 u84 84)⟩,⟨(R Z1102 u30 30),(R (R Z5206 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1923 u117 117),(R Z6186 u75 75),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2942 57),(R Z6955 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4286 u26 26) u90 90),(R (R Z7592 u28 28) u104 104),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,(R Z6542 u28 28),Z2140,Z2140⟩,⟨Z3357,Z7076,Z3357,Z3357⟩⟩,⟨⟨(R Z646 u78 78),Z4564,(R Z7758 u28 28),(R Z646 u78 78)⟩,⟨(R Z1579 u63 63),(R Z5562 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2396 u78 78),Z6768,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3593,(R Z7204 u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R (R Z7357 u28 28) u104 104),(R u65 Z27 65)⟩,⟨Z917,(R (R (R Z5078 u26 26) u84 84) u90 90),Z917,Z917⟩,⟨Z1761,Z5970,Z1761,Z1761⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6890,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z286,(R Z4132 u84 84),Z7501,Z286⟩,⟨Z1125,Z5266,Z1125,Z1125⟩,⟨Z1968,Z6266,Z1968,Z1968⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6987 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4308 u26 26) u90 90),(R (R Z7623 u104 104) u108 108),Z440⟩,⟨(R Z1389 u123 123),(R (R Z5391 u26 26) u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z6658 u108 108),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3424,Z7099,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R Z4680 u117 117),Z7820,(R u7 Z707 7)⟩,⟨Z1600,Z5632,Z1600,Z1600⟩,⟨(R u127 Z2441 127),Z6795,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3633,(R Z7240 u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7399,(R u1 Z44 1)⟩,⟨Z971,(R Z5113 u84 84),Z971,Z971⟩,⟨(R u107 Z1808 107),Z6031,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2789 62),(R (R Z6912 u75 75) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4172 u84 84),(R (R Z7526 u28 28) u104 104),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z6354,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),(R (R Z7027 u104 104) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z517 u43 43),Z4392,Z7677,(R Z517 u43 43)⟩,⟨Z1464,Z5444,Z1464,Z1464⟩,⟨Z2310,(R Z6727 u108 108),Z2310,Z2310⟩,⟨Z3469,(R Z7131 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4788 u26 26) u90 90),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1649,Z5670,Z1649,Z1649⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6814 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3674,(R (R Z7278 u75 75) u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,Z7436,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z5170 u84 84),Z1070,Z1070⟩,⟨(R u116 Z1854 116),Z6110,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6934,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4258 u26 26) u90 90),(R (R Z7557 u104 104) u108 108),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),(R (R Z5338 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2055 u56 56),(R Z6430 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3317,Z7057,Z3317,Z3317⟩⟩,⟨⟨Z584,Z4488,(R Z7718 u104 104),Z584⟩,⟨(R Z1498 u125 125),Z5488,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2351 62),(R Z6749 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3519,(R Z7173 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R Z807 u78 78),Z4832,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1700 65),Z5715,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u52 52),(R Z6840 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3729,Z7308,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7337,(R u1 Z14 1)⟩,⟨Z880,(R Z5059 u84 84),Z880,Z880⟩,⟨Z1743,(R Z5828 u117 117),Z1743,Z1743⟩,⟨(R u116 Z2646 116),(R Z6870 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4012,(R Z7474 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z5236,Z1107,Z1107⟩,⟨Z1928,(R Z6202 u75 75),Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4290 u26 26) u90 90),Z7597,(R Z386 u104 104)⟩,⟨Z1341,(R (R Z5366 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2161,(R Z6558 u28 28),Z2161,Z2161⟩,⟨Z3375,Z7083,Z3375,Z3375⟩⟩,⟨⟨Z651,Z4582,(R Z7778 u108 108),Z651⟩,⟨Z1584,Z5590,Z1584,Z1584⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6774 u104 104),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3608,(R Z7209 u75 75),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,Z7367,(R u65 Z31 65)⟩,⟨Z926,(R (R (R Z5083 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨Z2722,Z6894,Z2722,Z2722⟩⟩,⟨⟨(R Z295 u78 78),(R Z4144 u84 84),(R Z7508 u108 108),(R Z295 u78 78)⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨(R Z1973 u104 104),(R Z6274 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3020 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4328,Z7637,(R Z464 u26 26)⟩,⟨(R (R Z1393 u75 75) u123 123),(R (R Z5397 u26 26) u90 90),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨Z2254,(R Z6690 u108 108),Z2254,Z2254⟩,⟨Z3430,(R Z7103 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z7834 u104 104),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5653,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6800,Z2454,Z2454⟩,⟨Z3644,(R (R Z7244 u75 75) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7405,(R u65 Z64 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5125 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1820,Z6046,Z1820,Z1820⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6920,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4191 u26 26) u90 90),Z7532,(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5322 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z6370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),(R Z7040 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z547,(R Z4408 u117 117),(R Z7696 u28 28),Z547⟩,⟨(R Z1472 u30 30),Z5452,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,Z6733,Z2320,Z2320⟩,⟨Z3489,Z7146,Z3489,Z3489⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z4793 u26 26) u90 90),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R Z1657 u128 128),(R Z5683 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2507,Z6822,Z2507,Z2507⟩,⟨Z3691,(R (R (R Z7283 u75 75) u104 104) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,Z3914,(R Z7440 u108 108),Z141⟩,⟨(R Z1075 u117 117),(R (R Z5188 u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1876,Z6126,Z1876,Z1876⟩,⟨(R u127 Z2869 127),Z6938,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4263 u26 26) u90 90),Z7570,(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),(R (R Z5344 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2100 57),Z6462,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3322,Z7061,Z3322,Z3322⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4508,(R (R Z7723 u104 104) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u126 Z1541 126),Z5521,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),(R (R Z6754 u28 28) u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3525,(R Z7179 u75 75),Z3525,Z3525⟩⟩,⟨⟨Z811,Z4843,Z811,Z811⟩,⟨Z1706,Z5736,Z1706,Z1706⟩,⟨(R Z2586 u52 52),(R (R Z6844 u28 28) u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3737,Z7313,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,Z7345,(R u1 Z18 1)⟩,⟨Z897,(R Z5067 u84 84),Z897,Z897⟩,⟨Z1752,(R Z5848 u117 117),Z1752,Z1752⟩,⟨(R Z2665 u123 123),(R Z6878 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4034 u117 117),(R (R Z7479 u104 104) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5251,Z1114,Z1114⟩,⟨Z1937,(R Z6230 u75 75),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z6973,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4295 u26 26) u90 90),(R Z7607 u104 104),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R (R Z5371 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2183 u108 108),Z6602,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3384,Z7087,Z3384,Z3384⟩⟩,⟨⟨(R u14 Z657 14),(R Z4635 u117 117),(R (R Z7787 u104 104) u108 108),(R u14 Z657 14)⟩,⟨(R u127 Z1589 127),Z5596,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u107 Z2432 107),Z6781,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3613,(R Z7221 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R Z7378 u104 104),Z35⟩,⟨Z940,(R Z5092 u84 84),Z940,Z940⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨Z2735,Z6898,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),(R Z4152 u84 84),Z7514,(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z5296,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z6310 u28 28),Z1977,Z1977⟩,⟨(R (R Z3092 u52 52) u64 64),Z7010,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4342,Z7654,(R Z488 u78 78)⟩,⟨Z1439,(R (R Z5403 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2258,Z6716,Z2258,Z2258⟩,⟨Z3445,Z7112,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4764 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,Z5658,Z1634,Z1634⟩,⟨Z2469,Z6805,Z2469,Z2469⟩,⟨Z3651,(R (R Z7261 u75 75) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7416,(R u65 Z68 65)⟩,⟨Z1028,(R Z5132 u84 84),Z1028,Z1028⟩,⟨Z1827,Z6074,Z1827,Z1827⟩,⟨(R u126 Z2818 126),Z6924,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4212,(R Z7542 u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5328 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z6386 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),(R Z7044 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z553,Z4424,(R Z7701 u108 108),Z553⟩,⟨Z1481,Z5458,Z1481,Z1481⟩,⟨Z2336,(R Z6738 u28 28),Z2336,Z2336⟩,⟨Z3501,(R Z7154 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z791,Z4801,Z791,Z791⟩,⟨(R u1 Z1666 1),Z5691,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2525 57),Z6828,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3707,(R Z7297 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z163,(R Z3978 u84 84),(R (R Z7448 u28 28) u104 104),Z163⟩,⟨Z1080,(R (R Z5196 u26 26) u90 90),Z1080,Z1080⟩,⟨Z1897,Z6146,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6942 u108 108),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4272 u26 26) u90 90),Z7580,(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2117 121),Z6490,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z7068,Z3333,Z3333⟩⟩,⟨⟨Z599,(R Z4539 u117 117),(R Z7742 u28 28),Z599⟩,⟨Z1555,Z5526,Z1555,Z1555⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6758 u75 75),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3547,(R (R Z7184 u75 75) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),Z4857,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5748 u117 117),Z1723,Z1723⟩,⟨(R u116 Z2598 116),Z6849,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3750,Z7321,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7349 u108 108),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1757,Z5954,Z1757,Z1757⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6886,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z4127 u26 26) u84 84) u90 90),Z7494,(R u14 Z261 14)⟩,⟨Z1119,Z5258,Z1119,Z1119⟩,⟨Z1955,Z6245,Z1955,Z1955⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6981,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7618 u104 104),(R u65 Z422 65)⟩,⟨Z1368,(R (R Z5377 u26 26) u90 90),Z1368,Z1368⟩,⟨(R Z2188 u108 108),Z6626,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3390,(R Z7091 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4660 u117 117),(R Z7804 u108 108),(R (R u14 Z676 14) u30 30)⟩,⟨(R u127 Z1594 127),Z5610,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2437 127),Z6787,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3618,(R (R Z7228 u28 28) u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,Z7385,(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z5105 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1793 107),Z6018,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2772,(R Z6905 u75 75),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z306 7),(R Z4164 u84 84),(R Z7518 u108 108),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5313 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R Z6330 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z7018 u108 108),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4352,(R Z7669 u108 108),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1445 u84 84),(R (R Z5410 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2262,Z6723,Z2262,Z2262⟩,⟨Z3454,Z7122,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4784 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z5665,Z1640,Z1640⟩,⟨(R Z2478 u64 64),Z6810,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3665,(R (R Z7268 u75 75) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7424 u28 28),Z88⟩,⟨Z1047,(R Z5142 u84 84),Z1047,Z1047⟩,⟨Z1836,Z6090,Z1836,Z1836⟩,⟨(R Z2848 u56 56),(R Z6928 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4253 u26 26) u90 90),(R Z7552 u104 104),(R u71 Z327 71)⟩,⟨Z1193,(R (R Z5333 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2048,(R Z6410 u28 28),Z2048,Z2048⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7053,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z561,Z4474,(R Z7708 u108 108),Z561⟩,⟨Z1490,Z5467,Z1490,Z1490⟩,⟨(R Z2345 u125 125),Z6742,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3509,Z7162,Z3509,Z3509⟩⟩,⟨⟨Z803,Z4806,Z803,Z803⟩,⟨(R u65 Z1692 65),(R Z5698 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6832,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7301,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z185,(R (R Z3988 u26 26) u90 90),Z7458,Z185⟩,⟨Z1088,(R (R Z5201 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1919,(R Z6170 u75 75),Z1919,Z1919⟩,⟨(R u57 Z2938 57),Z6951,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4282 u26 26) u90 90),(R Z7588 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),(R (R Z5355 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6514 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3351,(R Z7072 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z615,Z4548,(R (R Z7750 u28 28) u108 108),Z615⟩,⟨Z1564,Z5544,Z1564,Z1564⟩,⟨(R u126 Z2382 126),Z6764,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3575,(R Z7195 u75 75),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R Z4864 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1728,(R Z5770 u117 117),Z1728,Z1728⟩,⟨Z2613,Z6856,Z2613,Z2613⟩,⟨Z3757,Z7326,Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40131 ok40131)
