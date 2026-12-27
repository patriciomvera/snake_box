import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39538 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 666609717644263436) (lf 90117)) (node (lf 53330676293661) (lf 4832264216) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 8412535047308448284716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 1035944469373550664) (lf 1859683) (lf 1859683))) (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 7969885233938512265236) (lf 79791760605869319544422404)) (node (lf 1035927981531652230) (lf 85765799608348) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 954868679756480564) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 1103458883646619656) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456905) (lf 100059182432267) (lf 909828290805055524) (lf 11879456905)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 864791188308705334) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 1103490771497566246) (lf 2023655) (lf 2023655))) (node (node (lf 10330573015638421438472) (lf 117656804573256) (lf 972881980096708670) (lf 10330573015638421438472)) (node (lf 12886417590) (lf 131948912001064) (lf 12886417590) (lf 12886417590)) (node (lf 14564376788) (lf 981896874993221690) (lf 14564376788) (lf 14564376788)) (node (lf 3195163) (lf 7305604282303086018568) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597573) (lf 3162463) (lf 738667311682322444) (lf 1597573)) (node (lf 1008894837821505680) (lf 4832313368) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 954875284410613892) (lf 864785693569187884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307497681061) (lf 1026943867054456904) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1663115) (lf 9060286488) (lf 909828289865531414) (lf 1663115)) (node (lf 58827831877675) (lf 7822194192156302082076) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906480269) (lf 7114129460) (lf 15906480269) (lf 15906480269)) (node (lf 62129856929895) (lf 1103469879031496716) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 126452897726516) (lf 1071957877524906022) (lf 12013756563)) (node (lf 132504104607917) (lf 8486457122796149047324) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748167) (lf 1026920777310076982) (lf 119311441748167) (lf 119311441748167)) (node (lf 16040845503) (lf 134705074077790) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888236565) (lf 117656804851798) (lf 18143888236565) (lf 18143888236565)) (node (lf 434221) (lf 7114129448) (lf 434221) (lf 434221)) (node (lf 999920078253801626) (lf 1026938369496236090) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408169) (lf 828753600028393480) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 5903633724897170210836) (lf 1409392645)) (node (lf 12013887651) (lf 116553870278680) (lf 12013887651) (lf 12013887651)) (node (lf 117661100425350) (lf 1008900882584829996) (lf 117661100425350) (lf 117661100425350)) (node (lf 108203214755541699262988326) (lf 963882478497087564) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7527046280383705464964) (lf 85771235524636) (lf 101165405372442) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1026906483658752028) (lf 97318390292645) (lf 97318390292645)) (node (lf 16107798672) (lf 1035944469373550644) (lf 16107798672) (lf 16107798672)) (node (lf 16175194349) (lf 1103472078725873686) (lf 16175194349) (lf 16175194349))) (node (node (lf 116558232961156) (lf 100064887128118) (lf 972878686393663536) (lf 116558232961156)) (node (lf 3557187605) (lf 94561892663336) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061571222) (lf 8855419040162426601526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 134704670769240) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084556) (lf 864776894657298456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 864796144030826654) (lf 1008926169741606952) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001951) (lf 126451891093562) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522869) (lf 909828288926007304) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3359091) (lf 738671709728833556) (lf 73735)) (node (lf 125355399856260) (lf 1026938369496236056) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098123517960) (lf 1080963973643681844) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500755045) (lf 1008923972329013334) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 9328607272) (lf 7453376406470775062560) (lf 1302663)) (node (lf 4228259887) (lf 864776894657544220) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 119854821228596) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 1103492970118201376) (lf 2023651) (lf 2023651))) (node (node (lf 963857191810515078) (lf 125353654517818) (lf 107764488405060) (lf 963857191810515078)) (node (lf 101717107859607) (lf 123151745187880) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1035933474257109050) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 6493920521460625080328) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 123151745089560) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 864785690750517292) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926708973726) (lf 963875880487796800) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211591) (lf 999873891047030792) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3473749) (lf 6493929530858903093260) (lf 155655)) (node (lf 87046201075363972919820312) (lf 119852807651352) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55530505150469) (lf 918828887084318764) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504023779) (lf 981902372551442504) (lf 15504023779) (lf 15504023779))) (node (node (lf 79174032212100) (lf 9328607239) (lf 972858890352525332) (lf 79174032212100)) (node (lf 57727112241189) (lf 954848888546983964) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 1026926274868150324) (lf 13758980293) (lf 13758980293)) (node (lf 1630363545429098570) (lf 1103472077786349576) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1450129) (lf 9060286516) (lf 1071946878650482724) (lf 1450129)) (node (lf 26941055115281) (lf 8855301932278463594524) (lf 26941055115281) (lf 26941055115281)) (node (lf 9002984002601856041108) (lf 981884780365168694) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 1103489672254357546) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 126452897726536) (lf 8191327254005001420868) (lf 85232590831888008332066826)) (node (lf 4228341787) (lf 963875879145439272) (lf 4228341787) (lf 4228341787)) (node (lf 52232909840411) (lf 112157300195386) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7305631303900850290696) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204363) (lf 3342687) (lf 7969759128750899150860) (lf 1204363)) (node (lf 1008911880453062800) (lf 119852807700504) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026937276964839556) (lf 963864884029227052) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1099008066820260004) (lf 123153356161096) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 80999653353768227677749252) (lf 116557561364504) (lf 7305793441184017317910) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8412490002516081475612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 963882476215304244) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 1103490769752735756) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004497941) (lf 7113965579) (lf 882796793409601574) (lf 29139004497941)) (node (lf 1080969475564880044) (lf 963856089278496796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804250415303) (lf 100063611781174) (lf 135804250415303) (lf 135804250415303)) (node (lf 15973728446) (lf 1103490773510832196) (lf 15973728446) (lf 15973728446))) (node (node (lf 18143888187405) (lf 1080987064931844192) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 1026932871938015272) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 1026940568519524410) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 747672311913824264) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3391851) (lf 675621314945531924) (lf 4630814725)) (node (lf 29139809902627) (lf 126450682888216) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964805) (lf 1080958476622889004) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 8265105231896812109908) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 864776899690758172) (lf 7305649331493499338784) (lf 385041)) (node (lf 97318390243469) (lf 85769960456220) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 981902372551442484) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990128) (lf 1103500666028621846) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 30238247673875) (lf 105557411708939) (lf 7969876242132420296752) (lf 30238247673875)) (node (lf 30239992635415) (lf 1008900880973791272) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1026920777712959542) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 5682227753418909384712) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 981870486713761816) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 123153356161064) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393488019486) (lf 981890277923422272) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522871) (lf 7969876220142187741192) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122439) (lf 3506547) (lf 747678908983590932) (lf 1122439)) (node (lf 56627600613411) (lf 117655797940248) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829040083011) (lf 112155286782004) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129454243913) (lf 117655798104150) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187857) (lf 123154362794024) (lf 828753601907441700) (lf 1187857)) (node (lf 7449468971) (lf 963856087936090140) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1080987063388209204) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 1103512761327796256) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 9329000506) (lf 999907981276201030) (lf 18143619768341)) (node (lf 105015642841239) (lf 131948911951912) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 112155286896698) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178773) (lf 7453151213295266594824) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 8053391384) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 963864884029063212) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 1008911877701107776) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 5903624713299868942348) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 7453178237092054122508) (lf 286739)) (node (lf 106113677910173) (lf 7113965592) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289283) (lf 1026915279751823404) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 117654858416200) (lf 15504007331) (lf 15504007331))) (node (node (lf 1138699) (lf 85770966892568) (lf 7969714098252183502870) (lf 1138699)) (node (lf 26940786647049) (lf 1080949679992406044) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 105561169854516) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 1103489669972656136) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 116553870114827) (lf 792724800862027814) (lf 1812127763)) (node (lf 62125695639569) (lf 1008892084880998428) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775721031) (lf 100062672142390) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 1103500667773452336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120407194837147) (lf 1080976069815566412) (lf 1071964470836527172) (lf 120407194837147)) (node (lf 11584834533905444192282) (lf 1080969471201902632) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558295504352788506) (lf 981901273039798330) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 6272631650169745866760) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3490145) (lf 972878683977744396) (lf 1597587)) (node (lf 2886000675) (lf 7114014744) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 94566053642284) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 125352379449416) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 123154631229464) (lf 891795196571336726) (lf 95118293082253)) (node (lf 94569476931722) (lf 85765799706652) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 1035940071326974004) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 1103464382010146836) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801122309) (lf 9329115188) (lf 7969786166841337839658) (lf 46732801122309)) (node (lf 1080969475564863632) (lf 8486511165991677591580) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631447) (lf 8265096208204882935862) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195139) (lf 134703328591940) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 126452897874022) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732412989545260630046) (lf 1008922871206674472) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305037) (lf 1080987063388209210) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 828759097586614280) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 828750302298767380) (lf 13221568645)) (node (lf 55528894341157) (lf 963886874261880856) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 918834384642424884) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 8412724220483030745172) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 1026906486007955484) (lf 7305703374689027883040) (lf 647215)) (node (lf 792728653582860428) (lf 7822239228152575868956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 117654858416180) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 1103489671180615706) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 112159514787898) (lf 8191264192615101841456) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 100059182432296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603545) (lf 1080963974181027894) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 6493884492663606050824) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 85769020735512) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272048) (lf 125352379449384) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195679) (lf 105560230395968) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277119) (lf 7453376393276635529224) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3424633) (lf 7969786154746709934100) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 1080987063388209176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 123151745237044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273269289) (lf 1026943867457142880) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 2214731785) (lf 126453166161960) (lf 765702103586127908) (lf 2214731785)) (node (lf 11879702699) (lf 1035913683047759900) (lf 11879702699) (lf 11879702699)) (node (lf 12544182333624451366932) (lf 1080989262411497524) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007253) (lf 1103489671851704356) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233367) (lf 9329115194) (lf 118759604682840) (lf 48930482233367)) (node (lf 7010591510958326464662) (lf 105557411708968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 123151745351738) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 5903633718300100444168) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 954857684640038936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 1035922479140732972) (lf 15235342531) (lf 15235342531)) (node (lf 15101321433) (lf 1035940071326974024) (lf 15101321433) (lf 15101321433)) (node (lf 3162443) (lf 6493920523659648335884) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 7453205258689818394636) (lf 1106053)) (node (lf 123705863938193) (lf 954863182198259736) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 94566053527596) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339076) (lf 1026940568519524424) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 614411) (lf 9060122648) (lf 828752501456273430) (lf 614411)) (node (lf 10920940892388331929636) (lf 774704901707366428) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14832738501) (lf 119852807815220) (lf 14832738501) (lf 14832738501)) (node (lf 15906676909) (lf 1103503963624030216) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 119856096297012) (lf 909828290939273254) (lf 14161191059)) (node (lf 106114751783085) (lf 8855355975473992138780) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 8855301946572114755638) (lf 65426780905495) (lf 65426780905495)) (node (lf 1941725) (lf 134703329247300) (lf 1941725) (lf 1941725))) (node (node (lf 981871590655615114) (lf 116557293224020) (lf 972886378143219782) (lf 981871590655615114)) (node (lf 483357) (lf 119852807815208) (lf 483357) (lf 483357)) (node (lf 122610245066907) (lf 1080980466318344250) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 7969732104954111623176) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3424613) (lf 882782499758440460) (lf 872488965)) (node (lf 15235063971) (lf 1026926274868150296) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 963864885371519020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 131948912394312) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 9060679704) (lf 7453205266386399789082) (lf 112711552835717)) (node (lf 26941055131661) (lf 954848888547082268) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174915729) (lf 963886874261880884) (lf 16174915729) (lf 16174915729)) (node (lf 202317723713640) (lf 1103490770289606676) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 117108525670533) (lf 954863185889493046) (lf 7453367404769078444074) (lf 117108525670533)) (node (lf 12282388643) (lf 1080949679992946716) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 8265105215404137693238) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 134703462809670) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 774704900767711256) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 116556286296104) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1080989262411497530) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 792708308187611144) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 720657311219318804) (lf 11074183301)) (node (lf 125905692565637) (lf 1035944469373550616) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 1008906378532012084) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108012517094375590) (lf 8412724221582542372950) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302673) (lf 3489988615) (lf 972878685319921696) (lf 1302673)) (node (lf 1062946280693858444) (lf 8486322014807327686684) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 1026940568519524404) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 1103475377931894816) (lf 2023669) (lf 2023669))) (node (node (lf 100615985488019) (lf 119852807700491) (lf 972881985465417790) (lf 100615985488019)) (node (lf 101717107957911) (lf 112155286732840) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 963875879145439290) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 5534689829625983565832) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 3892641816) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8053932072) (lf 1597507) (lf 1597507)) (node (lf 14967070935) (lf 7896161332227578953792) (lf 14967070935) (lf 14967070935)) (node (lf 3195205) (lf 8781541966586139164680) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 101165002719252) (lf 40134926082057)) (node (lf 127005875298467) (lf 8053932056) (lf 127005875298467) (lf 127005875298467)) (node (lf 112163810721930) (lf 131948912001076) (lf 112163810721930) (lf 112163810721930)) (node (lf 66527500738633) (lf 1035953266674679908) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 94567328546860) (lf 792723701350400036) (lf 10805715085)) (node (lf 11745452199) (lf 864776895194464284) (lf 11745452199) (lf 11745452199)) (node (lf 121510330785989) (lf 126451891093556) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 1103503965503078436) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 1080969473014235200) (lf 7305793463174249873470) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 119852807700520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 131948912115770) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293463) (lf 7969669054559328321544) (lf 3293463) (lf 3293463))) (node (node (lf 53328528793625) (lf 94566053412888) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 819749694074175532) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 963886874261880904) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342667) (lf 7305577262904345001996) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 8781316788803793485836) (lf 155653)) (node (lf 53330676293657) (lf 112155286732824) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 819749698234925100) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 116555346772040) (lf 6913040483) (lf 6913040483))) (node (node (lf 79791760605869320014209030) (lf 9059893259) (lf 8191246162823429537812) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 864776894657396764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182524098199620) (lf 963875879145439284) (lf 182524098199620) (lf 182524098199620)) (node (lf 62129453998121) (lf 1103463281693196296) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187977) (lf 3892740107) (lf 101166076461092) (lf 1187977)) (node (lf 16040583343) (lf 8412580074508629049372) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 100060390441014) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023639) (lf 134701315325990) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 119856096297032) (lf 7969885260326791331908) (lf 1269787)) (node (lf 1515702) (lf 8053538856) (lf 1515702) (lf 1515702)) (node (lf 15034163414) (lf 1008918473160097850) (lf 15034163414) (lf 15034163414)) (node (lf 3244315) (lf 6125039683181291503624) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3211615) (lf 828753600296828940) (lf 1204359)) (node (lf 1008911880453079196) (lf 112155286781976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026932878448541828) (lf 8855301941074556616748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 125909316706469) (lf 1035951066443415624) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 9328721944) (lf 972878684648833046) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 7895981168451274506268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 131948912115764) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929871) (lf 1103472078054785036) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161240211) (lf 126450682724363) (lf 7969849215037097885734) (lf 14161240211)) (node (lf 132503030833297) (lf 8855392004271011168284) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 1035927976699035702) (lf 119311441748119) (lf 119311441748119)) (node (lf 16510730462) (lf 16443179112) (lf 16510730462) (lf 16510730462))) (node (node (lf 18143888236557) (lf 117657073287254) (lf 18143888236557) (lf 18143888236557)) (node (lf 434205) (lf 131948912115752) (lf 434205) (lf 434205)) (node (lf 990912328639266970) (lf 117654858416186) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 7231871349203642138632) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 828744804740546580) (lf 2483134469)) (node (lf 15235113123) (lf 117653516124184) (lf 15235113123) (lf 15235113123)) (node (lf 126457193447558) (lf 8855464070661142249516) (lf 126457193447558) (lf 126457193447558)) (node (lf 108203214782563847118569510) (lf 8412724216084984234060) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7527046286980976582794) (lf 85765799510027) (lf 7305793443383040573466) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 1035913683047710748) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429389968) (lf 116555346772020) (lf 131956429389968) (lf 131956429389968)) (node (lf 132507192107185) (lf 134702523662358) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954848892909928580) (lf 1080963975187660854) (lf 101166881767472) (lf 954848892909928580)) (node (lf 29140480991253) (lf 864785690750451752) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 981884782378696758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 134705073422430) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 85766739034136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1035947767908483112) (lf 1581121) (lf 1581121)) (node (lf 52232909938767) (lf 8053932090) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 972878683709308936) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3391859) (lf 6494001592850987663380) (lf 188423)) (node (lf 1026915284114751620) (lf 1035945568885194776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 100063611633716) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 1026938370838528086) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433735) (lf 105562444922920) (lf 891800694129475616) (lf 1433735)) (node (lf 7449485359) (lf 85766739279900) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1026943867054456884) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 1103500666699710496) (lf 2023635) (lf 2023635))) (node (node (lf 963870385950048390) (lf 126450682773515) (lf 1071964475802632260) (lf 963870385950048390)) (node (lf 135802102669479) (lf 125351036878888) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 105560230330426) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260687) (lf 828743704423596040) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 125351036780568) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 94562832252972) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 8855419045659984740416) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 1071931485487693832) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 7305586270103599759372) (lf 155659)) (node (lf 87046201075363972919820304) (lf 123151745187864) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 954857684640153644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 1008923970718318664) (lf 15369789635) (lf 15369789635))) (node (node (lf 9195012228) (lf 112159246352395) (lf 999880488116797460) (lf 9195012228)) (node (lf 26940786663433) (lf 981870486713860124) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738507) (lf 1035933474257109044) (lf 14832738507) (lf 14832738507)) (node (lf 1630363545429098538) (lf 1103478674856214536) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1204243) (lf 9328721972) (lf 828755801064947750) (lf 1204243)) (node (lf 62125695672361) (lf 864776898415689756) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 1008906378532044854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 134701583761450) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897477251082) (lf 9329000520) (lf 972885278631592004) (lf 85232590957989897477251082)) (node (lf 3959840795) (lf 981890277923356712) (lf 3959840795) (lf 3959840795)) (node (lf 1558297154224275530) (lf 1080976068271767610) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 7969714090555602108424) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3408225) (lf 765688909446594572) (lf 1335435)) (node (lf 1335331) (lf 123151745237016) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 981879282807144492) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 1035953265466703944) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000833945388945089052676) (lf 117656804573208) (lf 882787997316579350) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 8486276978811053899804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 981896874993221684) (lf 6375989323) (lf 6375989323)) (node (lf 16175194343) (lf 1103500665357533196) (lf 16175194343) (lf 16175194343))) (node (node (lf 46731190542357) (lf 9329000500) (lf 7969885243834116915238) (lf 46731190542357)) (node (lf 1080961229026328720) (lf 8855401011470265925660) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 918834386655871030) (lf 119311441649815) (lf 119311441649815)) (node (lf 135255903944894) (lf 1103492972534120516) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 2214830101) (lf 123154362990688) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 1035940071326973992) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 119854821228602) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 6494019600652427411464) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 828747003763834900) (lf 9463472261)) (node (lf 29140078370853) (lf 131948912115736) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 100059450884148) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 963886875604074580) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 85771235688476) (lf 828753601639006240) (lf 647185)) (node (lf 130304007577765) (lf 819740897981153308) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 1008923970718318644) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1103503964563554326) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 105562444922938) (lf 882802290967740464) (lf 30238650343447)) (node (lf 34638307581975) (lf 1026915279751708712) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1026920778652483638) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 5903588682303826657288) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 1008892084880637976) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 1035953265466703912) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913148743045081579550) (lf 1008911876090298432) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391803) (lf 8191237149027105013768) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3252619) (lf 6494019607249497178132) (lf 1237127)) (node (lf 30239724216359) (lf 119854821228568) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979623499) (lf 116553870164020) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243881) (lf 8412724223781565628506) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140957193) (lf 123151745089547) (lf 7969741127546529169444) (lf 1140957193)) (node (lf 4228243495) (lf 981870486714007580) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 123153356161076) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 1103473179177041956) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 131948912001035) (lf 108864000032838) (lf 13745439023113)) (node (lf 100617327796375) (lf 8053489704) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 116553870278714) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 7969660047360073564168) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 94561490010136) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 981879282806980652) (lf 15235326147) (lf 15235326147)) (node (lf 193520556769312) (lf 8855464081656258527296) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408201) (lf 6051198665889813790732) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 7969687071156861091852) (lf 548883)) (node (lf 123705863954589) (lf 131948911951896) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311491) (lf 1035922479140782124) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 1080981565829988424) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 106507) (lf 85771235328024) (lf 720658410730946582) (lf 106507)) (node (lf 57727649128485) (lf 85769960357916) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 112155286896692) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 1103490769484300296) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 116557561364532) (lf 855785095410728998) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 1035913683047874588) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 1080963973643714614) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307046488) (lf 1103503966308384816) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 120407060603027) (lf 963886877550231636) (lf 7969903275824812474438) (lf 120407060603027)) (node (lf 532539) (lf 112155286896680) (lf 532539) (lf 532539)) (node (lf 12765570287405265141786) (lf 1008922871206674490) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195173) (lf 6493992579054663139336) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3514795) (lf 101164465848332) (lf 1597603)) (node (lf 11208532131) (lf 131948912001048) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 954857687056285740) (lf 56630687883331) (lf 56630687883331)) (node (lf 65428391796839) (lf 126450951569480) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 112710479126669) (lf 125353386082328) (lf 972859989864153110) (lf 112710479126669)) (node (lf 95668988559498) (lf 864776894657495068) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 112157300195380) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235950) (lf 1103472078591655956) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 83417800140907063963435012) (lf 100059450884107) (lf 792726999885283370) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 8855446047466539712540) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 954863183674900534) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 1103512763743715396) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 126453166309478) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 1026937269984591912) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 123153356161082) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 7231916385199915925512) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 7305631310497920057364) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 981901273039798296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 954863182198259764) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846534) (lf 1008922872817385556) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044590002182) (lf 1080949681804935196) (lf 882806692772347936) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 8043600157037493141532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430150867) (lf 1080981565829988404) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 1103490770692259866) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 116553870163979) (lf 972874283515314224) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 3892740136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348809) (lf 105557948629050) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 7305541231908302716936) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 1080949679992307736) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272032) (lf 126450951569448) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321431) (lf 1080969471201968192) (lf 15101321431) (lf 15101321431)) (node (lf 3309887) (lf 7969885227341442498568) (lf 3309887) (lf 3309887)))) (node (node (node (lf 22541666164741) (lf 3449251) (lf 792714905257377812) (lf 22541666164741)) (node (lf 88859811084653856798556166) (lf 123153356161048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 125351036928052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 1026943868396666976) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473609) (lf 9329000488) (lf 828759099465662500) (lf 3288473609)) (node (lf 11879702695) (lf 85769020981276) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 125352379449396) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 1103490771363348516) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 105562444988480) (lf 122058139566174) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 4832313384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103971162662587912732344344) (lf 125351037042746) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211543) (lf 828744803935240200) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 963864884028997656) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 94565113954348) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 112157300195400) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 828743704692031500) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 7969714092754625363980) (lf 1138821)) (node (lf 123708011454621) (lf 963870381587218456) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 864785691287486508) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339044) (lf 1035947767908483144) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1155211) (lf 9328558104) (lf 828753600967917590) (lf 1155211)) (node (lf 10920940892388331929608) (lf 7084324429206577840156) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15906480325) (lf 123151745351732) (lf 15906480325) (lf 15906480325)) (node (lf 15906480301) (lf 134699302060040) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 123154631229492) (lf 972878685722574886) (lf 10403111059)) (node (lf 132503030849709) (lf 918820093944234012) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 954863182198407222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16376496348) (lf 134703463465030) (lf 16376496348) (lf 16376496348))) (node (node (lf 981870491076804746) (lf 1008923973335646294) (lf 999907975907491910) (lf 981870491076804746)) (node (lf 532533) (lf 123151745351720) (lf 532533) (lf 532533)) (node (lf 122610245001371) (lf 116556286296122) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 738665112659066888) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 7969885229540465754124) (lf 1409359877)) (node (lf 11476983971) (lf 105560230330392) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 963864886311043116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 8053932104) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 774704907143184412) (lf 7969714100451206758426) (lf 112711552966797)) (node (lf 24741897609229) (lf 963856087936040988) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079569) (lf 981901273039798324) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792662138928) (lf 1103500665894404116) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 85771907383428) (lf 981884783653765174) (lf 891806191687614506) (lf 85771907383428)) (node (lf 12282388627) (lf 85769960898588) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 8486466144289054965814) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 1103512763877933126) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 85765396856856) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575583) (lf 1008923970718318632) (lf 12953575583) (lf 12953575583)) (node (lf 8265136760400524181660) (lf 125352379449402) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391797) (lf 8781442887394336833544) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 6272631656766815633428) (lf 13221666949)) (node (lf 94569074278532) (lf 1080980466318344216) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 1026920777309929524) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 8486511197877514797142) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433745) (lf 3489988619) (lf 101165808025632) (lf 1433745)) (node (lf 1433647) (lf 819740901202378780) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1035947767908483124) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 134702523744288) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 119856096297018) (lf 104465953521726) (lf 118209782145171)) (node (lf 105015777091751) (lf 116553870114856) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 981890277923356730) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326221) (lf 5682263782215928414216) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 105557411561496) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 131949449314344) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 8265096213702441074752) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227973) (lf 7969903241739952013320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 7305793440084505690132) (lf 79790579942186610048679940)) (node (lf 819750800901554310) (lf 774704900767809564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119860459298954) (lf 8053538868) (lf 119860459298954) (lf 119860459298954)) (node (lf 66527500738601) (lf 125352379498596) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 94561892663307) (lf 8781442902787499622436) (lf 11879456909)) (node (lf 12819226795) (lf 7527136358968959959068) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 131948912394292) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 134701181108260) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 116553870278663) (lf 882809987549134910) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 123151745237032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 8053653562) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326231) (lf 675614717875765256) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 100059182432280) (lf 35736342732825) (lf 35736342732825)) (node (lf 42336097181763) (lf 819749695013699628) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101304993) (lf 981901273039798344) (lf 15101304993) (lf 15101304993)) (node (lf 3375437) (lf 7453151215494289850380) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 6051207673089068548108) (lf 286725)) (node (lf 87045020344130017658339344) (lf 116553870114840) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 864785690750566444) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 1080980466318344264) (lf 7181475939) (lf 7181475939))) (node (node (lf 79174032212100) (lf 85771235328007) (lf 891794097059708948) (lf 79174032212100)) (node (lf 26940786663461) (lf 85766739132444) (lf 26940786663461) (lf 26940786663461)) (node (lf 182524098199564) (lf 981890277923356724) (lf 182524098199564) (lf 182524098199564)) (node (lf 66527500509225) (lf 1103464381204840456) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879587985) (lf 9328607284) (lf 891802893152731172) (lf 11879587985)) (node (lf 1450033) (lf 8486367050803601473564) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 918834384642457654) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 1103512761730449446) (lf 2023607) (lf 2023607))) (node (node (lf 50031738724379) (lf 123154362794056) (lf 8191246189211708604484) (lf 50031738724379)) (node (lf 12886417590) (lf 105557948629032) (lf 12886417590) (lf 12886417590)) (node (lf 15034163412) (lf 1026932871938015290) (lf 15034163412) (lf 15034163412)) (node (lf 3277083) (lf 828750301493461000) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3277151) (lf 7305658327697637818380) (lf 1335431)) (node (lf 8265006124671624773776) (lf 116553870163992) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026937276495052932) (lf 864785694508711980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 123152416637000) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217707533) (lf 112159246352408) (lf 101165136936982) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 8043555121041219354652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 8053653556) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 134702523580428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 7113965575) (lf 7305793449980110340134) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 954848890963263516) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881991) (lf 100062672257078) (lf 122610110881991) (lf 122610110881991)) (node (lf 16510730430) (lf 1103489673596534846) (lf 16510730430) (lf 16510730430))) (node (node (lf 15944730714125) (lf 1026943869403299936) (lf 15944730714125) (lf 15944730714125)) (node (lf 368669) (lf 8053653544) (lf 368669) (lf 368669)) (node (lf 999919527894007962) (lf 1080981565829988410) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 7305658325498614562824) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 7305586274501646270484) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 123151745351704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200121478) (lf 1026915281094344748) (lf 126458200121478) (lf 126458200121478)) (node (lf 131407143526599) (lf 1026932873280389196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 85771235573788) (lf 882790196339834906) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 85769020932124) (lf 130304007577771) (lf 130304007577771)) (node (lf 16107962512) (lf 1080980466318344244) (lf 16107962512) (lf 16107962512)) (node (lf 16175194289) (lf 1103489670912180246) (lf 16175194289) (lf 16175194289))) (node (node (lf 116558702747780) (lf 1080963973643681803) (lf 1071957878195994672) (lf 116558702747780)) (node (lf 1387137825643986964) (lf 94562832187432) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061472918) (lf 1008906379203444790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 134706147213416) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489035404) (lf 954848888546885656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356162593) (lf 119854821228584) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 131949449314362) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408183) (lf 101164197412872) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3424627) (lf 828753600833699860) (lf 319495)) (node (lf 125355869642884) (lf 117654858416152) (lf 125355869642884) (lf 125355869642884)) (node (lf 50033081294923) (lf 105557411708980) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731273498665) (lf 1035945569153761366) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433759) (lf 9328721960) (lf 972865487422292000) (lf 1433759)) (node (lf 3154468903) (lf 918820090991296540) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 1035951066443415604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 1103503965234642976) (lf 2023603) (lf 2023603))) (node (node (lf 963870386419851398) (lf 126453166161978) (lf 909835988728627270) (lf 963870386419851398)) (node (lf 135802102669463) (lf 126450682724392) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865737) (lf 1080969471201902650) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 7231790284410349322248) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 126450682626072) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 918828887084269612) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 8412724209487914467392) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 5534689831825006821388) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3539285) (lf 828747003226963980) (lf 286731)) (node (lf 87046201075363972919787536) (lf 125351036878872) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681079912863791333380) (lf 981879282807029804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 1026938369496236104) (lf 15369789603) (lf 15369789603))) (node (node (lf 9664798854) (lf 117656804573195) (lf 828750302432985110) (lf 9664798854)) (node (lf 57727649128487) (lf 1008892084880736284) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480331) (lf 105560230330420) (lf 15906480331) (lf 15906480331)) (node (lf 1630363545428901930) (lf 134702523547656) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1543675923) (lf 112159514787892) (lf 828759099599880230) (lf 1543675923)) (node (lf 62125695672337) (lf 954848888547246108) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834291348) (lf 1026920777309962294) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693419988264484952) (lf 1103489672657010736) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85232590957989897410068490) (lf 131950724382792) (lf 8781623064364780814404) (lf 85232590957989897410068490)) (node (lf 3959775259) (lf 1008911876090232872) (lf 3959775259) (lf 3959775259)) (node (lf 1558297154224275482) (lf 112158239719482) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 720650714149552136) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3440993) (lf 7969786150348663422988) (lf 1597579)) (node (lf 2617548835) (lf 125351036928024) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 1026915279751938092) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074083391570215076) (lf 125351439925320) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 119856096296984) (lf 7969885235038023893014) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 8855211860285916020764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1008918473160097844) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058031) (lf 1103503963892465676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 131950724382772) (lf 891803992664358950) (lf 46732801155093)) (node (lf 8855301943827497320592) (lf 8855419025868775440412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804250415255) (lf 8855355989767643299894) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 1103500669115629636) (lf 3162371) (lf 3162371))) (node (node (lf 2214830093) (lf 126453166194790) (lf 2214830093) (lf 2214830093)) (node (lf 96111964126363120197550110) (lf 112158239719464) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853149) (lf 1026943867054456890) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 828755799051681800) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 7453178241490100633620) (lf 10000343173)) (node (lf 55528357437477) (lf 8053653528) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 864791188308672564) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 963886876543598676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253963) (lf 954848891969896476) (lf 7305658338692754096160) (lf 253963)) (node (lf 130304007577741) (lf 819740898920677404) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 1026938369496236084) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 134700241584150) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 9060286522) (lf 7969885249331675054128) (lf 47832447000599)) (node (lf 65424633159703) (lf 1080958476085461032) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 1035927976967716918) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 6051162634893771505672) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 1026906483658555416) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 125351439925288) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195735) (lf 1026926274868215872) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211583) (lf 882780300735184904) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1368199) (lf 3375481) (lf 7969759133148945661972) (lf 1368199)) (node (lf 56628540153895) (lf 1026943867054456856) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 117653516009524) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 8486511200076538052698) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731789) (lf 125351036780555) (lf 747687705076613156) (lf 2214731789)) (node (lf 7449468967) (lf 1008892084880883740) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 1035953265466703924) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1108019663920054450) (lf 1103475378200330276) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48929945346069) (lf 131950724382778) (lf 1071965575314260038) (lf 48929945346069)) (node (lf 105015642742935) (lf 100060390408232) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287234073) (lf 117653516124218) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227925) (lf 8191020976244990836744) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 94561892663320) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 1008900880973856812) (lf 13624729795) (lf 13624729795)) (node (lf 15101321437) (lf 1080969471202246720) (lf 15101321437) (lf 15101321437)) (node (lf 3457353) (lf 6124985642184786214924) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3227993) (lf 828750301761896460) (lf 548899)) (node (lf 123708011454623) (lf 8053489688) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 94565114003500) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 117655797940296) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 9060024344) (lf 6272631657866327261206) (lf 221195)) (node (lf 57727112224777) (lf 774704901304713244) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849485) (lf 116553870278708) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 1103492968507588616) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 117656804573236) (lf 882806693175001126) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 1080949679992668188) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 100063611666486) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 134701986414640) (lf 2007277) (lf 2007277))) (node (node (lf 711654513434574986) (lf 1008922873824018516) (lf 909835983359918150) (lf 711654513434574986)) (node (lf 483381) (lf 116553870278696) (lf 483381) (lf 483381)) (node (lf 122610379350219) (lf 1035944469373550650) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 828752500516749320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 1071957875780075532) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 8053538840) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 8265105209906579554348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 1080990361923141704) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552868493) (lf 126452897726488) (lf 828750302701420570) (lf 112711552868493)) (node (lf 1417261) (lf 85766739230748) (lf 1417261) (lf 1417261)) (node (lf 16175079629) (lf 1080976068271767604) (lf 16175079629) (lf 16175079629)) (node (lf 1974385) (lf 134702523645972) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 100064886734902) (lf 101166479114282) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 1008892086491807772) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 8855392018564662329398) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 1103500669249847366) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 9329115242) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 1035944469373550632) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 1035953265466703930) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 7305703361494888349704) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 7453205263087864905748) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 1008922871206674456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 963870381587218484) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846502) (lf 1026937271326900308) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187979) (lf 94567060045864) (lf 891813892027105312) (lf 1187979)) (node (lf 1062946280693907596) (lf 8264961085922410414108) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 117655797940276) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 134700510019610) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 116557561364538) (lf 1071953475720249392) (lf 84023517546408279848181766)) (node (lf 105015777091763) (lf 105557411659816) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769431) (lf 918839882200645690) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 7969624018563054534664) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 85769960259608) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 1080990361923141672) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025162911) (lf 105561169920064) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 8191246156226359771144) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134925950981) (lf 3473785) (lf 909828289731313684) (lf 40134925950981)) (node (lf 88859811120685952419553286) (lf 125352379449368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 126450682773556) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454227529) (lf 1035951067651424352) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288604689) (lf 131950724382760) (lf 7231916400593078714404) (lf 3288604689)) (node (lf 12819243183) (lf 1080949679992553500) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522401300) (lf 126450951569460) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147495) (lf 1103492970386636836) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 1026926277485690944) (lf 1071978769453793374) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 116553870164008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048106303450790821912) (lf 126450682888250) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227927) (lf 7231799291609604079624) (lf 3227927) (lf 3227927))) (node (node (lf 35736342749213) (lf 1008900880973791256) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 1080958476085526572) (lf 15235375299) (lf 15235375299)) (node (lf 15101321377) (lf 1080976068271767624) (lf 15101321377) (lf 15101321377)) (node (lf 3244363) (lf 7010429357724455305228) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 828752500785184780) (lf 1204357)) (node (lf 123708011454609) (lf 100063611633688) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 7822284272944942678060) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 1080983764853276744) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 9060171800) (lf 7305658333195195957270) (lf 1269899)) (node (lf 1400875) (lf 774704902646890524) (lf 1400875) (lf 1400875)) (node (lf 13758931085) (lf 125351037042740) (lf 13758931085) (lf 13758931085)) (node (lf 1080994217999302828) (lf 1103463281961631756) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013723795) (lf 125351036878859) (lf 999900283486847014) (lf 12013723795)) (node (lf 132504104607919) (lf 8043735265026314502172) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151126) (lf 963870381587365942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577847487) (lf 134703731900490) (lf 16577847487) (lf 16577847487))) (node (node (lf 981871590588432522) (lf 1035945571099918422) (lf 972888577166475338) (lf 981871590588432522)) (node (lf 532525) (lf 125351037042728) (lf 532525) (lf 532525)) (node (lf 999920078253867210) (lf 981902372551442490) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 8781388844198808289288) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 891789699013197836) (lf 2483101701)) (node (lf 12013854883) (lf 1080969471201902616) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8486484153190006341676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 131949449314376) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6346382602072256233604) (lf 85770967089180) (lf 828753601236353050) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 981870486713958428) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107962572) (lf 1008922871206674484) (lf 16107962572) (lf 16107962572)) (node (lf 202317723713584) (lf 134700107366420) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 954848892909928580) (lf 1026920777309929483) (lf 972870984980430890) (lf 954848892909928580)) (node (lf 100067571941522) (lf 1080949680529866780) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076798002144061571270) (lf 963870383869182006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 134703731245130) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 819740897712504856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292335) (lf 1035945568885194792) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 126450951569466) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 882806691161735176) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 6493992585651732906004) (lf 13221798021)) (node (lf 125355869642914) (lf 116556286296088) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101532535098123534404) (lf 1035927976698888244) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9076870067985174806694) (lf 1008923971389489238) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 9328558120) (lf 7305793446681575456800) (lf 1302667)) (node (lf 3288719403) (lf 8855256896282189807644) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 119853881704500) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 1103489671583268896) (lf 2007251) (lf 2007251))) (node (node (lf 118209782210711) (lf 123154631229498) (lf 891820490707484740) (lf 118209782210711)) (node (lf 105015777091735) (lf 117653515960360) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 1008911876090232890) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 5903624711100845686792) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 4832165912) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 819749693805723692) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 8855392024062220468288) (lf 14967070879) (lf 14967070879)) (node (lf 3342661) (lf 8191327221019652587528) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 7969876226739257507860) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 85765396955164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119860392116362) (lf 105557948629044) (lf 119860392116362) (lf 119860392116362)) (node (lf 57731139051561) (lf 1080989262948466788) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187981) (lf 94567328596012) (lf 882806693040783396) (lf 1187981)) (node (lf 16040452267) (lf 7822284264148849655836) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 8053932084) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 1103512761596231716) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573011789929414664) (lf 116553870278667) (lf 7969885257028256448574) (lf 10330573011789929414664)) (node (lf 12886417590) (lf 126450682773544) (lf 12886417590) (lf 12886417590)) (node (lf 123159866687700) (lf 954875276826345530) (lf 123159866687700) (lf 123159866687700)) (node (lf 3490073) (lf 5903651732698609958920) (lf 3490073) (lf 3490073))) (node (node (lf 53328528777241) (lf 3892740120) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734143692867) (lf 7896026213243641315372) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101272225) (lf 1008922871206674504) (lf 15101272225) (lf 15101272225)) (node (lf 3391821) (lf 7969660049559096819724) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 6272568601973985820684) (lf 548869)) (node (lf 87046200935750735069642768) (lf 117653515960344) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 94562832302124) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 116556286296136) (lf 7181492323) (lf 7181492323))) (node (node (lf 79174032212100) (lf 85770966892555) (lf 7969903248337021779988) (lf 79174032212100)) (node (lf 22542605918217) (lf 918820090991149084) (lf 22542605918217) (lf 22542605918217)) (node (lf 182524098150412) (lf 1008911876090232884) (lf 182524098150412) (lf 182524098150412)) (node (lf 61030076604459) (lf 1103469878763061256) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1319057) (lf 105557411659787) (lf 972867686445547556) (lf 1319057)) (node (lf 35737416605737) (lf 864776897476165660) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 954863182198292534) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 134702523826218) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 123154631229512) (lf 891820485338775620) (lf 85231410240267290920763402)) (node (lf 1573049) (lf 918839882200645672) (lf 1573049) (lf 1573049)) (node (lf 1794139) (lf 1035940071326974010) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 7231844327605877866504) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3318163) (lf 747674510937079820) (lf 1597575)) (node (lf 1008911880453079184) (lf 117653516009496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 954857684640268332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260036) (lf 1080987063388209224) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 42334217805837) (lf 116557292929048) (lf 1071957876451164182) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 8264916049926136627228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854107422429315212) (lf 954875276826345524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666798638) (lf 1103489670241091596) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1220629) (lf 9060565044) (lf 8191237165519779430438) (lf 1220629)) (node (lf 864788446912544912) (lf 8265105201110486532124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110881943) (lf 1080963973643829302) (lf 122610110881943) (lf 122610110881943)) (node (lf 16510599358) (lf 134702925938750) (lf 16510599358) (lf 16510599358))) (node (node (lf 1946378261) (lf 1035951068658057312) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 954875276826345512) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 117655797940282) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 7969741112153366380552) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 7969669061156398088212) (lf 4630683653)) (node (lf 1351717) (lf 125351037042712) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 94566053920812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526567) (lf 8043744303011894837332) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 864776894657298443) (lf 972862188887408666) (lf 253969)) (node (lf 95119232770189) (lf 1080949679992504348) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 116556286296116) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 1103490770423824406) (lf 16175177905) (lf 16175177905))) (node (node (lf 1237015) (lf 1080963975456096310) (lf 7305793455477668479024) (lf 1237015)) (node (lf 1499191) (lf 963864884028997672) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1008906380142968886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 5460866824533992112136) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 963856087935844376) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1035951066443415592) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756520478) (lf 954868679756546112) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3424567) (lf 7305793433487435923464) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3473779) (lf 7969741118750436147220) (lf 581639)) (node (lf 30239321546787) (lf 1080981565829988376) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829174317131) (lf 4832313396) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642343) (lf 8855473100950141190230) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 783713206245867654) (lf 117656804573224) (lf 6494001601647080685604) (lf 783713206245867654)) (node (lf 4228243499) (lf 954848888547131420) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 123152416636980) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 134700912672800) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551422750854) (lf 7114014731) (lf 972886383511928902) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 7113965608) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 105561169854522) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326223) (lf 7305577260705321746440) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 131948911853592) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 954857684640104492) (lf 13624713411) (lf 13624713411)) (node (lf 193520556818520) (lf 8855446067257749012544) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293511) (lf 5682263784414951669772) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3359063) (lf 7305604284502109274124) (lf 548875)) (node (lf 87046201075363972785569808) (lf 126450682724376) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 97926681115941660810297348) (lf 1008900880973905964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007363) (lf 1035945568885194824) (lf 15504007363) (lf 15504007363))) (node (node (lf 9664798852) (lf 85763786211335) (lf 7305631311597431685142) (lf 9664798852)) (node (lf 57727112241161) (lf 1035913683047612444) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980237) (lf 1080969471201902644) (lf 13758980237) (lf 13758980237)) (node (lf 1630361895557480490) (lf 1103486371437723656) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812111379) (lf 116557292929076) (lf 7969786164642314584102) (lf 1812111379)) (node (lf 62126769446953) (lf 963856087936204828) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 1035927976698921014) (lf 1761367) (lf 1761367)) (node (lf 206716307161192) (lf 1103490772168654896) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 87421711769747) (lf 9329115208) (lf 999906876395864132) (lf 87421711769747)) (node (lf 34638576050203) (lf 1026926274868150312) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 963886874261880890) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 6125057697579801018376) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3473761) (lf 792710507210866700) (lf 1335443)) (node (lf 2885984291) (lf 126450682773528) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 1080958476085690412) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099008066820014244) (lf 1080989262411497544) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95117487743109) (lf 123154362794008) (lf 8191246163922941165590) (lf 95117487743109)) (node (lf 95669055742090) (lf 819740897712701468) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989319) (lf 1026932871938015284) (lf 6375989319) (lf 6375989319)) (node (lf 16175194287) (lf 134699570495500) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 8053489675) (lf 972868785957175334) (lf 46732801187861)) (node (lf 1080969475564880016) (lf 981870488727535644) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609976631495) (lf 7896161326730020814902) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 1103503967650562116) (lf 3187075) (lf 3187075))) (node (node (lf 1946329101) (lf 1080990363735162982) (lf 1946329101) (lf 1946329101)) (node (lf 11732417495893667069982) (lf 963886874261880872) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305045) (lf 1035951066443415610) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 7305676339897124077576) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3506539) (lf 7969687075554907602964) (lf 11074084997)) (node (lf 55528894308389) (lf 112158239719448) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745223) (lf 100060390408244) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 981901275053113428) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 954848892238331932) (lf 7305676353091263610912) (lf 647199)) (node (lf 130303739076749) (lf 7527091322972686172188) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 1035945568885194804) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 134702523695130) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 9328721978) (lf 891809490222497840) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 94566053412904) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 1080963973644107830) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 6272523563778688778248) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 1035913683047514136) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 1080989262411497512) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101321435) (lf 1035933474257174592) (lf 15101321435) (lf 15101321435)) (node (lf 3244351) (lf 8781532959386884407304) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1630343) (lf 3408249) (lf 765693307493105684) (lf 1630343)) (node (lf 30239724199971) (lf 123152416636952) (lf 30239724199971) (lf 30239724199971)) (node (lf 99739700883462732043010058) (lf 119852807700532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 1035947769116541018) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473613) (lf 126452897726504) (lf 7969759141945038684196) (lf 3288473613)) (node (lf 7449600047) (lf 1026906483658801180) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 125351439925300) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007269) (lf 134702523777060) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768329) (lf 8053538827) (lf 111063023288394) (lf 18143619768329)) (node (lf 135802505322647) (lf 1080963973643681832) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 119852807815226) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326229) (lf 666607518621007880) (lf 3326229) (lf 3326229))) (node (node (lf 14966841503) (lf 94562832187416) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 1026915279751774252) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 981896874993221704) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490121) (lf 6272559594774731063308) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 7305631306099873546252) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 864791188308672536) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 1080958476085575724) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 1008926169741606984) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 352267) (lf 94567060045848) (lf 6493992586751244533782) (lf 352267)) (node (lf 57727649128457) (lf 6715389547731715719196) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 117653516124212) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 1103500665089097736) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 119852807651339) (lf 891813892429758502) (lf 12013707411)) (node (lf 91882494649641645491159056) (lf 85769960620060) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641372183) (lf 864791188845625398) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 134702926594110) (lf 2007261) (lf 2007261))) (node (node (lf 8043492070650799079562) (lf 1035944471588290644) (lf 8191327255104513048646) (lf 8043492070650799079562)) (node (lf 483373) (lf 117653516124200) (lf 483373) (lf 483373)) (node (lf 122610245066955) (lf 116555346772026) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 7305649318299359805448) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3391845) (lf 7305793435686459179020) (lf 1089541)) (node (lf 12013838499) (lf 963875879145439256) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8486466138791496826924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 126451891093576) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293049477) (lf 131950455947288) (lf 7305631313796454940698) (lf 95118293049477)) (node (lf 26941055131685) (lf 918820090991247388) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101173905) (lf 112158239719476) (lf 15101173905) (lf 15101173905)) (node (lf 62129856913457) (lf 1103489670777962516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670547) (lf 918834388870463542) (lf 1071957877793341482) (lf 117108525670547)) (node (lf 3959873587) (lf 8855473069064303984668) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 954863184614424630) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 1103503967784779846) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 85764591550488) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575607) (lf 1080980466318344232) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 125351439925306) (lf 14832803997) (lf 14832803997)) (node (lf 3260721) (lf 7969786148149640167432) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 7969714097152671875092) (lf 13221601413)) (node (lf 125905692565667) (lf 1026937269984591896) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 981884780365135924) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071983720075411622) (lf 981902374564741206) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 94567328481320) (lf 909828290536620064) (lf 1187975)) (node (lf 1062944631225090188) (lf 8412535038512355262492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 1008926169741606964) (lf 14295916739) (lf 14295916739)) (node (lf 1666396739890462770) (lf 1103472079396962336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279781031942) (lf 117657073008698) (lf 909831590682116158) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 4832264232) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 954868679756480570) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260685) (lf 630578721601978376) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 3489988632) (lf 4228112407) (lf 4228112407)) (node (lf 106115221553312) (lf 126451891093544) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321375) (lf 8855355995265201438784) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 891787499989942280) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 972878684514615316) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 126450951569432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981896882577490058) (lf 7114014772) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129454227497) (lf 8855473108646722584676) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9731940489) (lf 94561490010123) (lf 7969786163542802956324) (lf 9731940489)) (node (lf 16040468655) (lf 85769960505372) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530389) (lf 1080990361923141684) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 1103500666968145956) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233365) (lf 1080969472745799744) (lf 130854232637544) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 117653516009512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048137830297584074776) (lf 7114129466) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3277079) (lf 7305586267904576503816) (lf 3277079) (lf 3277079))) (node (node (lf 53328528793629) (lf 94565113888792) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 94566053478444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 112158239719496) (lf 15101305049) (lf 15101305049)) (node (lf 3293515) (lf 7231790286609372577804) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 7969732107153134878732) (lf 1335429)) (node (lf 864779649745649808) (lf 105557411708952) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276964839618) (lf 8412580083304722071596) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603338648727093284) (lf 119854821228616) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1400971) (lf 9328607256) (lf 6494019608349008805910) (lf 1400971)) (node (lf 32438747504683) (lf 7527046286976412385308) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738445) (lf 126450682888244) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 1103464381473275916) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 125353654517812) (lf 101166210678822) (lf 14161207443)) (node (lf 106114751766673) (lf 8412670146501176623132) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 1008906378532159542) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577716415) (lf 134704671424600) (lf 16577716415) (lf 16577716415))) (node (node (lf 1286173) (lf 1080981567373705302) (lf 1071975465952804952) (lf 1286173)) (node (lf 532509) (lf 126450682888232) (lf 532509) (lf 532509)) (node (lf 999920078253867162) (lf 1008923970718318650) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326247) (lf 6494001586253917896712) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 972854492306014220) (lf 4630585349)) (node (lf 15235080355) (lf 105561169854488) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 8486511174787770613804) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 954875279242330188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7526974222789667537028) (lf 85765396856843) (lf 972878684917268506) (lf 7526974222789667537028)) (node (lf 3288702989) (lf 1008892084880834588) (lf 3288702989) (lf 3288702989)) (node (lf 15034056848) (lf 1026937269984591924) (lf 15034056848) (lf 15034056848)) (node (lf 202317723664432) (lf 1103469879702585366) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 116558702747794) (lf 1026920779927552054) (lf 909828291610361904) (lf 116558702747794)) (node (lf 3557187621) (lf 94561490010152) (lf 3557187621) (lf 3557187621)) (node (lf 8191327264458147414166) (lf 8265123229802647207990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 1103503968992739416) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084564) (lf 85765799510040) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819292319) (lf 117655797940264) (lf 12819292319) (lf 12819292319)) (node (lf 53332690034775) (lf 1080990361923141690) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 891813890416492552) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7969732111551181389844) (lf 1105927)) (node (lf 1026915284114751620) (lf 1008923970718318616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098123534344) (lf 100062672109620) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129454243941) (lf 8855446079352376918102) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433739) (lf 100059182333963) (lf 882793494874718240) (lf 1433739)) (node (lf 3288719399) (lf 819740902141902876) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 1080983764853276724) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 1103490771094913056) (lf 2007219) (lf 2007219))) (node (node (lf 819742003734659206) (lf 125351036928011) (lf 909834889216999492) (lf 819742003734659206)) (node (lf 135802505339063) (lf 119852807651368) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 1026926274868150330) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 6124985639985762959368) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 116553870016536) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 94561892728876) (lf 5033746499) (lf 5033746499)) (node (lf 14967038111) (lf 954868682172563520) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 972852293282758664) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 882786897804951572) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 819740897712603164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 918839882200645684) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 1080990362460094566) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715081) (lf 94567329103916) (lf 891813892295540772) (lf 10805715081)) (node (lf 12819226791) (lf 7896071240443822080028) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 131949449314356) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 134702523793446) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573015638421454856) (lf 116557561364552) (lf 891817186803892286) (lf 10330573015638421454856)) (node (lf 12886417590) (lf 7114014760) (lf 12886417590) (lf 12886417590)) (node (lf 123159866687700) (lf 963882476215304250) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162395) (lf 828747002958528520) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777233) (lf 105557411659800) (lf 53328528777233) (lf 53328528777233)) (node (lf 55530505150531) (lf 8264961094718503436332) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013431976714764448) (lf 1026937269984591944) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457357) (lf 8191020978444014092300) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p39538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc254931aa65b03cc257863926354cae06987610e9201fa994c5e3097d1d9e3b380d2a64f21ac39953258a021612991c06102de0542990c68708e54c7e1d48204a63b0d1c13d531b852e114c39ac0610e694b360b792cca6331d740695317a47a09ca984d30901a5218e43f88630dad4c5602c813aa6270184143803d00f54c463a487b4a61f05bc078828b05be4932986c061007e116403e530b838e036407286a9075e1ad41e1832ea49b018494088270f3a09c4008800524994a06030874d0ef24a02936d26d04e94c263b187d190a61f42983d2710f05494e00b80d324a61cc23d6c8270f59496604f9258a5db08d4976530580d607b42938160a5f7074c04a92fa8fb721ac3ed5303846a0b52980c113247d4bfe1ea83868fd31f543f452fd836e47b297dc3ad030e4be63e992f7904e1e1a97ac39515c51e563ca80d2a5e7015416392f1846a096a977c75f01a549561c780d324aa061a962c09f25894bb604f82c105614bae9508204a4c708cc93152af80b24aba974c11300d607ac0af52e780c203ac054807d25cb1d243aa52e38222053a151c38f05454b8626785bf0b1948c60369230a5bf132c27652dd812e0a8a95ec39b18cd358e95e8d62a5b70bcc07352d9822a0712968d2d118ed4b5e1cb8c76a5ab0e5460a52d385e20aca968c39319194b3e1ca839b1ac51f2e43f87caa59b018407881cb040a053c965d2710f1d4b26518839314754746034804d23a11d663d688270eb14b1e07d82c9064d2bce1ca8af2a523026c07d82c925214b1611d82f905654b0e179827a8f47217c3d147418e82202a918c2f324614b068ff85e8a57f0e5462f52bd872a323240dc87f10354aee93887a890e321cc43847658eca034a402c87f10094ae65bf839516cd4ade1ca8b7ea56b086c1ea52b38cc246ea91ac0f924691dae3b5887d0e8d4ac6073801b010d4abe119825aa55b0e5454c523f80d607ac91f47a590f61e92955c04f010d4aa6034810301194a9e0f780e6a54b08c431d8276a54721ac3cc52a18f1e1d264358748a53f0684102529380ca0a2c949408b80d20134045529d82de081294dc06301a649bc0ab5299820e17f411352978f4e49dc18a5295809a4762949c03b00f51d4e43e8752a4871b5c9218834a523015405e5283812e01941189283054a1e5c947c87d0f4d49b69368798a51b086c1eb528b80ca4a0a934c1c90346034c05587958eba21ec3a8473d81de0af418a47398fd2034c39e87668e5f1e543ce872f0e721d143f39268a5131d84069473581a61d743b0872f0e6a1d143f19269a4d201fa943c86b0fc54a163ce88270fcd4a0e1188272a50301ec001814ea4ff013c2a2527d820e039a93dc0a9062649e63a9927790fa1eca93ac04d010949ce05080e6a4d749ac069527190d61dd2937c77524db21ac3b0526b8ec647940a747b98e721ee2934c007086d48d604d81b724691dc643d8770a4cf018c01e80f102de499603d923781a648dc3a2526385fe01b41ad827a8f0b214c3c2526180961512924d2490f29497e0e8814ea4bb21ec3ca478190fa1e0292dc2d505b2027c17d9259846a0aca3efc87b0fbd495e06992558f02494e43e875ea4a31e2c1034199813a0662927c11302bd1dde3bb88530f3549360a7807b24971dc4924c87b0e89491e3c6924590fa1daa921c88110c1099604f8264a4831ce43ce484990fe212291fc35d02bd48f63ce80d30e721d92132c2fb055d097612e801f04c9067604e819ca47708c4138419d8236067291cc31301a61ec491bc87b0eb948d602980bca46701b417f9231846609ea42ec50102811cfe39f885ca45f0084019825aa45b0144043408981ee0222915c09d033948a635587248f9315ac33f92028e871d0c3e4423d847a08fc37652098b724822913c80b0e221d063a08876a44b07f42f452238dea19b4386522190de1eee43f87baa43f478c01a521d900e13ba3e1c8810f85486e26584eea43316ac38d5217829a0d42432c8650dad201e43988068efb1d043be5215900620664408818a4272064440886c8a37146c401880f9102203a908c3d5241f0c9418e80e6a41b00bc0188612a417090c17e82aca413085c05981c0a40f1bfc2ab814d0a390aae17d82aaa40b0be415652038e1a48062f391ff90e221cc41651fd8d022d128fdc54d23f3132427651f7803a00c421051f58a6e14bc09251f3822e04ea8f8c3ed08ed47be05083ed08f947b6089813aa3d70c543ca887b0f6147a60f685370bc1110603784430e0e11028f3c7e523cb214c3bb51e3846e08e437651e180de110a8efc06f08814776050847ca3b7078c2f051d981fe1512410c87b104108a6089813c844708a406c8222a3af1a6c38d51d58bea13128e9c06923a30404044454580d2022223bc0a108ed14fe2a286e30a7d473e2fd871aa39b17b438d51cb83c608842f7871aa38f02841f391c6a39301bc1f28442810f01a40818086a38f122423b51c58d36470e36e91c18b721c6a8dfc2fd055d46f611d82aa8d1b11ac34651bb8e1e186c8dcc86f106f21fc41b51b78dba1a6c8dac5b10e3546ce2358590a34b193c8d251b18dee157438851af8246065a8d6c6850ad61c4a8d5c6f90e2146a68d48393073e2bd28d4cb09073235928d3c4d709b200d28d2c23b05f20a0a8d1c5bf099e162a8d0c43108b9) (ReplayFast.packedGroup 6 0x4f7634a82d6a7b70bd40f79336a7b31a4c8e053d783de4dea9eac3db08694f4e2878160a7a3017421053cf83d601ac9bd53cd8c6247829e5c1610062477a9e4c20701564f1e3a9878c86df0dbc1b486eca78b0b7c31b86b70d494f0e29b8444a7831db43aa538d85764e329c4c7490eda49c49c4807ca71703d40d4804105724e2a9dfd1e304c14ef60198422a59717942898207259605428f5c2df0c6e1adc8f58272a77705443b88768a773145c0ab53b7906649429dac4eb02694ece0cf813aa74b4e941e053b18a4e05929d7c3e5088d4eb6012825aa757143c3188446a7530b3c38d53a78b6a1c6a98cd1e304c51ea698c87a8a74b0c0c39153a387920df29d0c4a101814e7e3818722a52f0b7494b82a4a73b20642c5539b893e1c6a9ccc77124bd4e5e08881c90eaa1d5c9388791029e08141a3939587860f029c9c3e508454e4607e849d01814e3e1f28424a71b010c117938b81521d641525389826a15340a85387820e08829c2c1bb0e354e0e2d88224a6c70fac1f486eca6ab01ec925925ea6930f04181932f8e06174c391532d809a151293dc2df050a49ea991c1410b6e070293dc0ef00860af493d5321820e12fa98dc40109d94c669519346a62f05bc92f530f872a04ca1bcc70b06e50dc61b886e506f14a1694284368ec301b43b0530983b64c22985c4b3261549ee049927aa5cf024c9aa52a580ca4c5a936c06524d949a60769268a507026498d527585be4cb2397c0670e5d499e0e592668f3301943cc42a3812e0a8a440c099264121fe04c934890fb12cc2e5487b80ce4a92439c09325cd21ae0e5936290d301bc99b486783964c8a432c1cb261d217e049932e90af0b94941485580b2096a03fc06100fd01ee030807a81030184040407d80c201f2041c0610105061e04a818684e3019413840ad812602b2152c0970549062604a8188831b02540c6443980ce10e221bc067086d02a604980a888e30264238443580ce10d221ec067087910ee033843a831702540c5427780ca09da139c06504e509d6032827482af018c0ab415180c605420a9c06302a505560318154829f018c0a7446f813211ba055c09301550aa604b82a888e7026423942a7812e0a9a429c06b24e921464398864908721cc421481190e620423e3c8730f8d20e643988388ffb21fc3fe473390d61cca40ac86b10291db6435876c906721ec98c472d90f61cb23f8c87b10a11f5e43d87f08f831f5c3e04831906620c2405c8331015200641988008fdf20cc3f7484d90be2132422c85f10891ffe42f87fe8fdb217c3f6483b90be20ea39dc8810e75211e4408846907f220441f47d58faa215a414c7d510511f763ea87dc904f209c42a482590a6209240bc853102d1e4642987908e6321f439847d990fa1f623c9c87d0f251b5e43486d690c3219c36b473b90c21b5a00bc73b002d1cde39b80168e671ccc00b47318e62005a396c72d002d4bae078806125d54e061c781d305ce0eb29bfc2fb05654d1e0329346a4bf0444031925ea6eb07249ba52c380da4b0a905c09f2415481604f92048557027c15551f380b247ca8eac10723a9031604d80c48183026c06046298dde18a28d2c06d234909ee036827a88f3028423c428380da0a0a13fc06d04fd09f6036827c850301b414042b3813e0aca156c09f05590abe04f82aea37b027c8de42b1813e0ac2283c6f10a0d057e035815e82cb01ac0b2416780d6059a05fc09b017d02f604d80bc8187026c061416380d6058a0b0c06b02c1189e37786268c5f1bbc317462b8dde18aa316c6ef0c591436378850c8a131bc428445058de21412285c6f10a1546be04e91ae832f02740cb4195813a06520cdc09d033511160378444a5a7027c969537d87da477a8ecc05123b14dee18180e6a6f305ec10352eba5d601ea9bbc1df249f01ac9275375812a043c0d08186a52703cc94953738d2e1c6a9b8c06b03be057a82ac69b05a5406680c81a303423fea80cd019034a415293bc2e101ea0f1418947a7a4ee1e9a971c1d300ca0d2c971536f8bea476a221c0230062110a984c5c302ae1de43e983b08b87170c98483b0a6db17f4262536b83c617cc11052f78be6088a223c06f088d4a0608384c0a4774a043e9c8270fa51e7697b879c8f330bac0e9838f24760ec43cc886b0f9d44fe89f828b1f814da688c834b21411fe63ea87f8a6cf0404073477f90f61dfa9b2c09301de0af402180a8a6c704340b4814ea6c302740f49336a6bf093c8dd535d83be039a9adc033084d46fe11982608ec7027c8df40d38ec6034a044c04b00d202229acc04f23b1474e02791d2811b0364070808ca6af04040425327802e4c9c3aa4085804a007c04253558f2a02b29a9c101263b01a4046477580964762047c051011d1d8603080d300c21d844358775263a053a9a8c3c504094d3e2358b98a69b025c94d534b8fbe1d123afc0d30fe61d7a9a4c3df264149b693680d2a68f0b9491d534582124d029a1c7e10fe721f43f95341813e0bc4073447b814211ea3aec06101a61d7443d874500fe001498b533f8646039a937c0d324de05423f1c0d30eba1d8443d886b0e8a1f8c03e800708694cf608492daa67715e421052db80da4b6a99cc2f7266f042407353358a1e4a6a999c34b24994cc61a5929a88fb0284159803308f94cbe01c80aca637)) (q (ReplayFast.packedGroup 6 0x5040e155758d221c6a825d0512096068c7f9555f8b4e557aab9c39511f155c604d801b013e00ac13082d6aadf0e54496556d8136027c16a82d10d3254f2aa0c09b013e0c84aa0556b8e320b52aadc09b013a556aab4c3a11209559e2d78579294d559625686a92ac7209c3b255618c0a186aaafc0a1013a173c2d0555d8d021c3aaadc5b304360702aacc69904c1555e2358688aaab19dc30d554d88d6162a467c563243522a6050809d0b525532449c893119e226c09788a8919f04ac09489129127224c460812d119d485e37f9216aaa713242a884eeaaa354dc4b8554f8c0a0a84235868ea647026c014801b013a4c8c0de554d89aa168aaa5c7190381552600d802b04b5551e01c807aaa8b026c00d809f00561c6caa1d45705ad550634a82d4a8c312a4a30553f85ae54f600d802b04c121e6050809d09b617642d243518df20d423a1c2cb06550d461a887110e8621e2a9dc5d30bfd54e601c807d25ca217aa9bc395126154d601480dd02bd1af618286bca17f037c06a832aa037069480d47398e7210d2818d077217e0694818553388b20a5430b8b9caa634c34a97d24b029d54b61799342974f2ecc5d38403172954ae12082430dd954a604b82dd0ec94d0e119827c88e712a41ef843d268611caa93c10909851cb6032822d0e59549608283cd064d548e25683df0c7610f2a90c63b0875547e088926eaa3b11e48ee85ab2981546e04c84ab1065546614b911eaa2f0bac0ed9288aa2b05cc0aa551383ce0652a88c1052a1f0784073550d820a078c073550b846a0ab2a84c1e105ea541e1e583c0aa0b46e438754fd80d653f2a81c6bb2a031cfc43a5149a29210d2a7fcffd02e63f92a7ec06f0a7d0fc629283f10e4619148f054fb8b1211ba3acc2b90eb1539e087816b29cd4b7602c81408eb302a43ac92dca9f3193c141538d85ca1a1c9c654f78d0e11c2a7ac1d10222061aa79c2f5064d4fb697280a8a7c703ac01c93e30bea12fc0cf93eca76b011c9da46a78d0e1a9aa78c09f05f6039aa77d1c71ff51dae22b84eb0ed601f2a76c10d02223f9a3b5c76b026953ae25094baa9d30484915526f80c649baa73c1d1030e4c1c0a854e580ba00d2a71c22f05764b72a70c60f29bf1c2437654dd863e1a6c05a82d48f4f0b7418987a725b9536e16e822f056e0a92a6cc4b10c6a10daa6bc1e50236059aa6ac5250889534e0f382fb07810cc607d80c086530cc406d8328a9a316e405d81c4a99f533ca688b6b0cee33caa68c6810ce62d8aa67ccff16d219ec67854cda7b60f5aa65cae7073e355aa64c6030c35531e264854b09dd53162d7871aa98716bc28254c189b6167a0a2c115032904fe0a2801d027d52fe26a8504a97b0fb48f044298c3220e4425441f883e008421454bb81fa0302a5cc3e7084152de2d484d50a0d52d640288370c321b4427654b38dde1c6aa58c4d50a1552be20b850aa95b15ac38854ab8e16151aa54c4d30a110fa637386290c4e01741f48420a94f134c28354a5882e18b2a51c21b07a51fee42387faa94320ac2f3549f81b20652a4ec60d0069487690e881ca93721bc3885499840617aaa4bc1390a155256306860b0069524e2b084ef024e07140f985eaa92313542ce533f86364cfaa47c6af28fd523635780e68427086410980e6a9170c0c359496386420f52491c923072a258aa44c7ff103d51f604c809728f9521e438884aa90b07cc1ea5483a5c22074a40c8710e2151fe25d80e6a8fb1814347547b899616423f3c0650fce4a1c9209479a51200341395477813212b44195475813603e40735473803a096aa38c5b92412039ca37c09b038151b62d585a2a8d70f948ef53c7840a4f1c054546980ae02faa33c38f0761519602c8260a7c7041c9f154638ea61f82a30c3df08a6517e21b945da69601faa2dc1e324f951660d480a8875b0b841e283aca8af1bbc1305455807e03cc14b845900fd514e17083c50eca1f4c1d6545181de120402280aca89f03bc240804525cd51362d981c4a89700fc226843722934d2c03e5147a292453422b9146a29311342289148a893012c05f544785ee511636286b2a887079408d8194a8831a6c253543f8e061c92a1ec0a9278e081aa1dc101011d50e60f2815ea86f075c1a5814ea86b136c2d385cd0b3950ce08a81dd286306c40ca542f87ca50b629b91dea85706540cc81230b394a5e15b822f252d0d96295816306ca477aa14c69b284f17dc38d542185ee5082a12c6450c961bb2a11c52b27955086362832ea83f184c3765235820a48d40db8053059a02fc0a2941d8b6a506e378871aa833026c0e154178b6e1c6aa0ac7050e450d961ac836526d30fc41f786eca4ab025c1739254a493492413952e386964b8c3bb8270a2af4da48ab5413a6c61082a08c4d30a094e8616693a0a81f214440e858aa5774aec154540d85ea04141e58326a817132c2c5540985ee1c92a03c22d2626492413854058796435aa01c3e50a56477aa00c06b03d6039a9ffc5f5044d4ff638185d30e4d4fee03e93f9a5ca02aa8f6c05923d94fde0f6815ea7eb0f1c1e053f3803a1512928c77124a14fc60f582f5078e0d741e053ef85ee0c9a9aec06b26b94fb623f80aaa7d71b1c38d53e985d24a229f3c105097e130436391cea7cb473c25f53e38bea08929f0c6930e354f7e1c781d3030d) (q (ReplayFast.packedGroup 6 0x35c226845308a2577c8c58f31097e56949d3d3a70b09577e228865b264a114c06b84bf093256947a0871a8cb7035c32d844d08a63adc83f8eb9897e5694487465b81ae01bc75c9085097e569422c890f20f5195e32d86e10cad57762da94a6abb748043894eb7804e006437886ef084a3ada9e0d3c108b611448b553c1a2ce114c8b8515da2ba1164226916aa2bb45742299160a16f06a49e0500fa01e42dc0d29016a01f06a40d0900e93231bbc38d86970d222642829c06f00d6423c0b59052a95f134c2da94aeabb31c1caca55d78ad615b445c55d589aa1782ae9c3c9044d574601380190d261a4421155a18e025682ae7d2c10e25573601395c6ab970f7c237551f83a2547aae4c0e1004647040cb4f7d8e0656ea7a5c5a90e353d267a48f4b034a3df27a4c1a903423d229e0c0ab278204d2ae3c69308f1517e00a800528bd57163488626ab87180c30c55c186420f5a4a6c3951299518ea3180aaab7f1a6438d55bd825a13d24c0c3351301512e1ed944a930b0a141438fb69303180ca6486fd248522864508985133615b44c049858aae156c4c248a1915e22842a988aaab7701bc03584d30a8556e60b988aaab6f3f0c0b88f72ab6b05a47b955b3ab6605bc0ba9042ab6741440b5908cab6309dc3bb8156ab5f008c00c8140ab5b569438d55abab4a56a627f871aab4f035c25f93a72b4b035c2628693097d24564c9812d12293ee61428fb8ab47006401286970d36098aad0c06f00da1aac32d490f89321c6a44ed5951165226644c8395113922f645e890eab3f16b438d4f61a0e63d841479062ab3b01e47c2559b916a228421888aaab330a2c14390f2ab2f1a64317559580de01b4ac9c6090cb1564634993a6875b07341d6558f85be4a92397c72f04e556362d681c4ab170f6c2248434aac70bb413955578042009c0168033234e142298dc10f034a06226eec7050e49375e17180ef251116662cc922a9a9f08f413d4d3588e21a9441387f69a5b0e3c15c8d2d030e000c00887589a5b1e1c3c287ad0eae0a8c00280a89a3316240c6475985ba1d6258fc1d10222055a4bcc3f50dd9250e2cd91f090af0b9413b431180b6108a0a2c1b502890c360eb815686130264343823106124a9413988570f3e0c343ea86a486130c2415287af251e1f5497783110d490c2618583092ac61a92403c6f91a32174c40389431aca25de1cd8c789287440468948079a324ff437c8399100e16cc56e83b72351201e1cc839312f20e5468c85d3265e4ff437c8807191e0c0c88083bb12865622403c3931a324ff437c88071a5a0edc6eb48078df234649fe83930de6378c58f86cd0d9625dc42588071a6a159498d497992f2556c4694d359a4e0edc6e94b1f9a6a0edc6ee4977a65e1a7c2e98b1f12ee4404aab8d4eab1312dc073557d83825134ab9c115245537b61fa84789bc7174c99793fd0af2559ca9d957d26ee0da426986f10a7a14148e486450dd9346637b8d189a83213440f4d199b4a0e546694977963e4ff499783030d3e25dc4bc8d19077e039c6f6868908d612dc6eb4b1fa65e1a7c9fe8d41076e378ca1a8b1f1bd93506997869f1a8250d46a78b1f88c61a224e6d5732b1227340968b1eab1304a40978a56aae72834560812b197d243e44888a7025e226245ec90f117a04b4466490f825604a4487556f80d6058401480e6aa6f01b413e802b01cd54d643788370c3152e635594058e021c8a929c6f50e192036269870b0dd91f0620284f51012203441d87c10c3a48863698344a2af101489fc6050c31440638283b70e4d426626d859d297a151a7e0c4030cf218624d7c673135e20ec30d86cb0da61c3c9108344935f1ef443a83450d9e1c3a4d6c4d50bea17f42cf9433296d25960f094f092c31014a5a49558e32251e0e081bf00a603024a0c6290c4e0174a5c49358e1614f2214c60508521a22482c6a10c0e1a22479c69b01760b52478c0570189222618286ba88d33e8488a844d222d0a6688591190d0e4482135c26b01be00ac13d88fd2a820e0c234894711ea0a644d7446984d623f4aa0838308d223c406f88f30d661a848bb446984d623f4aa0838301be028404f8469226a45bc35989ad0d0e45da234c26b01be23f4aa083830d66037c015827b053211a48bb47a19072216a234c6a112810a66136911e84d7052447e95412ade05241358681072a2372135d537029323f4aa0896d02922384340897082930524123889f126a23f415a83832a6a037c06a80a1013600a400d809f005609ec47094570a8a11a419e890504c20cd434c896905aa0c1414c826b04da259430487a11ee601e44a747a1920a227c444809b0052006c0a6814b12ae1c1c37684d309b625540a0895b025a3fcc235846d1ec603ac01c92e68533426c14c8fa102d61e843dd834488d3428488c8fc122ae44fc0b794048293227c444893511fa0e0ca9a80df01aa028404d80910036027c01582d70d361a6413d88e10a8a25444b489610292093c4824149a20243a480e90991f2a11a4233826b04ce052c0a480eb0072494aab4c12706894926924807e91fb55ccab488fcab0f22a44ad5585901e1472914c7012451560e126861eab03028404e85ad0b4155fe19e86ecaae70e5cab9557d89a6174c3818540aaf71a7c39446d78dae55e640584ecaaef026c014801b013a) (ReplayFast.packedGroup 6 0x239c4d483e1089a239c22995df0bfa13340b790de910705bc85544f1911a1c6a266c34d11ce113422989a90a2e076425784cd110601bc036805f22523efc8a586c50cae23548c844cd869a0f84473844d08a626a428b84af01ae131445581d90a92178c2bc88b9114e1c4c437880509e2133426581511d6f1714414877a935301ac855499f935215e44cf48e787c23adc2fb88e69d6f035c25f849911cf57447de43e187c2009c011801911ce16c42d985af08423edc0a18eb6a7671bdc38847418e8213b27dbc0230032050c03780691f6e3d9c22b907a9f6f11442248f6491cf0f841a685bd29fa035c25f849911ce228475bc06f00d23dac840844d20f9239e1f080d72bde12fa446c0e101ae06e411043e180d63adc7db845308a242cc1a683e11d6e239c7db844d08a611449d996010b7a53f48c591532ba222348e7816f21c94ece036912e9f6f3adc037806d1f6e44ac22d912c9f6f3adc037806b1f6e460e856845b21613ede1f08eb700de3edc8a38f0f2bf13ede75b828b069a16f4a7e8fb700de57fa822d5d107c52236257805f03b2145c4468fbf81e60a2c16f883324de1d14001807a91cf16f4a7e88a100da01ac7df845322a644bc47390b29f7f16f4a7e88a101ae12fc23f806f00da01ac02f8023003242048a690ad22560f8c07981d905be122424e91932076546c01c8751276602aa473c5170516239a7dbc51311cd3ade1a6806f00d23adc7e9806b1ef2145c0368fa707c23edc2de94fd1fbe0a344734eb79d6e574475b8fbd9f961c6a75bc06f00d2575442ec44f08aa3f1a1f0c06f00d20f8442e8f671d063dac22495f91ec921761f0885d089a114475b95f920f921761a685bd29fa01bc035904510ba42021f0c34d0b7a53f406b806f00d601a41f091831f7e3dcc7e18e8d08924fac7de84c52ba2473caf08f84a30701bc9e0485d8a2656e21f0c3e106990f8e1f1918308b6461a1f1c45707c50f867be83e08cb71134229845123150f862de871b07c217fcad243e18e36038c06b83cd27ce4fac34d832c869b0d341f0865b10ba57dc22684512bf657642f69188abf72174afb865b2bf5580e11892a4abf7113422895fb2c033f2c79655fb88a2114c226871b2ba2462aafbc3e10cb62174afb806f0bda57ecaffcf3523321164afc9182a5170b9494555fd891e11daafdc85d08b6115c1f0865b2bee17b403791871e7257e638d95d181ae126cae884c0a80f0a1ca0355f780de465c22d919aabd3075c99955d9804e0064281908b8b62108246ac63b116921761f0865b10ba035c037806911aa130484595e9089e115474995d91f8d57a684595e92ba91ece3c987b2abd33f2c06b84c12bb357448e655d580de01a4ad1cfd708923f32845c0d7098217b40348e9700de3f4c38d8fdf2ba2112c7e45083803252ec7f0c6950e3523561f0865b10ba420c46a806f00d23a5c74984491d212356037806911aa3ae675c8fd291ab422c25a93a7239a01a40378f9700da3e9407180d7004a1a6c250832b055a3d4c7da8fe1050a23529d3c0690892113c7e65185850a563a845c019004a568ca2b91cca1070f8432d885d09363f2c8e64fe185720af47c84fcb804e006437886ef08492176034806f1faa3f742278fe08cb70f841a6806f00d2196c2f88fd51fc2112c42e8fca9efb008c00c86f10281196e1f0865b08b2113403785f12335196e1f0834d0be2196a4d5c0270032109434b842090bb1404ad7465b80de008c00c865b10ba461232dc4532b5e14048c743e187c257a41a643e187c2196c4d5899b2b56269a4cdc4311efa266a83fc5b5097d3ae67e4844b1fbd26ae32d89ab132a159475c83e101ae131403680691f4e3f7cad08639134d3ae632d89ab132a15941f080270032269421284210dde1a5c48749a588a611348c543e18cb626ac03780691d720f844ca85650b0a3f4c8c183e388b246621f0c3e307c2196c4d58583134a01bc0348fd6934b19b433c89a72bb226921f0ceb901c2035c03783e1232e12fc2da850509a6575275cc65b13563ae44ca85650b0a26ac03791992b5619b44d34eb98cb60d344d588e900de140420b89a50cf246641f0c65b07c123a606b84be87c7196c1f1434d869a196c034806f1ece420c06b908508b642042f889ab098a19b4ad089a6869b035c1a6844d08a6114475b908920fe422c2f88eb887c722bc03c88e8869b01a47b68069069a113c7b743e1915e15c44d5434d80d23dac2f88069274d0d2631d82ed25124a1c21e801307c60f8494d834d06921c34af8c73b10d957860b885151155575e3a0870c8cb701a42f1865b2bae57849d3cf6b01ae12fcad280691d064e9aaf0d5d70bc6196c03780692be23a4cad295e11fa526c634f806f00da18d432b89b10d0a23baaf4c58509fe57a27e7cfe308963f3aafad2870879227645c871124461c4c37988b50cf22272af8c65b2be157ce3048628abe3569406b84bf2be2161437895a8abe301a4af7871b1d36113c74b55ef804600642da85b9028557b637386e10a853ee67dc8fa8abd71fbc43b55e9ab4a506aaf3c59b245549a604a9268abcb1fcc3cb55e385d64ccaaddc7072b7556ae06b95a10989196e32d80d700de577caf1845b08b256ac79a8eb9230556ae03793251e5256ac2c255e3abae01bcad28f3923325786ad48584abbf)))) (q (q (ReplayFast.packedGroup 6 0x9c00c842108fe1274055901690d7139c09a426784ce072c035806f039e42bc763834d069205d4093886b239a17b44ca9191038a2242435c06b00de01b484e817501e200ec06b84bf08fe42c422c828f215201ec24e874720161d4c4cc4267869a0d240ba80f10076038406b806f0046239c25f95a508fe267c76988d10e3616d42dc85ab0932065c8078887119a3d4c22c83fd04ce1d544cc903c84cf05d4078803b00de01ac02f874900f642c4938810d10d6099c3994f5381c60384037806b206e42a48618999021a4e5c3aa917924e250da468c12700de01ac37787171f963b1c7948ea9038a04340d490b7080a2342769c0d72b4a12fc037849d093e1c6c4d0cf2908b23ce24cfc0d7097e0d34037834900da267c812849d224a1164896499f80d601bc036909d021a035c25f847f02ea03c401d81a9133242dc3aa84e724e24e24433912b0a1e15ea473c34d069226843c78ed311ce1d240ba80f1007601bc036806b1ea64274780810d2712267c8954f5391ce05d4078812701ae4a4c9898f53133e22447b285b321053d9607180d700de534425a849d0656451a4cfc5f7133d3d4e0378019004a515c7794ed3869a0d240ba8127289a265444849ab80324eb24d0c5e3069a0d240ba80f1040e2656070819f004601bc1a4834d11ce403c0cb85a703522654ae8903708b240f24cac06f1d521c6a473c1a1033e01bc07080d70046006405f85b1093a239c0cb89951e52267a4cac0d7003202fc24785b100de115c4ca86dd1e6a17c42ce499581ae006405f85b1133d239e0378ed3133d0d360378069069201ac7498f77021a0d344738fd3132a3e240b481cb02a249c43c789ab0bee3d4c07689a09ea717dc2f1806900de01ac7bb81cb02d23a4c10381a9134126ae034806f00d63ddc1a4834d132a3e240e5810d02d205443bc87b90ee601a40378f8901ae12fc26286b513563d9402080471ea612747e34f6588fe1d4c034806f00d63ddc086806d1f4a017c4cc8f53093a3f1c2478f651fa23ebc1ee89b09ecb035c00c80bd056a01b403780691f4a3d941618f971f6a0a1416f80f5062926660d489989ecb035c00c82c7017926ae23f875300d201bc0358f771f1204340368fa5024e038c02f8025033e53444d58f53093a123c7e38fd1008e0f744d882ad1f5d26c604b82310e6126ae020899981da02aa4cac06f00d2239c7e98e9301ae26544cc84bf2b4a47024ccc06f00d2239c2fe8fd2932b038406b89938bfa0882473c06900de038406b80270032239c273855f09d63f1c21089951332264c2d88220933301a4037806b1eee05b42a480e10046266445588af1f0214fc2e68196932b239c2738027003201bc03484eb1f8e10842dc8993935601bc0348e930e35239e034806f00d63ddc0b6812711ce264c7a98e9301ae00644ca80bf017a1a6c9cd499980d201bc0358f7702da3e240d08890932b01a4037806b1eee05b42a48127114e22ac2db94a6932701a4037806b1eee04344c98f8103a24eec450499381c2008c91548e78a9201bc03594b7132614fc2e689950ad62662450c041034a04d244ac76d0f0513c601380190b5e422a1f0c1a927910d361a6806900de01ac7bb834907c23e240b488b900de01a47eb866d0cfe22d4ad088b6899b010407690b687c301a4037806b1eee17d42fe8fd50a263f4a1a6c50f00de01a44508fd30afa3a4cad3434980de01a41a683e111ce13341a495a5210a13c444a8f6689e34214ad280d7098a01b40358069095e3f647b28fa31eea3f3427881d90a2e3e1c8828fb30d8a26c47e751058c720a3416f80f50fce10f400780152b1d3f6684295a500d2112c44a8f6e9eaf16142c1899d8b6a134c2854349899a239c1f0806f00d20d244ce85fd1f11267603487438e8617f47c3474380d217f42258f8c86931d0c26688e707c20d340378069210a17dc1a48fc71fae01bc034899d13433d4c4cfd1910e3526760e780ed008a1c6c071806f00d2017c012899d0d8e1a5436095cd1f6a0ab47ec8fd105be3ebc25986370611267607180d700de01a402f8025098211fc34d848d055a3f447d784ab05ca4b9c15c832b1f690d261f088e7099a17dc1a687430bc601bc0369105230e15e41a48f7d0c72145c4ce89a10cae19fc360899e86930f8426690850bee0d348829191039e01ac0348f7b1eae03b41a4519181ae1284841d0830981461e47384cd00d256bc7b2844b1edd452e037806d0e0e1962882c4cd0e364216034802300321bc40a08e828693024c1f084cd069a145c25787430bc61524034805f1d363dbc882871b2b5e15e44d083491fc61b044cf87131f53540435c4f7d80d601a446acf7508963dea3a1c4cd11ce01bc03680691f4a3e8c2258fa8899b01bc03684cd11aa1164896874311aa116426683e100de42147be8894a2530d2c43251058046006427f813d0b66161244ac023003256a40a0474391aa116426683e100de01ac858907b21c605bc07180d700de22541458287229e44143638742815b0af4056507b8bfa569246ac06f11ce133483d806d224a01ac8548f2911aa56948c3828f112a05bc27890dc91ab01bc47384cd07c201b4892806b215217f486e816f11aa0a3c44a4fb78cda19fc33c88b5116e22cc4d4c6910c12189a46ac8e7099a01bc8c3488d90ea1c4a266c453089a) (q (ReplayFast.packedGroup 6 0x35c00c85190b05017e2da850a80330d2400c816b04ce114c226802704de0434036805f0bc617c42fb90df039603c42179127085a1d04443442f8bc60d2400c816b04ce114c226826f0a92043409384af0a2e0ff4399877b114e20a445c842f0b890066013826f0692099c034801902d21d0c44848978dba1b642a348918b06049c06b85198b0a134c83f850a8033009c13783490a32160c2c2812701c2035c03480230032134c28585b70b6a16a41108891032e02fc7a445199172009c137854904ce0d24093806f00da3edc44b88ab2b36160428c85af0a161c3437186e710ea197439f869f0d5622da44bc26f0a92009c7db871310ea1fb42308349024e559c4538401114a1014459872d8d2e1bbc8da402784de099c1a488970e5a57440b5802709fa3ef2013cfcb004e006421288af0c12452c2c048af80da01a445788b50c7223447c148b5932e04b449048af80d223447c6489d900a20ac2f5472d87f209bc2a48027003222e439684250b02161445388b513491cb645c889704de15244d088af113a1cb443b489787f209bc2a48349021a049c0b481cb134e178c2c185851172227428784fd10de21d40a888370fda47943a589ab295e22cc33c8461007603c403d9583112e1a6ca0d49ab934e178c47449a7869205a44578027003222e44d08425134e22d637986f52b2a22d24d3c26f069205a445c89a10b02229c1fc8549134b1c44437880500de01ac38185d30a8e131c27649a1934209bc2a482670692049c037806d2ace1ccc20b959b0a3222cc32b86790d3e1c3443a873f2b4222de35c88b6934309bc13380270032108c99d959b0e0256521f0c04107c1267e1169184933717c42c385e0932b166c0cb4991839603d49374915868e534a487c0ed278d222e2fb94b2910f072c086888724e21e3c10381a920711d062f181cb01e2038c06b80190e82221c93891e50f1e1d2c103820d2626067c1e180bf017a12d41978f0d275243d2443c3fd231d1d067e5888689e3143c433442d839603c4086929305160b7c3a287490ee249744338431085a51e2217c71309961d02137c42f04ce114c22684512316099c1378349085e05ac44584f108a21134b0095d1239922f60d481a1202513c61338451089a58048c495d109e1222e2de851729fa22aa137c26f085e0d240b588b884df099c137842f01ae12fc22889a50932131435a847f004e0064ad589a713362644212426f81ae12fc23f8267085e11442269601069205ac229812700da017c38988771062196c8978f53110e467481f84a907be09bc2f5472d906217aa217c349085e05b413385150e5a01bc03588ab0a7e17d4445472d82da1454093806f00d622ac29f888b2ace17349d3802700323f2c44395d10e5a5724210488b915e15ac45c472d824e01a47a481bd112110be1a4810d04ce049c034888b0e5a3e2c0e588bd085e10b425488b5115605447ed95bb0ee63d4c45387531f92100402388a51332123c7aa48bd911601a41a481270e5a3e2c74b806d1f4e099c06b805f1fbe112c7e48f53110e3f6c7aa83df04de06a423f8891289a12fa396c88b00d23a5c133890f00d217d4a7e872d1fb9222e0348e9704ce0d2409380e101ae05a47c5888b117a089c2fd85f50a1a53f47ee8517122922f6093890f0bf6143445e490f81c2035c25f95a523820882445c069069205a47c580691d2e57448e795d101ae222a466c3df264d222e48784be8e67559c455426f8082024c08681cb133203b43aa875124e21ccc419826f029d221eae880d7093a12fc278c4f10e351cb628b88aa87fb07641a6c51702a1099e037834d04ce45744ca834d00de4f04133c267069a01bc443899f07fa453422d914e87fb267c1fe8fcb04ce0d241a688cd00de035c396888b27c923364d0810d02d603cc09380e101ae01bc036805f1d8e3d4c466845b225a465416f92930e8a1d1c3b88753286e45fc1e493e31356466a466c16b01e6038406b806f00da017c89588cd23260b7c94983c90e8a1d1c3a993e31356465a7a9c02700323b7e24491c71da752dc2104ec7a07a116c81d49ab83b2546a4d0c06f00d6460a4cfc3fd132b3f2c468826691cf0af405443fd84ce0d3403783fd11a20f8a45ec21b1179234607080d720f617f411091c1097d2336079806f00da01ac856912b22fa0a2c16f95e8910f23341fe8886919b41ec445c06f2089221e9f383cd0e36038406b85b927051cb624e83e287fb01bc7e589a087f711647944267869a0d24037826707fa43441fd872d059a221c06b8019017e01bc76f871b0b6612fa443c72d059a01bc76f939a8e5b01bc06b801901821cb487143fb80de01ac847810d00da433409390530076017c0138019202e024c075888711161d5405480ab056a11fc4d590c9262608b43a38731248a0fec09a90dd09ce1082445c06f202e03ac03690cd024e414c01d874900f60a3c871488780de0384011819f11150ff61a4806f04ce0d34070802307fa067c443888b832a403a443c349069a099c03783fd033e049c829806d219a4a4c3a687b905be0a2c07980d7003202f415a839f06251cb622c849d21b90ff6037806b211e0434093905300da433494987450e8e49143a980f30076017c09a84e7110e437420083fd015626c480b90cf25e6432439680991116123c870488780de) (ReplayFast.packedGroup 6 0xe8c54d4aa987462aa2a50d4a10e19583e09684eea30718348c14c2587363092b06c05d0849526e19a88632935582e20394b4ac1309348dd4c2587423092b03c39d17ed5816642839d17d558060108544abff145c7ff4ab997ce0e9455c55fb82be151a3e0c5670f81558eab1883cabf30e9455755f7873a31faaf8c3a515815786218866d0ab25782af7c6e30e4d5786af08710abd320fc43655e190ea211431e52b38c061bd495955df866a1bf439d549d8c5e18a420d949cabb31c241bb55d581ca087aae8cc47074233f24e1c12d138557361cd8ac0ab930e8460f55bb873a3232adcc67922ad2a6e1d08a9aab5f2a541ce8ab2ab5b1c8c34f8688aa871bd4aa1497987e625e2ad5c109064d566e1cf959aab4f0e845504c1d87360e8460e4aa987422aa2610c3a118415696371859eab370e945f05595884218b2ac1c055017d55f607e80beaac7202c27a5555998e0e8c5925553956e0e7c63f55438cc21c3aa9ac7050e4d54861278a82aa2f101c8fc55118e0e194aa7ec3ed08f1230e265826e917f22fc1d18395118522fe45f8399120553e62ac870ca9971c0c37654a190de206c8d152f58d0a19b45e5507ba0f60e8c97a549787322ad29c1c6730cf2328a9afd38326bd3886a4b8e210ae229b2a4bc56b0ade291aa40c5e923fe1c32841d4812105524e2da8419292d521ea1985fea9030e6c1ca8d529acb0e546b254798436414aa33c81b2941517e2b093e30e2551666388393190d51261ca8d9a9acf0e546b34d5b872a356aa1ec183038150e642588712ab950de34186b8a82b0cd41a253ed89ba00d29f3c3871ddd4f96018802102814f8e2dc886f10ee2014418949284df181c37a826ea78f202c41e447d85fa11f232ec7010cb94f061fa83e70c4d4eee12182350c513e0637a8f8112094eb633392529c4f15842b28e26a74f19fc38653a183ca046c0cb53978daa13ba9c5c10709894e0e1d1839b16154de633986baa6bf2b241cf8c90a64f0e8c5914b3d87462cf2979c3a316754b8e4378712a597212442c86b8a29318147da4b07960e4522949c4df0dd9495626f815b2955489e1d18b02a40b19ec9af51eb804209828cdd22709e9465e1c98c72a32b0e546e15193804a038c1595191863e0b628c7d18f072a0e6c6ab518f98d60e4c6405189a3fe1c4a8c3c4310c794616428884b0d1d460e11a862ca11710148fd4af395e6422a8bfc2590c5945f6428884aa2f3077410f515d83ba039a8a7c3a315d9242600c8908a29b157c2b08e30a29721bc386509da15a42728a4cac5073e32328a3c6f7290144b610189baa2570e0c1e95127872a369a892cc7907322b1a882c0db01b20acc0178194a1eb04540a150e18abe15842a58e14a1a30e544df50cf83ba0892866d0c321930e8c1ca8aeca18731c485dc399157d42de85790b1872a0e8c57350af95720e646354af387462bca856c39b07460e545704b0787360e8c58350a998e60e64560509da10a423e1cf83931561422e63b839915894216559839918c9420e63e839318cd41fe2b08563142941ee55a839918cd34d62568d34a0a716ccabe4d2d85c234b21f8c52907e14116076943ca07b073c965503b83a64952216c661085910be07a842e87c303b41f050398e2a550a3acc0ef0eb1375e0498dd6a06f0194a8b502581e24de280dc2e728cd405e17592e2a0270a348f549b185ba4e2a473c09b11cd228608788a0815b010c056465b80ca26c21f1c65b07c534660ea8d18935b16bc4d6480d8de22032807c4b12a41402e17a95109fbb0104a2c42a385ce0a8a440c4ad110121fe254887e90fb076c43e487b85d221ea439c03910e53f6e0f48994933301044cc4fd983be05826f1c7031bc53f5e32f94c89fab0c04a7c4fd3823650e27e8c0fd2741217e075885e8b3307a42cc4fcf8c761cba7e5c2fd01cd3f1e292946a8d7b1ca41ea869f0d793ef6119827a9f6f04b4aa94fb5849e55527d9c6f70e193ebe34f8fa5876e37727d1c2f305013e5e017801d04c11f8e3f18001001e45227c1c23304fd3e06a4387109efb1ba432c4f7582de578a7b3c6bf2a021c4a7b2c0f30e5d3d561ed84389ea703f40614f49856e49da397d45f0e5d215e11888569e1b1764a604ec7872a0e4c4ff49ab80b2050a4d3d4cb07260e6457e48bd917a406c85d49a58b5e141a490c675124126864d086670d022e7a4d0cba50cd638da4cbc9211c621a045ce49218d0619fc5e848e9880e10145c948a5807222922ccc1230b31239e03480f726f523563bb815491a308b41758270917303dca244229809a08a245bc4d50b3d22d637693631167184401a48af99e622ae1ca8dba914f08ec90248a581d64fb403d489181fe4c72443d41507811d0e08d923e8e8316cc7f0473385e609f2227c5510aae1574729442d8dea180ca9a870e84df57c438742678c76558a00cc06b04ce0064137842d08a2114c859442d80d601a47bc844f1ef509be137801904ce1ccc2268453085a23a4ad6806b093242aa399c26f01ae12fc00c806b00d209bc13395a50e66126446a473380d201ac742871a8a3316e40e2442f8352239a137c01904ce09bc2268453085a17dc035871b2ba242aa216c06b1f963b12137c06b00d200641338e85284e57447be401984de006446883498bfa009e378858480330d24013826f024e))) (q (ReplayFast.packedGroup 6 0x35aaba5ccbd072a364aba4c3772e8f047c37657458e164a4ab9dc3392e754e4602b9390ae8730c4620855f18655d0629685230dd95cfe1ca8c0eae7b136cb8757359852394a7d8d7351f615cee19d8034ae730c0413e5737ae6e29042b78dfcae6f15a42b08a44ad2b44f48c0838f218d0c2617683089f7f01947df56618842182c3144e53acc23924b4a8e52ae6b0a441428fa0ae673f148a1828b223d5cc638584df06761bb2b97c5b7234e00d409b850696e32dc41c9839b16a52dc65b88b54ae5b35ecb95c39519495ca65b297278cda2d5ab92cddb073641fab91c6eb06e5377e2b08d069bb7376c6ea8ddf0abe37a26edcddb0aca15846e557218aca35b27d8d10d2b323ec2b8fc33d26c51f8e03387e29acf016c0a04c9199220e6c1c98c7a9923359c648571d82ba52aab8dc11702321bb2b8cc11f06f55c5e6b2868116e15c5619d8372adfb5bf4886828f1f6151062dc9440ae270e1c1b95711a45606f2b87c5ad0b395c3608a81c0ae1723cc2614e75979209b473a570981620702b83c21301ce02c4829570589c6167ab81c3951b895c0663c8393191d5bfe1ca8b8296e30e545b856fd851a0a5c7d056fb84da312ab7cc0b105a95bde2d9871aadeb02c418f82d49bb337642a78dd90ad228dab76c4e108f1393672696ed0ace154470a56f3940a15c464a4c29985215942b489ee9853309c2b889f094a315942b88a5093e75bcc614857113e55bce2ac855d13dd392e72585650a9e3842725ce030ab2392a6eccdc70ab23762723ce470aca153c7044e479c8e15646fd56f1891a1c6ab77c7070ca939367268a5d0ab6381ab76ca4d0a9a29a2b75cc7d2dd318147e056e78cf219cc61756e5853a118c34746c18d821c8a3acc22f0eb15b3eb678cfeadc7181434456e18cf219ec3398ba2aca305348514c23aca2308ab6cc4072db15b7e00d81412831461e3509186ad6f181412883352d6d5b761d08b4cadb7490c7eb56d9880a37da6f7c407080a37bab6bd48f0e455b5626584cf1c995b4e2db85069cb329b42ae8e58a90b52142f456d18aaa15bc5304d41a41e0f5a2c7c6891a82163ab67c67519495b3638386ed1167183c4594b4987422d22b1ac3f92c695b2e37c9608ad93104428556c78ade15544f94b4387360e845a156c1849a5b02b04c6052c112236446861aab0b561443654838aaa520ab04c67b2c11526e265949aad8b1aaca5c93db0d915b0e3eb8750911b20ec44651b9a3721c4ab60c67b2d7d526e37c949aad7f1c348dcd1b92ac15af6357920f2d7758dc073539da73a20d2b5cc0d3104a17123e0c12d0f815ade39d88352ac15ad60c181bead67152ca8b56b18c06218ab28c39b2ca1308e6118c8ead5f18143454c238742308ab56c0ff03895aae30386fd0d425aa6136863ead4f25e48ee56a59a821a22b51c06f01cd5a8601984e4ad3f13cc9e3913eab9311ac24155bbab923222610cc212b755a769e3861eac23101cb08569b80a60502b4cc3011a9d5a5e313805d04b55a562b68e06a9071bdca4154398dea50e44825693903a207c438884d0e1e1b2c345569185fa5a32b47c681061e3d9ab46d43f0bc21ca2b45c7010e49532e26e94caad13137437656878d025a161858f66ad0749143f05681899e16fc903567f880247eab3ec875108a18fab3dc5bd0bcd59e634f8722919f04b446756778c1218aab3ac6912be559ce348862eace3132c235855f080259b2b37c1cf121d59b627684830ffe2022900d2010e2159aea448482acd304b45265667837e070c07c80c0accb132c8d95663803e00cc21054df8dde1824a6f4bb5976a19b43378b94acc3598c72456078ac215942b48a44984b3094b034bb59c021a145da4c1d983a5982b0ad615198d598e2b185671c51438619a86f9069d376e8708ddaacc32f9c1ce8c80acbb19bc64f507fa0fe3294675855f198d41feb2e907f0ad63252b2ecc9b0aca32f2870c56b1b8d39265398a4d0abe2972705c0d50989113e70590e12c8a29742278e4c9c173924705965c9c93392472985591bf9382e2a785651c15597e8ef8656acbb38a42a68e60acb704b483b56598ad62802a33c57119354b8697085bf28cd57deafb8be4acaf1be437b8c54acab2d541ce8b3eaca7160c282564fac9e282c2ae8ccaaca32fd41ce8c8eac9f15bc2aa8a06ac9b593433f868116ad59365b486851945592e340866f19ed592667d867f1941591e4fc8557187559162b785550ad6290ab21c4d32995590606a80dd044e4c8a52fca5f0aba15c47054a5f948a156452f5419813a5062b1fc46b2c71484e8ee84a6a36311ac26791b12426162a923c135248e081aabac6ef2ae958f61f3847898930e84624563b8cfe1c4ab1cc5bf28ce468ab1bc21707a958d62638504ac6709e4b18d1df0cb158be8f1825a8b23060c2c8562d8996517ab15c697238102f602980bc98430e6c6104c3d874230f261fc3a1187d58a617986c8ac4f181c73c5607ac0e3242b12c7090c221bb2b11c251049e2d3ab10c0790301587e33c8b84ac3b46e4386561b8e0e1bb245ac709116958662d484d52c2f017402c850aa307460c1565615874230cab09c24f1ddd5416a82913eab7756ec5f95611aaf244fa8abc40522ae55e6abc883cab37132c72bc4c91cad2a6e54d959aab5f09441278b42ab37566cad74a9b8736) (q (ReplayFast.packedGroup 6 0x1fac2ec2fd056543ce879910322860a1488f50f3a1e60a4c144910ca1e743cc14690e8ac035ecc393451f8daa147a85ac1070bfd415ec1883b31bb9413eb0091dea02b3ff482781a320ad403680a81a1201939f60d290b497972f2c73e8bd117b6197c5eb585b97a22dac1288b4eb0b3092c1268cf29cef540435f4bcb9cee61645e7866717953006c2d8c5b04963002c2dc24f049a2f72c2cc6610ce62f5273bc66f0cf61a0473b4e7f809e58ba73ece7f1cfa19ac73c4e7f8cca19dc73f58578cfa39f2c20c03d3081615614b8082b0a700f403e420b84161e443db55b7ab6e05ec0b790a2b0a351cc09d584f85165f42c26c28104fa0d8c11e584b807202a2c24c11102a1611e8f19464b08b16bca0d584382220622824c16f20914c469888312b0830a4403d583fa7d660f608484c0b07714542b95839807201f2c1bc6f7192d60d637c86f71a3960ce06c84c0b05f0074c174c17872a305ac18c1ed02c91e9e11782b70f4d60be0188422ae3f00cc018971eb05b0b7418b582b8fba1d6ac14c6990c4d2cc659889cf04062c12c13c23b05f209eabbdc11b2ef501360268140b04b05940b180d927e5608e1f68446b0431f9c21b981f801e00549524a37946e080c10089c6946f28dc0fe8afeb03b12cc2f3435380c601941a9581b8d2a0b4ac0cc5a70b9e167ac0bc11302c560561808280b02707ac0b25811860a1afac07c5a91e194d6e02e935b04c560363049675135248bc02e963104f2096a307c60f087e1962c05c6e71bda168ac04c5c503121e04411580789be150abf0c60510762134bf0861aa5974b2c344580580ba40b2c01c5d92e79600631d863722d53d9616f8f64a657077404e927c8e6f07740ca404987ba012439b521980c24caa23ec47d24321b7438b859ea4331b0c17e847d056600cc90c847891af027c04d82d111ad5e8601d810f034203c40c497a100f95ffe0ec85132edd5ff6257958aa54f040c03492a6aff7027c17c80e6aff312a41ef8434afef043c0e48188a7f7115c24093faa04b17940e79024afeb046c7ed476b80761daa9dcc1d927715fce08185f1097d5fc607e848f017e008423b48b78b5222da321c26d0c851fae40287eaafdf0edc1c155d381c2035cae95159a2360d2c8ac57ed81e601fabf5c5830a0d253619b834e9213242400c894cafd315ac9609222afcf136c2ec854691131cfc4445501aa021c3abf2c16b02d23e32bf1c6e90dc20ddabf0d6af048e0a7416957df8d2a0c8436457dd80de01b403587092f325f6e374837aafb354ac15957d78c9e5ce2217c041085d406e0e9901aafa705a4be9544181765102a52c6972949239e0f788e6a11f0e6c84740ad81de02b27eec0ed1fb956d62d395b4ae0b16b4b8257958d325e52a5fc5a9297d5f560898fd89bc716bc6f1538982da4e22984c06326114c2e177930aaacb0264ab2526b80c649aaa29c1cd28a55f4e0e5976eafa31e6c3a5807b000a09caa8fc0952a3d5f3e25a8478af9b013c90f57cb863e0c6407352bfa57e3442be4c05b23ee04f2be3c8370c3d5f1635c95010dee157438657c38e021ac43925447a88e1ca2be0d6c524515efe34f86b8af7b016c21057bb843a5ecabdcd7b32f6f1c9439383d307a25ed617b950caf670eec1dc80e6af630ee439282f725695ebe10e83d4af5b41dc7e1816b21455eae16c82d706320aca8c8c0b123215ea604d80a1094d5e9e04e80a10b453ae61f18eb8aecf056cbb357a582b60ddabd1d73b2e89598637186e5024903de07b80c09a5b182c20a8626930f03bc69648b1acc218ba451c8b10ad615bc45148b1916215c44c357a18f021d1abcfc5690aca290abcec64d0dd95e6e10d944caf331c2432c579789aa136491557958c1a095c31453bba7760acabc9c1dd24555e460e281c1022a4b72bc7c33b24555e360f081bcaf1735bcbc4c395193143be30690ee87ef13741fb5787aef20acab44c70b2d115e168838fdf050e44ba66bccbd25be335abc1c2d705b20c6c1595781896a5c92bbfc66f1b9d5dce1c98bdeac8f19bc70755b58b9a5302ad9cb570ad62d82620d64718815656ad98f852b6a3d8a949c1e9037944c63839292a1df1a44aca502d81425dca814d01f226240b415d90f6a03f407c15b82bd2051407e80f82b921dd35661ca8d58864f035406f8326aefb11e43058940ae0b064cb8256ef85e20abab2fd6ef2cbd24d62c28934aef707940b0574d80ba189a5cdcbb50ac21594711866f17355a5e37482372d2d5cd6b9a9607072e5d346c9577981b612fabbbc1e724555dd606c84bea8e700bca39577387ce00d2bb8d74d1ae215946c9574d8ac25d32b9fc3a12e7d565600f80332b29411e67083951b553de67bc90571ed605bc823576f821a0542848c32105b13de67c58f7902ea42427c5c16902d63e2abb6c0572cc15dae19082d326fe0f52bb4c68705495d9e8f08542aecb0fcc23b576380aa52eabb0c37706e607ac0b0575f89a6160abaec401090d5d6e17f827ca5f3043c9ef92f920355d66377959eaeaf43947ef915321662194897418f831e06fc0ef8124aeab0e3c4ec56d58b5a5b52ba9c4df02495b56271819308f2168a72bd6d51cae393aba8c1910b3d5d3e384973b0dd9591601d807cab330e5c5c14fb19f623e54acc90e894bf591452f4d5799020e546ab574d8ad6) (ReplayFast.packedGroup 6 0x3f424f84be9ec33ddc7b04f8f899648742c54f779eee080c0fe8a829eef2e340fd8a8c9ec327844ed8201136d3d3e7b08f4f1ede0a2c8344f5f824206527a7d063051a3d7a4c6cf771f1e3d3c4c68f771f1e3d3c7c94f9f96aa56bc5c74f8f9eee0a4c14a82891f3d26361468f8e92830e7c1c98ae2923304443aa87510eae49c43bf879124be4c7c0c349139282107a486c01b0056635a47ac8f511f3182435587013192194a47ac6ab31992396269961a91831a54ab848bd917a0e8c47a48bd917a2302471d147105922ee264854f09dd21e6aa888bb10f24f7246ec6971319234e265812b09dd21e6471932311c622ecaa888d310f2230245ec3a511f121e6454891311366344454809b013a15a445e955f10f215fa469c8d31176238c014801b0276232648c88c1121a24ac23588c891a722ec4719551013600a400d809d096a1a4c44d88c10276246c2b788bd11a6247c4c6858491a722ecaa8867b11b922f645e901491770e8c45d48c98142026c04e9019209a42e40d490109177234c471809b013a23240de88ba9193238c014801b11c922ee1cd83a11192550445d504d8142026c04e9019209923d61d088ba91a75544469867f11ea0e8c465498d8b6a105cbd448f591c64c8a472d3230275234e47183a32646234a471d55111c623944c6868511e92396aa886810cfe23924adc95b12a211ac4b453dd925a1a0446e48e381ba0354471979f044d25d604d809f27b9238ec6a979f11c6554433d891f073625d2c6ad79f31a9635e12d9674b1ab037406a821f29671a442d994b2b1a716b4b6fc02911525b7ac68c8a90052006c0a058cf8b7a4402b52c46b2d4a162ac66c6ef01aa26a434886c9097e12649f558cbaada096a831c28f052e418a82ec2bb05724172c64c02d0d564cbc8ef58c78d364702c62c27b0ca9439e37286e90ca53d4605384869e9f0a3c14b829521cd3d367a798c51e9a0adc7a858c585720aec7c94f7d8dca3df2c61cfeb0c2e3fdac60c5a70b453eae0d182069f23140421248e391c20e4c4714f4f9e9e3e4415e8faab17f136c2d2549d8d2e5272c5ec03300620cf2c5dc6970c4d62e62db9574b16f0b5c16c9193a3264d02584cab316123ed4541561dac3a44fac3ac67930e962d618c9588b1671a64a59517f8d3210748bf58b185ae03ec05f58af8bb24e7a972d2e510bd62a623196e2937b27ec50c812f13795e7eaa088fcac2704340ec81509d7f08ccbeb4e498056027c00d809b207223f25d9c59b23b52c9672a824f1771224e3ef88128433224c0b6817702f2086476d8ebf1d0e0e1c1c1835d26a60f5210cc891043129d637786f11ca22ec41278cbc8433224c10c85690ae215bc0bc8177024e1bc47468387164a29d46fe4b25912608642b485710de22c940948c94964b1bc4586421982f205dc3788b251ca6049c37786f114ea08641c384eb1db63a345dc8cc71caa4d64b094b25b1522c9210cca75070e3c6476d8e8d0432023a53ac21b2f36022474348939766224c50a86f114ba04bc4ea84eb024e392450a86ef14ea27a412786ef14ea285430f839b074220f451f89f91002086cbcd94d10146121c52748938de2224cb5dca052a77159450048938de2224ca9d5669af965aeaa9dc3951449224ebcf856511261524b3486f12a765cda9a5d34b2ff1626e24780fd098154ee38b93fd265e54ec181989b24f962b610d85fea487490c30c58aba7fa54ec1dc83bb24f962a62b4812d02562b22c53c22d05be09cac52c7531331628e3a2807ab143178c261589f893a51a2ba1c1d72edd4536c4d966901cd0946378907f0dde5d0c1288e55229a39cac4ec6ef0de24e3ac4dc6d90dba078c0ef8540b1330e0478c4b258de2331c52e81291649625e592812d1591224e09387170de2224ab34c6d90dba01ac037854297672eccb3498970aca15a44ee5897acd22ecc5b5812d13d159a65d998970cf619f4b348ca4b12f2ecc37798970ace159453a589797661bbcc4b8cf3025a29d2c4bcbb30ad21bbc5234893a832224a5d9c6ef0de22eccc4b8e550d0a37fac4bc6f10cf619f47034bb38dde1bc45d98bb90cf22e52c4ac70906f5163e235858eb12747842a356a98dfa5aa2c48d8151f461b229e0d3c108f1623e88f90a50696456ac46c6a10d71622e08a8fdab11302c416c57e1860a5f82c43c6f1282d6216292937cab5b0efc0b043f387e6165c8ee54b5a96a452a423c60508d644fc9ce88350b7a211cad653bd803e4ef2c41c699245d620634c82d8b0ff1a6431457a394160e5451551878b6a105c2825111af4600d2876c6912f813ee638185df0e4d3e6e26d9764929b09b44a646698cd2461a7bbcf771f723e6a7bbcf7705160a1c87c4f77a1da0a4488847b380c2018c0338f7684a703cc16e822f007a0adc14883130f66094ac3ec06101e60b74069587b8a46353a988d84105224c427a5c6f11e9561e637b85bf2405491e08681cb248d61de2d385b3032d03de02580f6a73b132c30284070c3211ac9ce5875ab721594b0e5873aace16bc2bc987180b6141228dd1f90992146ac32c4cf2a99403637c955c9cfb619473e900cb0df1a5c317586d822a04642cf586b8b6e142ac34c09f05fa49f2c33c717037d61960d4900cb0c70bac13a57238dc65c8a7e7c4b11f9d618628a97d2a8430f34a10585f81d6))))) (q (q (q (ReplayFast.packedGroup 6 0xe841ca8c0493bf3b1c50f839b13f926de0b7815491333ee40c7431b8dde46fa0c7d7d70c9e00cc2234049aae20c841c38b250586063c02486f106460c6c1908899179a277c7838e9f1d8626dc111822714ea067c0d981e11e3e3b3c78b857f071e143ca734e9f81364d725e6c1b71be526de37786f1096a3c8c20f95331e3122665e68b25031e012438b86f106360c84b4d8edb13be05d44db8e9f0bfe22649b04e9f8de20124592969b0642277c75a818e979b2c940c780490de20c84b4d89df14ea161478f4b25979a063c01e86f106420ad459283871d4203ac791829530be1d1c3a980a9033e04fc4ef8eb502f23c7a592cbcd0de20c8c19082b5070e3a84439819f164a04fc4ef4e7387362d8a592cea510e6067c0d481a51db645e4767428780ba109a0c7c287164a0b0434a8ed1179a0a1c592818f1ce61b1436d8eaf0dde54f436c831b1d3e21a4329952d1dd53a7e36c81e10e4939ce1908049031e2c9473982b501d63a7ca9c4e738de20e1c96e89df02f205ac78f8e731d853a7e14383211d3e3a861c38ea49d3f11fc1438b25058240e419084791d3e12041c38f189d3f0e1c78e4df380a6050a0c7c31b0642063c07880eb1dae4b1c7504d3580b6050a592c32127cd0a1e19082c927cd063e18d83210d8a2f340c782871dae3b7477492c705823a8481c8ed91a6a3b8c378904d164934d63628ee91d423b745e686f106425e04592c4791dc212043438df2850f063c5e686c50db61b6418d83210d2a1ad459286310caa194c03682870dde3a7c8ef80330042098477882b31a693a7e0e382b50a1e3a9c96382332462515c1a3815d006e0164758807d0e8a1d1c3b887531dea055474f8ec49deb3abc7ee8ebc9d6305ec8344e9fa61a1d143a387710ea605547588fdd1d3d3a9e28781c71df63bc469a9827068e0574760816f02aa492c9864d359dfa1bbc37882d71dda0ba49ee8ef507ba1a1c7168e03080e34d2592cbcd0d8a1bbc18d8b252a5a09f477d8efd0066478477986351d4d2c960c78bcd0d8a0c6c1908b25258e0b0481c91e11dd63cc498f8f451e063c2c79c834707b612c443d863b25093bae3778f011d4f38dc5cf867b1c553a8e5b2839516f92c9677d8efd1dd618dc1478b9e831f1bbc378818f083d2736176828f0eb90a1e37783230d2a4cfc9a0809b2a7d063e5e683210d2a0ad423f849d1da20b0477d8ea30072217c3aa87491d4d01261908387004600a499f8b250dde3e5c777803d031e044c7618023005200bc36c86df0de20c6c15a804902de04fc76d819f201606dc1ba8f171d4a09ec07580a91dfe1d54143834b25462342024c18f02263b0c08a8ecf03a21bbc7cb8eef164a01840858031003a008c014802f0e2e1bc436e831b139a07bc8058f210b3e04fc76780950e2e1bbc378819f03820b0c05d8f07084e11dc1178f191e3a01242c487850311273676186d90dbe0dd478b827b1dfe0a1c1169016936f3b3c37786f11db6619c0d089cd1376093c4db418f964a0c841c389df0dde3e5c777818f1e3e3ad61908387179a3c8c14a89dd02d605d47618edb1ce7077c94c49df870e3ad20c7cb250dde3e5c01180290e2e1b7c37886dd06460c6c19080e7031e0e1c7918eef1d6a0a540bc89d713be04bc4db4a7594ea0862592c01d06460c8478d4a758de22c9453a854b0aaa331a53acb251e1229d2592c6ef164a29d42a78e73049e2f22592c6ef0de2152c2aa8b249e033c0431b86391e753c0678286351e013c961cd8c9c9e371514aa84f098a9e33aa753c07f052a4f9a5e6d733179a3a9c7988f2908a64aa47484ea7979a0c8491683871d4d3b4637786f105ae40e4b064ea79e363c8c2298e8c979b5ccc36d86d906360c843628bcd06fe3c64c4e91c9003e63125e6d79f10f24064b9986ef06361b144348ea705860b2480a921d1e123bc47488f3326fa0a547958687179a19e45ec4ea7a0320c84aa8831b2f3e21e443483472e663c94a358ea71da26262792d79f08b6071c1a397330642143c0ae906921723c940aa4ed1af3e116c18d887910d25ccc1918321056a50040f3906921723c948a3925f1da1626636286d90e495e7eb99831b0d2a3cc4c4e9015003e017415982d6ae670c841c3957108b23c8ab7ec4b324cd55c619090192aa30e1c74653dd891e53f298fc37f1e4548760e3850f202a02241908e911e62116c796852b20d242e47928155068e626281cc033004240e28a3c03901d6071c37786f1083e0f94c4e847f23be017402d885f0a1e1d54bb787491d660a5403d50b98dde1bc476490631d8941a690e83871d853c9622d86f106420ad485c9069202a3b147968581056a1dcc3a9914708b60c8490e8f2521720d1c834837f202a3c6290ec6f102de0e1c76d8f1f0bfa16128a3c6ef0de23cc420f901508fe217c7574f25a3ca1d2c3bc88270fa61dcc3c98321056a116c85c906905860b2480a8f091de23cb401e822f052a1b14292807b04aa3ccc79780f10cc64c2c76e81e11e4942e68f2874b0ee61d4c0758039015201ec0cf868526bd41a637786f11d4e3aac831c41f209b12d42c2501986464c7280ac05731391a9e17486a6a023004c21a42898512440c88f82871f890a26808828f05123e52808d0e9052a3e82590c5fb2641273e4e78b21025a2b0a7c9d6fd2e653dde954898c893f) (q (ReplayFast.packedGroup 6 0x3ffc7f58ff31fe23ef41b0835b06ae0d1c1b18fe51fea07c47f481dd2a4a3f9ca7682c124be3fbc3b9838f0f0234640c68ffb0b0e5a9a0aac0e504fa4004beb8ff904f60d1c31881c701b2278c7a384532a223ffc25790131fca145c75291e702a954460f681ef03c63f940f88fe893c740042a2922d009e59dcc6189e291333d1c0e382331fd600f4a7788991fea07840f581e703de3fa47f294ed1ffe03c4289807b2496054244ccf47046653bc11d8fef11323fa40ee97551fcd226611d8fef05ce0e9c7a3823329de025c7f5803d00c2071c078926511323ffc80081ed03e23f9244cc4af11323fe2a77cfeb052a4002a30c08d1e8d4c4628897fd0b9220943f2530b9ffa53fc0bd81df1fd140b62d7850a847f08fc80047d59ff218c4222423f8faa3fa40ef94ff047e3fca3eac17b1fe63ff411fd2310d3e03943ea8fed205a3f941b0827b050254cc11f852b2a2148c625884b3095a3fe47ff98851ff51f5631b828f05da071c3ea8fe503be3fa407889cd08a611647fc94031fed1f5617681c702de3fa40ee81e303c23f9c7ff8ff5012a0d2c13a926d0f361e7c07987d10faa41069858ff0a05b05bc7f481e103c655ea752c517087526de1a380d901ca09ecc1382331fde3fac04b82e9136e41040428f46936f0d1c072827b003e03642a283f3a00207c67a380f11fea071c07280e101ba3a740f8900326220fcc14a8feb1fe608cc7de952d205a0d8c1ab83470c62191c7fc86ed08a63a947ff81e91fce53b498b95310ef647947fb87e90e96423403e84e3000e10dc25494ee87e74c440f890031e8e03c47fa81c701ca018474e89b7068e48c47f5803d302a09ecc13807b0c6219343278fef0e9208f47fc914728c212bc7fd83f31ffd26de0f890031e8e03c40e396031fd600f49aa807b1fce1d140f487711ffe26dc2878517031e3fe2b01c1f120063d1c0788ff5205a3fe42298ea501063ffc3a281e90ee24c5c7f353119e8e3fd40e380e51fe20b848de8347247546f67a38ff5078a0b840788fbd1fd64c4415a82b7237a3fba0f8cf4701e207c47f381e92af5499ec1380971fdd48ee07883c5052e48ec1d7502d81ca193c9a14ea581e2071c06c80e508a6145c25787e305de0b8417390031fe23fbc36282c1065507c6b0381c71e8e02540f88ff90c6a12c422987352dfa0a541198fea83e307cc0a3818303e20254b038f471d3a40b401982331d4a3fac22382950ca2499c11e84ad07e63fea816c1112c0e03947a396fd095a3fecb0183ed038e039407088791e8e3a747de83472a623fdc02e91c9205a5cec324974523bd5bf60888095038e03943b0560781b203940708f4701920ba417782e31fde3fd47f8823b12ca07ac0f38fe91fca3f9c0b792ed2c073fac01e829526aa4f161a3827aa6f701841768637254a20cc00298a29e1301bc43c80e729e20b6c17f82f51fde3fb47f8823126f609cc079879f0faa4f143438f091ff541060f081ef1fd25bf47ff402584763fbc1198feb00560094b01864f04aa41047fc56038a1e00cc2238ff92bff145cad8c7211ffd55c616e955182123fc2a9fc2e1267a3fc2a9cd8271fdd54ce13d802f02c511c61ee8470a9cf0c0435954e588b24f768f083e51fed4dee43c863726f6400a9cac63105f23fbc1798ff10602400c03182db2a52209c35486b720014d9e0eb806306964d14944929b2546004413b534580160034ad84f07812e08c44cf958f1fd60a2c783533385b60bcc17a8fed1fea08c41a5931f84ee1ddc58f5307a00612c425984ad1ff23ffc7fd85d923dd0c2625683088f2715147a3436d839607347f2836d1fe9095612a81031e8d095611782470c9e3fe4800863101d200f4229829500fe51843a38ffb02121e4c7f882b704aa3c6cc6152c7823a5d1a94ec16f02be3f92942c2dd056e4e5498852639fe6498c7f5527fa4fe3faa93bc01104e549260349366a43b11442f88ffca37f067c0ca5179839a0b844195147812e0b9c94450b985be0b947f893451fdd425e9b491dea11b4d8ca72506980da3a74c20807b1fd600dc119803f006a4d8c7fb504d9fe60d847f2504b83da0582820d3d72bfd3c662578f191ffd40e61e68ff2a0330bf423c80330565404e1b08ff2a0133ef47f5500586b63fca79dc0972c053cce1428f2b85163c867f592ab1e8d3c7631d84b1250e4a8c21b801504cd3c6e244963c9e3312a47fd80a1254d3c5e2cd91ee939b18dc78289cc9e1301bc31b828d29e23fbc118928b2026497415b87451fd653f42448ff728aa3c1e93f8f469e0b000400692489e0301bc800887928b61ab48ea4efd9fca53fc9994eeb9dd63fca77ac1eb02ca057c293801d1ffa1144778c0871e8d3bae7758fe926e2046c7f381d327463fd2775c1c91fa63f9a774c63b07b612c421e420ba4ee0f140e6820a9dc30b249c84ed9963e4c1ca7a4ed181620712767c69312a9394e7298ec3ae6e2956b0385710ad6295244cc8990c9e0c048f08033077e0a0a728c5690ade394275aca751d630e5c1ce8c649cfb39f48254ea78a5214843764ea58a5e14d411e4ea1a1b23e140b9908c9d3f05cc0bc817b20813016078929c979b2f3415d82b720112f3680282b9212d2a860ae870b0a8127c64f88bcd154204b454a4bcd825204ac5f349f193e226e409789ea964b16b4ba84a758736) (ReplayFast.packedGroup 6 0x54549bd953383a609540858031071e3ceca98c18d095254962c3951da3ba3feaa8ac025051a0a3c7f892491e8d53b601887ab2842046c7f3809504aa074c3288fed00ca00a4011802501ce53b43b287ad021600bc1598fef046240ec1d282a2aa23477423c85ab0b3d53b6a768fff095e12ac7fc8ffb29df547422354eda8c23fe4a7684a91ff553b635984b908f1518629b84468f6f1eac12a86511fda50840148023004a039c3db879b005e041c99b81031fd23fc47a383c505160c5c35a86b30c624a2c9bd5421804600a401294208f57008c01480250f56508607480e6a6f70acc7f7533b88a6400299ac11d023612cc25884ad1ffe3fe47fd91f530451eae801811b1fce074c3288fed00ca025412a810b006200bc1598fef04620e3c3d582a90d0e3fec77580d30f0a06342c391dc9dd7047408d8031096612c47ff8ff923ea477a3d5c09504aa042c3d5928f0f0a4bbc0c684b1095a161c7fc8899a3de3fea328d0131131192632486510dd91cd674e8647200612c431880952002114c7758734a63f041c08481031fd23fc47a3816f08a66152931c02f04f942e601180290206039a44cc02f04f5095685c82db005e09ec85c825520060bbc44c4255a1720b6c0118029005e009407382b31fde0b9c7fa827d04aa498a323c6472f3942e60118fed004a42e2989c02502c14c2e17685170c764c7a958c4b1095a3fe47fd80a110d148ee7f481cb068e03547f8802502de3fcc1ad8ff52a7e48ec800524b82de072c085800329da46fc975501785165fb27bac30300d2009408092b09d4b0bdc07348d5a5563faa326c0f102f601f21b5c79f24ba1fa43a28437000e020211fc2e92ed107c61a588d530c503869208856810b143c8ef4025a8c240040128fed051e07c40788fe903be07740f08fe51fce3fd41a5823f010a405c3bc91e5000a49043a580e10c62618a11fc1f101e23fa40798ff101b208fc98590030bfa0d9636284c483e30dac0128fed051e071c1b28ff90c72114cc1082eb1fea4c4c0f8924b01050d960128fed051e19347ff836b038e3a747528ffb01323dd498593131fea40dc95193351fca14ac8ef803106ca3fca99ac2eb069649b4138863100224cd4222531383c207ac7f4816f1fc93dd67528ffb013200947f6828f0c9a3ffc1b581c726f6400c7ba930d262601ec7fb8feb000a472431892a52b1e410617295309eeb02640128fed00ca071c06c87450e961d243bf951b0f2240dc16f8ff51fe207840f581e70d8a3fa47f28fe7098a53b42c485e3031a0e4c1064ea587da00947f6828f01ca3a74a5e937d088218c44db8ff7007e116403f874524ba4a2c7f791ef09b65f624dbc48929f90dae0128fed051e0364065864d1ffe12bc2558ff91ff60fb41b584591fee1224bba97cf09810dae065864d1ffe12bc7fc836b0e8a12ac7fd83ed010601fc9858037007e3fdc9be848926765dd2326c0251fda071c0f681ef03c63f943268ff486d7497406880251fda0dac318928b04e63fbc11583f381ca0aca1b5c771019600947f681c707e63fd41b58fff03da078c7f2864d9eea3fa21f9c1e103d6079c0f78fe91fca53b47ff88670956143cc118ffa86d712aca5e8ffa869b03d40798fe911223d1a0f8c1c703d6079c0f78fe529da0d347ff415581e66102070c08108b2114c046cff723923fe2042c1df03ba3f9492f8fe6804b00940468f4720260212046c02501ca3a74046823f2616400c7f98361050254cc326987a811b023401281df1fd203c403081ed1ffe07947f381eb1fea07c40e380d901ca01ec3a2874d0e921e943dc80e104f6609c11582331fde3fac7a4914705463fc425982b506561b1480140e1a0260092046c02501ca038406e8e9d007a00fc7f58ff7046609f413d870906d60564846402583e23f940aa9003011a3d1c012823f136e0fca44cd0051fe900960aa90031fca07c40e38f47047e0fcc07880251ffa53bca8a91e50e96020c22d900082ab3f940f880d901ca226413d81552fae0d1c7fc931d1e8e05bc7f48ff303ba078c0f08fe729da3ffc7fa8ea52771226606c801f0a8a41047a38fe502de009444c8ffca08308cc11d8fef03e203647f481dd03c23f9c7fa8ff3071e50847f78feb1fe20b4415b8b409d4b1dcc3bd928f0fd23a94115823304763fac7f782a3056a0adca928ff09d4b09f4beb86311ff2400425784531d490fce7f481e11fea078c7ff81dd1fce07c407283f304fa09ec0aa8631068e400c92f84b305de1de4b7e87d3104e03cc82043f39fd207847fa81dd1fce07c411d97551fdd00967a381f101e205bca88900302aa08cc7f5803d00f61d143b883f3038e079c01294ed02a154467a3816f01e207c40e39231136e54440008003007a49ac7f582e305d254c67f892ed1fdd54460b781f1136e03c40e3951100f6002ca975511847e01840f881c701e226dc9aa92651fce0bbc0f38ff4a9df3d1c7fe930b0a263ffca889000810b039413d80d9010907c60f88fe501b20394a778f470a8a007c809827aa9df07c47f280e51fe653bc1b08fbc83e30394a988347011a3d1c0f8823f02de01e48018fe929de07740f18233268653b47ff97d70c623fe49dc8517095e1dec3f4843aaa630364072827b003e08cc2a294ef1e8d278e0f4872683e340047a381c701ca3a74a888295052e))) (q (ReplayFast.packedGroup 6 0x47c7f9834b1fea1a947a384430c6209540858031069a0a2c3bb83c91fd205bcbe891e502a51dde221825508da18c43528f4700ca3f9408f834b1fea1d741a3802507811d7617a82fb1fe23fbc1a6828b1e7504763528f4708da110c08f834700ca3f94031802f0c9e4b0cc13827b200640047f88fef05fe1adc1a682971fea075c08e952907521ee4c1646a5803a021a236c01d1de2047c1a380651fca00bc01286a508da53fc0b792311fe63fa48018fd51fda0d2c7fa830307920f02352c11f068e00a401780250d4a036c8008297051e3fc439ad2db1fd91a9613d87b71fd911b623680cb019e110c31880651fca095408580310106477c287815123ca5f447f6864f200640049188ef488db00c408580cf00ca3f943a2877102a702140a8412180ca3f940118029004a4f6c0848ff525b60d2c7f6411f803a3bc408f8ff10062477c26f850f23c201947f2810b004a3a740a985251ffe07640ab91e5024205bc7f481070bfa131425f93d9044104861a6863100ca3f9412a8e9d309e3fb4324864f0242400c7f384b32a3d054e08f8ff1069a00c48ef84df088201947fe854129fe054c8f2874b2002116cc2a43b180fe0014138415380ca3f94085850f0a4a53fc0a943ad851e3c14936411f80ca3f940858031023e0bcc17a82f11fda3fd47f791df23c2143c318830d062f1ddc42b411f80520094434411d812e01947f28255021600a4017802503ae04747f8811f1fda0bcc96d9249020a3d1c7f4816f061249ac95890030c9e09f2184c2f3005e4f1208ec11d1fce048c09080311d3a047c7f6864923c1047e0328fe503ae095408580310696047c3e783b0823f49c495181572756215a08ec0651fca075c085811f031a161c44c810b00ca3f940eb811f031a095404b8587023a3fb41a593091ffe08c403180310612111c287929b163e11b495d43098c620c2442b90030f363c043e883ad1fd1047604b825500ca3f940eb806303060c5c06991e52a52209c018802f023a400c39a863123de40047fd86b70d0e1a9239ac0651fca075c12a810b006200bc223850f0ca34a6c278c34704fd0476180864f02390c5e0328031005e0c5c7ea864f06765d4c2234317a00612b444c411f80ca3f940eb809700c609543c1878524e2034c03b8fed023e0c04018930723bd047e0328fe5021600c40118029004a039c08390b91fd2477c2788f46823b0a0c22383470a1e2c7a03bc7870fa61eb43c192a304620d2c1518271060e4e02032c255021600c408d8fe7012a0c5c328807720060bdc18182fd06023fc47fa8fef1fda0d341c78065023a047c7fc94611ffe53bc7fd8d190956495a08fc31700ee400c1808fed023e0bf47f7823104aa007406d82f71fe20a3413982a98c724002146c28b0f25047e18b807720060c047f6806502363f9c1818ff505fa3fbc1c782f71fe20d34328809504aa042c018879725461e04a989288823b0c5c03b900306023fb417e8fef04620bdc7f8834d06063fd408d8fe7023e047412a8e9d0c6250947fc9001051a54cc3ce827280ef0c5c39a8ff105e20bcc7f78fed05521e5c03b863125164d4c3db8f4680ef0aa43cb83170e6a3fc41798fed00ca046c7f382f51fea0bc47f7838f0462194404a8255266a4bbc2218ff90c76099c9a98f4700ee28ba154c11b1fce0c5c39a8ff105ea3fd41788fef071e0bcc7f682310ca209540858031251e1e04154818d0d0e549239ac11f023a00c40178e9d0eba3fb439a8ff90c92111c0ad827e8e6b1d747f6834d0f563d1c78e8ff302363f9c08e811f04aa00bc1b0873504fd3c7614b90008f570c5c06d93f28ebb3ccc1a68651062e046c7f3809500621eac7ff84b30eba3d1c46a8ff9279a0d3406d899f24fd23561a6863b133e23523aec65100ca046c7f3809504aa4a249438765248200943ae8ff90c76099c9368015068e10f428781648ebb194408d8fe7012a0954012875d279640042958ef588b63ff23aec75d243218c4775c03f27b91eae01887ab096250b47fc47ab869a0074778865100ca046c7f3809504aa4a240188025285a3fe431d8f1d24da11441a393b11ff9194618b80db02363f9c12a80230052009406380cf03aa07240e98fff1fd23fd49eb889120160bfc8018f471fe23fb414586511ff23f3c2288ffd0a4e415c94c4651804a3c2480043178052008c01280e729da0c5c8018eeb02363f9c0e487ab27e200a4011802501ce03a43288fed04aa00bca8a47ab8f563fe401893cc8f5747d47fd831720064fc40148023004a039c07487ab1fea19447f6811b1fce047c12a80310c7612c40838fe903923bd4a8851f5862e400c9f880290046009407380e90ca23fb408d8fe704aa00bc25691f51ff218ec0838fe90392545679d937aa3eb00c48ef8317200612b40148023004a039c07486511fda019408d8fe7012a047412a850f23ea3ffc0ea858901a620942e554ed820e3fa277ac09524da60841a38ef4862f4fc40148023004a039c07487ab1fea19447f6806502363f9c04a811f04aa00c401787211ffe0754a888ffb0956546c3b287b124820acc7f78f3b268e18c41a386b307821ad41e1920f062e3fc29f8c7ab1fea19447f68f331fe64fc47f847b7851e40023d5c7b70f0a1eaca10811b1fce19447f6811f023a00a40178e9d29da18c4a128ff92002) (q (ReplayFast.packedGroup 6 0x1c848014073823a3fe40328fe504ce3fb4031825502160d2c13a843725124bbc9358749254609dc218843300e623441d88f2080e7099c7f680651fca018c085801d04d21cc40398ef084ef01947f28255021649ac031928925464a1c1338fed023a09dc7fc43af84ea099c7f6818d1ffe01dc7f3811d1ff20954011863b062e49b479993611fe10c5e0c68fff00ee3f9c018831684eb06347ff80771fce00c413a831781320a367fd859b23b909d618b8ff101b6099c7f680651fca018c12a801d25124a8c13a900305fa3fbc146934684eb04747fc82550c763ccc13a431784ce3fb408e8ff900ca3f94031825505ee0bc48018fef0c76025c91e885684cf06347ff811d1ff201947f2806304aa009413382f905fe0bcc1808fef1fea3fc4801809703ae0d343b387f908860ebc7f483170a1e14542f085f31ff90c5e1d78fe911223d1c18b863100ca3f94031826705e63fc41a6825505f23fbc04b82ff1fea075c9449287023a3fe499d843a875f099c0c68fff05f23fbc1809003012e09541798ff1069a01947f2806305fe3fd40eb87670ff2110c419878b0eca1f4c94492710216007401283c5075e219c7784317831a3ffc13382f91fde0c04801809704aa0bcc7f8834d00ca3f9403182ff1fea075c3b387f9088620cc3c587650fa6042c0178025062e3fa41e28651075f075c28785e10bc608340a683ae888701dc7f3811d1ff2161c2cd887f1ff50c5e13382f91fde025c12a82f31fe20d340328fe500c60bfc7fa81d70ece1fe41809003031a3ffc03b8fe7023a3fe418b850f0a2a3ff42f98bb323b63fec2c3887e862f099c1798ff1069a01947f282ff1fea075c17c8fef012e0954085802f0ca1099e0c68fff284201dc7f3811d1ff201947f282550216008c014802f004a516c7f480e70396040c7a3816f04ce143c28a8ffd0be217842cd8ffb01321d82133c18d1ffe01dc7f3811d1ff201947f28255021649bc3f18099089a3fec7fb859b238d0636017818d1fda099c17f93c5031a3fb413382ff00ca3f940ec811d1ff2145c12a810b28424a6c184c097258a3fba133c18d1fda099c1a68ff105e65082133cff5023a3fe408580651fca099c9dc9271031a3fb40ec851700c6095494d91471fde0be421b4267831a3fb41848ff1069a0d1c0328fe503b200bc13f939504f506360328fe5031a0d2c2218ff4831b06347f8811d1ff2099c801863b062e01947f281d90a2e09540859421268a4a6a221c18d1fe20d1c7f983c707090c5e08e8ff900ca3f9408582f105ea3fbc7fa834b062e4ee2133c18d1fe201947f281d9023a3fe428b82550216009417b9421086e4a6c133834706963fa4a838ff4886f00bc04b937a84cf06347f882f7284201947f281d9023a3fe428b8255021649bc94d816f06963d1c7ba8ff4831b00740c68ef0829718ec799814a831b0d340328fe503b204747fc851704aa0a2c0a9c2a902971f9cc0f843c80ef01dc0a99003004600a408fc025267101de7f8834d00ca3f940e88255012a018c0a587671052047c7f6807706963fd40a990030e423ffc08e8ff900ca3f9428b81d10062172c2c385892a39052e0328fe5023e3fb403b834b1fea054c801811d1ff212bcad840779fe201dc08f8fed023a3fe40328fe5004600a4012814b1fea063478c80e7020e3d1c4328fe8831b3fc40a58ff5069a054c80180651fca074404a811d1ff2095408595ff2535052e03b811f1fda01947f28023005200940738103020e3d1c8948fe880ef0d340a99003023e3fb40328fe503a204747fc8255021600c418182fd1fea3fbc1a5838f00ee54c40a54153823e3fb40328fe503a2025408e8ff904aa18ec2588153031a3fc41a688d5086e3d1c1a5875d1fe906360a9811d1ff2047c7f6863b00ca3f940e8810b004a0bc417a8fef1fea08c4999838f06964c2c287851510f63ffc7fe87970f02266c0c64153a84204747fc84b1023e3fb431d80651fca074404a806304aa1d943b392410fd210dc0a98ff11e6623541338f47002a001421e814d24c9054e0328fe5023e3fb421b8ff306963fd40a9802527e910de08e8ff9096201947f281d104aa025403187670fd21d94920811f1fda18ec085926b04ef49b413b8f33002a08b47f884371fd601e48e98f4682a704747fc84b1023e3fb431d80651fca074404a8255004600a40128347284249b479993371fe1047e017811f02a60d343998ff082a7047c0a9802f08860be417f82f31fde3fd47f884f10295110e08f9262850717c42f04153823a3fe40328fe5004600a401780250962400c180927d266e0a0c073810324763d1a08fc02f023e0bfc802827a823f047c800414b823a3fe40328fe5012a07440858255253614547fe85171ffe018c3b287d325de1e049ef838f2702067ca2983c325ee3fa208fc183023a3fe40328fe5004600a4012811f060250840738107263e04240818fe90e8a3fc47a38771262e05bc1a391bc823f598487386530dce049208ec6a51e8e110c318811f068e01947f282550062008c014811d1fda0d2c7fa8ff302a6031c0ec81cb03a2052c7ff8fe91fce0f24a69900b1fde3fc4118828b04e649743a2808323be149477a900082a701947f2811f023a3fb47f9834b1fea1a947a3846d088618c41a38255004a1d740a98777a7ea3fc20a9c0651fca) (ReplayFast.packedGroup 6 0x49cc003844d243a07c2003c0e301a23fb416f92a91e8e0a2c1a68fcf2006400417e86391fde4a2c3cf925d0fd21d1421c8007202d006607180d11fda0b7c9548f4705160d347f28ff3031a18c400c9003200221e4229836d250612bc7fd8fff00e617d40a582771fea574c9eb427785160d2cc31879b24ba47943a2830d0006405a0a5c5f50a1e14549b78bb31ffa16540e1936a8033063431892a91e8e038c0688fed1fca0b7c145834d004a3f3c258814b08a2006479d85171ffa3fbc7ff85f1098a53c4914418d9fca038c0688fed05be4aa47a3828b069a01840c690030c7612c40a58923254a49b44198005029a628a0c6cfe501c603447f682df25523d1c1458025200218e422989231eca4a0c93a8ffb1ffe01cc2fa818d1fde4a2c92e874528aa07c67fb8489097d06364c4986881a307c417c8fef0602400c071834d25523d1c80082970d6e03447f59297031a1a1c3da8ffb0e923c6ca2a8ff681a3038c0f883012006400435b92a91e8e0a5c17c8fef05b601b41a6802304660344c028ff708b251543a682770f720c541508b7284ef4aa47a382971e363fdc22c8ba081a308cc07192a91e8e0a5c0f882f91fde0c0480180df00da008c7fd868701a251547fb805d006a0f947fc8453174107c60369001004a21e4073418d85ba0daa071cff101c640020abc4c103e2475a090c4890981047e94e8fe881c721e413b80e310f2009431b863920063fe417b96a281c74aa47a3811f00da3fb414788ef1fe6047c090806f00da195c0718721078e52e41974121a5523d1c0368fed051e01ac0c68fe5004600947fa97dd05d609540eb95e3253a3fcc7f483cd2531047e43c92a91e8e009408f828f0e69047e08f900310f24aa47a38025075e10cc7f6865705da4d040738fef02ae0bd404b928b1fea1e6c951925d104a1d1421b808302423f94a7f81d7069648c41d64437a5523d1c22c845b1fee3ff47e39231206e3ffa219c879004a4b6a1d7c879075e09de13b8fec876308f413e43af823e400c43c92a91e8e0094176934101ce3fbc0ab928b24ba1d141d78ff909620db21d7d2a91e8e53949548f471dd601fa1b6c4530e5d047e43c811e809f013c978436b856e0c521b1c2e325110c5e0119312851b073c7f44277804a4cf213acc05237e3f9a134c26906da0d1c7f8834d004600948028ff5078a09d47f9836106c60d5c7f29069249654ba13acff51fde02747f3838f11c109a60b7904c84cf00f4074864d00fe3fa414881051fe109567f281d71df902362288457011907c626085b1098906360c68fe510f20d347f8802500e2055c4348ff908a603c47f480e903e24ffc94c8fff0a7e145c52141f1869a3fc407890391fd106360788fe9069a3fc401294ff20724a620abcf4701e23fa41a68ff1019603a4011802505ee0bcc17890031fda3fbc31b828f25161e7c3f481571ff2114c070900f06d60f7c1ed850f1ff63fdc0b0848929fe17f425f41579e8e0d347f882f31fda0a3c17b90030c6e0bc47f7928b0f36209417a8ff502ae0486011802502c2057c2878537068e3ffc43e87990b0e04820abc0f11fd20d347f880251fca3fcc1e68157253253fa0abc34d1fe20bcc7f682f51fea0d2c14782f7200618dc1788fef251649743a2879b23ca031c0f8814f0a1e000c040845928d63fda090d22b1fcd038622994d881a3009403697fb1fde1d143f8887901ce4b6c1808ff120061adc25686a680ef073ca8d40739fd23d1c0b780e100ee3fc4362807300de3fe42548ffb019603440368fed01c6035c74e834b280e3fac19582cb0e36473424584c281c30474012933901c1047643c900080ef01b403b8fec81c33fa47a38ff100ca009407380771fda1c8491d8f4700ca05bc8de4077a25201ce3908ff480cb0c041818fed22523fd2011c031023a3fe403b8fe7004612bc254828d1ffd008e03b8fe700ca3f9412a810b004600a4012818d1ffe01cc070843701ce041c9b081031fd23fc47a3816f1321038603982671fda04747fc80651fca095413480e104ea400c31d93671fea0bd417d8ff11fde3ccc945879f0fd2548c7748ffb238e3fda070c07304ce3fb40c68fff023a3fe40328fe50216031c1a68ff102420bdc178815720063fbc3bc863b01c109d603982671fda01947f2825502160c0c17e8ff51fde075c1a5934c84d301cc1338fed031a3ffc03b8fe700ca3f9412a810b0b363fec04c826904ea400c1818ff503ae4cc213ac26900ee3f9c0c68fff0b363fec2c3807304ce3fb408e8ff900ca3f9412a863b26ce11cc7fa868705f63fba134c073031a3ffc0328fe50216031c1a68ff102420bdc178815720063fbc3b987f3088501ce1338fed031a3ffc08e8ff900ca3f94012850f0a2a3ff4039834d28423fc42f8812105ee0bc42f090031fde18ec42b95e5088501ce08e8ff900ca3f9428a8ffd0a1e06347ff80771fce008c01480730396075c7f48ff528b617cc06d91db0772064c867407384ce3fb408e8ff900e63fd413482f505f60c0c7f88fef2006025c118863b1e66563a134c31704ce3fb413a8ff3068e01cc7fa811d1ff206347ff802504d209dc3bb899f1e5509de1338fed00ee3f9c0328fe500c609540178f3b254a3fbc11682ab29a63fac97682b5078648e47f842698c7609a213ac0731fea06347ff83af04d3)))) (q (q (ReplayFast.packedGroup 6 0x2c7f5803d00020bac7fa82df1fe20f1c0028023004a0df41a393551fce544cac6922a8017000416f9040800700041708ff505ba3fbc171900305be3fb480291a48003001c002810700024aa40058ffb1fd200547fc800f1fca3d1c0398fed00061d143b8925d26fa52f4287863124ee219a005c00f1fca4aa425684ab0015000e7f480731fda003c7f292a91e8e05bc00c80071fe2019400080151ff203a403d806f00063fdc8e4946b0c62143cc2791e510cd01ce032800701b640240078fe525523d1c0b780191fe2019400380e901b60094c20874d0f7201cc7f78f49250a3fd2039c74d0f7200647f88065000200547fc800701d2469480190010d6e0c5415a88a680cb00041a380651fda003c7f2800725523d1c08381091fd221947f84065800e4aa47a380651fd6041c0848fe91fe20a44962826880cb001c06d80151ff240040028233001e4aa47a3827d0c9e400c9188ffd29fe116c4ee4015801e3f9400392a9096212bc083800ba00601cc7ff4005a5523d1c00c8f1d1fe1000600580011fda0014802800725523d1c9198feb05225542002c0011fda002c0078fe525523d1c002816f1fe63fa41ad93a2800b0234002400d820e001a002c0011fda0c240078fe5000e03a49548f4700c24994001803d24d63fac1a380d08003003c7f2800725523d1c00a800d0016003c7f2800701d24aa47a380191fe201941e180010e961d3404187910f723fa418981cb074a3012000c00d000e03a49548f4700f60234000800481070f247f94065801a002c0078fe5000e01940418004811b001c0078fe50107072ca76400580323fc4006800f1fca001c07492a91e8e0184419928924ca3efc3a292a3000a143c041827308621f52032c00f1fca001c07492a91e8e025c04a80cd1fde3f9c48a924c80330424003400d800e4aa400c8f468017001caa8800b25523d1c00682910516035c7f582331fd9003600380e925523d1c030800f1fca3fd40eb800d251249c4419878b011a3fb41a58064811b002c9548f47011a00f47f580d18466001c06d827a811b002c0078fe51fea075c9548f4700c2001c074800d00460094046926480df4aa47a3803f01a100360058ff5001e3f9400380db012e00040068fef00de3fac11a80d701a21d1492e80e31f7a3fb2071c34b04e1035e00380db25523d1c145827b1fd9034600380e925523d1c011802500f60236083811e80df002c0078fe51fea4aa47a3829100de3fb41a588de80df499c005c00b1fe901ae2f98bb28017001caa8806b012a3f9c0058347001e3f9400392a91e8e008c01281071fd20f148df92cc80d70d1c0078fe503ae001c07492a91e8e018441992890f1649c4032c00f1fca075c00392a91e8e008c012810702123fa47f89317078a09d200cc28b2aa100560b794ec801f001c084831725523d1c7f880191fda0a2c0078ff90a5614cc29d8ffd002a1d1400380e901ae03549548f4700463a740838fe902f6020cc20807b011a3fac01b843f243d00564108317001e3fe429b8fff0a563ff47f880191fda0b7c9548f470a1e001c0748061020e3fa40e785e500ee3fec2e3858723dd003e7f880191fda0b7c9548f4705160c5c28780650e8a1f7c92e800f055209cc00a8438801f01943a28ff100323fb416f83170a1e4aa47a384511ffa0aa4293800f1ffd0196011802502be4aa47a38ff100323fb414583170a1e001c07480d701aa008c74e870b00ca3ffc29885271ffa1144133807f1fd600fc03591e3211a3fda032c2df25523d1c1458007095e01940e794ec80cb001c07481528033008c012901302bd003e25787df000e03a49548f4700c210f40078107051a20ca003c019000e3fe403780e301a23fb416f92a91e8e0a2c1a68061004a0194800887901ce0bf47f78097023a4a2479d87490c6251549ee411d80ca001c7fc806f004a400443c80e706060472032d00100ca3fec80180071ff2006407180d11fda0b7c9548f4705160d3403080250d6e18dc7849565023b3fd40eb81db039a3f947ff8fe9278648a48ea4065800e3fe4a5e863101a2001c7fc80e3200601947fa80191fda0b7c9548f4705160d349be850f26ce3f9429585371ffa3ffc0ed900108b62732035c023004a057c1ac8ff280cb001c7fc83ed003201bc9548f4701c603447f6828b069a0094a788fef23be52f43188f1b25163c1c7fb925d007e1d1480b84571ffa14acc428fe503b23ffa00cc0071ff2006480184ad1ff64c1c9be401980d63ffc07180d11fda0b7c1a692a91e8e0a2c00c806504aa3fd40038ff900de04749eb406b81c603447f682df069a4aa47a3828b0032019412a8ff5000e3fe40378025096612ac8018ffb060649ca032c0191fca001c7fc806f01c64aa47a380252462400c0358fff09563fec93994bd00ca1ab49b68fe880d748c480180191fca001c7fc92a90a4a01cc78084448033001c7fc806f25523d1c07180d11fda0a2c01180251d3a057c0b083470a6614ac29b8ffd1ffe12cc25590031ff6400408e83ed24e6116c17e8fef268e49743a2901728aa00dc7fb973b116a4722003c023004a00640678006803303447f682a925523d1c071828b05be0d341b69000800f00649e9801900d6052c25484af1ff6001c7ff414b81c603447f682df25523d1c145834d02a5001e9548f47004a) (q (ReplayFast.packedGroup 6 0x33f2408caf30fc61a54493892b102233742d6871b0db223442de96010e464644b7a88e1846a6172468c0a50fc633f417c8cc30906334446a8ce69023120c66888a7014a339c2df85e70906334426780a519ce16fc4168811076e317c9038a1089071f8c34a8ca10906330cc438af2902b1a5419086a72121120e67e8815090633bc33c896125c51fc61db83d089072054493892b090621bc91190ed19e9120e40a87e30d2a120c65988d10fe1120e40287fd0802120c24384f525be118c0d78cdd30062b123f8c7e30d2a20543f88cc312c233bc37791c115e51fc637885b50fe1146e28d91f8853719bc136829a91ab1bdc2b0920091a3249c495866d2f8233d245ad3a71941229e0528ce70aae284244cc0d9098921f613c82448c871bfc2188642814b029467e4865866e485a0d3d4cd29450346ac2870c814b2bcc06885bd0b9e33742e98cd1099e1bdc05287e32c921c3c437881b0b1a060c0d38cc30b5e175c493892b25a25f2c10d83d5038202c4bd941a7913232cc06885cf19ba174c66884cf0dee029467d85bd0a9e1c4443788051036486c039858d19de069c3778ac50b6621f438d821b10c9226606885d319a21bdc44c86f10dde330c677854f0e2221bc402908b194122662d8871b0d361f8a448c69b310d21fea81870e90fb132c90d858d10f7049cb5a48658e321c5461088650d3232cc67786732c1521968eb8c208fff07c421147ef8b6662b2360d81107ad034667e80d118be440496840d1814a33ec06885490d821a7c8d588750e7e592435c472f9f524e9a360c0a519f603442a48729265e501467a93ad10da1f0c508835199a20e9c90b833718ed0346052892712561b043978c8d220262ac5088c5f19a2053406883a718ee328419b8cfd0ae20d42068ccfb0e52106467e869f01a25f12397c0a50e5e33f449589270d8242d42ff800f0d8217fc0f083c30e464cbc3828cd118be28441c081650fcf1574b28472f99f61c9c394841919fa1bcc34f80d10e5d029667e80a525a11b062d98af2814b1b04052892712561f9c38d84bb0db258023f3c0a5096a32cc65094b919ea19b437a85af0b4e330c66e85650802575c96f46c199421a4467786790d2632cc20180a5297233d43018fc1107a1fbc360870319a215648d0451ba78e1862052c5d71256249c052933f09761f9ca4686c8814b24ac493947f05b612d465988651986328420088210be212ec67e85bd0d6a24945f985cf0ba6523466e8cd1099e4b7c37b88091006146c3ff8819101e10c424384830b1a147467a80a503a243b4ab2841f2319219637887e7239920961de8ddc9043328440accfd0ae228423f8c71b0fcf1a543f1d2d717e51f5685a84c08fa704bc27a47d1a26e40d415c91448f9f50ac2d045db8bb62c923dbc7052ec11ed630882b28f571eac2ac8a508f571eac2ae85691bf11eae520854f14851e7e2da85048f3b17f4990479b80b63e42236c46d179a401a3ccc6092c351e5e33596aa8f27016c28091f702810ec61ba837705fe0ec23c3c6910c511e16865909b02de3e823bbd10b071e444a3b5c23d2e711d9e1cd89ea8ec30e5460c475d866e218a39ac85b10865aa2397d5010d711ade022840b305602aa356c55527651a9e12e82610d2a4c0a352c5272ef5195e2b48a468ca70e545c04651ab322d3a2f9d70319fd17466bc85cb872a328a2e3c1cb040d1716361871a8b2b05dc9da453b82ea5e82299d7b31f725232278c3d307a25ed43924473832a066c0f4859c800712b40014437886e10e45d4446d81462f3484a82bd213d110e06d95d4887f00bc0199663293a109221ecc9d1926101c64a4439974e10dc2008b9c886f23a45d342c1939e0b04095812f141d0b0652c81291981013e160804e819715cc40988150fbe1e3c21a80cf0196081a219c4af0bca144421a88930ae510663808726875f4e9439343ad8fc21d1c21a80cb00f90db625585e50b890dae22b9025254219321b1c10f0ed50d3625594fa8697070402981be865f016402a81c2862f5174bfc431580c20a2c16f9264844b035406e8224861b101cb4f430982324fb217cc6951e95065e08a819685db014cabe42b781f20aae02980be85534da4223428d8ba22c9213dc6d923ad09de34a8ece84eb07bc9144273906e1eec910861a84e3101c30c42698832017a133d15b226a0e3c86042558d360b6211dc3b727f907c601880210275075e0eb812b025a2b1a0ebcb23025233120cec19d163a04a465d419d825604b455e406d814201b418080e68017002c8179021056e40aa0c6c1e90bc1054e0f4922a82975eb40a5904302f23dca0a5c17302da3d8a08fc1e50339047619083d081c71a5434d84c081af11acb35986481a333d43338cfa819b0424262408dab6e3a82041c6990c5901ce2a7951680df16dcb2940658db21c6a012cbff07423162011c39718e1006633c861e802b1ba43708372801f0c0ca87400d81ea0d8a005c00b22660aec87c400b857a0ae4878400783ce5e32002c02108f1000e1ee94f68003000c1a380051fda000400395712a71000e0028fed001e3f949548f47001a3fa40b78001000e03a4011802500323fc416e82e100063fbc7fa8ff9200208ec229985500161d149cc8fe68017544c155922b0b5a3b42002cff3001e3f949548f47001a3fa40b7800701d2) (ReplayFast.packedGroup 6 0x35a41ca8c92a16b35cc64ec3951939428e70396d91c61427e48485cf2abe3f9470ac5cf0e451fae70a87eaa12b160438194c11fa64262848d20516e537b62e785fe935b169c2e785490bfe37b44d68d6d0a9e35aa834d79303894176208879ea0b34e9c33f8fa8a0af044c0b0504da58e0582334c6070cd1410e1ed840aa083169caba503d8bce1ae481cc5bd2cf140de2aa9878841f0c2c73b4209841e031c1045035860a39da817c3b706f540ae2dd871aa04316a4a58501b8b0e062280bc699310d404e2e69098a01f1554408500981760952803c0c700f940168ac90a28a3b133c28e50038a02359a800c6032cf93e9e1488fa69cf3180c32f861897af085cb844aa9955257c45f74aad955a0e8c5fa467d97ae400473c867d1c6d400633886651c612f5e5d28bd10cc62f5a7ffc6e90dca1bac32c969921cd3ff61cb8c2c9ff70bec67a46a38d461ae2286c5b70a193fe613690e09fef183411986289feb0efc7dc45338a665ecca1f4ff38ac22f9a7f8c09d22b93fbe3788bdb889e3d025e7d0330352436a4cbc3951815248649096e1132e38bc3428bce9243248471e985717b5248649089970cee2e927f6cfeb294e577438c95f308453fae21284210d2e57ca2cbc5972ec91f3633787cc9f1f11ac7c74fe98b5e14326dfd68922211f366df839519ed062e0e9901b071e1f343c0818a881f13ac023840e9fcf138c27080349777153c2b08bba9fcb1c9c65d85fe9fab26ac69a862c9f9f128ca344fcb80aa098257dd55307362bea564c399072a2b227e0c0d901b6173c4438728854b140409f423184620b941524fbf813e3f2a7dec51311d13d7e0f38f5e9f57198437a961c9f23412c1bd4f8b839e07648494a1d87460e849564a1ba2ee600488f4a198b9e50124e9c1d713a604bc50945519432154450e854f143515462a885691a79286650c8d2f0aba34da7bad05d00013d9639297b50e4d3d6601d80f102ea01ea714c09705ba4a2270ac50f14be38a42ab8a4c84e3101cab182708fd7297c5348e150ada398222ec54d23f61fac22e4f498e0a173c3934f47877a5f0a79dd1870dce5292091c19b2742048c01898929e6707a40cc4f2b85c6607491c4f218ada588239ec0ad24f21cf278ec1e11f713c1e7838c9f0d0a2d9278cc6f50cde1c3a786cb130cde2a12784c6072d513c1e33797269e0b2c8c16c4aa18baa2a82780c1711eb13bf6014813a9deb04fc5b3813a9de300c401081429dd71ba4373812582b604925c7cb8f0cf61a146e64b8fac3e2e3a774d1e12bd93ad675a878e9d9f47c4bb285429d6f02542c484ab2d71261e0d289869d6b49c44744a5381d6551a0cec19d14a604bc5044ea189a6530a52eca5d312e04ac0948cc694bb29744ea812f14293a769c196ce9c9b4164bf2909295f70e8c57d4ded89b61764786870328861502175c2eb05ce442a1d8c387076137ae6f6859c9a3337ac1cd8cf099fb149ca2194c099f7136c2ec980f0e062e9ca2194fd0a8d33d637286df0dd65f6257ad125072a0e8c57a4cef88e6168a66eccdd19cf31b41cc8aba99bb0e8c1ca8ae899a30e546c64cc38de2564206bc5bf01ad24560e489149977041c007453b839214ea1b5c03f06d5239637888e49967025cc3e4ca183c64ffa4e6c9cd2451267e072899e930f074c4c34c8d8516546263bc4a92b950aa636d82a886cb04241b2427b8b6209ea62fc64f29cd127e2f6849e98430ad475a4c1982124fba602c5b52d912ffe075983897e70c84c0d47078072617a307c7070c1d05b60b697fe979b1444bfe4bb383425fda5d4c69521212e9e2d49490856f06dc15b4b6789a661ca591c0fd313d01a603497cc963b1a54bb54ac5846a5e1a52cc10d2711294619d974894871a54bc14a118dee57824e7c1d325f12736ad096c4933f0ee4b48499b82da3e2a4c4c7ab1c99258619c9624925719e497a492987ca0fbc28549279d6e5dba0c6c59b0319249602c921e922b03b47d548e983a26122471c2b9309522d60f394f0904305c481e42a98dc21ba415447e3827204dc45947cb85fe0a0228dc6030cc2153c28d472f880e1584a5a46438ade462491240a5814a4b42320c73f0d71170630196b30cbe4f1c13844f18d2a621a1d4c3a910c9120e3388642872319f437f84310c0609b432040a5814a33f21a8c8e30bcd02962788fa518be0e4466886f7014a339c2aa848319f60f0c49289290e5e1c3443a886d10ee1cfc3e188310d721afc2f385eb303a0b8c07a85bd0b8220cc394878b06a231dc1cc82048e5f120cb2444f18722334437b80a519ce15542418cfb0d3e3284b24872e872320842418cfd2c9233f44b08915158a13c4383839119ba1f8c0528ce70d3602ecc43962d19850e4667e8915158a25842dc848319f6249c49584db0bb2167c63b96010e4e44040c183a718be22d419b886f0f960e4447487e289e313c45b348ef842e0f5a278ccfd19ea494c43687c309e233f467a925310ee20c40528ce7090644047d283b70b7a1acc17b948489e333f467a86f5124e24ac62f870311de1c9c1c184f0929b1bf44a64961814a120c25e48b58df222d248ac19f15e523be1d3894d18ed23a614e94dc91a31aac7d24811a5824eca241c7e31022047424185bd114f44041c14483814a1f8c408896303e6120c66888a719ce17a441688712766))) (q (ReplayFast.packedGroup 6 0x16b420f86950e363cb41ca843c8d8f24242d6955f109a1c6c36384bb2f664ad2426c9092abe173c36e86d9051a5b5a28dc4070a35211e26d93fd051a4d22365c633081119ce30186fb2db5186e48493392519172e204972b0812172c42386cb0812005c42790830c3616f42ec844f072a326c42683b71f4a1a7cc1b86730e1a520443a81f30e7e0f541829378909b60d433992028c3721348808395219e186c37c8c4e8c370e5464d86730e1a1344319869b017621bc9f188370da2186c12380cd05b1213e48486cb0ce6005c42385ab0b9e557c84184b7109e5804bd9885910b61b8c37987030e522124438859d0d3e1c3423196e31c95213e48484b70d725eccabd4847908e433c2044847908e12f2426c39520fd211e3658017109a15244238df51c7a201c4908834909b169c2e787d4908f005c84186cb08120e541cc8ca51212169caaf85cf108e15242a798ab0fde2c3a423cc93107319cc888472f92121c04b0046cb993a102620486cb18ce0e84603882907462b8a365c0171ae610248418d7b1ad635a436589091ad6101c6bd894f0b9e169ca5c91011aea146c6b6909531551b2e6b897710d1e19ec5b9468f880e1cbc36586cd2af21862204cd7b1ae6005c6bc84090d1e20e44238d03076e44047d285bd0b9e176434f8d712ee235b437b94810e1a07cc43a888907a9211e2d58d6b129e1be4633870f074221bc60388370d360e8c38d8ae30176211c6b8945f0da23ed45b9484792121b642e784b72c0120e63478d7b081235ac00b8d69107244042e784bc907335ec6b990e71a06173c37c88350a921fbc4d64835ac16452a332c56922210ffe12786651301005e32b801707fe20a4268801707fe1214414d8c70db2012440fd00911e6200611a86fd8566617417d87248b2302eca2081c308c61642347d2bd1aa5195e319858e8c7b0e545ab4633872e0e545f1458f980e0e8463344d1872a525a242cae308530e8c63343ffa1c224841ff44099ae619cc6bc43ffa106005c204972b002e420c204839519320e641ca8397002e132c4858be3156a02ecc6386d907fe517c64d43ff92120ffa204cd7b121235bc265894f18ce0e841d18c0715c602ecc63945f0db235c41ffc21b20a603642eb960087171a6c05d82d6845b1cfcbf086ba82db2424a3f4017a17205b420f882907161a3c00b86ab08f608b4bef8c2a845b242491483b9077652e42de86ab1f4a08b4701897f1c0e346c2358605066e1be4a0784cf1bf214cc9078397184e1a5407e8ba9055f496416a422da97216f435584cb045a38ec235858b103e5f7c42688ee845b132c2039229077252e42de86ab1f4a08b433d97df055e2e8423586050b1644e440e82a117f60cdc37c8850845b242491483b907761aac7d28701085a262c69286f90e5e51fc712401792121a3c00b89831bf6387c6f78e1b0cc21bd428d872f1c12385c25d8532802f1a3c3198e071c02198437a8017072e5f7c61340179212380c302846b12f625fc4be83c30d3e10a4b71847b07fe1024425884f1072210c40094c90c7a18fc1168657099e13446fc80170a661fa406c8325086a12bc242858f030a2c3493d96bd0e42454232bc6572d4918ce26588471c7638dc30288350dfa1a7c3198fa52fbe34a4618833722fa553a37ec60508d65a94b7185bd1096440469483370dfa214241ac6050996101c89f842d106a1bcc382873b066e34a2423c8610996101c4b984292c2210b434f854f0e0a1c0c4238e0e92e7101c71986030dea146c921872f1c220cdc712823b1a49218633d8661173d211e20386030dea146c921872f066e347c9978d1c8d1f38646ff8e2d0d1e38ac35589728d1f11ac2658e310c0e1bd4589869f1f4a348419b8861109a1a3c1508846962711acb5286890b7a212c8808851066e34824b9c397108f5f7c616438b90524304414816d108e371c265838b297216f41c98dd112e611ac2c5881f139a213434a954f183523beaa78c308717101c1c98dd51ba2373c7d586611bb637641c5842988d610a2423cdcd105120f648487051bba4f6c391482982da35cc6b58d6f1af6101c2658d7708d620a46ba86ab297243e42de92df242a162a414c4070a3619846b687030859206648497b707765ee4be588ee8caf21442de83372202346a2e4c395014905b685c816d21c110b623584070b9105b62169789083e05b42168c9d072a24842038701108e02922e4d39d207210a22c6d7bf280910b66bb8d731ade35e46bd846b080e132c33984292c221a7c87c416d9796172432b840702da387471c8e3d1c6a11ac28d8fab0852384c713838b8d3e4cba0b6c40702da387c2168e1a82db101c2c684cb02da38cc71b939d2c2215842de85490732388c3f78b1282db132c2038e79071643140b6811f2155163687883931b920e4c6e8846b0b19195e70c8e2d1c6238bc715846b0cae3e022e4cd771ae635bc6bc8d7508d6101c2c6c6a1085105b641e880b106a2064265947b25be163427984650a2607640b6877b105217242f184bca24b00bcb505111ac164b8a87ccd6b2ee2153c9978d6c8717180cae1838b106943c61c98dce87170e2c1c4873b22f61bd437e83b71a51439e6b98d7b1a0635c437c872ea1c335ac867c395192943061c98dc898570e5c6154ffd9ffa35ca6e3c3931b8d37361c98dcca173) (q (ReplayFast.packedGroup 6 0x18a2848d5c110f232eebef8cbb02390dd61bb909106e942663058ee8978f1a143368bc6a1233fdcbad508d893255d2834c4b901cd129638283bf094941461c9839b18e5298e2b7855514c5295e536856114ad402e2d3871a84bf00cc010825e9cbf00740604e179cbe21825cec2110b5a06444a345db89b6176a495c0330559218649588611256385c5ce45a389aa16a467781150b452d06805839507422d0281cd73d288662fa805cb53072e2cfa72fce5f11a224827f8c0d924553f9e1cc83a516813f9637884d50dd93f2e7d5803497631bc44278d28975f2ebc2aa8bb09f7f4b3c0524fb5825207ec8284e5f9cbe2e3a7d9c2d31f960b525cbcb970a9e2e5272fc3930736397a792c67b0d0a3c927d5d8710a0d3d962b4953a9eaf24942854e5f98ce19e46394a7183de039a533ca671cbe15745384a678ade15545334ea78ba635da752c5a7213d3a8635880e69d3b0e7c1d18c8894a32944bb04e79876a039a725cc271b7d345e68b839b189d372626e8dc89c7b03ec9464e39824e61aa719c38322e138ae0b49246961f15e47504633817616e40e041a78436556c0d387ee8b2316e42c8458f961e2c32242c48515091346267940e890b0e8c5ab41c3aa560ac200bc4850c66070c242801709e21342242c4850386005c278858e9c4f0a848c245cb8aaa172a711c583296d385e3378e2a9ba30a84b574c3198620e846524dcf906e5582214c98105a1070e0e1839908512b8e35987248387070c2688ae29aef37443914a218b5e1354a5b98190b9e521a466c1df02c91ece2db94b70a0e136471643f18b320fc232ec3cb1b9d12461ca8b72845728841ca8a008387420c00b85b70de235dc8eb81c3026e38cc11586e309aa388c371821723aa38e2115c017210635dc0e181371c4e16dc378871b04561c0c24d806e845738cc00b85b7210608ac0e08d77038604dc378871b0922151c24698028923005c37890831aee070c09c85b723ae4c64719822b03824c8c09b8e270e36067c2c187eb00de10442488035047a54ac1f891df0cba1c941e983d505ee1acc4b083828cbb346c39080e90f6622cc32e47b397964674897919f207e441c9c6913c87e3385c393422b9c66005c8418d77038604dc71381390b6e1bc48eb847f0e36067ca19929507e21c14381870111fa605c2c187eb00de2f2c9d790b3218e3f7c8cc903f082212443d98095022203ac01c8035233a02ac11588cc87e3005c8418d7703864a5410882171c6604dc09c85b70de2475c98c83f10a0a104471b87250ec623f400b86f1006a039c6e7823d2f86392a1f8c017210635dc0e18e3d0de2085c09b91d507e1392e5e5800b131a2d1271ec0170de2420c6bb81c30b6e475ca198217026e389c38d806f0922168c8ed8e398e4e38de47e8d1a9c67005c6bb85b70de2128438d43f18e06440439383f10776493a713c5b70de21c6c10d84a1038238bcbbb922b1c4e175c20c4e2f8b9e12345d34e27aeee48ac0728e258bae1acc39444a58bae1c9a0e1c5b70de21c6ca0c8e251c5e61ac71384a509221c0c0e181c53006085c108979329d21bb49068e3181ce346cbe14e2f8b6e1bc438d8e2509aa136471684a51eae1432716d0690385389e2db97ea9c4b1284bcd4d779aee12f2711c1c12eee16643934e1da3b61c9a70dc3d51c335fbc1eb4547aeee3ee491543f18a8e0fc47538d2100560cf270bcba72eed384e285975f0a1935de00b85b70de21c6c34e8d770ba138362eb83b9183535de00b90831bc642d46bb8e0c9af70e0c9464d77802e378c1ca8d7b1ada35dc37b860521213836aad8e0d1d3a029470988750e7e623464f87010b1a5ec42e785d7183538366528a010aba325a523ce31148e15747064e13994a3ecc64b4e11875e001c393463d8c7a2dca707c21301ce03f4a264e098bae2224bd78c9896230e8c58849c38d96270a701c6c50e51380634a91cf12c52c3e58b854f161d37fe06d84c09bf737ec1d183a517c537ee55a83a1153937e62c08f4091df1fbc2eb88ee9beb03ec061490992123efa6f7c9091fe1376e48497b89bb324247f34dd192123f926dfc9091b7d249648489249b9f24247b247e392121f8a65dc909197522d648488b4834f24240d34dcd92125eda21fc909087d0c264848308916724244594dc992125b326e3c909242114ce48485329af324249394d73921242326b7c909267135a64848ea4801f24240074d53921262d26a0c9092cd134a6484974e9a4b2424a4a4d219212580268fc90921d9347648497ca9a372424bd94d0392125eea64ec90926553266484948c99272424bda4c2d92125cba615c9092b11309e484973a98372424b834c0792125af25fdc9091a812e7e484949c92cb24244b24b13921254324d6c90929e1262e484900a9307242499f4981921251d2109c909042525fe484947092fb2424a4749739212516a4a7c90927ad242e48493da91df242499b48899212483a073c90901cd00d64848034909f24248d3484d962e0e8c65248298d2a2732408c84910811b2e097812b14011b1e9a78ba08b9716fc408440992822be41d18c7c82bf173cc0c96ed0b41005e20484d1002e172c41486ca802f005c2688408802f420c2e580170b5a1b1c26d87030bb252e48809705164a057c84c46c7881218cc00b85cb21061024363844f0af6) (ReplayFast.packedGroup 6 0x1741198b930826504cb31825b0d220fe40348df119ea199c43c841b193101a643c8e171a3e08cc2ee80d72105005670b828f0d22199c1198b9300d21c8400a466790f220f43644069851e21e470b8233172600541df87050e46326425d828f10f2385c68f8233172e2e4c78384130d220fa400a83bf0e0a1c8c64c8df1277615ec03494730837260c1d8c0fd05a901a611988791c2e347cae282a90c161bbc38280690761005643c8e171a3e57146f8801487633ae41d84413846621e470b8d1f1be21a4438286ef0836188c02e8413184e1bb43338df10e0a1c9c5cf84e5005e452cb8c4b9f90f21774834441b9be221e43338df110f2347c382841b0e4d2e4e6f888791a3e1a4438286ef076e44045c983e923c6452c6df9137173e48ba6dfc6ef0dd23e44a398b9f92c638049904b93a11a106e85c81ed1ead0d460f6837a851f21e470b8d1f051e3c1a00ac38700290a3e14784a51be221e40b6428f9c2e08cc14788791a3e59cc5cb841b23ee2e4cad688791c2e347c11987050e4e16f41d886850cda2f1c1a88bbc97271a4443c8d1f0f0e18348a586e90dce1bbc18b441b846615ec70b828f10f2347c5cb8bb50f0e106c5c9811313ca0e1cb2d4b9390f2385c68f86910c1a452c3748df10e0a0dec333c3bf20d10ec61cd9110851f1a4443c8d1f0f0e18348a586e92ce637c438283b722020dec7c8815920d247da119ce170e0a08cc5c9828f0cce385c382823309a61bbc43c86911a5a2e7c8f183b10dde10743118e4a8763385cae286e90dde08cc5cf84d30e0a478c5c983b102b636fc8674b9f8d221c145c984d30dde1e1c87386e90c1a056c1d84b9389a61bbc43c860912c25cc46e94667ac96199a119c7051c2e1bbc43c8b9313423fd46f88233205e2e7c1b4906700ba41a4a095067973e056c81788791c2e2e4c4d086910c4e34946dfc25922b12e7e8178b93134221e470b86ef173e4724311805d20ce469c6df50679c2e188c37797310dd60ce483394aa973f1a4431386e70c1642648f08b9ea05f08cc5c989a11c2e1a4414796730f0e18348a5902f06ba48b41449728a05f1e1c3739673239257b45cfd4ab0ba61612119cb9313421c1470b86ef27fa1c9c5cd8b9f205e188cb989067067208cc8f1853106f540be4d087050e4e385c348828f0c4e182c85591e12556149c75c965d16ad2e7e5c989a11be23fd470b828f2ce61e1c00a922d070e385c4d08df10f0e3774306973910f2039c4449637131a43c45ab4b93851e385c43c8d1f2c990ec638283b1062e5ce41db943e926b137c89c441b8d2e2e7a147c41b1c2e1bbc43c89a10d220a3c2698d2d126a1074613880d0c1a34948a5815b062d24d670b841b13421a441478d2d09a61c1437788792ce657148f186e922960c5c0ad8925006a52a4c3582590a4e440454d43178e0a40bc1d8428f883626847fa88791be2039c25d841b13420a3c8e48bb51fea21e46f880e701d2385c348850f17362e4cb3183e92efa47dc49a9067116200dc02d80510b0a279409690871ed6420482f829508a60c5a833cdf11fea1c1470b86ef10f2017412d8d733166260c67a849f2ad52e4e20d89a11fea21e4363cdf120d10a3e70b841b13421a44377839507360e8c147823b2dee2b82147ce170836268434886ef1fea37c4b3995c50c163d5cbbe860d229647843738bb50e0a21e45cd89350bb229242c289e522723ae409689251726421c7b59067051e1b1a7abc87920d137c61de86af1bb9106e3828e170dde21e430497310836134c4b08dd38b762e4620a8df08b771824b3b862731063d5a248c4173175106e20d867f0d02124220dd1a510f2385c68f839b08362e441db91011f725f0c2ec823b182e62cc6a085ba9723374c3428b908837385c37786092e6221e420d8413006a469ebca9158a34b385c30486270d3245628d0c3a11559467e096856922f54636b879442a3132fc41cb8c74a30b0e841ca8c12a2fb32d4052846b19bd305e1d08c16968b0e845a2517b8e2221bc40287bb272e0d12333cb650cce2da2876c0e501b20caa71ac6671d452f563298b689747036ca3447cd8f9a2e8c33390ec9777042419547cd8d021f325d1cb6907462a424d0cbbb13422e8c3378e3497771a1433f866d17a92ebe5dd8baea2ef2d043408af49763182438488792cee107420a963317613d5e37788790c4e1c647ab4dd3970a1a046e94df18c1210745d84b93972619bc6f8515d9a5a1bbc43c86270dce1b847ab515ba27204ea782cf050c5d2e5e5da915b172e153cb23515b8d0a19b42ac8bbca2b32d043428656971b2e341cd8b60a2a326345a0514b84fa5ce4b1440158c1a09f400a514599060e4c6364d939b1e15546c94d599ab2320a89cc70b2ecd44de34895c527a218a289ad0c52267044c09d805921cd2a3e1d18a8ea253560c16a5111aefe2e1287cc6910dde40aa860c8792156571402e8c2721820dea855c6910dd242aa06bc6850cda2f1c5e98bbd1786035c5d550f18d0a19b4876cb7d07322a3a873c8790c5e18a4870c41d1a49427e374909ea19f1bbc43c8d251ae65712862cfc320ee05d486c4a49a55648b431749e593ca19bc3428a4893cb277433689e4a1831a447fb97392fbe096a85cc69130de189c37486e1215718341bd97392a5a1b225cfc8790c5e104c5cf509fad2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb64713d2d305ad385e0309264862b03cc18a491983a62462704c04527f538160ea980894b300ec52c443988fe10e221fc01f087d0db60e7836c86c705e41b14e0181ea45e26f5c4af2621082e07a820a9ba7041c8a646698df619a26e7c605227e5584b74987507f2091c2c68ca69a270e4c4fe458d87165b94a20451dacae08cc65a8ca91a2616340a68cab0b7a14726dfc39f225a2afa4e0c9c11b530e7c1c989be938327041cc8a1e9b4336842a797209b4328942ae8d8e9b0b1a54c224d75804202e402d92128b4711e42d14d65889e45c2329c6eb0ca660626afc6ed26c613ecbde4d3b82d642ca69ccdcf10b134c62b585712f45147e0a6851f242d34be1cb83a118f12d0e5a1965498d7086c2d9970d2f35265e4cb8be7072e31aa4cbc3a1132d323e51e839b142516461fc859092ef25dc6b28c8e92ef0e4c4bb4d27a0a2357c1ca8c889a475b4472c4d138e02173c0af8191075d2e7606c8b9c98e7028c243433185920cc2617c1653026077c1e94c218e023a92547ca8f18422a525dacc2f176a34c2617c5610aaa34ba610c3971561305e1d195a6982304bc45d4bf98ac2153c665466f874619bc54b4befa88e0f5256ec3a315b92f4e4b983d4978f4ff4a45932e95af316c1d18ad6978733a42b08cc496073a74ae68b02976f36a42df8da0976b153c69c4bb18d2a44a45f94bab8dbe3ffa5cdd2930bc109de06c83bb042209dc1ea81e917352e7e29980d9042e2fea5cdc6c30e51176e2ed85d9075d1c863908e08862f1bd418b4b998996553253dcfe714f60e8453e4a579ca2295a5cbcd851b4261946d44b9397260e5c1ca8bdc97272fe41d08c4a96df176c26d97052bf509e613c8c73072e2fba53aca7518425dcc5f04b6d9b3e15745154a8f874a22c61cc8bde8cdf0e84afc45bb866e389a18bc6f70df234ea119c31713420c5c78385bb062e08cc2db866e84672db418b8f07062e26842dd8a8f317208ca2ddc3170b762682336c699116116ee336831716de2e4c78385bb176919beaba88608b770c5c11995750b5a2e5c5cd866f062e16ec5d08b990c0e526a5cbc3951ae92db618b8b6c87d3169c1f44b95a2520b4a5b7c66d062e2dba336c31713420c5c33690f1172716ccaba82328cdb456418b8b930cda2ed2458d00905b202dc458466d862e08cc3779575318e16b43368685178e2f4c5d5967117852e4e18b90f0951f0c5c342866d151d2e3e8c2918896df3c1c5b6c3a31e1916ee00a8b6d0cde348a209c69930890c5e2098b6f0b6e16ec18b86f12b7e005a5b7c31720f52d5607c82d4968b0ec425f4aad8b4652da541c69b2839194e2e7865294970e0ca5149e7982e20a24f2cc61072a344a329cf5f0e4d0c5e18b867f0d0a194cb26482997ea0e5c63c467b81fa560a18bc3170d0a2d02209c2330c12104c2dd964d105219ec1198609082616ecb26882930fe091c00a89e50d022db437c919f13b92796304987f048e349c37c919f149520a6342867f176e61fc123801516de1be48cf89e68cf738143408b948ccf015cbcd45bb882616ec33383a12c99199e8fe8c2e8b77104c342867f2dba593224cd2df19bd106e55691a1074a2b1a209c23310f2347a1bacb5507462a0a18bc8791051096e0968f8e8467096c18b8921002a0e0c8488233171d0c5e33c801684f30e541d08c1084b7096c13c867b1ff909e65a28b5684b71a1433c8b4b07422d8a119cf251ce5035e089904a802b005411987051c2e1bbc43c80d704b61a64bca82591a5a106c6138035109e268437684f12296188c18b81130a1640842d7837484b7385c3828233002a104c4d0841b01ae189438c8609245e58c495794730b76135413c825b00aa38b48bb441b8c1221e469686272c6209e45c8441381ae385c00a98b91c2e1c1400a869128e65a5c209984506eb21e470b8d1f13ca00543488d2d255608cc382858314be106c1c38223226a0dd220dc8791a3e1c141db9101218205660f685e081af00541198e170dde21e45d889a10d221e1c33390e70dce1ba4306973901ae13c418b815913063c1206bce17002a08cc5d889a10d22611470b801504662ec44d0869121ce1bbc3c386e90dce18343339739062e0564089977b2ce6105c20e83f91a5a21e42c18a5f296e30b406b85e1018a3c3488083872061104e2d48fe50c4645721f4c6e70b9e37aa034d71b0279005600a83b70825005600a8069134102363828f91220101a6034801504661c1470b86ef10f218240468f47094a1c9c2e780e70836126441e8c1b07d120f668e97ae893351cc91784e51a51106e382808d0e4e173c2528e170c1201a400a801d04b20174313922b0e320cbc8bb408d9c2e01a400a8233083612640468413802a104a046c60910f220f431387051b9a1bbca098357011920f638286990e4e51cc917825b184e09e47c844998c121c1437798bb011a09e412d849923ad106e70b860900ba62ec25e44138826106c1c98b530d0231e220dcb550d02323a209c39b2e2d0fa68568af5211e1a045aa428f80aa01640e24069802a01a44d0408d8c12564c1f2963080d3385c304987f22b10056147801500ba385c31186910cce21e468f82330e0a1bbc20983e9282601a439383bf06de0d5464c84bb02064c842bd808d13c901a643c8df100d212940b640698e0a005470b86ef051e) (ReplayFast.packedGroup 6 0x6ac4e0437582fa15c420481ab82fa0e040d581f906ea5aec1cd81aa86eb1be4378837507360e1451c8a0c870b08cc387886f1092206c2a486052a0a46ec1fc82470a1a2c3ca6194bf0b1a605c50384d7141211dc501986508d6144c850437587360d4eb2c8a0a83f305f42b890828357277c0be85691aae05f42b785710de206ac34c96f71b9506ae0be81818ae2005a0bec17d1f7d05fe50b839b13f505f60be817f07360e4c625417f82fa31341ca8d0082fb05f421e89c082fb10f454d817d0a3a10f41d4823302fe060437c870d10ea1cfc1c28f91061e0e7c35d869f07364cbc3f3418184660ea421e851d02fa05fc37c870d10da1f0c1cf839b1bc62ac20bfc385044605fc09f8f91061e16145c290c482ff088c37c870d10ea21147c88797073e05fc304917f010e3c841cd8f8500f22ad20bfc2231662436a0bec43d1536147421e83a904661be438688770efa21b43e18875108a06ac0be86990df21c3443b877d10de1eec1c28375027e05fc1d18c8118fa04ac03c81811ec606b4044800082ff2bf44ed8ab282fb0e141ba8797160a18248bf808703f20e8c63e80791a263a9c0a6817d02fe3dcc0d08fd31efd07e65598af9066a01e46898aff029a485c7b98fd307e63dfc7d6838f15c106ae37c81f904461a64386886f0f760e1409f89a70b0a276c83b90d903562aca0fcc2230df21c3443687c310ea1cfc42287ed070a0dd43cb8b050c1245fc0438fe7066a0e8c1a988c7146e2c0457c850f0d4601e4a1b8f850d7e118422f81f9001a0f6cafa48e58c1223923b3c39d0ecd10f653a843d07522bee3778a398d325bda4edc6f9025a466ca0a83f9048e18ba21ec3a9087a29d4469c6ef318e12f228ec43d12ed0ea6693851d04660ea437c870d10de20dc4d395b9002d147611983a9087a14746d486f90e1a21bc41b89da8a3b234c11983a90a3a1be4386886f106e44fc51c839b07f22c3c43a873f108a0e147c7830f0f2e0e7c35d8ac315761a7ca02814d3062429251cc6f90e1a21bc41b913f07f22c3c1c28ea714720dd228ec3a9087a46a21d4c3a915f61474b478e728a3b0ea421e8d18875308cc37c870d10de20dcab08afb087a0ea4126839b0a3a5a3c386886f10922fd45c38cc48a3b2bec1cd82330df21c3443788371612147451e8a02961308cc37c870d10de21247868a748a3b0ea411986f90e1a21d4422843d11a62bec43788372ac209341cd8b090f2e44fc1fc8b0f0b6621b4407873f002e5ba428e8cb096131be4386886f106e21245fa8f0d196a28f6b74801687532bec4698233171a0ea451e8b6314e928f637c839b18cd0ea637c870d10de20dc89f83f910da1f0c1cd8b0f16ba0ea45a94a39829a005c8528079304a3f124edca3913b5234e1198385087a28f458486f90e1a21bc41b88d31b5228e2469c233087a28f4469838504460e6c6df90da9613088c7b090da91a7088c37c870d10de20dc1c28f2506ea181458488d303fa436a51ec43d070a08cc57d8c87002e45c42c285b7147a01e47e28c8fa63a022404596ac947b08cc51e8c87971a5a3c6474b8d8736275a5c3c8351e1a32d251ec6f90e1a21dc4188a3c96c71be4386886f10920e6c7868b62947b52645c64a39947228f48a489fe91a7379c6f29149190d10f65c3843d0466234a689d5670af2022c7e148d39ebe0e14469839b1a260e6c7c7839f0d222ad403c8a491f891f9e2c087e71575234e37c870d10de20148568ab313fe3ff464088d3208232127fec69130893f9e1118ab3190e27fc63e81fd2b393d7e37c870d10ee20c47af839b073e26ec1cf9499157d28de11185830fce28dc86c4f9187363e3e1cf8a7c9ebf42b48424f21873636fa5c3c43d29662e1a6e7c139026e34925c3c43d317208cc1c2858522e12e169a9914092831a5406d832319ea0b4a21ec43d170a465c1cd8b84887b2e14119843d12821be4386886f106e0e6c1cf89a72b722ad24a0c2330df21c344378cc3128110f653a8233170a2e1c1cd86f90879319e5ad883516b12e1e5c382330df21c344378837227e0fe45c2884909a62c3c1cd986b14ea049c78683931b9e3d7c6338a032dd22802633c8770efa080c7908c669ebf326cb748cac9b9f2d64b748b56970f2e145c3908e9a270e7c4dd4b87970a08cc37c870d10da1f0c5c3839b228a344c21ec70d10de20dc89f88491e1a373c21e4d139a260ea45ef96c116a52e1e2788a74970b2bec11986f90e1a21bc41b8f252ac242141d1952095f708cc69386f90e1a21bc41b8afb10921814ab0913f048e0fe42c686f90c0a2e1490296eb18fd2e165c396e917092beeadd956114b756bc7cf824d17c1274ec08900883af274c0eb8a5a928320dc4a096e915f5177e2ef80e69eaf022c2268fc49e4b489c64449c38d96270c55a43f382c6059401783f28887110c4c04f0dad7e1814b0e824707f21632783c0b101cd3c168598165302e60940ef90891fbe05d487247e79e0a60943f34f058fce0594c0b81df21892c1664583a316093a9e64183a315fd28de51b8b269d3b10c489d4ab195762acc4dd83a9156138260758e089cb3182484c48618e063a9a347c5610d1d19f6430867c91c703ac471443f805610fa329c6e50ca523d647a8d1e91f323e468f4ca1820e3282728c0312da9301626b8c04837306e427f813e9c97)) (q (ReplayFast.packedGroup 6 0x2fcc17c8b5f206e2d7426987031ac90a6e389887710623d9c7959058835b305c55f829b035a22c460b8ddf213a0c943488233117a0e8c7a5853315450a6e1d081ad916237d460b823314f60a6c5f18bed152a2f744ba84bd2cea2fc47d1826d035a409a14dd5f90466305c4588a7b0e2621d43d183051bf612f4b3a83a515860a6c03c89b89163305c55f8dfb1bbe379484e8a7b1162372c119871310da1f0cb3a897503e60e8c1ea8a9715560e9c7fc48b191622a526f2c3a1151d377e60b84bc9bb32f8c2b58bec9b97305c1d18aa69b9333a4b428bec9b7f22242eb8e029b7736ec6fd4c178dde287434c94c4943b28745474ab9982e2ae228ec51d198936f6674856b194536ee2b889b99b760e8c1d089b89b7727ac1d289ba957f37ec2b58dbb154e0e8455f4dbb874a0e8c5f64dab99ee337c6698c610c0e133c3ae8c7897474b9452947d3a5be1f4c5af4a8b95164b7c5444b7994e60aac06d82b296eb5eac5d182b296e72dd45b98b790aca4b7a493c1d9124d260e34a85df13065be26cacd051c5a015465d40dd81ba027c06a80df2a6e15146ca40d18dee034246bc09b130a235a6d4c09f1b29235e81488d69b2b21e404d8d949a171c14b918d0b06f5367e6c6846b1b553656005898d11ad364e38280e5077e2b8a6c8c029005a1392620c9f518810ef62f88c2b077a1c9a6c5c67b2ad533be23c8cee818b0314061801d293d36264c28a7a9b0f03642f04d818e0a0dec9828726949f29ac2358a4e975b46bc9d08540814f2a4c5d680a7169d2a8e5538aa5206e2a8a688d1e3283d34266d98d9b0a96369a682c32f2ccd304e402868c96df08cc6958b6f16fa5a1c6094b6fad0e3052415c703300617645b7438d903621241c696648d1b20ac42c903c8663015419843a98d2a0ea21c6c38d0d1928fe7d4900c91ab34246828a3f11aa3442699c6071a653596a9586fc9a930ee4be14d459b62362c6dc868f1b3134ce350846b25952e062358b809a573444c468d0e8cef2e0c6e286771b752db66b28b6c986b08cc6a48d331a8a1a3c6954b81920a20443cb4a178c0e285c4a64b7da01a57a43cb451b9b2e36dc6c48dbd0a36368a593cb8116fe62345be437586ea15bc59348d588d63e0241ac5bf11a91df63be870d10de30d4265883510c6180c6c34c359b2a30d46c7477d9b2236743be8d809acb15bc2aa8a26964f15745934c35899e5ac24fad6c713ea157461a4bc9a25e441cbc2828523a2454a5d7cbaf17922efc2a58bb89ab70c2c43f4d57877606526aac0e507763892537ce5d0aba29ba6a6c3c91c3934eeacd84f29a5345ac7ab91609a3325c48514b6fa9fa2dba68bd3bd26c6184a132c76304ca1c92689c5851ca63de2685c4df0a6248fc39349e38332079c4f14309806a0c240898540800f001c7dc4b258bba2c92683c2e705ca448a59acf7520b52c2e2bf8d64948f00b421297a88ab315645234a3f9bbe342a101cd930a9e15846cf41fd83fa28fc1018b34947f28fc0fe8b0a970f16bca618fab2725275614680e688db11b40b58f4c891b509c2f8848d0b39080610089d490bb21745c38f6e8aa71524a08855294ef44fcae18a769a0356046ec859e997732ec7164cb99f0a32e48694cbb9fe20302196c2f7065929cec5882d292e325c472a8401080a39124b8c403080a38fa47fc8ff054225c20fec1fd03f637a2100ca73040228fa65cc44d21a9321e07280d9065932160bd90da8d135b8cb13868899033f1486d816f214931f623a946c98cf1324b084c4dafb20b42619d3690a8530a649085851ca645c25fcd0891a763f7a534c5012f912176726817520910f8e75c83e310ba29a24c3d153218e44f48c09089130e40fa5f7d1311b9200d24fccc291866159c4fc49e9806210924f0c5050e3218b22b6c56d13d215ac4f04883a1be220c7e6456d8ae215b45e44b8d8b6e16e420f4b87afca3dea434d77510d12e16348860d0c592c0668d8bee8fd72c04ae045538fd6297c2a94637a23605cc84d46358c6a18dc31c916c8c6b445c31a912096c72fccc2e97de966343947ef816f2165261659889851f320a2c87b4b31a21e3e9c8754b0980b61092582d1cf270d2c06aa08cba857743a481182bb22152bfe1dc80e695fb111475c4af981b603941104ab3a84e30ac34e4ab1807600e4000420d81e20832534c3e32b45156e4fc855b1875154e558856d0aa629a2558ca730ab6398254dc6972839298628b916c94732eb42358bc4907f20fc401415f8b4e057a51bc2f70d65285e1d3957b2d5128260d68486829b29dc6a6814d1cc91cd6202969d2115197e39a86b884e3197c301827088bb1004218845c93b71c1475249cb9a4a309c40649c7abd21c3a1f8c4d907e115662b8855914c127165878f1b28691f3e3e7847902be27060188194934f1c1470a48b3a9c222cc69449758ad617ac8ff91ac918f341c6858d0d0d1e34123f3c5a71bd91b4636884f28efb153c41a46a3a4364b7c2c8c1270b21186604f809b05ad176e0448fa08ad31c0c2ed451d8aca328a21ec3951aa910266ad8c8487e71a64bac43a992ea260cc4480e683f31b94c2e8ffb0e4906ae5fc8cb90aaa32f20bfc6050c3258d439d417d82fa07e4964417d82fa06ac0bf417d82fa06ac2b88d16835706ac53a4385938a153c4e34375939615544e341ab86ea) (q (ReplayFast.packedGroup 6 0x8cc387886f100a1ff41fc8b73072a11845ac4487890e0e541d09185311a3052243c0a5311a46221a7c49f03ff04c45a041f783ee0292098c0750262121c0ff834f202e0e84b9f856f0ad627ba1a7c48700ea07fc1a781310466405c37c870d10ee20c443a873f0742279c1ca8c0f16de28fc2f3869f0b7a5012243c34f090e1a6403a817d09db4644260449f87e601d2243c131046607fc24f839507425cfc6058561090d127e1a789e689330e5460644878df24b545be870d10ea21dc39f88312e7e4614380903c83ff01d41a781ff02f90d3e03a98b900ea43bc1a794b302fa2fcc1f9841b933e0aca1a7c6ef00ea1a44acf9675026208cc1a7833507420e548c28c0d1186302a1a7c131041f0e8496a413180ea1bbc20d85b72b7e04c437c8233069e121c6de820f1bb1121e37c8131069e02944f38b7d04661c3443b883110ea1cfc6e49687207a1c04565441b826201d437c841b15f60fcc83f82330e1a21bc40286990c5e0fe43d184991989118634c862f2cc60fe463997aa8837029409886f90466106c4148b7d23121c04011955d10ea21dc73b873f10620c2c7f9903c883704c41a7c17d03fe01d213fcbe5072e31a20ffd83d1af507deb32887b243504c603a98b90d2201d40be86ef21de04c45d49385163904c603a94b320fe08ccb3a807529661a44377959f0df21c34437887510ee20144228831026218b430086e1035a4624b54869f2cf61c8a0d6ccbd195a326c2008cd682631be43868877106221b43e18875108a21bc40287fd014a0fe44878cd72312179c2de95c9142e31ba011c02317d901d603a81ad026243bc84e81ff175222e40fb9675213a09fc54441f7874607da13fc321069d07fe0d68131157107de03a81ad026243bc84e8b5b03ee2ae2098c41b035a04c403a967521de09fc84e846106422ea445c83a303fe29fa230c41b026219ba20dc13100ea2d440d690ef213a11840fbcba91172106a098c2330df242740d6807521de04c40fb907f0e1a21bc3fe8a8f1752028c45c841b16b25d745ab441b864259d41a7c27f03fd07de0d6813100ea43bc0fb8ab714fa59d456186f9213a08cc052834f0e1a21bc43a8805108a3c2455a869f080247ec9978aba83ef06b409886f900ea43bc348909d04661bbc1a7870d10de20140fb8b5916ae10043e941f78466427403a8131035a43bc1a786f90e1a21bc4028875108a1ff405296750d221bbc20d81f72a822ea438d84bb239e127c58041f79e121a7c99781f717ca2f8cb3f8be8883732c464f8401058213d20fbc6911e121a7c997841b07f218b437081f70e49106e8fc8f5119510d3e2b2854f069e325a098c1ad08361be403a967521de09fc84e83c3046613b4386886f10ee1ff44028831074614745438a8d150a1004ade84f50bd6179c24383a1026259ba28ec3c3046614741d083a3153a2a9c54f840115b914761908ba901122632276c5650ac22c4220dc075035a43bc20d909d035a01d411986f90e1a21bc1d188052cea43bc13f86910dde402c2768321175202240ff8a87150a100454544ed87422a744ba8401153d106e84e85650746163c1a7d32f0d5e0d3c1598bf2869f4ff40fbc4bb1c6d01d60fb8aa5035a07dc03a9327198901d637c81ad03ee08cc03a8cb50a3a328c386840110de20140eb84f480eb07dc03a83a3158e0cd437c82330dde1c3c437841b100a1a648058b2d0996218c3008083162a0fe42b284ec80eb1be403a83a303ee106c6748cb516d222f465140758df207dc84e83c304662ce45998ac715221c3c2b0833510ea21b41d0841b108a1f0c03a8b3704da3c24137834f0d3e13241d3943f165501d65638b19166608cc3048083162a0fe403a41f7835a2a640fb87ed15460e8c5a88c51014a0e8c54b86ef0d32402c62b84cb08d622c4a1c8c5c9163182404188b1189d2a8e56d8aaf159e29fc33786ef0d32402c56984cb08d62a8ca1c8ad8954718240418acd11630fe42b2966c83ef2a640d681f70fdb2a8c62941f783ee2a641d18c590fda15844588b5083ef2a641198ad514fe15843f68f670d3207da54ccabd07460a6c55e86f9072a0e841d18aab15312b761d080751bf52aae1198aaa957f0e545784abd957e029411986f90e1e21bc40287fd15ba2d7c55b8ab508022af25afc3a5073218bc34c8bde95bb2afc05282330df21c3c43788050ffa0fe44dc8add156e2ad455ec56520b247ecae4869f157662bc55e4add84660e941cc8aab17bd2b2e1198aab17e12afe0d682330df22d6c55c8aab8d321e8a552cadd18c12a8e1d18ad0952f0e945ee497595720e8c1d0900b12e92a564fe839913752a061d18395159528265578399189526e653e839916a525d696f8aa4921f329c96f8caa8fa7402c3e948db98c2314462e80a51a66315a46ccb69014a62345b247ed8cde1186afc8bdc8203040416c40758e2621dc41888750fda21bc3fe89750bce118424381cf00ea01e41d1890e8f4740d43d148b18d3208cc6308f6703ef0c143d141ad83ee42740d688b11bbd22f634c862f07f208cc387886f0ffa28244ba47a385b21e8c16948b197522fcc19087a38112609c0ffc3831f6107de0fb81ff05370e5454041ff874607de60b81ad056a42741e182330dde56cc5b088d911b62d5c53e8b510e261be443b88310bd607dc0ff829b16d2) (ReplayFast.packedGroup 6 0x567c36c8e1505a70e0c227857f1e3d09de119829b05a60edc6f8827712c608441d4427784660a6c1698fa522020edc1a382fd033e0f0c3b188fd180e3fd413b81e903da621c227857f21665a548639181227a044417392fa85a708cc14d82d30d2a0c84aa091910a3a0eec64c97de85a708cc14d82d30d3e1aac2c788a3062e2e4c5a0870f10f621d40529189108a3c22451c6ab04d60e0c5cf47f18fe21a3e1d083952e7e30243478c0a8fe302943fe8b932d962d02169c03704660a6c16983bb11fa346c4448759842e19b2320d5a50e450b4e47e851d24521c94a1f87290de616f43208279168221ec05286052c122f7c5ee8be517d22fac19b82d28c832e7444442fd84660a6caad82fd076e3e942528c0685fb08cc14d86412ab61aac39082fc8c83556c3f883bb04360e0c5fd42fdaab6086c25d8b008537228c3ac82fd053644042de8b6114fa190c4eb42fd85fa1d644518fa50d3e08ec14d86408eb3228c7d282fd0eb222f4127869f15ea1ae469c8af2917b0bf44518fa5117a1a7c46190cd1f521c4c2b78a94918744042de8ce9158e190c50948bd8eb2228c7d2869f076e0bf450e84a504761904127839525660e8c57888c51a92230a320c6410dee339a3acc8a3006e1d6488085bd076e32bc5608a0d0c86338c11d8f49199a02948d88cd89147228c4788a81117a23c412786f911b523c650486f9006e22f4387886f0b46029441b8a3c8c5718ac65a48db8e1e21bc46bc8372ac22bca320c70f10ea190457a48d5870643ca461c83d01cd22f601b88b18eb242a23f6c7290bae347428e42fd943a2ea43f683b7220237c417e89628fdb1fb4451c29b13711fb63f68a1c85370e8c14d487d830a31e243dc24f256646123fecbed17ca1a3c5f347f18e52175c444851c8fdb0c845f98ba9304e22e44c647d3aab627523d3c39507462b923d1c3a321a11d661ca83a315dd19be53785550ade2992336c38307ad199e1cc8ac28c5733a43478cc48b472adc1cc8c688b1f00dc13c4553adce2d2c3408c428a9f3e5422690fe8a3b0e0c1e844f9870630a227ac28105fe0f4221fc43f083513b618183d4876b62f44bc4253872a368201bc253006e405c01b86990c5e094c01b96630d320ed4713866c89a31acc3914037806e29d21a7c39318fd0b4e23584d08567014c5bc419d833a2722129c0372139020e3738dcf30d501d60f6956e806f01d401b8549076e020c1298e531146297c2db8553294e04dc20e4253a56a52ccc1e408380ea3e9401b854909ea0acc7298253146e1824169831f010651a41a742d39f4a28dc30491010e0a42fc876826509da03fc2f08b9109a62782159c2d305662fca27ac075006e1bbc11d82d30d3253144c4441589a6105489c841d883a10544e544ed955a52dca5f83e70b45094e12982d39b7600de03a82d3006e3e9437783650b6660fa243c5b7003a04e471644618b6e0f340e081c5026e48aa21fd7771cbe51e2107c20f0149106e10d85b3128d0d3e34c82d70c12020c38486ef2f560d3ca9543f1ae363f52169c037143a1a6418f83190c5e51a49dd82d6806f00dcb3a82d307e21a6427643f1806e0b4c03a83b71a920f54b1b821111fa039a169c075006e1c2430486ef143a1a6416982d9010655b4a34805707e210546138fe52c864404a628d8687e3598c5ba40ff867221f201bc03701fe405c07f8037317208cc158871281ff094c07f42fd83c6260207fc0750fe201d411980ff076e1c147d28ae30e261a7c06d830105fa21d4061931d00161cfc4c686b9169903fe03a803707e2440438283b71be21a443778f4b07aa35348e584d301fe61346c4841b0a4e5f6c315419989a6529c7d58198883713f4aba43f19ffa00da0ccc1f122b500de0cc866d006d0ac643a873f090e279a01bc037033201d42c284bd21de0ac46f883b7220209f4b1b83d503c6039c98e88d6876b5db43174371ae2a412c1b841998332094e34c825305a50ace34c82538c5e5e545ba41c395f20aca0ccc0370466161409f81990d22454c84481d713e20c2c53d4199827e00dc2c282330c5e10fc8a9908911e20ac480f89f0818b1764880403780ea0d1c1198037251a086caad92b507660d7c1ae835b0cda031423085810fde4a9cbab40c580ea4a3495a835b076a51e407b9150806f0fc420d813f0d3208cc377862b0dce1b840e180370b0242247a9902913e100de03a83f1083604fc062862b0dc21bbc34c86e70386066447e8d25006e3d4c09f8233001627c4837800120c241cc547839507461d62062c3f10c561b84377841b027e1a6437381c30c161c64c058cef2886031400e8461010e094a230c5a7202506663708eeb03321754091441b8c5e0fc603a86ef23ee0fc494692b506aa0d7c6b3866728250fc6b3183f10d32106a1f8c3f10466598c15888f12f92002c2c089f12111106e5ba82d284a70f0c2c0825287e308ec03a4253a05227c48388f6b20be41b4079829104a60e543d3434f89f21c6a098c3b70e0a373203ac0750dde04c42db834e83ff1b8c1f84131826201d41198461083607fc1f989e509ea236c1ca88d51a1d13d634c95f2893f279446d83951a55106e230807502fa1bbc34890ef2b3e07fc20d8bf288c301d437785b3069f56fc0ffcb93026301d437781ff0d32505c1a7817d03fe04c434c86f90c5e)))) (q (q (ReplayFast.packedGroup 6 0x230e291836e917b0cecbd248a392f211da34ec5e1220104e609c869c90f71b9c3758a50907b159cade46d78cc620f22a6c54d0dad20f6264854d22ad207e5648c7b07462bda3ffc76117ee0e5c63d476187421d8237dc98105a91b5e26486fb0dad1ed69be946b094d15bea958a7286a70d4c2b794668f670edc7a445df8bbe44023d3d5d902265d8237fc55d1905168e30a8a5a8aa71a6c1658762824b137c0924519813e026c16a44f98f6a4b14bcc43bd894a1c141de4487813a027c04d954b05ad0b2600d8a46849b04dc0be4245a99e0e842a941378f4e04da11bc51f1859053690d8cc8826f168c30a823705921bc409b869b048a5bdc0a6424581760c845d482f911e608d42438260841f09cc12792b6829b168c11b8137019a1314479900901b6496209bc2c9046e168cc43813709421d6471785d728f104de47e824d09f204dc381865d0a3904de27c824d0b460b2411b88fd041e1c0416482370b461bc447e824d09f2083c37194930dc21b942dc93e10dfe1c4c4378837042e08440a6805f026e06c40db87ff048e1474b7792db146e0914b468c7d006905361fc95c3227e29dc2c1814d1e09083e37f871310de21243928dcd0d3e353471184d50362083cc54946c89f3168c12682171c6d093689585a3059208dc30a83b90776093400b8d311c6e25fc38980b310de146442481370a8e600cc5784630d3e5b8c107424d846e168c16486f10dfe16e49f0871310da1f0c1dc83a70c2a0e0c1eb832b0166146409b87ff1682093c600824d13d62f7c4328be88593168c11b82c90b721a6c0329545103e19742dc869b017653440e081150f650b262d182370b7220f410882172aee0e0c164806515fe3732164c615046e0b2434984f8907b19b489581091c6d1ff640c89248f675e440a0801f1c95163e883912f050a454a13bc2771e690b262d182370f6609ec164858e8f67168c3ac85cf0bae51e40598e3714951d66aad821b096e1cbe3978b008b1f556c25b8d208593086c2dc80bb038207a4aad8d5311e64ad417d8c2a84730e0c79142378b4618543ac82030fda091c7cb82c90ffa1bc42db93a90ffe15243d981270272098411c82370b1e593c4d78a668fff16dc38991b910de029441b82730c3e049c1fc90211c591ff63ff82c98c2a1fb410185a30592621c1658d7a858b1ff418c82c4903300cc8f547ff8eb2185427c42c98b46080c30a87ed043616cc1c1979105924a323fec21b2ab61fbc95a87e71c191fc69d497908e874c043a181be8eb3168c30a87ed06421d646bd84be8fdb097410147a78cf21df630a80168b47168c3be85b50de2475c50e477d8efa2bcc30a8a810f4e42c23becaf30c2a1df485787a78df261d400b477d950228222d1c6150b461df43d345a38b461df6119877d07461df41cc8763048e1fb48dd860501491fb637c8c4a8efb08cc3b182470fda2a0437c877c8fdb08cc55786f90ec6091c3bec70f10de20dc30f8403002d0ace1598e4a89e7101c27947638406427238ec7a315291bfe4fa83a12c9d1aae7b296f28d3b0144810442992ca10a2347c5f507a9141e2838fab0ffe1412011d73f004518ae2d68d0083f309040fc461b806224d207fc61101fd163e37896428a3f135c82e451b8dfe147a0b6c09d02d910fe06a883c885b44cc09f441b83aa3ada17ec321176102361db808c858b556c477429b938211e213bc44d1e59080e10182c504660a6c13b82fd063e3e9417b91010836130caad84a51835106e2d685dd2dbe35a217ecfa505a70bdc5dd42c584660a6c10183b72c6e09dc95a84c281bb006c06e420384660a6c1698203058a0c7c21642c584060b1438e82d304660a6cab6838310310b1610182d304660a6c16282fd083610b6a8483bb1a36027404d954b316d0b3616681c0883708cc14d82d304060b1417e956d1a350bf610b919101621c64aa582cd838a0454bbb42c584060b4c119829b0b5a0b1418f95091a360274a3742c584660a6c2d6820307720b4cab682c50e02501468d919117ae02c438a859918990b161198277040662bc3e5831711aa1c3c43a873f164e0e5446c420385a609dc01b823305361474182831f0632080c34f8a4b059a106c380841905fa621c16283831b9a0274133814885fb08cc17e86f9118e30d421685df072a595a216c93b127224fc216893685fb08cc17e441b84ee0b4c28e83190d66080a166c5ad0d6610642ee96df1a81080e13b82330a3a0c1439286f30e02080c5ea887f25721a847514203806e08cc14d82d30a3a0c6421f841b0e4a1c047d182770e5216f4379943f063e0c141019887059a121c1c1849f8a8a0a22101c2330e1e21bc43a881b0e7e127c2c78395066a080c28d877d172d163e05286bf1b5510fe39286e30e5216b42ee97a71a81106eaad87ec85fb21fc6a283950c5633c2169c277006e08cc14d82fd0d3e0b4c21f83bb08362d0434e988704662e4c4f382790df2356c34787fc8837106ca3c443f8a3a42fc51b87010b1d0b4e17e8277006e08cc14d8b9d0d3a621cacf8e49087e20ac169458f8706373221fc3830c350bf613b803704660a6c34e988705fa1fc413c42fd806e08cc14d827705fa1a7421f851d0e4a43b436c96f72d1910fe1dd9479070638f421f441b81fa52ec20d801d2eed0bf613b803704660a6cc57869d310e) (q (ReplayFast.packedGroup 6 0x444c885911507b2230c121805b00690a0e0818fa1020e432c0bd911b0f0a03640ba906520ae14ac08981fba00611a2074c0e9191a01fa0fac1031f4203f48118039020e432c074853503ea446c0fd911d050611a4183807d085f1e140ba852701ae4192183c283222e12c40fd911d0212443417181031f42018407e90230126041c86580e90e8a10bc41981c921790a0e0fa911b03f6447429a91150212443417181031f42018407e90230072041c86580d90a4a535429c91df05064df431883d90b0e4464256848124d211bc85e87f70ff210bc413875b14a61aa4185945083f707d488d853502124434171869f02063e8403080fd204600e40498107219603a406c84b3039e375c9778833250e1d243a9878b087611a429c8e1703f641940d48fdd060e08120fdc1072196073c07e90230126040c7d084b301d2042488682e303ea446c29a911500c2375c3a480d90d3e4a1c21d84690a7207ec06a8eff00b21ec484d88d90a1e1484294899123c6042c01a83ed0f7123668ef937d0f734464a2782b5245d1ec606c94228a73040c08380d928461e1221dcfa121962ffc3c2817520ca415c287852b0876445a0fac535222a042488682e302063e8403080fd204600e40498107219603a422b864d0e8a07d488e84b3039e20ca0fac0e90212040c07e9023020e432c29a91151f4200e422b864d03ea1d1c3a9910d01b610bc85e81a311c602a488582b52a1510be3a387530e8a14d488a8109221a0b8c0818fa100c203f481180390126041c86580e9085e380441991130396426c08d8539090244643a6c59b023d14e6055819f2a2510be25884ad222e3c5c88c4313ae3624920fac74d0f721d1c3a98749221a0b8c7d080611f6243a421780ad26ca0af48328481033e068c1899119217a07d408a8dd71fb612cc88e45358212443417181031f42018407e90230072024c08390cb01d23bfc29a911709621ec488d84510c9a1d143a3874d1c0220cc3a987b92226073c0e481cb223a42f484d853921d24d9415e81f51f620c4a29cc11b01aa4fdcbbd870b06d214e46b947b18a6a445c2588109221a0b8c0818fa100c203f481180390126041c86580e901b223645458dd70e92323470b8f590f0a415c83241fb81263e8403088330f624bbc3a98039221a3ec487481fb1c2d2a2e08390cb039e07240e5911d0d4b42f4352909a91b3041c86588d9039e072c88e8a898a4e426a46cc535222e12c4084910d05c6040c7d0806101fa408c01c8093020e432c07480d91bae1d2446c8e171eb21e14543906502b6400a46cc1031f420424646910c8a6b042488682e302063e8407e90230072024c08390cb01d2035477f83e528d6110428785351f8e14ac290911d21361e1425981cf1c2e26447d8810b23c6236229ad46b07ca1104084910d05c6040c7d080fd204600e4049810721963bfc88d817b151250bc84d8535095a3c6c88c45358396143c1f280e901aa385c4c88fb1021614d446c4a8982063e8408390cb223605ec2878109221a0b8c03080fd2046024c07480d9223a179425981cf276e5ae40cf81a30b0e2eb485e4a87a1963e843c28175249e4192542cebd0e352a063928b25180d238680488e111e529fe0b58ba286f3309c1bc4a7d8dde631a4c0c6ef239d202e53e8dc08da3187440586d0846b4b146f881f922021bf4132837b03da08d44b189811751205610d85b317520a3c40a4a7d872a33e2530c0f1276d270e8ba8a61214d1fc63f8825c8d97270c55a86cb1929270e4e18b0d02522902097cadf025e34da53dc5cf0b621b7436c859f1c2a1c9c0f383031855164626593b310de201440d88bb0b2247e253bc59b08ed29be3ab83a11fb9299e1ee8481069a5b0c0554a65897e1d04c19419b9976066a477c4cf11dd11b637a90012a8500062368001166918ee04b93e888774f5421d91630c76445252dc25d1df62946c2d8a5130b2588c5fb4a5197a261646224a4784661afa51fc6ef2c5528f69c291ca942f3f5c14293789413325c1ca8d6c844b590411249f5894a3d1c07349f184b2095c01a49ef956201f24ecc9d9072a275a4f4d6ff16d50fd623c83e707ea57121abc301309a191c1ab8baa93cb019c04c84a9251107ee07a82bd26ca07ec189404d838a070408a804c8b47168c7cf8c890496307a4f0c52b02c5275602e80571c9527060f5905682e739bc6a1826d178905c60b881731f1925e64bc844b08b23e222aac55529411d662e787588f430e8c56f46758cea100c35c87a10c3d26e668a839518c526d660183a118c526ce119870e8a7314c429c91e28a6b14d429791e2859f5d8c16791cc9347036c06c83c0933f03bc714499b8ee21f7c28b84af20220ff24c7d12523c5122e24596f082ef3de474f898f133605dc7b8498f9d3e3c047ae4979a1ba114c7c3497592f211e24a3c69501124c7419182d8927f00744f441018112040498e493b9baa2c5c5268fb51949153e2a790fc86e31c141db8371220121ee371887a9273445c257911c926f00b42238879013e26cc4d1898f1d3a23fe47f89b4926b1bdca7c462d8d32183412b862c921f1b9c8bf884e91e32d545ca48bd8e1622f2477c5bf2d49049619d812491b71c24c0648d980ba00d2154c2a9275e189a46ad0e101051e9e38487a6918f2a4c1cc8b82800300047ba82bd20d5) (ReplayFast.packedGroup 6 0x170e3ef8771086a004c0a8452d80d2127a291c749093f4c3488f4159893e05642c245219242447a24fd11b02b2394a23ec47f097d10be02d854481af144428a911d01ae426a1b4d32d1f410c4e825911c82f3224c2ba4159848205e40ac911706260da21e7c2bd17450da677f879f0dc61bac269909682b305e428f911b06d244543cf94bf09a605621bcc45103710da620b8179223603a400b8451011e3e82189c49b283907ee228851503734d2c5ff417988fe139c28081fb222a022c7d090cb0a5205e20acd1df222e112450485150a22426c0ac911c82f303c401f806900fa1d143a387710fb2410c205911707b2004c8ef850f0a56219c84d406980d2432c0dc911b02f2394c99081fb99864e2a0bcc069219606e403f8fa10c6e446c0bc90652faa4ddc38581df02263bd477f91cf056e067ca1895b50bea447485e81fb204600e407593e51ace44545339119091611da15bc5fb0bea2c3c269849b0a7a1f54aba8b86837301a486580e90bfa0adc1108eff00fe3e840ef909b02d641940dc889927c25dd215bc069219617f407484c500d2432c2fe807f1f42447c15b845908a6445488b946b0a56426c0b5932520c90ade0cf8069219607ec811807f1f4200e40758eff0f3a11fc2dc80ab0eaa1d2418993eb22190ab62c285b71c25082e94a90ca83f7082c2508069219607ec0dd864a8417082c120c0e9097d082e03490cb03f606dc83285fd223605e42ed41fb80d2432c07480891f42082c11085fd223618dc0bc81fb20c9082e0448fa100c22c8c88a80692196071c0ee81e303c2077c85e911d2226426c04a816b20ca48d415b910d08fe123c07982e122320f74255875f069907ee02992fc83d703a4047418baa7a1ff20b1c113200501a6034814580fe3e820a0c089204501fe074931c80d307cc038817502f61e14832911b022601a403f852b13c21e9c222407f80d201c40f9817b223610bc88e817520ca1e1408980f1222e051485e807f028204fc2738501116e4454234803f07b604ec0f880532046068c53386b7223211fc23b414183d6067c072911d039e044c078900302821edc0b1414180e211a488a9113217a24e488b80611dfe143c291852d0282408cbec820a80ff051403881f302f6446c2178939222e01a40ba90650f0a044c07880e91dfe2a1c0b0870b0a1e148cba0818b2046026c0298d2520064454234803f27aa1fa43a7807f0ffa127a0c5d0bd1272445c88e81cf01e2068c01c811302c2143c04a806101d2400c151911527aa299c943818b2231051603881f302f6446c2178939223a073c0ba90650f0a044c07881e5028a408c8df977b0a1e445c089803903f6446480182a3222a5fe4240946283f7024cbbd850f03ca044c03080e920060a8c88a93d5250e062e94482db1af101a603881f302f6446c217911d039e05d48328785022603c403080e91dfe1b9437480692046024c01c81fb068e0da419c9003222a0a8c1bc9117127209040c590bd023e510c0f2977b1af25cf20c5d11d039e03c40d1818a8483039416d904d2512143c94393d48317060c8898039223a018412082ad22160bac0c542ad81260ab4c2e82b5224202a4177879486f314acbbd90bd0346299c15f42a38226400c88a803900e211a4295937d23be5dec88c81f1217a067c53341fb80d2408c03881f302f6446c217911d039e05d48328785022603c454392e91fa6605c4f080e5217a143c88b8939034607ec120c521028342f488980390126447403080e914ce4f5488c87e1250e1d4c8a392890152442c17082ef056a4434890847d065501a637486e500e207cc0bd911b085e44740e7817520ca1e1408980f100c203a477f805306f207ac0f290bd0282605c4f08241017e47cc03494a50a0211a400b42419272445c287809522260394029809b033e082c120803507b20a8c21a928725120b8488682c305590a8e0748eff08d24e4424e8a648417445c04a910b05d640ec8a387650026004494387ad054610d415a939108d105060f290bd012a07ac88980e500a6026c88e81cf02260d1c19c8c2702ba04ec0a083d9033e18ac280820b22160bac1c7818b1b3a162488c83ed222e24e4234873883170e3c04a85c30315082e88981f3055a0ad416182c7221a0f3c7d883c504162e2c2df8b8886f3014c04d86e90dca10bc3c281131dfe2a1c826836906720de4287852b222605140a083d9222e24e485e8501012a11a421a9287228e4a2488582ef30ba4482183c1a9060d1df69168fa08e0f510c84d464b9dfe1c6a183c30720c919160d18587032e42f2206c77d081910be865842f1f4114d685e8587023e426a290d00322290c4e6468706857f4df488c424383524944be941f5a45a4452074c10901fa040c88690231f4203a40fa8c8d14a507d60fa912102063e8408390cb01fa408c084910d01aa3bfc15f843b2236090c832875b0a6a14048e483e528d6016c32586451fd61484189475b9f421aa688b853988a6447a29ad1150a53116488f443b88b6447a183c19f034642f408a8994857f04240818f9301d22772141cfdb2179090e3a38753057e3f72074c1031f42018407e90230072024c08390cb0212443406c80d51dfe05ec3c28175150e446c83290570226143c2958527222e24e488e81cf050603a43a287490fbe38044cf93d5086a))) (q (ReplayFast.packedGroup 6 0x41149db878d056a0b6c3c0818926ea161c14f84771256442a085c04520ca043c25780690a2238142c391c7222a035e5e69683276902f62c4931a808b02f406b81a702b2011488b91df161e04fa05ec045222e035c08b81a702b20fbca618ef0807f00fc326404581ae445408b911b034e05642f180690892011427385af0a0a046405e909b0a2a60ec40987df0ee2266cbfc88e9223a0a0c88c40bd82b201142d780d7022e141408c8b0f09ce44541ed911b089201a4bea90cb08660c4a022c1a7008a408c05e8637213502f608b911b01ae445422485151412045c0a3810b01d2069c0229023017a1a6c21581591dfe473429f4045822e446c06b9115089210ac0d381590bc601a4022909b0a2a282429f85cd0baa17d40cb90cb022a42f2022c10b02b2035c05185b1022e446c88a8449008a129c34b80168217045c88d80d7222a11240d3806901d20aac811810b2232120409e909b04523e847048bff06f21d1428785110fae5f5488e8c77219607b4322413d8216446407481a70556408c06b9115022e446c22480690a2a06e41b4410b81d2069c15590230856045c88d81590bc601a4022909b0a2a042c49c85f521960454c4590bc822b3ad448a4045822e446c06b91150892069c0ac806904523e845ff87450fbe2f3488e85f503da5fd486583070089042e0d381172236035c88a844902b2178c034851527aa1f948f2881711d215dc85e8763022a26aa06bc15901ae169c0859117027a0a8a085c0d70a06069c0858d34827b03a41b481a701d2035c7e79023022e446c0ac806906f214442f6911c81af045c88d81a700d204f488b8b232046050c88c922d1f42035c1bc4143827a445c08b911b245a3e842288117245a3e840d38b23204604f488b805b223601a45ff87450e961dc43c888170346139c0a18113022a426c85e851511d1068e08b911b034e05642f18069307615cc84d850f0a22044cbea911d1fb642f448a90ca827b042c08b81a702b234d427d813d096a461c290413d80b603a421a410b8216408c0d38b2282170f94089909b022a42f40e8810b022e446c0ac85e300d202140a8927123ca1e3c3a5891521964a547d0843b17fd045e0d381591dfe04f40d881a3222a016c28083e51a6a4e3cbde81170b621a5c3da91e10c1244c20d1c1b501d205649968fa10362408c01c80eb0bc601a42fe85f70be2432c88e81cf036e446425583dd0902068c85e82bf041a0b1c29187f4858f0f0c88c81a71dfe11bc2c3819703ce444c1e2910d27d6321a15fc0eb00d20afa0d1c1a314cd06de09e8159034e4df42bc813e836b03a40ac8eff01c6509a0d8c0e902b2069c77f80bd28520aaa09ec1b1222a069c59190230a02016c0ac85f1223a17f486585f700d229a487a813d091242f4c369119034616244e441b182b217f486585f1223a03a49968fa101e224e488b8069089a00fc03e87450fbe266c9ea909b0a1e044cc0b84a502c1069e0d89115034e408c0db90cb036a42f40e48159033e178c034808b1f4203c415f82068363069c81181b7219606d485e81c900a6067c0ac80e9093a11c43be91170bc601a477f80f1040e1e3c3c88749036243a4c29815508a2443488d820b9fa2509a0d8d391093a3bfc77082c7059e443488589391965069e1b590bd0362432c1058fa1034e445402d81590b6603a477f841b22361404a13849b085e107a20dc09d01d6067c2f1806901d2106c238911708a22ffc3a3874b0ea61e441039025039a447488988b51216144e88588e3221911c62d98435a72610beaba84c0883700e40758eff08fe126c05591cd0eae44743c8902486d706c405181590b6650f20d8c20b1f42069c88a819f02b206c485e836b21365f5428795b501d601842f180690bea471c88e91190836162416d88ad04250dae03481d10bea17f488e911b1f7a1dcc3c098430b0e1624151d1c72231082e0d3911501d210ba0d3c1a701d603b41058fa0834f056407481a722360a8c84d932d033e178c0348fa10bfa432c2e382bf8a461e3a151c1a7223605640cf85e300d203a40899305223a214c7d085fd2196073c103878f0e920a8c5ff41a7833e03a40d3909b057e10d4022d0bd0a9201140ac85e300d2115c35b8e0917fe11fc88c874b0f22245486585f526ee5f543858f9b2b6a47c429e42bf834e426c089819f01d207940d890cb057e445c2248471090244644298fa106d6579c88e4471808a01a407486b7086b214c7d042bf8362432c0d3909b008a067c0ac85e300d20afc23f80ab0eae1e4410381cf039a4474889853713810afe0d890cb013a01140cf81590bc601a4074873901561d443ab87d70f22081c06781cf039a44748898943116a253c88c829908e1069e2a48045033e05642f18069086a143c28a8513222e44740d381b12196171c3c68753015611fc24089432231069e85e8159034e01140cf8069057e02ac3a8877f1d8e53d215fc481057d10d60ac8549034e01140cf86e50fca1d5c21a80ab222e11fc39cc48129fa4462372c19f02b2178c03491e50f2223a42e390bd0362432a21ac3db089201142f18069179a10d4bfc911d019e12c488c85f52242432c2e390450f1a0ad43a98c190156443423f82b92032442a35bcbff01d64fe206bc50f01ad18de0898df28c573e84034808117fe3e4c14492912045) (q (ReplayFast.packedGroup 6 0xb6c9be91171272145c93780eb01de3e84085d3532219035e1fe85170ef61fa49ea40cb82363f6203dc2a3000b011408c902300f6012c06b8005222a124c15f40058216067c06b83ed019642f4002911d03aa0114832810f0232408c88d8069276a1da43bf81890b0e57f2085c119204601ec02580e90215035e08c902300f6012c07480d70217123c05f40d7800a447488d911700f6011483280cb217a043c034819f01ae06d203dc005223a032c85e81192046446c23180e91dfe3e8403d80f301e24434865848f035e0cc488b8451027a067c0dd810b27d6628209ec511008a41940348b230ec6445427581791799001600281192046003624b84950c950016002963d222a165c0229065019642f408781192046446c03480e91dfe02fc0cf93b50ed21dfc00690cb037611ec728980b0b0e06240e881d32136444c1b79370801b0114832911b019642f40878069276a1db400681ed0279032e08c902301d2123c065819f0285032e07481192046123c0658143800a02fa065c1192046050c88e848f223606cc86584790bca0114832806907b20f9c1f69115222e13ac22485110195050e247859b03d229dc018922a8233446c022906500d201040a190cb01da06a408c911d02b242f42cd91c7222a13ac3a6909b021a38ac26685e308fe06343818ece82b3050c8658119223a011483281a92236043c0e4813d03da00343b6859502b244543c691c70f02406a006c78f0019050e88d80a1008a4194034807f1f4203ac0cb911708a22ffc10390bd034a0d8c0db81432229081e03f8fa100d2446c0cb911708a22ffc3a588170e8e1f643a287df08c6082488e804520ca166c8e3936f222a143c27583db2b163d542ba840f09621984236419788c601fc104911d1f42446c0cb8f172179065e075804520ca06941b189b7222904662318209008a4194020911b00d203a477f80ed039e06a42f293c9040e11fc0cb878f222a4a1c5e68119222d08267d080eb00f504661f691f1023213020d7c0e91dfe123c090d1f107da626c08cc4bf2b8e402a03dd11901d201ec25f8eff091501ee88d804520ca3e8401d806900f611fc24784892046445422b81af0d6d01ee2f1911b008a41947d0803b00d2048403d87450e961f7c40b8f1b222a115c275811882433e8402280e9050e471ca5b820902410a1e2f1911b008a419401d8069222a115c275807d0e8a1d2c3ef881702332f3408c857284130f9cae38913083e188c14440e1a69601f2009c77d10f20114832804100d203a407586b717fe21cc23f87450e8e1d2c15a87df248a1e4415c910d002642f445084e726b60b1c6b786c5065a549c0e383c3042a08148654013a21a0ad402e804520ca01a41049121058e4e4c88b80e107b2004c4358286858f44843118f1b22320b1c88b83e52cbe4722163c3df01c1082603480e90d8a0bdc19695271bde0f0c2f1820921950ae615a805d05724bc488542bf87ce3b4c8f840ab80c60114832804100d203a4055926912320b6c538911284eb535413a85e08557011483280690a1e14acb09909a841b17f410690ca854726dc24480c1053f1e74865428381260114832806901d204340ec926f2ede0b6c3b98def0ea6266486541b7808a41940d2810f0e8a1d1c3bf8753036e0622120c04520ca42f40d28fa101d644541b182298f3a446a0dbc04520ca069407481d3222625944c58512822b011483281a9008201a4074909b021a072c063850f022a1db409a81b708fe26641f087510a961f5c9708c77209e445a0dbd09b039601148328069245a445424083e10bc6090208ac04520ca06a4076806901d21d543c789990b8e11fc99440c7808a419408681a9008201a4be9877323ca491453781328183445c0748eff022a06dc7d097f3098212fc88e80c72046012c0608741117106de08a9117008a4194034807101e206dc3a2874b0f2208a40cf81a920465fc4591859b08d244744cd8706845303a425f820d80d2178c2f88207039e44720dbc0f1008a419401d911700d214e403e4115a22e07cc022906500d242f408781a1039204547d0803b01e206dc3c7878d0e921e0403e8189028611a20dbc1f3222e04547d080f1008a419485e81c9034201a40749329040d045685e804501d25fcc25f911d0bee0454811804b037e02fa0acc04520ca06840878069223605649da8fa1036b065c88a41b1808a419423f848f034f2664811400d81d235e402290650f064dd4006910d23260bd43bb400d808a419408781c90f0606242c380e91af2068c890800d23de445a006c1c9012a019c258800c834701a417b8303221a045c889419787ce014476f4159808a419409e80f1204a0d8c88e9115285e471c88b858708a214ea09ec1c9008a4194087909b027a3e840788a5906c61e0c88a81890287161c8e3413d808a426c832810f00d248b488a93b50ed21dc4c3088e90233445c287937c822f03d49a840c78bc60284022906501d2010408b90cb0bfa07746f7813d018e076c0ec911321360bec4c5811b2216443415c8119237e02a208cd11b0eaa4a1c5e68118827b446c6f581199e36445208bc093095e019c022906500d203a40e780ed03524edc10382db0f1e35e493881e52136145cbb74115808a41940208093095e019c2f18069021e07540d2810b223617f486580ed122a) (ReplayFast.packedGroup 6 0x1148328069223617942758457148a3fa452040c780f6426c085808581d20b8416e82e32226442c890809f279d01ee02290652fa601ec7d080c7028101ee8f2874b0192004c29691148027000c022906500d2004c03d909b021a0214be9877324e249143c780cb019220842e3911b0bc648b47d0803b026a139c2c240cb800601ec84d8085008a41940868005223212ac0e7809900d249bc4c880f1221a50ec7d040858a1e145c042407b80f648b47d0911f0183116c229911b2806445a042d46b222d01ee04290bd013a01ec0f2877d00ef001488c8003008a419403480e900c200ec078807d0e8a01dc16d80e680f7000c022906500d2426c9168fa1007603c403e87450ee2266c03d40858006001488c804520ca162429d877c80f75f4c88b80758a1e51aa009c04520ca067c0d48b232045000e0029119008a419488e80752236000c2549117002601ec7d0803b0c9a1d143b880c1222a50bc1f2909b010a5f4a060d11d00ea001488c8003095a4484009911b008a419403d8fa1007619343a587910e8e1f643a287a5019e03a427583dd081611fc240846708ca408c29d809b217a07a448480e71ade442c0d1910d033e536cac190e880f7447403a80052232000c25491170026446c0229065245a4454275804f03da14dc8ef80312aae447c703801502cd013e0229065223613ac002911900d2426c08680c08027446c21d8fa1245a002488a400380ea446c001843b1f4207d403a911b0006002622a911e8007002489080032226073403a911b223a001488c8099008a419407480131f4200ec078864d00f61d1c3a582e105d61d4c3c8910d1212032c0f49023217a0b0c0d0836327224452009c0092242000c8898075223644740029119008a41940748013022a03dc17082eb221a242402781e921d242f408781a1245a447c88a861707ba165420787dd0edd045603a911d00ce445c031909b0a6e446c0229065285e477c88a955709d625ea07bc0092242000c88981cd000a446404c80e925de20cc3a9878b0196498481140cb839a0114832806903523f7408b8205056a44341e18c188013000c88981cd00ea446c00291190132011483282ef001244540659023008203b407b877d00f7018403d40f7808a41940659023035203b400491150006444c17781cd00ea446c88e80052232026407b8fa100c21144944911714b250bc84d40f7801207d2065c009222a01d488d80cb0bb6015c0748451222e2c8c24e8471097d032e001911305de073403a911b000a446404c804520ca02247d08061007603c403dd2370c990026001911305de073403a911b000a446404c804520ca01a427580111f4201ec00480c1828202a624084cc80f7001488c809900ea446c0019113039a0bbc0088fa1008a4194044902301da120401fd8a525dd004e07681408023018422b80f1246e00fa001c075223644740029119008a419407481ef135a442c0089115008e13ac1ee80031f42018422b80f1007e1d143a387490fae1f6420584812046026c4a791210c7622040e481cb0a69000e022906500ea446c008911509d64474002911900d203a4001912111ce253c811809d0902133408790bc800701148328011222a011c88e81ef01d226b488581f3000a446417480031216027404d90bd037a39f48118885090249a2001c0052232442c3439115008a41940748eff221a4aac874822f29b626c43d790230ff2000c23f84bf01461302008c77d00ea446c21d80f1008a419401d911d03de03a44d68075223619343a387530022408c0d480a90576004c88f40118e8e49143a287a5008a419401d81ef01d226b48858005223201a404d93911646253c53882b5033e448414c82db047e0a9c008930e80eb01d488e807b222e030488a844b223d030688e807500f6445c91685391f4101d688e804520ca01a4074807501823e8401d80f100fa1d1c3a985f1097e11fc24e81a6818307ac03ac075015703b407885db204501d6002911900f6445c25483df018244542f880cb0f1a1dcc022906500ce026403480e901ee4bbc16d8075213604340a780ab0136039c53881e9222642f41d5929e815703a40608069008a419488a8047000a446403d911709520f7c2f880cb0e8e01f47d08067013203dc97782db00ea426c25f84c50d2611fc81184a7035204542dc88cb015503de0e481cb0d49032e3ec804520ca011c07484bf08fe1032060c07b222e001488c804520ca143c29397f90196426a03dc0e9008a0032035c5250b05003629285f1097e13148ef82750b5624a42bd4005800a003407b988522390036006902300d6432c0229065035201ec88a8047000a01a4060847f25523e8423486b681ef01ac86581cf001a408c022906501da001403480e926fa143c29582ab21361dcc12187530bc606c425f409380d2223a006c00d0125032e8f397d2814722e43a080f6812701ac865800501d23bfc09080c080d700140359023091e1e72035c07f00d6028c03d9115000a01a47d080eb0126149488e82ab23ca1d2c24f40939f42143c03d9115000a01148328069222e11a44f787450fbe1dc49ea80cf12725dbc544406b80f64aa4035937d08d101ae022807b20ca01ac85e81a525523e8488a804700d21adc23f824080d7024c002804520ca01a4065909b021a01ac88e81d9193a))))) (q (q (q (ReplayFast.packedGroup 6 0x1032008c00923be00840069115000a44640748eff08fe12040429022801b002403a807f1f42002400190cb000a4464022906501d23bfc88f946b007e426c023902301d6004422d911b001a1e7488e847f0956076415582830ee642f43c080bc80230114832810d223e21e403f8fa100d22ffc3a2877102a223a4ba181d9217a444c88e890b0022004a023c49d00ae021201fc009223e21e41f2804520ca01fc7d0803b0006432c0029119013201a407481df285e03049ae911d05b612ac01f911303b6011c6b7910d1f2603cc70b404780121104395403fa23e21e403f80032196001407493cf12ca262c14c80139f262e82004d2a91f421aa40229065007600240cf8013000a446488b83df00ce000c865809900d23bfc0dc97f9075a408c3f4924503661d3c85e80812c8a043c079873102664434124938521d201547e840098012000c865803f0bfa17d42fd911d008e000c86581df000a4464022906500d205947e994a7286a42f42c4819c808f000c865803f0bea03a400481df2202087a01fc003219600240ef80e90441004e00190cb0012077c0748013044200fc009850f0006432c00481df1dfe059443d8045134a446c002906500d25dec85e98c114ba0e1472381851b4100fe0098003219600240ef80e91325004e2878003219600240ef801302ca17f400190cb01d20dc41134013a236143c00190cb0012077c0228eff02ca21ecb69898880134aa4004401181d202744a780051dfe0a642cc871f1ac9002684d9117000a4464022906500d23e8401d80090eb600fcbfc400980263e84004909b222e143c28b911d0a72445c00190cb000a4464034936f0022161c24e8c7720461fd43a48bfe802701148328fa10076002484d810d000a446488b83df0952000c8658069222a11a406b8047223a143c9b7858718ee1fd43ed840c8023000c86580e9002500260229065213604340029119222e12a400190cb00d203a423f8009222a1204811801108d2035c009911c808f011c9ea803f8fca1fa48f2874f200e5dba008c0030eea432a004d09b08fe445c00880092045004e2fa84be8013000c8658009000a4464034801303f6446a009c003053d004684d847f000a446488b84a90006432c022906500d23bfc59181b3217a0744008910d245a3e8401d80f30452114428a807d0b861d12008cb2300ae3f449c24009a3b23e82001c0090026445400181cf000a4464022906500d200fc008804f204612044cc80930eaa1d4c2df927100965f4c88b909b055607949e5404f8026013c88b80a9011211a2027c00900f6001488c80030956073c04c80e91dfe028c29582ab21364794031804f01a502a603d804520ca004c88a80470006073c002911900d202ac4f2874901910046008800900f6001488c8013222a0f740229065008e000c25581cf00d202a481180c7222e02ac4f2804b0e921fcc2378401019301f40a240c7800a4464255804520ca01a40748eff0146143c29582ab21361dcc49387f30bc611f423740a987ba12044cc96c308dd028e8ef802100ee4e6c042c077097e5bdc05f40778942038ca5d404b80f6001488c80030956073c04c806701564bba01fc011000a4464009911507ba000c0229065217a16245d987890ff20d342408401204614ec2ed4011808a41940099115008e000c002911900d2004485e810f0342162404281348023002400991150006073c0029119008a41940348eff0022178c0499023007e03c407a8fa1221a012c105403f80d2011483280052232000c0e78013222a00442f18093204600fc84d808900ed024e24083e080ef00242fb85e300f601148328013222a011c0029119000612ac0e785bd013201a47d0806114c24a240cf8749274201f4a1a859d08d213848ef403f801200442fb85e300f601148328013222a011c0029119000612ac0e7809900d20434715926f033e143c28b911723be00c41f78472802303a42628013222a001488c804520ca01a400881e5213604340549023009e0114832810d00f6001488c80030956073c2de809900d249bc2878517222e52e4222401180f6004c88a80052232000c25581cf013201a4008803f2046013c03b8fa100c2148c9444077807e0502027c0f10bb500fe03d8013222a001488c80030956073c04c804520ca03b40d48481012600fa008c09d0022004c88a8fa10a5201da008c013000a03a425f86930b720224253400980f6001488c8013222a000c25581cf01320114832911b09d600447d080c7217a028c2c3804f03ca046c9d0850d0012000c88d85e50b7a07cc6fe98770bfd028e88d804520ca001488c80030026445406390bd013212ac0e7807b00223e841ee80e91dfe013c064836d10461fcc05140c983ca16f40028eff0a1e1444a6b911723be11141f794e1231a5e3a051c46f08fe120425f84c10146408a063c10f034216242ca8085912a2eca03dc14500264454294801300e2032c03d850f019201148329115008e000c03480e900fa1d2c3c88085222e477c1f780c7041a40b40cf86ca818f12fc602857c810b01a40229065008e032403e874505b6001488c84ab0856512c4cd86312136021488694450c6a447a03dc0c9008a41940099115008e001488c806900f6426c0638fa10196033c88b846901c1033e29585291411032e7d091150006) (q (ReplayFast.packedGroup 6 0x1ec4f58d49076e440454a811b1a82280c10881e90c6501fe09b89de80ef2854090954310ea1cfc052860504661bd48dd8247015601dcc468a1300fe280c3b1840709e22812090ca150dea0294302824d046646ecaa1824710de21d441b88490e7e3e9434f80630d160a744fe8dd113d62fcc4eb8a171425046e506847f142a04dc1018fa5048e097434f804b142619d4500408193f618c450a8137141a00dc7c1808113ad01d654a8a010cfe046c43a873f0d721a7c03a411b8cfe24d4b1d8a070d56378c1a940758cfe1bbc35f807513fe02943508a0f0e021c8c7d285bd13f61be403e87c90d325bdc5054117853650aa01cc6ef0d22402c01c41158056006cc65410da2024272080d195014903c61c1835525fd020e3658f4e807352cc7fe8039010612d408d80f1022e0404086846b1bee01e451c410d9c7601e45ec410187463382078c03914ba04fc25a808302364aa408080f11eda04347b58177022a4e842c48f5a81071a4425a93c100724aa408080f1010604a4090813f14ba3da2094c691096a4f0401c8ffd14ba262409f8581210d04862d785790bfd020e0418691096a4f0401c80f111f2048486b8129149a1164229915f23924592094c17502de41d421690a08243040445383868107040404188a7070e020a08bcb3b165e11ac58d4083a5521a4425a93c1007204040788fc521b645bc08d8c81190a05d48b890790bee1e4c08b81130c5e26a431398b325ba020c6f189368237293c53c411783e204fc17685af206617fc2bc879323be458469484811bed00e69548101096a03c434886ef0bc600dc1198117056a1d0408c83871f8a436c8b981cf0cf600e483c9845027d00e6819803921b62f3c0ba90448233258c190867b24b5045e37786912dee287208aca6b1c9e159c70f410f866a1532086c6911115042eba6862882031a4437791cc81ef04bc63140f59b3e370a078c691130103b631a8a1a81d3202c5df843117490386377879881af294477740cf8a3e3f2a065c17d06fe29447d8854f1749032610e82151c610306248841711ba020a054c12b0252314a051c6e30fa50136044804c810b029463c80a3198a030466f84cb01521bbc6978af517ea28fc34c8cb522fa5bdc6748bc3010a21bc40d838d0b16468c34f85bd273e334a063d67f0ba1030605489e70d321bbcacf8af4815333c4a6785d1014633142b2871310de20dcadc80a48147028c05484bc815702941199504815302a46518571142502a605580a30152337c63088071bc60fa42e7823319a6328c509870d10ea21b442287c3101e03041d392170a360ccc2188fe50e0233da060c72908321a7c67b848316d102aeb8080a90f66337a054c0a301522b1c6f18cd3099e02ac40e8871017b08cc38940ab996a029443e91b28153028c4968977015233c409b8705094a0edcbd882031a820972054c5af12ee086cc438de319a6133c0518cb531660294119871310de206c8d9818312aa03f40e040a395ea1bc4c638828810b1c4c8d5801518c101fe5098a1513be021444d91011f4a1c84042807f014a280450588d1141e181c7d2869f220216f41db8df11136284450385df2c6e26ecbf483a503e6258c4f5409384da000a03fc08500fe2852042c9fb0d26226c4e68a0f13ae6244040c26d0706000a03fc6931136273450786f5002a0294303870f10de21244ef83211f4a27ac34f868b054227f203ec9eb00f70e5c4fe40778ece27fa03ac30f13ad01a626586a280c71bd44e3863e809f4aac080404b86421a541db91010e0a37c44b181e3046a1bea01dc04b007609741c391028097308c2d1804b061e2d0a025c03b06520e1c8a140478b6216cc3b1403b848a3092009c5cf1c2a0c0c39340118b7228fc01d98872b3e470c03297a9164a004c00882170436039c6908d490bb22f2c022c57f17b5004e8e18b250b725ea40328a8109722bfa008c03b0b725ea400880131c3616e4bd48065021200fe1958d1b281100ee34d8693007e1b8c37584db09c600ec87690bf267a02341c181091bb500ee70d803b0d3628fc349803f0eb2097437184d509b616e410b82112aee15fc227804525522612022cd1b0e4a3a84a73403f947e1a6c38a803f0b725e9c06d804704ba01145a04047808e03147d28131031e0d5a023c2810e02353a022c03f021216e4647898c807f16e4bd380110b722c94bd38d1b0d261d6407397c3007628fc5e5803f0bb201146ee851d25b61a6c1c18165311e30048814045860228dc4c68545027215fc227858e807f1ca48808a370a3900ee34d8b4080270e2c804869b288246448e282f1164a35e2008ca3f0b72097405d869b238a01945928d1d10020b52006c98d0ed600340088fe305224422008c29705263e72006d1551f760a5487d40098d320b5a002c6f504660ac4387400380fe3e8400691150a52004c88e8005008a419403f8fa10076002400190cb00d23bfc01f82ab23ca1d2c5ff90230f3a1284008403f800a003488a804520ca01a488d94a909d62902009c005001a445403f8fa10012011483280690a4a14bc88d850909d6115c5204005800a003488a807f0a523e82002c00923be0084022906500fe3e8401d8003219601a40748eff000a2ffc811807700234e143154005800a4464008800d222a0f74022906500fe3e8401d87470fb2) (ReplayFast.packedGroup 6 0x1ec1d087a3202e27b2039ca35144e01ec039807f00322db42c180d1026e0e6c50f40d1944e1ab44378073002a034451494b7024e051413940d1802a0d1c2df94830b96133c06881c924be04443b987810746061a03fc6f700f601fc00a870f074227b438e886f1036003c5148891144628c4c3298cf13bd01ce51386f7144a3684264871110de20146088073137e288c1268015074227b405d859128be28a40078018828b093c4ec41439e7600da0a0c56d0c7904ae1118f6112f204aa09ec6f70aa904e60428cfe826b1bac685413389ba30ca097c66b0cbd048e79981228253036421f41198116018a076ce751a8d022e1ca801880c7008ca2c808b19d2018c065c3830fd5018e6759459019603b40318ce281db51647d2802328b2022c6748a0b16c233ac00a80cb193615c403c83210d2a2924bca8fdf2e7216147bb98b3153613c459081188197516404588d119d1028e95589468117029467580a319c6032c01194590466022c34d8fa500f6060434f8713045a21d2051c6b50146008a065cb6119d608cc62c900d10de21d4402873f193604bcba5907f019632b40d686b908021a7cc5781288197008c07680cb19c504be0768ce300461a64c4390cc82535d2c66581ab23f103b6a2c813719d501a6402881b00d1032e53e90c28147006446990ba80c733940118fa50d3e180c37a801500962d84674887f00c60a14959408b99d632b430a801512360edc7d29101219a080c03d824704ba4acc67280a30cca0b2c04540a3ac6e0f540f18ea08117621cba5403b855a088a00cc03b2e9600646b88db32ee2022c6d8867f0e2621bc4028c7107462bb40118a7d1b06100441e8a2a811736cc01d80a31b5e1bd4045974b18e2467c51540a38032257468f408b98e2022c5bd82470032092c6078a7d006e36ca01dd0cd0b6e006437795bf004500665158c71007636cc6d680cb18e200641d0804b181d00666d98d710ae236b433c80a318e236c4389886f106e201407685b516f6093c00c89af21920fe40938e12824316d48eb40edae96101441e40a3814636ca071c4f10979028e6b88d8318e236b433c84031a621c4c43788370146187a065cc71026e00ea051c24f16f5022e8a78c7080cb0c845a2403b87363572009cfa309e9003e00785cf0146004c086817c8027003c051935e801f004c00787012abe308405185cf007601941de848f1c210196007801314321ac42e784192abe057c0f38e0e8077003c2e78a190d62557c20c85a70b42079c7078013801e286435885cf0832557c2d38013174e16840f38c2b0075004e00780130dde173c20c8c210e02557c03283bd12ea53f41b38f7c80cb003c045800f0026182438086531fca04fa009c013019604fc26a80648197004c007808b9842028c423806509aa1602032c00f0b9e106438080a33032079c1d74013801e2864358955f094a30ac009803b801e30849f2858108f250d2009c5cf001e286435884a52abe27d407e8c210212169cc36870129721bc426a8ab303163132007c0652abe003c2528705002604a4073400f801e00ec3f385cf0b4e42545d38f1b204101962e78729134e028c70a86e307024cbc2d3859d30461f2c076817d101500ee00787e70b4e00ec25a80650dc61b64246406580261acc70a403b8076022c032815e8117173c2d386e30b3a07c423c40658b9e1c9c0098e1503ce05b4359403b801e1f9c04580a30b9e169c01d86e30db21c0c382859d051a608c24680651e3611e40718fc1019600e426040e38dc60a34aaf897d1bfe1aca065c0a30b9e1ca47e0888705ea0bfc071825f0195046e74d806d9e721134798403b8026173c393803b03ce05b4268403b8026173c26884b502bd003e00785fd13b5003e051800f02fa173c2d3880b00da078401d932f1c2a046c371859d30460f0417f83813002000a01dc06d03c2028c01d411b83c2028c0be85cf0b4e4cbc70a86e30db21674c0c982329ae534c4d195090702087c090874113861f4461d406d801e557c2e785a70e4e1ca437186d90d5e1674c0c82130e6e00c49f08478801f046c00781070b9e028c39487270dc660640ee817d0b4e167403693fd29ae118c34f8017179604bc1c0988e825f202c95f8d511a7a19a44088688801f028c4d181e10146003c01dc3030781003e0f0811b001e028c2e785a71c2a1b8c2ce981929a6087c090803b11e60b4440c84788077028c01d400faabe262c08285cf0e520bdc00741218366110a007d55f0b9e37bc00795ef3031046e2d398b3014605f461240a38236028c08bc21b1439028e08d85cf0b4e028c09086410e520eec71b84b7022d048605185cf0b4e048406c84b70f9d04a625d86b28243048408d8e3707a9048608d86c505a5028e2e78121256a1c9c39482f70212028a090c11b0b9e440471b81091af5046e08d955f02520482095d0e321be11347c6411b8b9e557c08d8191220234746bd41298b4e29ec8eb41218b4e173c08d81210b3a11e401881950e6e036439741218dc6138c6ab87268237173c2d398190b4213848db84788157529401b4081872a01ea03eca210fde175ca5d947880f701dc506807b00eb01d403b8a0c80eb277c44d80751426347c507807d01020c846f883b717a6440203ac075142901ee54a8a7d00f901de50a89df049a01dc50786151136))) (q (ReplayFast.packedGroup 6 0x5de443440b98e3200ec58783390e16134c3788fb32ef25f62057c5b50d365ea405c899d006a04ec1f69440813b00ec016833b06721ba426985b50d365ea405c899d006a04ec1fb863308ea03aa01dc03b06720cec04e809b006a107440c80af082212f44a084f1017d02be01d83390676027404d80350822107426986f10af216bc28387410162130204ec03b005a0cec269809d0af22a84ab389c520a604ea04ec09d06720cec06780af0979033e0008339148600ec13040af89a616d434d80cf11ba54f4725409d8de213f401d802d0a02071419c809d015e1c6a05ac015116246e457940af8672556204ece4b0d3602d201dc02d067202e402d805d00ae275438c81c5016900b60b88339005a02e40958b670dd245fc34a89d5015e290c02c803b06420272057c053015e02dc01d8af919ea0bf20b8c339005a05c405cc4d30d3602e413480591c9505c60bc802c8257134c7d587190b6e2754a5491f3056500b638586f1005a15e42d782b70e3500b65418339005a04acc438af919ea0984539412b8d2a060204ec3390e16134c37898871f662be4bec402d8d3200b419d83391a5a00d2016ca83005a0894454956d07960f3404e41038e32098430c402d805a2a0cab38b0f0b5e62cc18840eb8676054cb8e922a816b1d8c40f4087864212f2040c08100e500c60fe8200803b0a94018861b0e1600740ad9807313a137c19d870b01c2611a018c031016a2c24c17879b003a1bc40ad870b300e16d40cc80eb006200a4017830909be0cec324837b03de05c404383b3070d021e0ad870b06761bc4c0384df0b6a0664324837b003a021c07580290256263483489d91242040a0b8c3c9070d04ae1e3838682072cc40b8818281d7137c19d8649117902d6377815b06761c2c09f82a5082e39646af40838d360b647d980b5135900060d18705034a020cb1e8001001b176481c97e68003068c0d080830d2202f408480fd0256065401b81070206347c7fa87050dde1b2434f87870dce0fac905800d01d6107420a8b4f02b627642808000832b01749179473083a1082095c705310262cc12b811f8dfa55aa075d1f72f7a5c4487c40838342347c6f8808304fa4d0c5c240838342069405e810701fa042408186910e0a1bbc0d6812b2a6a03ac1bd85310a4e056c08f95c50c5e0f8c30589250c7a06f4a548082825706840d181a5034e1c1437781ad12ea3fd46f883b7025606540ad92552fce3ccc4c18a74832b5ddcc01819482570edc0d081a5017a041c07e810902061a4438286ef035e056c91f95c50c5e3e4c373860b124a18f40de812a835f1c140d683b7070e0dda0d6c6e92b89069e3488df123061c1431686fc834b068468f91c923c2182cae241a383423fd436341a1833a068c0d0407f90f2161403f41a3aa8223441db819d11ba21e4014802b0d2237c413e95490c521ba46c0807f9ca601fa0d0ca3f2139067606a84be832f02941ca8968813b21e4050809f013a099c4ad916e83230e541a28997031f04b403940f9a2021bbc68e869905aa0f5407c8a3c831b04dc52b418984220f520c3c1bb07ad06161198b0a83073dec0bd909283032a0c25e417f883e109402b825482f32d9c25e4177aace12f20b6d6fb18e902a64de80a915a204b45574167849e101c1a287bd0f7e20ec3684165893612f20a1c3a3157d01de03b87ab0a9205940a1855880fb0b1403e4143b08a16bc0a1872d31661894a618fe909b2016409d807d14e90596691964f07420e8c620901706e901de03b866f0a9202941d083a3073605942ae8c3916520b146f0416593ee27441628a3a80ef05941cd839300ee157463641658f56059452f823302ce1bdc66e82330f56297c0b281670dee15241628d5882cf2a0c2d786050a921c3c8dd886f10da091c41b817f0ec60cfc16286ff00ed05960b283a113e5059630a818100ed057e2fc98b282b30714044885c82a315a42a3414f814a08ccab040eb8e160314b89407fa2e2143c1a3809d013e026c863913d207e01fc859835d230203ac84481a5139d03ae8b8850f00fe42cc1ac809f227a0d841ae8d07013a5a5404d903f005200ac1a380eb23da4b742db84d3101a1414311946481d744bc8838bc90f52538a03fc09b207e027c89e809d218e00a48b88347163e04443b9928f0f0201fc84480eb06b64604b4a93df05ce538c0cf9315220d03ae04e90c7163e1de492087730ea64a3c0e881110142467404d903f013e44f406a8091005644bc17293471792215499682b51fbe08c4075885f08ce4a6a03fc347013a431c58f877924821dcc08880a1233a026c81f809f227a45c40d280411db25a541ad912f0cb6215c1ef83dd0c6246648e4918a80f7179c00c4073946a01cc03f807b145903462d98860817b3fd46f880e680f701ec44f83a113be1e8c4f681371f4a0edc7dc8d4113b21ac412792b3145d01fe51a807b00fe21c41d087a313da405c0689771017901fe03d8a35046601fc068801880ff178c51a807f10b620b4039870300f6227c1d089df0f4627b480b83832ee22e7c81e8a32828b0c3c35f407f80f601fc51983a113da012c4ef407f946a005442d89df2f7e3e92039c07b00e628b403f80d187421e8c57d89ec80ff28d400c8073145a289c03d86ad00fe28941d189bf10de201451f8a232cfe08aa03fc073145a) (q (ReplayFast.packedGroup 6 0x29c08e8bcb1615029e061825d0406202c528826d014e407205ac0930e021c1400983d107a609ac36c8719015e2f2c466988e815f0c742e28b130e5102a6380870504d61b8c59288cd311e22245e540938e0a26e409b8c5b072a3432012c7010e0a004c1e883d304d6009410d8215119a22240498bcb311e02bc09b8ad681270094380870507a6086c00980a91016024c057cadf07323452049c093118d02a601283d10e021c1413583d3042a22244668013015e057c0548077200902be082832b05ee4dbc39440a98436057cc5985af0aa204fc0549076804b1c1438080130006009405780770466160c8b840af901605cc07685bf01690096380870500260f4c05780250ca21c043828013000600941e981f3015e02e4067826d136900961e981f30e021c1400980af0172403c1e981f30e021c1400980af0172033c070800304da0092070c7050e020f4c0f98013015e02e4807806307a61c043828013015e07cc05c900f1691033e380880b019e008c2e58cda819f1c044058c3f0b9630f205cc013017230dc1d08cce8173000c05c8b4707422d7205cc26d17fa0e8462a40b59a7a024c5df40af823a02e406780af023a07cc38086f3016a2ef472d8e670d02298ca4040cf8e0a02e40f98701019e403c69f8bc1012639b2067c1f30172172c08c40b9823a1c0440580af016b1a6400187010dc2189c8ed93af22e618e48b440af8e022f2c8ed9172813b16ccabb886081330ed423c407d843616cc37186eb114601f40ff834a80fb136410d85b300fa13dc0cd81be812f003c729409595f225ca044c095016a022204ac39b0111024676188e51c4102260488089013a033c04480af002a025404e88d101e1024604a8039015e022404880971a3e248a04bc6f51e320504388409581c202240578121011202e404e80950132025c36686f90246240400a89171f4a440434f85bd01d60292091c0890df20e544998395013a022400a86cd0172025404c809712b2259c7d291010d3e16f4075d6930b2502e604480eb01721be44808395126502e604480b9015e0486aae870f0cfe18f205cc0eb011202e40578bd5128a1be438780890d0a1742075c089015e03ac04e40f18e1e1bd449140eb802a0314071c0770e2502e607180af011203ac37786910072567c07881210df202e2090c0af13660222078c089090a237c47586f9295903ae044809d019f04dc05790b5127a1be4067868511d9038e0448015015e027446880c500ee494c49140cf8e1e022205cc0af013a02240488137127a347c78c8922815f033c43780b9015d03864b583950271033e43780e101c60e5406740e391f60e8448140e1917e1a6440d80950132621c1f980e1072a254ca3d895881c3025404c891128f6245a05cc84928fa02e2067c39711ed02e62e48966816b0e4c48140af92be0e5448e409d92920e544834089925e0e544b7408782b24d645fc408380363bf202bc3b31cf1014e0be8c90806b23241ca8148806300c400e817d1506378c38184d30de2359401a40519506080a018c03109e216dc6f186f123ae12f201ac4bd0d2a0c84aa083b10a6500c600e838326be2a0c6f1870309a61bc46b284bd0d2a0c8447895c0805b4c0c16c40219a3a0f5a00ec01d048e02bc016870b09a61bc440691e300422d9c02e80592c2e0154a54826930d61c6401884bd0642496c7d981c312c500c62a4860126be00544468b028043134c37880af0e164efc00ec4d30de20074ab38021006200d44ce896116c612f201ac03100420074ab3802d09a61bc401a8a830c8e5f7c25e4035804200c4057801d2ace1bc430781210846015c5d484bc80630074ab384d300621c6434a81650a1500c600e84d3006261ac4ce80b880630084016801d2ace134c378941b0b6a16dc27e94e104461d8c7f6803100a20e1c86c893b21b6116c7c24021950600b400e9567015e1c2c26986f1006a1a54029986b101a022401097792fb229ca029c0af005a1c2c3788d17101900d60bb801d803a1a5434d8de3097900760298035015e00b438584d30de22034043801d047a184c324809c803b021c016880d006a0074057870b09a61bc4bf1837b016a033c309942501065f7c1c34083815e2c3c25e8899019a020a067c035005a203404386f10c2256a477440b5806a1c2c26986f1013b56a42a14087805a00d438586f12b5204ca00ec619005a1c2c26985010a860f948f084d30de2203445987e3003900d630c80af005a1c2c26986f102b6021c02d9363084600d4a95838b0139021ec43815b0e16134c37880870b6a1e7c67e80b50275021e04382b280a7007c02940b98ec64d7a05ac5b51ae9014e0298e4a815f02bc34c8619016a056c20e862e816b00b44068e59016a13f4c5940b5ab2e02be016880d0c462c3c30584d301c2405c05794af204202d40ce89f0816b1c2c0918124815f00b440691ed1cb213fcc59409d803a04ea044c6131a22021e00f856e807703c41eb402d805a00ec3749828805b021c016803b161e038a043c03b06760ce4057809c805b0ce4044824704c204ac2a480b509a6022419c82612c2e4aaca9e803b161e00b4043884c811300ec587833909a6022428582b30d2a12f2044c03b161e1d8c426802d06721c6472586190112021e05c80cf010e0e1a067c0cf0062570425e40cf9972) (ReplayFast.packedGroup 6 0x26604b80870466440409b80250e4e1c8c34f88b12b0216b409b80251a36085c0588ed1024e0e5468686f9066a1c3c43788750f761cfc1a286b9048e2ea46dc4097810e440409b8025123e025c2d591d70dba1b642cf87270e46346c18f94dd11c2441204bd101026e009462d86f9001e018c11988b1012e32fc2b0870d01320314666409990de201465f8caf2cfe005a04bc0a5010e440409b80250de20be45d38031010a118c03b8f8119da1c0404c4087804a4404027c13704f1009606c800f01b600942d68a3f07e62e7404b82331ca24b74062857f02c2013c095808700e9013e012823301b2025c0078a3f018a15fc719402581b2003c2c280d9027e003c072802520ee0e0c04e910110ee16f441885e70231009606c802503ae013c50e40258d6a009400784bc81cb003c76140258dde009206dc6ef004a00da06cc0d9153600da06cd6190b5262cc06c94b7297e1894c43985081b3036c8108625310e036206dc00f01b628fc2c180c5818a20aa06dd6190b5262ccc2840d9801e105c67d8582819736e46da89051b6d014e0468052817f023484e40af972a617400f80bf0059013e3f583f30d3202bc17c803907920e0c1ae804f027e344c04040af8dde00944b180392641023600680ca80ab33dc37786990e5a402c5b2955d10de104c6608f651982206c4028cdb1962486c160821b0b6607da006c04b0001001e53a80c7001a001c0008039089e15ec71982331861003600381150002031c34880390552113c2bd838322e2459c11980e9046619c44054007800e1a4484f8115018e00e4377870326c623f429980db01b2472483493c101fa47dcbde800d028240aa003c08d022a0004063869100721bbc31786272a9248bc37386e1021602bc00380550266478425c93c1001a40aa02ac0e501b23ee478e853328020df40784007815e1a4431795490c4e51cc69280550dde1b9c370810b0002001c09980db028205441d7897303790506acf82172e2104ce0738c990d920bd439240af822a1a44317922f088e02340638039015e195a070c7271c3a2e6a046c691245a189c37086ef0c5e189c3738e7e80031c1434880e1213e00041df83512a69000653a8df10002039c01c83b7064a41a499083d48003038401c8001003600a406a95490a8a02343c340e18d223fdc08a914a811b1ba404680e0822b243468f410b80b258ba063c691310e2872055d22f28e61392037c06f0156094c0998a3f015601bc04e886f100a0e540638d7d022a35fa063c06f013a21bc3dd8037048e0e54055880502160d141cd8141018e236c68f804b129505061ca81431b1e1bdc0a04143872a063a085c06f013a21bc1ca80ab0e12201436a83330d9e042c063834109de05066b5918f1f5e4162063cd99018e3692085c6090dde1a444d4810b282504ee1fc80c0826702ac037809d10de20141ca8da1216e337408ac4c92c1e01ca060d0b720f647ec66e40ab8182287403783950182045400a80ab0b5e16a400c83a319ba40dc5754115813a21bc40d88dd12ae25a4ac38951118a61941cf85bd2202252a055c6090156095c123806f013a21bc3dd8132818316dc06095750c1202ac12b806f013a21bc3dd8247072a21d439f81150267243c30486ef0e122e4409986ec822b04544b68305148d0306060809d10de1eec03786090156621c2db82470c121c2431281331fca537c26b84d92c624abc6ca41338dd60cccab4850a82570e546d0809d10de1eec1238395100a064403986d52c1e265a037c09d10ea1cfc00a806f1f4a234434f86b90109032695a8a1c80df01bc47a808480df182406480ab013a21d439f80151d6204ac099806f213904ce5f08145167d01be12b96411722243c037412b9d6201dc84e8afb17c25a3c59f40c991ea0322092cb53028a3192086c34f18d1032604280c90e12018c0d5809d10ee20c443a873f002a40f2071d03d00c503263968039010a027443a873f002a038cb45869f0d760c14a9a85bd014a003c437881b006e043484e83d5022a0322086cafb256a3074b028b992bed038e1db909d15f629d204ec09d002a038a04ec09d1bc6027400e8023002a1c4c2b5809d003a195a04ec0150e260494b9285d3002a1c4c2a4809d0219049611d80151d861c4a091c6ef07e104868fb966306790226044831481a702240694105811249b207bc089247103c6aca808081db160c00e858481d7509c9d494ea8017002c4c380770ab503861938da8819f101c12781670da61b5430e93c709e5030ea9e8486817318b49bf40b5872220fc84540af8afa0f8a054c0db1835029e1d08498808305d40e781a9114a01041ce92ea81271a84ae840258b564dca001c7050706000a009c5dd1111000e380870504d61b6437183d307a20414012809300060c7405785ab07ea2c4c6f785a48007024c012800f0e021c14009800307a60f4436c86e3014e62cc38d8697143a1ffc10182330c4a01bc58540a7801e0c140f987050e021bcc2d485ad014e02a45da871110ea1cfc5238af4815303b469e80f71a6e531c2a5889c814f0c142d68701014e02a45ea8e35103d02a613687cd1015029e2d68701014e09b40a187010b5a1c14333816c814f16b42d4800f17aa2ebc7b3881e8127009400787010e0a004c00183d307a2041436c8093015202d438d8f4b0b56)))) (q (q (ReplayFast.packedGroup 6 0x1cfc1e583c70d8100260058005001a1a64317800b006e28fc002831f31663f3c004987f0c1a4b4a006c01b00160014c598699001a00dc82a82d9094602e2006c0070cda002c002825700360034c5983c90046061c08f402380360014005869907761bbc582401b800e1474002800b011a0332006c00b000a1b84c14800b000a02343808703000e62cc4d0804b09fa15ea003c00b000a0234001800d00de001a006c3b71f72002c002808d0dde003470580f8801b1c146b292c5026900160058005147e2872003cd930d39001600d88fd000e002c01b80050dde000c00685af143a086c147807d23c60092006c00711fa003468183bb0016000c01b8a1d0b6651e414794ba801b002c0038039003600dc00286ef00061c949fe800d0c1200aa00dc00b000e00e41db8fa5047601bc006ca370191001e50e8003001600dc0029549245e51cc00383b72202003409885bd02a6006c02285b71c3a0cbc4e5401b801600dc96e801b03e6386c19881bc800f002c01b94732a92091c002803f11aa001c011402ba8e600aa01fc003001600dc11994732a92001437783831b9a5ddc01f85b7065e3414b1784f709a6012e03b8e32807f0e0c001800b006e51ccaa48247000a1bbc0118b9f0057263c055957e804b1bbcc4385b7109e1894310850b2e3655fa011c2331d861c4c437887510ee1cfc418802301c60212011c7bb03220cd45c9401b84663b0cae78118800b2874011800b003600dc00280390e02000c2d9828f1aaa52ec0124023822e001200dc00b0e5a001650e82330e06002c00280c70e0a1c040018a3f17262e3c01189970036029413f802b072e31b441a8c6e80572fac5f4846b0279006e11980a7072a0cd41d084cb04de3052002c701000a2e3a009c8bb22f60532005c00b002608441dd802a8027004c09b801b04f100960e095730389006e00d8013026e002c001804b004a014401f83b9009e085ca848d1b2a7a10a2027c3b90186039c05882cd0e32013c8c8403f84661c9c2de85e10062576c01f40518026006c01282330de61c0c025813700061c34436880f023248045db839518b63364666968100e9013e1dc92592dea346a025c013026e006c00598c70db216e444880bb0466000c012871310de21dc418804b0bd6179c0f985bd059a1c9a025ce6b00d25d2a01fc0631cd6390c5368e7104b65d2a015c0132255009603b80310319006e005801300360094162955b000617c40548d210026002c00d82c5004a000c10d9053016e02ec2d986d901d6080a012c3bb1495006e005955b0fda006c01283b91855009600580131495006eaad83bb031236fc87640138016000c38283b722023e94009955b04364ad4252872100d6347401f87ec8027002c0098025009600ac00d81032aed012e012800b2202013c1088fa5042e24240258c932e15013e012801300163e9488083b70e0a000c99183d500d635047dc81e90c66080c7cb92dd06620382012c013013a21dc41891010b7a002c7d283b70e0a00541a3819f00060f0c3f685b9023255dc01283d500d600fc11a8dc70b8a07b40f48f0b1e4e3b3476a82e702220e3c97d403f8b7243b401f897f01664b640a9402583e65cd42f44013813a21dc41891010b7a002c0019887002600943f68693023201140f980170ad617a2022cfa5076e4c8c1ea90ed1ad203ec23040258b6e1bc488083b70e0a000c01888910d3a387410181e927520702009c00b310e3e941db813107a2035406f953d0d860144195400b80163e94009400b808a013c940804f001601145e580250d3601ec1e68f23236a0d9203dc0250d36013c022851923aa041c9c5827b1a4101ceb06817e809f013c035c2f709d9013e022800b0d650116012804b002500960128137155100960128045009e44041db808e809f3e940128364808b00947d2800b0056006c131836501b9009600580250056006c1318763096a42fc06e4025894a3e946b79101076e1a3a005c7010006013c00989e3008a08ec13288d122020edc00a8017004a006c04d80d5217e0f54041936b001600ac1314025808a013c01287ec809f01146a48013076e129409480e70056006c081956d0aa65512008cd1d063e0042022c0130e02005c00183c3076e44047d288d10b7a01144f1807318be62540fc8d3100d6013a039c003002e011488083b71a920f0c00b8d310b7a1c044f184f9009e03b450e404f802a0d1c8c090b3218e5a5489e8111003201cc173864325f5011604e8877106244042de83b7002a352400193a123d207b427c85e10a4e34c4b4a807a804b352438084b7185600462eb8d208007021c2ec800f0022013c00a80030b562a0c02291d68007013c1db80110006021c2ee8025001e1d8ca9e8d1d011f02541ea404f804a04dc00188b0802704dc4584011943a000ec6980870bba003c0018d1d1c36085c68d80e70a3a37c441288e10985000e0018011042e3864b1b4011800600943f6801104ba634c04385dd1a36039c047851d104a0c048a84003b1a6021c2ec8013281a000c32e4013adde634c0438013004a1fb4008825d0b5a013c3828fa5007e28dc07d920901fe07140c9805b1ace400c11b404f804a013a04bc0c31a39021e04b8087004a440409b823301321b8c36c86f30e061c0403b870d10de22c442485ad2e1e3f8423183950195) (q (ReplayFast.packedGroup 6 0x47940b5976e806b017400786ef0de21c5412e881928ae109c24e802c8047007c791400f801e1bbc9a98e9b124208cc024825d14a23a22007c023001e51ac01a4023801a003c37880231e7211446fc40238de20034007845b08a6008a01cc071004a01b201bc45b08ae3cc201ac00d001e1bc44c4858100573cb422c8f408053046c012c02507f63a4a012c44b08a63a42011c5811e69006e02c831a802f1c5c38a8e9b1dce3d040ba816f150a058c766400f802e006c36f80230db200a41b983cd004a057400787170db61bc432c852b0a6e17fc729807f1e82222400f4029802e0f1c01493531d1900a600b83cb078e0094011800f0db61b64014852b0cb100a676d8f1f02f60202012c0230036005c00786d90dbe0ddc1e398948047006c00b8023079a0d840128ee71d9a020438b871502de05a474d91d11509009600d802306c2005c1e686ef002a020400f804904ba294476b8ec102de05a474491d11d65008e00d86ef1e46005401180491241008e377825d01ad006e00d86ef124208e200fc6ef1241006e377804904ba0e0c7918eef0466294200bc01b003e012400b401f86fe1bbc378825d1dde002c528401b8db21b7c00d82f505e65c4a00dc017009256aa00bc6ef1242007a007c00f0dde2f2c0118f23078e3ee4011801b004a003c00b8d1c804b1bbc52d4023801e1bbc5e5801f870e3c8a00dc6f10015005e04f80a101be21e47858f3d0d663d143438196801f003c00b80490dde09749f3838714a2042436c86df29e60dcc0be401780921bbc192825d000614cc528809f11fe3bb2008c05b271d003e00782f304fa007c01986ef0de2003433e84251e623a6c8f0844d1e71003e9ab8732801b5cb400190828003001c05f80008017002c003800314ea00340019725001e1a546f8800d0006590400880bd1fea0c8c05882af075100460018387001a0612007c003001e25dc04e88750e7e00548c78d271072004412389d3002704341cd843c802302744378837002a053cab092ce801f234c006c00b0012001c2d998b3002e002c0048011003616ccc59800f0026003200dc54901a201da009c93f083e359c05d8e2c801b003400580090022003c25280a913ea2f1c00585b30022000c00285811aee2bf4650804c802316ccabb400d8016001c0048df1094a00e42d983a90e822304024821301ce0a3c05886a68017000c84e4009800629d2002c7050e02001c00680131796002c002800f00221c1400387011016003400487031cae1bcc0408023025a39a4731801b061a09ec7204023800e02047db83951006577c68a401b9a7a39a473196b71875004e00284b50e0a001c006801700221c044058009000a003c3818e5700161bcc68c801b0026198c921833506861cd469e401b9a96043c73140118e0a001c380880b001a1c0c008800a8027003c00384050cc634ecb4f88032bbe4afa008ccd519e6029436b8ca4801b003400280390272312401c813915f62cf2006c00d0e5a0012006c00d000a00440528c4715f64bca008c005001e00343818e570e02202c38286f30022318c6708cb717022daa008c607001e00446018afb0f410036002800f0e06395c380880b0e0a1bcc1d08c6319c20294303872d196e11ac2dd8c7a8017002cb0a800b00063072005c00b0006463a005c00500162becaaa400b800a003c38287010e06002c4058e57198e34dc72a83ff1771002e3828007800605f2002c705000a001c0be40098c06181c73d40058e0a0024663800502721ffc005805319e5002e5b587050e02202c3818cd518c602d465240058e0a1c04405800916d6318c335800517ee0c2c005885b01261aea005cb6b1016210c3cb80a4800b00245b58701101619ac0318cc70e0633543828c63000a1bcc63d800b19e6207c1f98ce10b7e4b842f38389105a1f1c4a6400b98f60cdc26486030b8219cc3ae8cb7048e207c42c89d28013022c3ff881f001200340059449000a0fccb7f8cd10e02202c3358703224e004c22e978a802758e41ca80f480230cd44288863109621044828797147100363ff800914fa207a005c5f300121c140298760801322ac00496ff0e02202c1ff800b09925122005c703224d002638289b8800b1c0c227400380120034009800b000a62cc00385af15f6182434c87010246011c12c82570e5a1bbc001801b002200d45f740118016003430487010dde006c37680053166001c0238d4924b21cb400185af15f636440088d8a8037001400598b3000e011c00687010026095c19e8029002200ea009c00b000e08ec037400d800a002c003808d178e002c002800700060234c59872d15f616bc0238259134200341db802330521804123831700ee1c3400d886f10ea20144228af5216e004c274886319ba2bcc83d83410cd20152011c6ef07f2188c21081212e3e532c379801b80ee1c344378805018100360058005000e62cc2d78afb011a4ff41ea8319134201dc57187130dc221bcc14880502750026002800b000e2bec39698b30d3217bc10e910100124cbc9fe9509015d00260058005000e62cc2f79101008e0e0c57d85af027e4d642fc8c2f02961c72003c0070016001430a801b001a002412b802300ee0094014826b067a0242012c3bb1a39008e005800d000a0c7c046802315ea28fc261402380360034119871310ea) (ReplayFast.packedGroup 6 0x4c0138fbf08d60e1c8b7402f800e00cc017809d10de20dc0098035014a5ba40064035849e2dc2019c015013a21bc41b861f07f2002cab0802f029e09cc71c8b06805f00741018013002a02744378837048e00a630f84030019004e009801d000610f463f4013803a0f0c0094027840600760068027049a02744378015001200bc00e83951b4600c40148d97080a5f1a00ec0270746093404e886f109218140048015106e5584123913f07f2163400695b9005e00cc573801d15d100ce1ca8026805f009c126809d10de212441b8015001200cc0178605227e55841cd83f9048e16341ca800315c100be013824d013a21bc00a820f049a02744378805001a422c0178027002a049c1ca8d97005200d481040338746009a017c027072a009c126809d10de0054017812704e6093c004800b003a2ddc01b802f024e09340138015013a21bc3028273002e21b437b84cf006500de013824d013a21bc00a802f024e00a4139402f849a005404e886f004e20dc017824f006e009c017824f0016017c5bf8605004e093c1268009003a2ddc2638027049a027443686f700670cfc39d402f8012093400a809d10de009c00588d70b6a1a6c05d8033180a38b4909802f07f2392c12397c6806702ec2da88370d36049c13982471c9600cc90983f9227e00a201bc3f9227e2dfa01ac3f92f8d00a61278b7e804f000c126809d10de20dc0a78247109202940048605002a44fc1fc858d213900962ce80168047100400640218b6662cc2d980210162009401140218b66323c00d821b18d62054c198035006205840108921070632040404021843616cc63581c12f36556cbcb80211a3a4ad41af83b30052009a01ac01b0b66086c01a8203083e2054c198c8f0102248468c888322c21d0c04b92b4801f003c1da4035801e1fc2015c00f114500a6007818a804f003c6264025801e3f82011c00f02ad007e007871a8037003cc6340178036005c204401b87260e6c63740178006411a008c6830019003e954800f003e004400b84b50055003e007800d0022116c0114011801e004401e8e848023003c2a4800d028e0044748801b1d35007e014800e8023003c2a480170dde1b6437886dd083e12d4227801f0a860044741400f801e00dc74b400f804a003c37786f1004e00e401d8f111e5a107c80a83e5285e11fc7558b092c1a3b2475d803500863bda01dc0250be200ea01cc027001a11640128017007212d47a0803b8de214942bd40398de21bbc016c00d001625c2013c0270057003437786f1083e00ac01640378de200ae0158024804f009437880271e6a00ae2f88584804f005c25a86f1001a114c2c28f40804b005c37786d90de21b74012800d004e00ac29e802d083e12d42278f3508a63fba016c27708ae1144794402b804e009400b802d096a003437786f1083e00aa016c027001a0094016802b806e00aa016c039004e00ec01280170d6a003c38b86ef0de21c5420f849d07ca51ac23f82c9161258340398035007e00b47558ebb0e7a010416d8dd31dc500fe77b801f1d6500e6013800d004a003c788845b1e29009e37886ef004e418c00b4035852e0a4477d4027804a005c01a80270de21bbc00684b508b21134007871500721b2479c843705160a447818ebf1df500e60078f14806b0d2476e8039006a3b140b78080807300e4006403b801a009400b86ef0de200fc76580451e7e00d42c2803b1e6d0116006802508b63d0a01fcf43001e3c4c00686ef0de2116c2298459052e3cfc79b8f2f069240541f2841f1dca3ab4b06847f02de00fa021c2bd14fd00fe1e78ef88077113425a841f1e5d009636c86dd004a00fc74b8541007500fe37885810a92009400b86ef0de2225c215800d004e12d420f8e911d1a34641c18015013a57ac22f40258de200f474b85810a56161400b86ef0de212d4006841f004a3a6a01ec00f1d161bc438a803b0a1e086474181132d364b7474082d91d120af44fc800c80771bc44c440298de2394a00fc6f10432143c227401b88aa116474b4017803e006c00b8e9b1df63d04011803a802f0034014801b001e1c5c37786f10e2a15241a48e9b00c23c5477d8ee7052203cc01e801700723cc421b8439007e0b2402181551eb205bc5428f2326023b32021c631001e3c543a2874724ba1d4cc5380ad1e063abc17f864f01fa626c7a280e71e7a0b8c0e39476807f3b9c0078f15088a53548f094bd0a563d0c0198f3d1d9a3e2cbad84ab02de02247814017801e3c5414886ef0de2107c24e801708fe0f3c757402980523c8c007834925fd00d6378852b0b0100a6014801b001a00d47a0800d0036003c37786f100763a2c7478e9305c2019c2248e91083e122424e847f1d2a3a04254804301de0af497381cd03b63a1c8ea8e988077003400786ef0de21c5422b84511e523c3c20f849d05b23aa415e89f8806b3a2477984511ded00b600686f114aa0942014ce9b1e82008e38b8715001a00dca35989d0a1e016c10c8a84803700d400680290046003400786ef0db21c5400f8e9b1e2a018401b80f30056097440c82b523c2477c318850f0a4a14ac7a18ecd03b2006c3278f03051600ec2558f3d31360b54016937f0e4d00ee16f810501ee0d1c1e1837c803707640078f1501e6018438b86db0db21c547a2865505c612cc00d80d3150a))) (q (ReplayFast.packedGroup 5 0x4c4098b324b255aa00bc4070031001e8808055002e001a00cc46b2b921fecb714015800600a401985bd0076015c0044003801a00c40018013872a00d2001c00d007a0034016800310b21f140098081001a0e540088557008e003400581390bd6179c0f985bd220200ac19b9217074e1af2001c0130022011c2db80810aae00340058849002a000c1ca81390bce16f400480252202013a009d887010220bc39f882d0f8e003400583950272011434c800900a2002c09c8047001a1a7c0098fa5074e21940154015903600442df98650011004e34f86a100b61c92008c047008a0044010806280230e54006c045008e0084017802700160074004801900860034024805d0c0e1a84404882f0102004400a8031202e00dc0258bcb0aae000c96585e708c616f40124011825a158c4678271002e62cc000400d804e010c00c803f00620054005801d005e004c00680010286033a006c7013166005c00680111826008a01fc7010012009c021800b003a00640178037007e00040098041229220dc029868c807f00dc00c98b3202e005c01f963e80bb1cfc024988d0cd6004a011c023001a4b7a02bc46b00ad00c6018804480b71c04024401f802e007a02cc09b1e0d015e011940b29125722010c0210085009602b8024809f013c003c701000e0092006c55f0019005e2d6801680af16a400b405589b6005a026c00b0099014e2ab808080a3533c35c404f88c62414024404b803200dc47780268077176400b402d872a00ca005c047008a002c25a800b0d2a00b44b185fb003d00b600595410976015c19086950016008425d8b95070604744b295c08017013c006808d00021a5404085851ca6028c00f802d007604fc7b58079001e002c3e08405048e41f45d484a3083d00b634a804f1ca61614051801f01020034046801b171a00b47e480790095013e6c286951506019425f8ac501fa2ea2000c001115d013600085f2809700044f440498002202a023c0011921011600087fe8087000440f4041800219da01fc0011a1100f60008ac88077000452e4039800224c201bc0011b4d00d60008cd48067000465b402f800231ea015c00118c500a60008cc6804f00046c6401d8002371200ac0011b35004e0008b82801f00045b5400b80022ee2004c0010201001e00784788007135400b4001800e027443a873f000608cc000800907260e6c09289768003004c00598b90001002600580090062000c003801300de25dc003809d10ea1cfc00182331ac600541ca988d19150056c468d608027000c693824d013a21bc41b8015002600a401786eb0016091c371801d09aa00ac1268015002e) (q (ReplayFast.packedGroup 2 0x6c0224001801a00f40228011000a143c00185e3001a113c1ca80330052000400f963f0011000600586990002533c6338008800b0134022800d002600341ca8009008e0054880802b273e1a7c0018043005200e401980050092181c097800e800b011c00180050e4e0ee41dd939f0d3e347402c8007002e) (ReplayFast.packedGroup 0 0x430002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39538 : (runProg 6 (evenMask 217) (s39538,get4 s39538 0) p39538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h103 h104 h116 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39538 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R Z6899 u116 116),(R u1 Z4 1)⟩,⟨Z774,(R (R (R Z4787 u76 76) u90 90) u100 100),Z774,Z774⟩,⟨Z1723,Z5216,Z1723,Z1723⟩,⟨Z2507,(R Z5667 u100 100),Z2507,Z2507⟩⟩,⟨⟨Z165,Z3881,Z7154,Z165⟩,⟨(R Z968 u84 84),(R (R Z4907 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,(R Z5342 u90 90),Z1931,Z1931⟩,⟨Z2684,Z5954,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z366 71),(R Z4255 u90 90),(R Z7525 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z4984,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z5418 u93 93),Z2177,Z2177⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6422,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4478 u100 100),(R Z7792 u116 116),(R Z572 u28 28)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5112 u84 84) u93 93),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5534 u93 93),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3443,Z6772,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3750,(R Z6957 u116 116),(R u65 Z23 65)⟩,⟨(R Z806 u76 76),(R (R (R Z4814 u76 76) u93 93) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1760 u100 100),(R Z5243 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2593,(R Z5687 u100 100),Z2593,Z2593⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4002 u76 76) u100 100),(R Z7251 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z4927,Z1032,Z1032⟩,⟨(R u104 Z1966 104),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2826,Z6042,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),(R Z4294 u90 90),(R Z7596 u28 28),(R u65 Z430 65)⟩,⟨Z1223,Z5016,Z1223,Z1223⟩,⟨Z2217,(R Z5448 u100 100),Z2217,Z2217⟩,⟨(R u127 Z3257 127),(R Z6558 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z653,(R Z4614 u124 124),Z653,Z653⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2345 u125 125),(R Z5553 u93 93),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3509,(R Z6808 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,Z7038,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R Z4839 u76 76) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5296 u124 124),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2637,(R Z5723 u124 124),Z2637,Z2637⟩⟩,⟨⟨Z296,(R Z4060 u90 90),(R (R Z7360 u28 28) u116 116),Z296⟩,⟨Z1103,(R Z4946 u90 90),Z1103,Z1103⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5377 u90 90),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u104 Z2907 104),Z6178,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4356 u117 117),(R Z7693 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u30 Z1294 30),(R (R Z5059 u84 84) u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2238,Z5485,Z2238,Z2238⟩,⟨Z3337,(R Z6694 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z702 u94 94),(R Z4738 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1600 u93 93),(R Z5165 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2408,(R (R Z5579 u93 93) u124 124),Z2408,Z2408⟩,⟨Z3570,(R Z6842 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R Z7093 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4870 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1844 u40 40),(R Z5324 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2668,(R Z5800 u124 124),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4136 u84 84) u93 93),Z7468,(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R Z4966 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R (R Z5395 u90 90) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z6326,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4400 u93 93),(R (R Z7746 u28 28) u116 116),(R Z541 u76 76)⟩,⟨Z1375,(R (R Z5081 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2254,(R Z5516 u93 93),Z2254,Z2254⟩,⟨Z3385,Z6737,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4761 u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),(R Z5195 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2449 u103 103),(R Z5621 u117 117),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3644,(R Z6881 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3712,Z6906,(R u1 Z9 1)⟩,⟨Z781,(R (R Z4791 u76 76) u90 90),Z781,Z781⟩,⟨Z1731,(R Z5224 u93 93),Z1731,Z1731⟩,⟨(R u121 Z2535 121),(R Z5672 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z3918 u93 93),(R Z7168 u116 116),(R (R Z190 u84 84) u100 100)⟩,⟨Z974,(R Z4911 u84 84),Z974,Z974⟩,⟨(R u104 Z1951 104),(R Z5346 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5974,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4266 u90 90) u100 100),(R Z7566 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1194,Z4988,Z1194,Z1194⟩,⟨Z2186,(R Z5423 u93 93),Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z6462,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,(R Z4494 u100 100),Z7812,Z621⟩,⟨(R u30 Z1450 30),(R Z5118 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2310,(R (R Z5538 u93 93) u117 117),Z2310,Z2310⟩,⟨Z3449,Z6786,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,Z6978,(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R (R Z4818 u76 76) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1764 u100 100),(R Z5249 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2608 u116 116),(R (R Z5691 u100 100) u124 124),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z268,(R Z4012 u76 76),Z7265,Z268⟩,⟨Z1049,Z4931,Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z5364 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u63 63),Z6074,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z452,(R (R Z4299 u90 90) u117 117),(R Z7610 u116 116),Z452⟩,⟨(R Z1230 u84 84),(R Z5025 u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2223,(R (R Z5452 u100 100) u124 124),Z2223,Z2223⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6602,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z663,Z4662,Z663,Z663⟩,⟨Z1554,(R Z5142 u84 84),Z1554,Z1554⟩,⟨(R u126 Z2380 126),(R Z5560 u93 93),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R Z6816 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R Z7051 u116 116),(R u1 Z45 1)⟩,⟨Z866,(R (R Z4844 u76 76) u100 100),Z866,Z866⟩,⟨Z1820,(R Z5310 u124 124),Z1820,Z1820⟩,⟨Z2655,Z5754,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),Z4072,Z7404,(R u7 Z305 7)⟩,⟨Z1114,(R (R Z4950 u90 90) u124 124),Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5382 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6218,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z496,(R Z4371 u93 93),Z7708,Z496⟩,⟨Z1355,(R Z5066 u84 84),Z1355,Z1355⟩,⟨Z2242,(R Z5495 u117 117),Z2242,Z2242⟩,⟨Z3353,Z6715,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R Z4743 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R (R Z5176 u84 84) u124 124),Z1638,Z1638⟩,⟨(R Z2426 u63 63),(R Z5590 u100 100),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3579,Z6859,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R Z7105 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,(R (R Z4874 u76 76) u124 124),Z921,Z921⟩,⟨Z1877,(R (R Z5329 u90 90) u93 93),Z1877,Z1877⟩,⟨Z2672,(R (R Z5812 u117 117) u124 124),Z2672,Z2672⟩⟩,⟨⟨Z334,(R Z4162 u84 84),(R Z7491 u28 28),Z334⟩,⟨(R u7 Z1145 7),(R Z4970 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,(R Z5400 u90 90),Z2145,Z2145⟩,⟨(R u121 Z2962 121),Z6346,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R (R Z4408 u93 93) u117 117),(R Z7751 u28 28),Z547⟩,⟨Z1379,(R (R Z5085 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2258,(R (R Z5521 u93 93) u100 100),Z2258,Z2258⟩,⟨Z3412,Z6742,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5199 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5636 u124 124),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,Z6886,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z6926,(R u1 Z15 1)⟩,⟨Z787,(R (R (R Z4795 u76 76) u90 90) u117 117),Z787,Z787⟩,⟨Z1743,(R Z5229 u93 93),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R (R Z5676 u100 100) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z194,(R Z3974 u76 76),Z7198,Z194⟩,⟨Z982,(R Z4918 u84 84),Z982,Z982⟩,⟨Z1956,(R (R Z5350 u90 90) u124 124),Z1956,Z1956⟩,⟨(R u126 Z2809 126),Z5998,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4275 u90 90),(R Z7586 u116 116),(R u1 Z398 1)⟩,⟨Z1201,(R Z4995 u100 100),Z1201,Z1201⟩,⟨Z2194,(R (R Z5427 u93 93) u117 117),Z2194,Z2194⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6518,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z629,Z4542,(R Z7817 u116 116),Z629⟩,⟨(R Z1473 u61 61),(R Z5124 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5543 u93 93),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,Z6794,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z6997 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R (R Z5256 u100 100) u124 124),Z1773,Z1773⟩,⟨Z2613,(R (R Z5696 u100 100) u124 124),Z2613,Z2613⟩⟩,⟨⟨Z287,(R Z4024 u76 76),(R Z7276 u116 116),Z287⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4938 u90 90) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5368 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2869 127),Z6102,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z460,(R (R Z4308 u90 90) u124 124),Z7639,Z460⟩,⟨(R Z1234 u84 84),Z5037,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2228,Z5466,Z2228,Z2228⟩,⟨Z3319,(R Z6622 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4702 u124 124),Z679,Z679⟩,⟨(R Z1579 u63 63),(R Z5150 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2388 126),(R Z5569 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R Z6829 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R Z7072 u28 28),(R u65 Z65 65)⟩,⟨Z882,(R Z4859 u76 76),Z882,Z882⟩,⟨Z1827,(R Z5316 u90 90),Z1827,Z1827⟩,⟨Z2659,Z5768,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z4098,Z7437,(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z4956,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),(R (R Z5386 u90 90) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2945 57),Z6262,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z515,(R Z4380 u93 93),Z7720,Z515⟩,⟨(R Z1364 u28 28),(R (R Z5073 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2246,(R Z5506 u124 124),Z2246,Z2246⟩,⟨Z3372,Z6720,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4747 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5181 u84 84) u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2431,(R (R Z5594 u100 100) u117 117),Z2431,Z2431⟩,⟨Z3610,Z6863,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7124,Z141⟩,⟨Z938,(R Z4886 u76 76),Z938,Z938⟩,⟨Z1894,(R (R Z5333 u90 90) u93 93),Z1894,Z1894⟩,⟨Z2676,(R Z5839 u117 117),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z339 7),(R Z4172 u84 84),(R Z7510 u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z4974 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2160 u58 58),(R Z5405 u90 90),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6370,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z553,(R (R Z4416 u93 93) u124 124),(R (R Z7764 u28 28) u116 116),Z553⟩,⟨Z1388,(R (R Z5102 u84 84) u93 93),Z1388,Z1388⟩,⟨Z2262,(R (R Z5525 u93 93) u100 100),Z2262,Z2262⟩,⟨Z3422,Z6749,Z3422,Z3422⟩⟩,⟨⟨Z754,(R Z4774 u76 76),Z754,Z754⟩,⟨(R u65 Z1701 65),(R Z5203 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2485 104),(R Z5658 u100 100),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3661,Z6890,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z6940,(R u65 Z19 65)⟩,⟨Z799,(R Z4803 u76 76),Z799,Z799⟩,⟨Z1756,(R (R Z5233 u93 93) u124 124),Z1756,Z1756⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5681 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3986 u76 76) u90 90),(R Z7205 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),(R Z4923 u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 Z1961 104),(R (R Z5355 u90 90) u100 100),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2816 126),Z6018,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4284 u90 90),(R Z7591 u28 28),(R u65 Z422 65)⟩,⟨Z1210,Z5009,Z1210,Z1210⟩,⟨Z2209,Z5440,Z2209,Z2209⟩,⟨(R u126 Z3207 126),(R Z6538 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4582 u124 124),(R Z7828 u116 116),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5130 u84 84) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2334,(R Z5548 u93 93),Z2334,Z2334⟩,⟨Z3501,Z6802,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R Z7014 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z4832 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,(R Z5281 u117 117),Z1789,Z1789⟩,⟨Z2623,(R (R Z5702 u100 100) u117 117),Z2623,Z2623⟩⟩,⟨⟨Z292,(R (R Z4042 u76 76) u124 124),Z7301,Z292⟩,⟨Z1079,(R Z4942 u90 90),Z1079,Z1079⟩,⟨(R u104 Z2072 104),(R Z5373 u90 90),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6142,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z484,Z4332,Z7661,Z484⟩,⟨(R u121 Z1276 121),(R Z5051 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,Z5474,Z2234,Z2234⟩,⟨Z3326,(R Z6646 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z691,(R Z4734 u76 76),Z691,Z691⟩,⟨(R u127 Z1588 127),(R (R Z5155 u84 84) u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2394 126),(R Z5574 u93 93),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,(R Z6837 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R Z7080 u116 116),(R u65 Z69 65)⟩,⟨Z909,(R Z4863 u76 76),Z909,Z909⟩,⟨Z1834,(R Z5320 u90 90),Z1834,Z1834⟩,⟨(R Z2663 u116 116),Z5796,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4125 u84 84) u90 90),(R Z7449 u28 28),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),Z4961,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5391 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2949 121),Z6302,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z531,(R Z4391 u93 93),(R Z7737 u28 28),Z531⟩,⟨Z1370,(R (R Z5077 u84 84) u90 90),Z1370,Z1370⟩,⟨Z2250,(R Z5512 u93 93),Z2250,Z2250⟩,⟨Z3378,Z6731,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R (R (R Z5188 u84 84) u117 117) u124 124),Z1659,Z1659⟩,⟨(R u127 Z2439 127),Z5608,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3633,Z6868,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,Z3864,(R (R Z7135 u28 28) u116 116),Z161⟩,⟨Z958,(R (R (R Z4899 u76 76) u117 117) u124 124),Z958,Z958⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5337 u90 90) u93 93),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2680,(R Z5855 u124 124),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z362 71),(R Z4192 u90 90),(R Z7520 u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z4979 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2167,(R (R Z5410 u90 90) u124 124),Z2167,Z2167⟩,⟨(R u57 Z3022 57),Z6390,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,Z4460,Z7769,Z561⟩,⟨Z1392,(R (R Z5107 u84 84) u93 93),Z1392,Z1392⟩,⟨Z2269,(R (R Z5529 u93 93) u100 100),Z2269,Z2269⟩,⟨Z3428,Z6760,Z3428,Z3428⟩⟩,⟨⟨Z765,(R (R Z4782 u76 76) u124 124),Z765,Z765⟩,⟨Z1712,(R Z5208 u93 93),Z1712,Z1712⟩,⟨Z2493,(R Z5663 u100 100),Z2493,Z2493⟩,⟨Z3670,Z6894,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,Z6900,(R u1 Z5 1)⟩,⟨Z777,(R (R Z4788 u76 76) u90 90),Z777,Z777⟩,⟨Z1724,(R Z5220 u124 124),Z1724,Z1724⟩,⟨(R u57 Z2509 57),(R (R Z5668 u100 100) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z166,(R Z3895 u76 76),Z7155,Z166⟩,⟨Z969,(R Z4908 u84 84),Z969,Z969⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5343 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2685,Z5958,Z2685,Z2685⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4259 u90 90) u93 93),(R (R Z7529 u28 28) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1175 71),Z4985,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,(R (R Z5419 u93 93) u100 100),Z2180,Z2180⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6442 u116 116),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z599,(R Z4484 u100 100),Z7799,Z599⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5113 u84 84) u93 93) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5535 u93 93),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3445,Z6780,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R Z6961 u28 28),(R u65 Z25 65)⟩,⟨(R Z807 u76 76),(R (R Z4815 u76 76) u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1761 u100 100),Z5244,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2596,(R Z5688 u100 100),Z2596,Z2596⟩⟩,⟨⟨Z247,(R (R Z4004 u76 76) u100 100),(R Z7253 u28 28),Z247⟩,⟨Z1044,Z4928,Z1044,Z1044⟩,⟨Z1968,(R (R Z5360 u90 90) u100 100),Z1968,Z1968⟩,⟨Z2828,Z6046,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z431 65),(R Z4295 u90 90),Z7601,(R u65 Z431 65)⟩,⟨Z1224,Z5018,Z1224,Z1224⟩,⟨Z2219,(R Z5449 u100 100),Z2219,Z2219⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z6562 u28 28) u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z654,(R Z4616 u124 124),Z654,Z654⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5135 u84 84) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2346 u125 125),(R (R Z5555 u93 93) u117 117),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,Z6810,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R Z7043 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z4840 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5300,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2638,Z5732,Z2638,Z2638⟩⟩,⟨⟨Z297,(R Z4067 u93 93),Z7370,Z297⟩,⟨Z1105,(R Z4947 u90 90),Z1105,Z1105⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z5378 u90 90) u117 117),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z2908,(R Z6194 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R Z491 u90 90),Z4358,(R (R Z7695 u28 28) u116 116),(R Z491 u90 90)⟩,⟨Z1296,(R Z5060 u84 84),Z1296,Z1296⟩,⟨Z2239,(R Z5486 u124 124),Z2239,Z2239⟩,⟨Z3339,(R Z6702 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4739 u76 76) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,(R Z5167 u84 84),Z1606,Z1606⟩,⟨Z2412,(R (R (R Z5582 u93 93) u117 117) u124 124),Z2412,Z2412⟩,⟨Z3572,(R Z6844 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,Z7096,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u90 90),(R Z4871 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R (R Z5325 u90 90) u124 124),Z1871,Z1871⟩,⟨Z2669,(R Z5805 u124 124),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z328 71),(R Z4140 u84 84),(R Z7472 u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R (R Z4967 u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R Z5397 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z6334,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4403 u93 93),(R Z7747 u28 28),(R Z543 u76 76)⟩,⟨Z1376,(R (R Z5082 u84 84) u90 90),Z1376,Z1376⟩,⟨Z2255,(R (R Z5517 u93 93) u117 117),Z2255,Z2255⟩,⟨Z3386,(R Z6738 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4762 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),(R (R Z5196 u90 90) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,Z5629,Z2454,Z2454⟩,⟨Z3645,(R Z6883 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,Z6910,(R u1 Z12 1)⟩,⟨Z782,(R (R Z4792 u76 76) u90 90),Z782,Z782⟩,⟨Z1734,(R Z5225 u93 93),Z1734,Z1734⟩,⟨(R u121 Z2541 121),(R Z5673 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3931,(R Z7170 u116 116),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z976,(R Z4913 u84 84),Z976,Z976⟩,⟨(R u104 Z1952 104),(R Z5347 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5986,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R (R Z4268 u90 90) u100 100),(R Z7568 u28 28),Z387⟩,⟨Z1195,(R Z4989 u124 124),Z1195,Z1195⟩,⟨Z2187,(R Z5424 u93 93),Z2187,Z2187⟩,⟨(R u121 Z3060 121),(R Z6486 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z623,(R (R Z4500 u100 100) u117 117),(R Z7813 u116 116),Z623⟩,⟨(R u30 Z1453 30),(R Z5119 u84 84),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5539 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,Z6789,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R Z6980 u116 116),(R u65 Z29 65)⟩,⟨Z811,(R (R Z4819 u76 76) u93 93),Z811,Z811⟩,⟨Z1765,(R Z5250 u100 100),Z1765,Z1765⟩,⟨(R Z2610 u116 116),(R Z5693 u100 100),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z269,(R Z4014 u76 76),(R Z7270 u116 116),Z269⟩,⟨(R Z1070 u93 93),Z4932,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),(R Z5365 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2856 127),Z6086,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z453,(R (R Z4300 u90 90) u117 117),Z7614,Z453⟩,⟨(R Z1231 u84 84),Z5026,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2224,(R Z5460 u117 117),Z2224,Z2224⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6606,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4666 u124 124),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1558,(R Z5143 u84 84),Z1558,Z1558⟩,⟨(R u126 Z2382 126),(R (R Z5564 u93 93) u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,Z6818,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R Z7058 u28 28),(R u65 Z62 65)⟩,⟨Z875,(R (R Z4846 u76 76) u100 100),Z875,Z875⟩,⟨Z1821,(R (R Z5313 u90 90) u93 93),Z1821,Z1821⟩,⟨Z2656,(R Z5757 u117 117),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),(R Z4076 u100 100),(R Z7413 u28 28),(R u7 Z306 7)⟩,⟨Z1115,(R Z4952 u93 93),Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R Z5383 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z6222,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,(R Z4372 u93 93),(R Z7710 u116 116),Z499⟩,⟨Z1358,(R Z5067 u84 84),Z1358,Z1358⟩,⟨Z2243,(R Z5497 u124 124),Z2243,Z2243⟩,⟨Z3355,Z6716,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R Z4744 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R Z5178 u84 84),Z1640,Z1640⟩,⟨(R Z2427 u63 63),(R Z5591 u100 100),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3591,Z6860,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,Z7107,(R u71 (R u65 Z125 65) 71)⟩,⟨Z922,(R (R Z4881 u76 76) u124 124),Z922,Z922⟩,⟨Z1879,(R (R Z5330 u90 90) u93 93),Z1879,Z1879⟩,⟨Z2673,Z5817,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z335 7),(R Z4163 u84 84),Z7497,(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z4971 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R (R Z5401 u90 90) u124 124),Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z6350,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,(R Z4411 u93 93),(R (R Z7752 u28 28) u116 116),Z548⟩,⟨Z1381,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1381,Z1381⟩,⟨Z2259,(R (R Z5522 u93 93) u100 100),Z2259,Z2259⟩,⟨Z3413,Z6744,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4768 u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5200 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5640,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3653,Z6887,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,Z6928,(R u1 Z16 1)⟩,⟨Z788,(R (R Z4796 u76 76) u90 90),Z788,Z788⟩,⟨Z1744,(R Z5230 u93 93),Z1744,Z1744⟩,⟨(R Z2556 u117 117),(R Z5677 u100 100),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3976 u76 76),(R Z7200 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,(R (R Z4919 u84 84) u124 124),Z983,Z983⟩,⟨Z1957,(R (R Z5352 u90 90) u100 100),Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z6002,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4276 u90 90),(R Z7588 u28 28),(R u65 Z415 65)⟩,⟨Z1203,(R Z4997 u100 100),Z1203,Z1203⟩,⟨Z2196,(R Z5428 u93 93),Z2196,Z2196⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6522,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z632,Z4554,Z7819,Z632⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5127 u84 84) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2321 u61 61),(R Z5544 u93 93),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3489,Z6795,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R (R Z6999 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R Z4823 u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R Z5275 u124 124),Z1779,Z1779⟩,⟨Z2618,(R (R Z5698 u100 100) u117 117),Z2618,Z2618⟩⟩,⟨⟨Z288,(R Z4026 u76 76),(R Z7288 u116 116),Z288⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4939 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6114,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z461,(R Z4315 u93 93),(R Z7641 u116 116),Z461⟩,⟨Z1235,Z5039,Z1235,Z1235⟩,⟨Z2230,(R Z5469 u117 117),Z2230,Z2230⟩,⟨Z3321,Z6626,Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4704 u124 124),Z680,Z680⟩,⟨Z1584,(R Z5151 u84 84),Z1584,Z1584⟩,⟨(R u126 Z2390 126),(R (R Z5570 u93 93) u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,Z6831,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7075,(R u65 Z66 65)⟩,⟨Z885,(R Z4860 u76 76),Z885,Z885⟩,⟨Z1828,(R Z5317 u90 90),Z1828,Z1828⟩,⟨(R Z2660 u116 116),(R Z5772 u124 124),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4112,(R Z7445 u28 28),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z4958,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5387 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),Z6266,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z517,(R Z4383 u93 93),(R Z7728 u116 116),Z517⟩,⟨(R Z1365 u28 28),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2247,(R (R Z5509 u93 93) u100 100),Z2247,Z2247⟩,⟨Z3373,Z6724,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R Z4748 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5183 u84 84) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u127 Z2433 127),(R Z5595 u100 100),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3611,Z6865,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z155,Z3861,(R Z7126 u116 116),Z155⟩,⟨Z940,(R (R Z4887 u76 76) u124 124),Z940,Z940⟩,⟨Z1897,(R (R Z5334 u90 90) u93 93),Z1897,Z1897⟩,⟨Z2677,(R Z5841 u124 124),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4176 u84 84) u117 117),(R Z7512 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R Z4975 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5406 u90 90) u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,Z6374,Z3018,Z3018⟩⟩,⟨⟨Z555,(R Z4424 u100 100),(R (R Z7766 u28 28) u116 116),Z555⟩,⟨Z1389,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1389,Z1389⟩,⟨Z2264,(R (R Z5526 u93 93) u100 100),Z2264,Z2264⟩,⟨Z3424,(R Z6754 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z4775 u76 76),Z758,Z758⟩,⟨(R u65 Z1703 65),(R (R Z5204 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,(R (R Z5659 u100 100) u117 117),Z2487,Z2487⟩,⟨Z3663,(R Z6891 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z6942,(R u65 Z20 65)⟩,⟨Z800,(R Z4804 u76 76),Z800,Z800⟩,⟨Z1757,(R Z5235 u100 100),Z1757,Z1757⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5682 u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3988 u76 76) u90 90),(R Z7217 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z995 u28 28),Z4924,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u104 Z1962 104),(R (R Z5356 u90 90) u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2818 126),(R Z6022 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4288 u90 90),(R Z7593 u28 28),(R u65 Z424 65)⟩,⟨Z1212,(R Z5010 u124 124),Z1212,Z1212⟩,⟨Z2210,(R Z5444 u100 100),Z2210,Z2210⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6542 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z650 u93 93),Z4594,(R Z7830 u116 116),(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5131 u84 84) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2336,(R (R Z5549 u93 93) u124 124),Z2336,Z2336⟩,⟨Z3503,(R Z6804 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,Z7018,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z4834 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5283 u124 124),Z1790,Z1790⟩,⟨Z2632,(R (R (R Z5703 u100 100) u117 117) u124 124),Z2632,Z2632⟩⟩,⟨⟨Z293,Z4056,Z7303,Z293⟩,⟨Z1082,(R Z4943 u90 90),Z1082,Z1082⟩,⟨(R u104 Z2076 104),(R Z5374 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6154,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4340,(R Z7671 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1277 121),(R (R Z5052 u117 117) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,Z5476,Z2235,Z2235⟩,⟨Z3327,Z6650,Z3327,Z3327⟩⟩,⟨⟨Z693,(R (R Z4735 u76 76) u90 90),Z693,Z693⟩,⟨(R u127 Z1589 127),(R Z5158 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2396,(R (R Z5575 u93 93) u124 124),Z2396,Z2396⟩,⟨Z3564,Z6838,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7083,(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4865 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1838,(R Z5321 u90 90),Z1838,Z1838⟩,⟨(R Z2664 u116 116),Z5797,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4127 u84 84) u90 90),(R (R Z7451 u28 28) u116 116),(R u71 Z321 71)⟩,⟨Z1129,(R Z4962 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2121 121),(R Z5392 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2951 121),(R Z6310 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,(R Z4392 u93 93),(R (R Z7739 u28 28) u116 116),Z535⟩,⟨Z1372,(R (R Z5078 u84 84) u90 90),Z1372,Z1372⟩,⟨Z2251,(R Z5513 u93 93),Z2251,Z2251⟩,⟨Z3380,Z6732,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4755 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R Z5190 u84 84) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z5610,Z2440,Z2440⟩,⟨Z3635,Z6870,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z162,Z3866,Z7145,Z162⟩,⟨(R Z964 u84 84),(R Z4904 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R (R Z5338 u90 90) u93 93) u124 124),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2681,(R (R Z5858 u117 117) u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z363 71),(R Z4199 u93 93),Z7521,(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z4980,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,(R (R Z5412 u90 90) u117 117),Z2171,Z2171⟩,⟨(R u57 Z3032 57),(R Z6394 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,(R Z4473 u100 100),(R Z7774 u116 116),Z564⟩,⟨Z1393,(R (R Z5108 u84 84) u93 93),Z1393,Z1393⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z5530 u93 93) u100 100) u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3430,(R Z6762 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z770,(R (R Z4784 u76 76) u90 90),Z770,Z770⟩,⟨Z1713,(R Z5210 u100 100),Z1713,Z1713⟩,⟨(R u104 Z2495 104),(R Z5664 u100 100),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3671,Z6895,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,Z6903,(R u1 Z6 1)⟩,⟨Z779,(R (R Z4789 u76 76) u90 90),Z779,Z779⟩,⟨Z1726,(R Z5222 u93 93),Z1726,Z1726⟩,⟨(R u57 Z2512 57),(R Z5669 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3898,(R Z7156 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z971,(R (R Z4909 u84 84) u100 100),Z971,Z971⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5344 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2686,Z5962,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4260 u90 90) u93 93),(R Z7550 u116 116),(R u71 Z368 71)⟩,⟨Z1182,Z4986,Z1182,Z1182⟩,⟨Z2183,(R Z5420 u93 93),Z2183,Z2183⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6446,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z609,(R Z4486 u100 100),Z7800,Z609⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5115 u84 84) u100 100),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5536 u93 93),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3446,(R Z6783 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,Z6964,(R u65 Z26 65)⟩,⟨Z808,(R (R Z4816 u76 76) u93 93),Z808,Z808⟩,⟨(R Z1762 u100 100),(R Z5245 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2605,(R (R Z5689 u100 100) u117 117),Z2605,Z2605⟩⟩,⟨⟨Z263,(R Z4006 u76 76),(R (R Z7255 u28 28) u116 116),Z263⟩,⟨Z1046,Z4929,Z1046,Z1046⟩,⟨Z1969,(R (R (R Z5361 u90 90) u100 100) u124 124),Z1969,Z1969⟩,⟨Z2848,(R Z6062 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z436,(R (R Z4297 u90 90) u117 117),Z7605,Z436⟩,⟨Z1228,(R Z5019 u124 124),Z1228,Z1228⟩,⟨Z2220,(R (R Z5450 u100 100) u117 117),Z2220,Z2220⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6570,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,Z4650,Z657,Z657⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2347 u125 125),(R Z5556 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z6811,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,Z7046,(R u1 Z42 1)⟩,⟨Z859,(R (R Z4842 u76 76) u100 100),Z859,Z859⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5301 u124 124),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2651,(R Z5741 u124 124),Z2651,Z2651⟩⟩,⟨⟨Z298,(R Z4068 u93 93),(R Z7375 u116 116),Z298⟩,⟨Z1106,(R (R Z4948 u90 90) u117 117),Z1106,Z1106⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5379 u90 90),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u104 Z2914 104),Z6202,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4359,(R Z7696 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5061 u84 84) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2240,(R Z5490 u117 117),Z2240,Z2240⟩,⟨Z3351,(R Z6710 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z704 u94 94),(R Z4741 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1614,(R (R Z5170 u84 84) u124 124),Z1614,Z1614⟩,⟨Z2423,(R (R Z5584 u93 93) u124 124),Z2423,Z2423⟩,⟨Z3574,(R (R Z6846 u28 28) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R Z7097 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4872 u76 76) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1873,(R (R Z5327 u90 90) u93 93),Z1873,Z1873⟩,⟨Z2670,(R Z5807 u117 117),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4144 u84 84) u100 100),(R Z7484 u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z4968 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2131,(R Z5398 u90 90),Z2131,Z2131⟩,⟨(R u121 Z2957 121),Z6338,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4404 u93 93),(R Z7748 u28 28),(R Z544 u76 76)⟩,⟨Z1377,(R (R Z5083 u84 84) u90 90),Z1377,Z1377⟩,⟨Z2256,(R Z5518 u93 93),Z2256,Z2256⟩,⟨Z3388,Z6740,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4763 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z5197 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z5632,Z2461,Z2461⟩,⟨Z3647,Z6884,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3715,(R Z6922 u28 28),(R u1 Z13 1)⟩,⟨Z783,(R (R Z4793 u76 76) u90 90),Z783,Z783⟩,⟨Z1735,(R Z5227 u93 93),Z1735,Z1735⟩,⟨(R u121 Z2542 121),(R Z5674 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3939,(R Z7192 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z977,(R Z4914 u84 84),Z977,Z977⟩,⟨(R u104 Z1953 104),(R (R Z5348 u90 90) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5990 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4272 u90 90),(R Z7578 u28 28),(R u1 Z389 1)⟩,⟨Z1198,(R Z4992 u100 100),Z1198,Z1198⟩,⟨Z2188,(R Z5425 u93 93),Z2188,Z2188⟩,⟨(R (R Z3092 u58 58) u64 64),Z6502,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z625,(R Z4504 u100 100),Z7814,Z625⟩,⟨(R u30 Z1455 30),(R Z5120 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5540 u93 93) u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,(R Z6791 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,Z6988,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R Z4820 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z5252 u100 100),Z1770,Z1770⟩,⟨Z2611,(R (R Z5694 u100 100) u117 117),Z2611,Z2611⟩⟩,⟨⟨Z270,(R Z4020 u76 76),Z7274,Z270⟩,⟨(R Z1072 u117 117),Z4934,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5366 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2858,Z6090,Z2858,Z2858⟩⟩,⟨⟨Z456,(R Z4304 u90 90),(R Z7616 u116 116),Z456⟩,⟨Z1232,Z5033,Z1232,Z1232⟩,⟨Z2225,Z5461,Z2225,Z2225⟩,⟨Z3317,Z6614,Z3317,Z3317⟩⟩,⟨⟨(R u30 Z666 30),(R Z4696 u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1574,(R (R Z5146 u84 84) u124 124),Z1574,Z1574⟩,⟨(R u126 Z2384 126),(R Z5566 u93 93),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R Z6819 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,Z7062,(R u65 Z63 65)⟩,⟨Z877,(R (R (R Z4847 u76 76) u100 100) u124 124),Z877,Z877⟩,⟨Z1822,(R Z5314 u90 90),Z1822,Z1822⟩,⟨Z2657,(R Z5759 u124 124),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z308 7),Z4082,Z7416,(R u7 Z308 7)⟩,⟨Z1118,(R Z4954 u100 100),Z1118,Z1118⟩,⟨(R u57 Z2093 57),(R Z5384 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2940 57),(R Z6226 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z503,(R (R Z4374 u93 93) u100 100),Z7714,Z503⟩,⟨Z1361,(R Z5070 u84 84),Z1361,Z1361⟩,⟨Z2244,(R Z5499 u117 117),Z2244,Z2244⟩,⟨Z3357,Z6717,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),(R Z4745 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,(R (R Z5179 u84 84) u117 117),Z1649,Z1649⟩,⟨Z2428,(R Z5592 u100 100),Z2428,Z2428⟩,⟨Z3608,(R Z6861 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7114,(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R Z4883 u76 76),Z926,Z926⟩,⟨Z1885,(R (R Z5331 u90 90) u93 93),Z1885,Z1885⟩,⟨Z2674,Z5818,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z336 7),(R Z4167 u84 84),(R Z7499 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z4972 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5403 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6354,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z550,(R Z4412 u93 93),(R Z7753 u28 28),Z550⟩,⟨Z1384,(R (R Z5090 u84 84) u100 100),Z1384,Z1384⟩,⟨Z2260,(R (R Z5523 u93 93) u100 100),Z2260,Z2260⟩,⟨Z3415,Z6745,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4770 u76 76) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5201 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2482 104),(R Z5647 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3656,Z6888,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,(R Z6936 u28 28),(R u1 Z17 1)⟩,⟨Z794,(R (R (R Z4797 u76 76) u90 90) u124 124),Z794,Z794⟩,⟨Z1746,(R (R Z5231 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2560,(R (R Z5678 u100 100) u124 124),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3978 u76 76) u84 84),Z7203,(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,(R Z4921 u90 90),Z986,Z986⟩,⟨Z1959,(R (R Z5353 u90 90) u100 100),Z1959,Z1959⟩,⟨(R u126 Z2813 126),Z6006,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4278 u90 90),(R Z7589 u28 28),(R u65 Z418 65)⟩,⟨Z1205,(R Z4999 u100 100),Z1205,Z1205⟩,⟨Z2198,(R (R Z5429 u93 93) u124 124),Z2198,Z2198⟩,⟨(R u126 Z3204 126),(R Z6526 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4562,(R Z7821 u116 116),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5128 u84 84) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2323,(R Z5546 u93 93),Z2323,Z2323⟩,⟨Z3498,(R Z6796 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R Z7000 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4824 u76 76) u93 93) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5278,Z1787,Z1787⟩,⟨Z2619,(R Z5699 u100 100),Z2619,Z2619⟩⟩,⟨⟨Z289,(R Z4030 u76 76),(R Z7297 u28 28),Z289⟩,⟨Z1076,(R (R Z4940 u90 90) u100 100),Z1076,Z1076⟩,⟨(R u104 Z2070 104),(R Z5370 u90 90),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2878,(R Z6130 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z462,(R Z4316 u93 93),(R (R Z7650 u28 28) u116 116),Z462⟩,⟨(R u57 Z1239 57),(R Z5040 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,Z5470,Z2232,Z2232⟩,⟨Z3322,Z6638,Z3322,Z3322⟩⟩,⟨⟨Z683,(R (R Z4716 u117 117) u124 124),Z683,Z683⟩,⟨Z1585,(R Z5152 u84 84),Z1585,Z1585⟩,⟨(R u126 Z2391 126),(R Z5572 u93 93),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,Z6832,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,Z7076,(R u65 Z67 65)⟩,⟨Z887,(R Z4861 u76 76),Z887,Z887⟩,⟨Z1832,(R Z5318 u90 90),Z1832,Z1832⟩,⟨(R Z2661 u116 116),(R Z5777 u124 124),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4122 u84 84),(R Z7446 u28 28),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),Z4959,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),(R (R Z5388 u90 90) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),(R Z6286 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,(R Z4384 u93 93),(R Z7732 u116 116),Z518⟩,⟨Z1368,(R (R Z5075 u84 84) u90 90),Z1368,Z1368⟩,⟨Z2248,(R Z5510 u93 93),Z2248,Z2248⟩,⟨Z3375,Z6727,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4749 u76 76) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5184 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2434,(R (R Z5596 u100 100) u124 124),Z2434,Z2434⟩,⟨Z3613,Z6866,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z157,Z3862,(R Z7131 u28 28),Z157⟩,⟨Z942,(R (R Z4892 u76 76) u124 124),Z942,Z942⟩,⟨Z1902,(R (R Z5335 u90 90) u93 93),Z1902,Z1902⟩,⟨Z2678,(R Z5845 u124 124),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z342 7),(R Z4180 u84 84),Z7514,(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z4976 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5408 u90 90) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6378,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,Z4448,(R Z7767 u28 28),Z557⟩,⟨Z1390,(R (R Z5105 u84 84) u93 93),Z1390,Z1390⟩,⟨Z2266,(R (R Z5527 u93 93) u100 100),Z2266,Z2266⟩,⟨Z3425,Z6756,Z3425,Z3425⟩⟩,⟨⟨Z761,(R Z4777 u76 76),Z761,Z761⟩,⟨(R u65 Z1704 65),(R Z5205 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2489 104),(R Z5660 u100 100),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3665,Z6892,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z6949 u28 28),(R u65 Z21 65)⟩,⟨Z804,(R (R Z4811 u76 76) u124 124),Z804,Z804⟩,⟨Z1758,Z5237,Z1758,Z1758⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5684 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3994 u76 76) u93 93),Z7220,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z4925 u100 100),Z1023,Z1023⟩,⟨(R u104 Z1963 104),(R (R Z5357 u90 90) u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2821 u117 117),Z6030,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4291 u90 90),(R Z7594 u28 28),(R u65 Z427 65)⟩,⟨Z1217,Z5013,Z1217,Z1217⟩,⟨Z2212,(R Z5445 u100 100),Z2212,Z2212⟩,⟨(R u127 Z3255 127),(R Z6546 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z651 u93 93),Z4602,(R Z7838 u116 116),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5132 u84 84) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2342 u125 125),(R Z5551 u93 93),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,Z6805,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R Z7020 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z4835 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5287,Z1791,Z1791⟩,⟨Z2634,(R (R Z5705 u100 100) u124 124),Z2634,Z2634⟩⟩,⟨⟨Z294,(R Z4058 u90 90),(R Z7322 u28 28),Z294⟩,⟨Z1088,(R Z4944 u90 90),Z1088,Z1088⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5375 u90 90),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6162 u116 116),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4347,(R Z7683 u116 116),(R Z488 u76 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5054 u124 124),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2236,(R Z5479 u124 124),Z2236,Z2236⟩,⟨Z3328,(R Z6666 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z699 u94 94),(R Z4736 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1597 127),(R Z5160 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2401,(R (R Z5577 u93 93) u117 117),Z2401,Z2401⟩,⟨Z3568,(R Z6840 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7084,(R u65 Z71 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4866 u76 76) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1839 u40 40),(R Z5322 u90 90),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2665,(R Z5798 u117 117),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4128 u84 84) u90 90),Z7461,(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z4963,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R (R Z5393 u90 90) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2952 121),Z6318,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z538,(R Z4396 u93 93),(R Z7741 u28 28),Z538⟩,⟨Z1373,(R (R Z5079 u84 84) u90 90),Z1373,Z1373⟩,⟨Z2252,(R Z5514 u93 93),Z2252,Z2252⟩,⟨Z3382,Z6733,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5193 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2443 127),Z5614,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3641,Z6878,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z163,Z3868,Z7148,Z163⟩,⟨(R Z966 u84 84),(R (R Z4905 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5340 u90 90) u100 100),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2682,(R Z5860 u124 124),Z2682,Z2682⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4200 u93 93),(R Z7523 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1171 71),Z4981,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,(R (R (R Z5413 u90 90) u117 117) u124 124),Z2173,Z2173⟩,⟨(R u57 Z3033 57),Z6398,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4475 u100 100),Z7778,(R Z570 u28 28)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5110 u84 84) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5532 u93 93),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3437,Z6764,Z3437,Z3437⟩⟩,⟨⟨Z771,(R (R (R Z4785 u76 76) u90 90) u93 93),Z771,Z771⟩,⟨Z1714,Z5213,Z1714,Z1714⟩,⟨(R u104 Z2498 104),(R Z5665 u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3672,Z6897,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,Z6905,(R u1 Z7 1)⟩,⟨Z780,(R (R Z4790 u76 76) u90 90),Z780,Z780⟩,⟨Z1729,(R (R Z5223 u93 93) u100 100),Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R (R Z5670 u100 100) u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3899,Z7159,(R (R Z189 u76 76) u100 100)⟩,⟨Z973,(R Z4910 u84 84),Z973,Z973⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5345 u90 90),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2735,Z5970,Z2735,Z2735⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4263 u90 90),(R Z7562 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1193,(R Z4987 u117 117),Z1193,Z1193⟩,⟨Z2185,(R Z5421 u93 93),Z2185,Z2185⟩,⟨(R u121 Z3058 121),(R Z6454 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,(R Z4488 u100 100),(R Z7801 u116 116),Z620⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5116 u84 84),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2295,(R Z5537 u93 93),Z2295,Z2295⟩,⟨Z3447,Z6785,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R Z6969 u116 116),(R u65 Z27 65)⟩,⟨(R Z809 u76 76),(R (R Z4817 u76 76) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,(R Z5248 u100 100),Z1763,Z1763⟩,⟨(R Z2607 u116 116),(R Z5690 u100 100),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z267,(R Z4010 u76 76),(R Z7256 u28 28),Z267⟩,⟨Z1047,Z4930,Z1047,Z1047⟩,⟨Z1975,(R Z5363 u90 90),Z1975,Z1975⟩,⟨(R Z2849 u63 63),Z6070,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z440,(R (R Z4298 u90 90) u117 117),Z7609,Z440⟩,⟨(R Z1229 u84 84),Z5022,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2222,(R Z5451 u100 100),Z2222,Z2222⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6594 u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u30 Z658 30),Z4654,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1553,(R Z5138 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R (R Z5557 u93 93) u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,Z6814,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,Z7049,(R u1 Z44 1)⟩,⟨Z864,(R (R Z4843 u76 76) u100 100),Z864,Z864⟩,⟨(R Z1817 u103 103),(R (R Z5308 u117 117) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2652,Z5753,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z4071,(R Z7393 u116 116),(R u7 Z304 7)⟩,⟨Z1108,(R Z4949 u90 90),Z1108,Z1108⟩,⟨Z2083,(R (R Z5380 u90 90) u124 124),Z2083,Z2083⟩,⟨(R u104 Z2920 104),Z6206,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z493,Z4360,Z7705,Z493⟩,⟨Z1341,(R Z5064 u84 84),Z1341,Z1341⟩,⟨Z2241,(R Z5492 u124 124),Z2241,Z2241⟩,⟨Z3352,Z6713,Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z4742 u76 76),Z705,Z705⟩,⟨Z1637,(R Z5173 u84 84),Z1637,Z1637⟩,⟨(R Z2424 u63 63),(R Z5588 u100 100),(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3575,Z6856,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3839,Z7103,(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,(R Z4873 u76 76),Z919,Z919⟩,⟨Z1874,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1874,Z1874⟩,⟨Z2671,Z5808,Z2671,Z2671⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4154 u84 84),Z7490,(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1143 7),(R Z4969 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R (R Z5399 u90 90) u117 117),Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z6342 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z545,(R (R Z4407 u93 93) u117 117),(R Z7750 u28 28),Z545⟩,⟨Z1378,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1378,Z1378⟩,⟨Z2257,(R (R Z5519 u93 93) u124 124),Z2257,Z2257⟩,⟨Z3390,Z6741,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4765 u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5198 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5635,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3649,Z6885,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,Z6925,(R u1 Z14 1)⟩,⟨Z784,(R (R Z4794 u76 76) u90 90),Z784,Z784⟩,⟨Z1736,(R Z5228 u93 93),Z1736,Z1736⟩,⟨(R u121 Z2547 121),(R Z5675 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z3973 u76 76),Z7195,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z980,(R Z4916 u84 84),Z980,Z980⟩,⟨(R u104 Z1954 104),(R Z5349 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5994,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4274 u90 90),Z7584,(R u1 Z392 1)⟩,⟨Z1200,(R Z4993 u100 100),Z1200,Z1200⟩,⟨Z2189,(R Z5426 u93 93),Z2189,Z2189⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6506,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4508 u100 100) u124 124),(R Z7815 u116 116),Z626⟩,⟨Z1461,(R Z5121 u84 84),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5542 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,Z6793,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R Z6990 u116 116),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R Z4821 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R Z5255 u100 100),Z1771,Z1771⟩,⟨(R Z2612 u116 116),(R Z5695 u100 100),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z285,(R Z4022 u76 76),Z7275,Z285⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4937 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5367 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2860 127),(R Z6094 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z459,(R (R Z4307 u90 90) u124 124),(R Z7628 u116 116),Z459⟩,⟨(R Z1233 u84 84),(R Z5034 u124 124),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2226,Z5464,Z2226,Z2226⟩,⟨Z3318,Z6618,Z3318,Z3318⟩⟩,⟨⟨(R u30 Z669 30),Z4700,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1578 u63 63),(R Z5148 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2386 126),(R Z5567 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,Z6822,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,Z7064,(R u65 Z64 65)⟩,⟨Z879,(R (R Z4857 u76 76) u124 124),Z879,Z879⟩,⟨Z1826,(R (R Z5315 u90 90) u100 100),Z1826,Z1826⟩,⟨Z2658,(R Z5766 u124 124),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z4084,Z7427,(R u7 Z315 7)⟩,⟨Z1121,Z4955,Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z5385 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),(R Z6254 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,(R (R Z4376 u93 93) u100 100),(R Z7716 u116 116),Z514⟩,⟨(R Z1363 u28 28),(R (R Z5071 u84 84) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R Z5503 u117 117),Z2245,Z2245⟩,⟨Z3359,Z6719,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R Z4746 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u94 94),(R Z5180 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u127 Z2430 127),(R Z5593 u100 100),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3609,Z6862,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R Z7116 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,(R (R Z4885 u76 76) u117 117),Z928,Z928⟩,⟨Z1893,(R (R Z5332 u90 90) u93 93),Z1893,Z1893⟩,⟨Z2675,(R Z5830 u124 124),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z337 7),(R Z4170 u84 84),Z7508,(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z4973 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5404 u90 90) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6362 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z551,(R (R Z4415 u93 93) u124 124),(R (R Z7757 u28 28) u116 116),Z551⟩,⟨Z1386,(R Z5099 u84 84),Z1386,Z1386⟩,⟨Z2261,(R (R Z5524 u93 93) u100 100),Z2261,Z2261⟩,⟨Z3420,(R Z6746 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4772 u76 76) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5202 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z5655 u100 100),Z2484,Z2484⟩,⟨Z3658,Z6889,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z6939,(R u1 Z18 1)⟩,⟨Z798,(R Z4800 u76 76),Z798,Z798⟩,⟨Z1755,(R Z5232 u93 93),Z1755,Z1755⟩,⟨Z2576,(R Z5680 u100 100),Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3982 u76 76),Z7204,(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,Z4922,Z989,Z989⟩,⟨Z1960,(R (R Z5354 u90 90) u100 100),Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z6014,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4283 u90 90),(R Z7590 u28 28),(R u65 Z421 65)⟩,⟨Z1207,(R (R Z5000 u100 100) u124 124),Z1207,Z1207⟩,⟨Z2207,(R Z5431 u100 100),Z2207,Z2207⟩,⟨(R u126 Z3205 126),(R Z6534 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z647,Z4570,Z7827,Z647⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5129 u84 84) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2332,(R (R Z5547 u93 93) u117 117),Z2332,Z2332⟩,⟨Z3500,Z6799,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z7009,Z35⟩,⟨(R u65 Z845 65),(R Z4829 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5280,Z1788,Z1788⟩,⟨Z2620,(R (R Z5700 u100 100) u124 124),Z2620,Z2620⟩⟩,⟨⟨Z290,(R Z4038 u76 76),Z7300,Z290⟩,⟨Z1077,(R Z4941 u90 90),Z1077,Z1077⟩,⟨(R u104 Z2071 104),(R (R Z5371 u90 90) u124 124),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2885,Z6138,Z2885,Z2885⟩⟩,⟨⟨Z473,Z4328,(R Z7651 u28 28),Z473⟩,⟨(R u57 Z1248 57),Z5048,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R Z5471 u124 124),Z2233,Z2233⟩,⟨Z3323,Z6642,Z3323,Z3323⟩⟩,⟨⟨Z689,(R (R Z4733 u76 76) u84 84),Z689,Z689⟩,⟨(R u127 Z1586 127),(R Z5154 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2393 126),(R (R Z5573 u93 93) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3548,Z6835,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,Z7078,(R u65 Z68 65)⟩,⟨Z897,(R Z4862 u76 76),Z897,Z897⟩,⟨Z1833,(R Z5319 u90 90),Z1833,Z1833⟩,⟨(R Z2662 u116 116),(R Z5794 u124 124),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4124 u84 84),(R Z7447 u28 28),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z4960,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5390 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6294,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z519,(R Z4388 u93 93),(R Z7735 u28 28),Z519⟩,⟨Z1369,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1369,Z1369⟩,⟨Z2249,(R Z5511 u93 93),Z2249,Z2249⟩,⟨Z3376,(R Z6729 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5185 u84 84) u124 124),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 Z2437 127),Z5605,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3620,(R Z6867 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R Z7133 u28 28),Z158⟩,⟨Z943,(R (R Z4894 u76 76) u117 117),Z943,Z943⟩,⟨(R Z1919 u103 103),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2679,Z5854,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z361 71),(R Z4191 u90 90),Z7518,(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z4977 u93 93) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2166,(R Z5409 u90 90),Z2166,Z2166⟩,⟨(R u57 Z3021 57),Z6386,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z559,Z4458,(R (R Z7768 u28 28) u116 116),Z559⟩,⟨Z1391,(R (R Z5106 u84 84) u93 93),Z1391,Z1391⟩,⟨Z2267,(R (R (R Z5528 u93 93) u100 100) u117 117),Z2267,Z2267⟩,⟨Z3427,Z6757,Z3427,Z3427⟩⟩,⟨⟨Z762,(R (R Z4780 u76 76) u117 117),Z762,Z762⟩,⟨Z1706,(R (R Z5206 u90 90) u124 124),Z1706,Z1706⟩,⟨(R u104 Z2491 104),(R (R Z5661 u100 100) u124 124),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3668,Z6893,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z6955,(R u65 Z22 65)⟩,⟨(R Z805 u76 76),(R (R Z4813 u76 76) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1759 u100 100),Z5241,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5685 u100 100) u124 124),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3996 u76 76) u93 93),Z7227,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z4926,Z1025,Z1025⟩,⟨(R u104 Z1965 104),(R (R Z5358 u90 90) u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2825,Z6034,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z4292 u90 90),(R (R Z7595 u28 28) u116 116),(R u65 Z428 65)⟩,⟨Z1222,Z5015,Z1222,Z1222⟩,⟨Z2213,(R Z5447 u100 100),Z2213,Z2213⟩,⟨(R u127 Z3256 127),(R Z6554 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z652,Z4610,(R Z7851 u116 116),Z652⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5133 u84 84) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2344 u125 125),(R Z5552 u93 93),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3506,Z6807,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R Z7032 u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R (R Z4836 u76 76) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z5293,Z1805,Z1805⟩,⟨Z2635,(R Z5715 u124 124),Z2635,Z2635⟩⟩,⟨⟨Z295,(R Z4059 u90 90),(R Z7358 u28 28),Z295⟩,⟨(R u30 Z1090 30),(R Z4945 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5376 u90 90),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6174,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4348,(R Z7691 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1293 30),(R (R Z5057 u84 84) u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2237,Z5481,Z2237,Z2237⟩,⟨Z3335,Z6690,Z3335,Z3335⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4737 u76 76) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u127 Z1598 127),(R (R Z5163 u84 84) u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2402,(R Z5578 u93 93),Z2402,Z2402⟩,⟨Z3569,(R Z6841 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7091,Z88⟩,⟨(R Z913 u84 84),(R Z4869 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1843 u40 40),(R (R Z5323 u90 90) u117 117),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2667,Z5799,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z325 71),(R Z4131 u84 84),(R Z7466 u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z4964 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z5394 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2953 121),Z6322,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4399 u93 93),(R Z7742 u28 28),(R Z540 u76 76)⟩,⟨Z1374,(R (R Z5080 u84 84) u90 90),Z1374,Z1374⟩,⟨Z2253,(R Z5515 u93 93),Z2253,Z2253⟩,⟨Z3384,Z6735,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4758 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R (R Z5194 u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2446 127),(R Z5615 u124 124),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3642,(R Z6879 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z3875,(R Z7150 u116 116),Z164⟩,⟨(R Z967 u84 84),(R Z4906 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R Z5341 u90 90),Z1924,Z1924⟩,⟨Z2683,(R Z5866 u124 124),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z365 71),(R Z4248 u124 124),(R Z7524 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z4982,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,(R (R Z5415 u90 90) u124 124),Z2175,Z2175⟩,⟨(R u57 Z3034 57),(R Z6410 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4476 u100 100),(R Z7780 u116 116),(R Z571 u28 28)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5533 u93 93),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3441,(R Z6769 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z773,(R (R Z4786 u76 76) u90 90),Z773,Z773⟩,⟨Z1718,Z5215,Z1718,Z1718⟩,⟨(R Z2503 u128 128),(R Z5666 u100 100),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3675,Z6898,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39538 ok39538)
