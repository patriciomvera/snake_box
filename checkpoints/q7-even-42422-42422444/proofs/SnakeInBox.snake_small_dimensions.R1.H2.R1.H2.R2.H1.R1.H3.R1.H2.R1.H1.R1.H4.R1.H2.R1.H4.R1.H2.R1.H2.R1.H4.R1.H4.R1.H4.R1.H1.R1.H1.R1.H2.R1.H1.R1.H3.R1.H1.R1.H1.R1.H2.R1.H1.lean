import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35608 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 84672461881366) (lf 90117)) (node (lf 12819095703) (lf 819740897712603164) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 112163071557696) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564909216) (lf 138003608223780) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1155211) (lf 3211615) (lf 108861986488346) (lf 1155211)) (node (lf 57727112224777) (lf 8412724189696705167388) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829174317131) (lf 1080980472492589132) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642341) (lf 1130525565817438282) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 105562444922920) (lf 14496235556) (lf 1812127763)) (node (lf 106114751766673) (lf 1053967664244621352) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237829) (lf 8634103167064992415834) (lf 121510599237829) (lf 121510599237829)) (node (lf 131407411994831) (lf 7305703361494888349704) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 972865490509791368) (lf 963880280480464968) (lf 8560181059691454447664) (lf 972865490509791368)) (node (lf 4362575917) (lf 131952938975276) (lf 4362575917) (lf 4362575917)) (node (lf 121510733439179) (lf 1130485979774369812) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315055288) (lf 828753600296828940) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1204359) (lf 3260715) (lf 909828289865531414) (lf 1204359)) (node (lf 123705863938193) (lf 8486276978811053899804) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 8412724209487914467392) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 138001058709546) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479093893) (lf 3244399) (lf 909828290536620064) (lf 112710479093893)) (node (lf 26941055131685) (lf 864785690750451752) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 9150611993433217990732) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905372803301) (lf 5682263782215928414216) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295408787) (lf 136347495235595) (lf 12349390886) (lf 14295408787)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 9150621013826612281444) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303419363505) (lf 107761266884616) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120407194820755) (lf 13691347020) (lf 14497022040) (lf 120407194820755)) (node (lf 1581121) (lf 954875283403014198) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 1130496975025029142) (lf 15101305051) (lf 15101305051)) (node (lf 17248952545) (lf 1044936278015803404) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 828750302701420570) (lf 2483134469)) (node (lf 15235113123) (lf 8412580074508629049372) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 8265060189303468556360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 16845766704) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187979) (lf 3473785) (lf 101166210138148) (lf 1187979)) (node (lf 3288719399) (lf 1116998268757737512) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 1117012568583372890) (lf 112713499443340) (lf 112713499443340)) (node (lf 13355929156955920744490) (lf 6125039683181291503624) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10256632915856606773254) (lf 11543085067) (lf 122056931524646) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 109962706092076) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1130480481410842632) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663780156267462668) (lf 1035945568885194763) (lf 8191264200311683235902) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 8412679167994082541622) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12913153249393756454942) (lf 1130496975293464602) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178761) (lf 7010456383720266088468) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3211591) (lf 7453250302382673575962) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 963886878959517724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595147973) (lf 8486529204579442917448) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394310) (lf 16845881406) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1140957193) (lf 131950455947275) (lf 972874282441244708) (lf 1140957193)) (node (lf 12819226791) (lf 125358553464872) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1080992567657365610) (lf 16040845519) (lf 16040845519)) (node (lf 7315693613) (lf 828753600028393480) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416458903) (lf 12214919222) (lf 7453376411968333201450) (lf 12416458903)) (node (lf 136902151184567) (lf 117659287601196) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368585) (lf 1130484879725854732) (lf 14564368585) (lf 14564368585)) (node (lf 16577781975) (lf 7969687071156861091852) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846487) (lf 1080989264223535204) (lf 8191264204709729747014) (lf 2214846487)) (node (lf 15235375299) (lf 126456051843126) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457348696) (lf 1130512368859136032) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178773) (lf 96766955749396) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 891795194289356822) (lf 548871)) (node (lf 1318945) (lf 1008892084880736284) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1035944475413495872) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 1130500274633703462) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3490145) (lf 747685501624156192) (lf 1155085)) (node (lf 7181017131) (lf 8486529180390187106332) (lf 7181017131) (lf 7181017131)) (node (lf 58829979639883) (lf 8265105227498765598796) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738601) (lf 16846143582) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161191059) (lf 112159514787880) (lf 7305676356389798494246) (lf 14161191059)) (node (lf 864788446912544912) (lf 1080990361923141672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573217428) (lf 126458467762266) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8855513644349823500462) (lf 855785093397463048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 972878685320413320) (lf 1035937874518523976) (lf 909831590682116158) (lf 972878685320413320)) (node (lf 4362592311) (lf 954868686333149238) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956933029675210) (lf 1130496974890811412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 828755799320117260) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335435) (lf 3522861) (lf 7969849206241004863510) (lf 1335435)) (node (lf 15101075617) (lf 7084369465202851627036) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 8634103152771341254720) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304034852) (lf 909820591069544490) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7526974222789667537028) (lf 3441009) (lf 104464342564896) (lf 7526974222789667537028)) (node (lf 59926403964941) (lf 1053936877918584872) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058123378647646346) (lf 8855491109851092566092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621465828) (lf 81372987424776) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537312389) (lf 819749699509993516) (lf 1071957877524906022) (lf 10537312389)) (node (lf 1458324) (lf 7527136367765052981292) (lf 1458324) (lf 1458324)) (node (lf 122609976631495) (lf 131956697071716) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507124957360) (lf 7969885227341442498568) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 981870491076804746) (lf 123159530528864) (lf 1044953873154637912) (lf 981870491076804746)) (node (lf 35738221944865) (lf 8412634131997808754742) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101305045) (lf 1130511268676403222) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 8560172032700990390284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3244351) (lf 87971265249306) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 105563585773596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 963886881912307784) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643271) (lf 1130534360165761072) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695889) (lf 3219847) (lf 11140382756) (lf 1695889)) (node (lf 4228243499) (lf 1035937872303685672) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 1053965472334954592) (lf 1695823) (lf 1695823)) (node (lf 1126030764498763978) (lf 7453205256490795139080) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 84023517546408279781031942) (lf 918834388870463542) (lf 7010555475006696325162) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 8412634126500250615852) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764553) (lf 1130491476527284232) (lf 119311441764553) (lf 119311441764553)) (node (lf 991349) (lf 7453151215494289850380) (lf 991349) (lf 991349))) (node (node (lf 86322065875085) (lf 14362435670) (lf 130854635290686) (lf 86322065875085)) (node (lf 4765294659) (lf 8486484158687564480566) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 1130511268944838682) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293449) (lf 8781343814799604269076) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 909828290133966874) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 1053958871507091484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 9150620998433449492552) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 13154295876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473609) (lf 116558702632988) (lf 1507364) (lf 3288473609)) (node (lf 35737416605737) (lf 136353669906472) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 16107864176) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929871) (lf 7969741112153366380552) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14564139159) (lf 116561118584896) (lf 855785096081817648) (lf 14564139159)) (node (lf 2039993) (lf 8634085127377715462188) (lf 2039993) (lf 2039993)) (node (lf 16711950553) (lf 1130491476795719692) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 130855172161606) (lf 4228112411)) (node (lf 11953832472922519257092) (lf 954873085050814528) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585320401323098144) (lf 1130522264463933472) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162391) (lf 7453340371076686266388) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 7010510428015306260502) (lf 548883)) (node (lf 10625756967207516225552) (lf 6715389547731715719196) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 14228652096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 1130512369261789222) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 6494001599448057430048) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 8634112140179386712092) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385855918090) (lf 119860458373196) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129453998121) (lf 1130534363252768862) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013756563) (lf 119856096297000) (lf 7010555472807673069606) (lf 12013756563)) (node (lf 1080969475564880016) (lf 1117021358502264872) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761367) (lf 8634103170363527299168) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 1044936277747367944) (lf 1974385) (lf 1974385))) (node (node (lf 50029725442067) (lf 1117002667811340360) (lf 13154844740) (lf 50029725442067)) (node (lf 4228309023) (lf 7527172402059630149686) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 1130514567077117972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711431637323710524) (lf 7969759128750899150860) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1597603) (lf 3260721) (lf 111060741341206) (lf 1597603)) (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 118211393167559) (lf 126456722931776) (lf 118211393167559) (lf 118211393167559)) (node (lf 127558718603460) (lf 1130525563669954602) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 253969) (lf 3359091) (lf 108862389141536) (lf 253969)) (node (lf 90673421238059478307602444) (lf 864791188308672552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285601153092) (lf 1008923978503028822) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1117024664621449416) (lf 5903651732698609958920) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 14295408773) (lf 116559776407596) (lf 107763280150566) (lf 14295408773)) (node (lf 30239992635415) (lf 8486367059599694495788) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 136354877866086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13651122103079349665842) (lf 111059801817096) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143888236557) (lf 131955623551088) (lf 7305793463174249873470) (lf 18143888236557)) (node (lf 106115691389105) (lf 1008922876978135094) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 1130522263792844822) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 7969903243938975268876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 828753601236353050) (lf 13221666949)) (node (lf 30239724216359) (lf 9150485866255372320796) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 14228717640) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 138002266783818) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302663) (lf 3441021) (lf 101166478606372) (lf 1302663)) (node (lf 7449600047) (lf 116561923375144) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1035953272848695396) (lf 6375989319) (lf 6375989319)) (node (lf 7584194667) (lf 101164196855816) (lf 7584194667) (lf 7584194667))) (node (node (lf 14429905047) (lf 981884783653765174) (lf 909828291207708714) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 112161729380396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 1130500272620437512) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 693631310845132812) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572181645) (lf 1053962168901124186) (lf 8781650082664010203198) (lf 121506572181645)) (node (lf 13356277955) (lf 8412724203990356328502) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 1130525562596212762) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260685) (lf 7010483405318030360596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205152083120300038) (lf 3260747) (lf 1071957876719599642) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 8412679153700431380508) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 9150666034429723279432) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500755045) (lf 1130534361507938372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 1008892087498440732) (lf 972881979022753828) (lf 11879456909)) (node (lf 62126769446953) (lf 1053962166686400552) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 8412724221582542372950) (lf 14698602707) (lf 14698602707)) (node (lf 110620845065368920025317422) (lf 828755799051681800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416360585) (lf 1053947873035026439) (lf 7453340386469849055280) (lf 12416360585)) (node (lf 4228276251) (lf 8634103141776224976940) (lf 4228276251) (lf 4228276251)) (node (lf 51133398212635) (lf 1130496974353940492) (lf 51133398212635) (lf 51133398212635)) (node (lf 1693419988130267224) (lf 7453205258689818394636) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6375858207) (lf 1080992562758418538) (lf 127556905664586) (lf 6375858207)) (node (lf 117111747289283) (lf 8486403099391829803072) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 138000118136868) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 108861583835156) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 7453250300183650320406) (lf 1204357)) (node (lf 15100813471) (lf 954857689471877148) (lf 15100813471) (lf 15100813471)) (node (lf 47833655337027) (lf 8265123235300205346880) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504007331) (lf 1130525563401519142) (lf 15504007331) (lf 15504007331))) (node (node (lf 86321394720901) (lf 3539303) (lf 7305703374689027883040) (lf 86321394720901)) (node (lf 1053937981860438154) (lf 128653330300956) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410282221763) (lf 9150593979034708475980) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608659657) (lf 5903588682303826657288) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1243008891726479364) (lf 128651921014824) (lf 8560081975002093977638) (lf 1243008891726479364)) (node (lf 1499315) (lf 16643981352) (lf 1499315) (lf 1499315)) (node (lf 52232641470487) (lf 9150666047623862812768) (lf 52232641470487) (lf 52232641470487)) (node (lf 13577312605488510992432) (lf 7453340364479616499720) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 85232590831888008332066826) (lf 1026932874555457612) (lf 1044943977549987910) (lf 85232590831888008332066826)) (node (lf 105565935550622) (lf 8265042165009354391606) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869853) (lf 1130488178931875862) (lf 6241869853) (lf 6241869853)) (node (lf 17181917404) (lf 8560081960708442816524) (lf 17181917404) (lf 17181917404)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 8560262110191096102934) (lf 1409359877)) (node (lf 11476983971) (lf 7527136358968959959068) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 136352327729216) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616135) (lf 1130507971886301232) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385055) (lf 3375481) (lf 127554087092256) (lf 385055)) (node (lf 11611226252) (lf 12214255656) (lf 11611226252) (lf 11611226252)) (node (lf 112713566560397) (lf 1117010369560117334) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076801099) (lf 7453178234893030866952) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14295474325) (lf 1053936880133685292) (lf 8191246172719034187814) (lf 14295474325)) (node (lf 65424633159703) (lf 105564659515436) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 137999850315814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 127552476479496) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025421) (lf 1736843) (lf 7969885257028256448574) (lf 33537051025421)) (node (lf 141300197695665) (lf 1080980471016194102) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690034775) (lf 1130491477735243802) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 693635708891643924) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 3522881) (lf 8560036932408750424090) (lf 188423)) (node (lf 56628540203047) (lf 8412634117704157593628) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 9150566955237920948296) (lf 57729259970569) (lf 57729259970569)) (node (lf 127008828350631) (lf 138004682702958) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 3383707) (lf 1071950177184858148) (lf 1695903)) (node (lf 16040468655) (lf 13690830888) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1053968770869837926) (lf 14966972619) (lf 14966972619)) (node (lf 7584194661) (lf 972852292208590856) (lf 7584194661) (lf 7584194661))) (node (node (lf 10134659209) (lf 1080963975456096310) (lf 1044936280029069354) (lf 10134659209)) (node (lf 12953526455) (lf 1053958872580833324) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 1130514566271811592) (lf 16711885015) (lf 16711885015)) (node (lf 7986667575) (lf 7010456379322219577356) (lf 7986667575) (lf 7986667575))) (node (node (lf 990878240020267148) (lf 1053965467436007520) (lf 122058944790596) (lf 990878240020267148)) (node (lf 13624729795) (lf 8855464076158700388406) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926440472734) (lf 1130496975696117792) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244303) (lf 909808493555646484) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106507) (lf 3490125) (lf 8560145018799807512602) (lf 106507)) (node (lf 57727649128487) (lf 8486484144393913319452) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 1008922878454530124) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129454243881) (lf 1130531063107223622) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 792721505079361672) (lf 1116978478823964700) (lf 13288128548) (lf 792721505079361672)) (node (lf 91882494649641645491159056) (lf 1080987063388209192) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569875) (lf 131955757547606) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090831) (lf 8191120055436793167880) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14563942537) (lf 12885426187) (lf 107763951239216) (lf 14563942537)) (node (lf 1414163271698956314) (lf 126455380754476) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 12765570287955625000986) (lf 1130514566540247052) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 141303956185273) (lf 9395535884) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966595743) (lf 16107233392) (lf 130856380121176) (lf 14966595743)) (node (lf 125907840344261) (lf 7896125303430559924288) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942040) (lf 138001863180324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244315) (lf 127553281785876) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 828750302432985110) (lf 155653)) (node (lf 14966579351) (lf 864776894657396764) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 963886881375436864) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214430691488) (lf 138004279394340) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1269899) (lf 3277151) (lf 111061009776666) (lf 1269899)) (node (lf 57727649128457) (lf 8634085118581622439964) (lf 57727649128457) (lf 57727649128457)) (node (lf 50032947060803) (lf 1117009269511618636) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454227529) (lf 1130531063375659082) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10134659219) (lf 109960223064104) (lf 15570108452) (lf 10134659219)) (node (lf 132504104607917) (lf 1080989262411497512) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 125358956118106) (lf 119311307415701) (lf 119311307415701)) (node (lf 131407411994799) (lf 96766150443016) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 972878685320429716) (lf 981894679258415176) (lf 111062486171696) (lf 972878685320429716)) (node (lf 4362575901) (lf 136350985551916) (lf 4362575901) (lf 4362575901)) (node (lf 122610245066955) (lf 1130488178797658132) (lf 122610245066955) (lf 122610245066955)) (node (lf 1121531562716496056) (lf 7010510422517748121612) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1335431) (lf 3309867) (lf 12349259798) (lf 1335431)) (node (lf 123708011454621) (lf 8633850931400998748188) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 8486511185782886891584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 1130507971483648042) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112711552835717) (lf 3285391) (lf 12349341728) (lf 112711552835717)) (node (lf 26941055131661) (lf 918828887084204072) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 125358016593996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789388489) (lf 5903624711100845686792) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10537312403) (lf 136348770959400) (lf 972878685722574886) (lf 10537312403)) (node (lf 12416606357) (lf 9150404810258172526636) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748167) (lf 126459138850916) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419314353) (lf 8560172030501967134728) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 711654513434574986) (lf 117661972357206) (lf 14899675230) (lf 711654513434574986)) (node (lf 35738356260913) (lf 7896125297933001785398) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832853205) (lf 1130500273559961622) (lf 14832853205) (lf 14832853205)) (node (lf 17248952513) (lf 8560145011103226118156) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 7010483408616565243930) (lf 2483200005)) (node (lf 1017911383730471075) (lf 8486367050803601473564) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8486466157489772093574) (lf 8633995070778330677320) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 1130522265537675312) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187975) (lf 3506553) (lf 855775192826560548) (lf 1187975)) (node (lf 4228259887) (lf 12885426216) (lf 4228259887) (lf 4228259887)) (node (lf 120960038027404) (lf 14631469146) (lf 120960038027404) (lf 120960038027404)) (node (lf 131407411962027) (lf 6493974564656153624584) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10256777031044682629126) (lf 11543863340) (lf 127554489745446) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 954875282731925548) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 1130484879457419272) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859763) (lf 828743704692031500) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663781805736230924) (lf 1053959969877868630) (lf 118760007204926) (lf 85837127663781805736230924)) (node (lf 1153027620231053472) (lf 8486466144289054965814) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12913148743045081579550) (lf 1130500273828397082) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211529) (lf 7305604288900155785236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3227975) (lf 7969759136447480545306) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 981901277469032476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 8855464086054305038408) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394278) (lf 1130525565012131902) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 774704907143184412) (lf 1044931877552914468) (lf 2214731789)) (node (lf 16040452263) (lf 126458065109032) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998051014) (lf 1117021364676395114) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7315497005) (lf 7010510420318724866056) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563942551) (lf 12214951990) (lf 8781541985277836836906) (lf 14563942551)) (node (lf 16711622839) (lf 8634058105779951190060) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1130485979237498892) (lf 16711885013) (lf 16711885013)) (node (lf 16577781943) (lf 8781343810401557757964) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228128799) (lf 1117018061242564708) (lf 118760544075846) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 128655075131446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517664) (lf 909815093511405600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195157) (lf 855785094202769428) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 909809593067274262) (lf 155659)) (node (lf 53330676293661) (lf 1080949679992406044) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 1053958873923010624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 138001058676774) (lf 7181492323) (lf 7181492323))) (node (node (lf 24740957921293) (lf 3514795) (lf 792721498568949792) (lf 24740957921293)) (node (lf 7181033515) (lf 8634103132980131954716) (lf 7181033515) (lf 7181033515)) (node (lf 58829979607107) (lf 8412679180088710447180) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731139051561) (lf 16846225512) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403111059) (lf 14228185128) (lf 7453250308979743342630) (lf 10403111059)) (node (lf 1080969475564880044) (lf 1117019159478976552) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 972894631594852500) (lf 128657491050586) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1080995317913600174) (lf 909828288926007304) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1269787) (lf 1035937874786959432) (lf 12752191550) (lf 1269787)) (node (lf 4362592303) (lf 8486367065097252634678) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029675162) (lf 1130500273425743892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 893021) (lf 7010528436916257636364) (lf 893021) (lf 893021)))) (node (node (node (lf 1597579) (lf 3178801) (lf 8191210135125922136086) (lf 1597579)) (node (lf 8265006124671624773776) (lf 7527091322972686172188) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768159698950) (lf 8855464081656258527296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474425541) (lf 1130514568553513002) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7527046280383705464964) (lf 3457393) (lf 7969849211738563002400) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1080958476085461032) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478159274122) (lf 128656551526476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461640) (lf 7305586267904576503816) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1286293) (lf 864785695783780396) (lf 7305766428382346068006) (lf 1286293)) (node (lf 1507476) (lf 954868685662060588) (lf 1507476) (lf 1507476)) (node (lf 135804653068487) (lf 136354743648356) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753663541424) (lf 8191246156226359771144) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 981871590588432522) (lf 125358553784420) (lf 1044957171689521246) (lf 981871590588432522)) (node (lf 1441187619047702576) (lf 8486421108292781178934) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 1130512368188047382) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 7453376395475658784780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 8781370839695903424538) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 7527172387765978988572) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259987013) (lf 1008922878186094664) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643239) (lf 138001461477438) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302667) (lf 3375485) (lf 972868784883023908) (lf 1302667)) (node (lf 7449468971) (lf 1080973869248479272) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 1080987070099226720) (lf 5302214727) (lf 5302214727)) (node (lf 1126030764498763946) (lf 87970057289736) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 14429642899) (lf 116560447463478) (lf 7453277332776530870314) (lf 14429642899)) (node (lf 105015642841255) (lf 8633995055385167888428) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 137997836386312) (lf 136903762043093) (lf 136903762043093)) (node (lf 958565) (lf 81373255860236) (lf 958565) (lf 958565))) (node (node (lf 121506572230797) (lf 1008926172627337306) (lf 8191327250706466537534) (lf 121506572230797)) (node (lf 5033746499) (lf 8634058111277509328950) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162959) (lf 1130512368456482842) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178765) (lf 720657306655916052) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061023700435124228) (lf 3424585) (lf 12349292570) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 1117009266290393116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 126457259802696) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870067985174806694) (lf 16845930564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 116558702665756) (lf 127555697704996) (lf 3288604689)) (node (lf 62125695672361) (lf 1736744) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 16644735096) (lf 14698586323) (lf 14698586323)) (node (lf 62129856897103) (lf 8560036922513145774088) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805747849) (lf 981890281211904064) (lf 12349472816) (lf 10805747849)) (node (lf 16711688377) (lf 8855446056262632734764) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 137998104821772) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 828750301761896460) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375596059) (lf 15436144742) (lf 8191327255104513048646) (lf 6375596059)) (node (lf 112713432342723) (lf 7896107289032050409536) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212121) (lf 1130525562998865952) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 104463537258516) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 91269531746326) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 7084324429206577840156) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172895966150788) (lf 8265105220901695832128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 3539301) (lf 828753601639006240) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 8855473069064303984668) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 8412724216084984234060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500509225) (lf 1130534363923857512) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161240211) (lf 123154362794024) (lf 7305703377987562766374) (lf 14161240211)) (node (lf 1080969475564863632) (lf 15704342568) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775721031) (lf 125359358771296) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856946225) (lf 1071957875511640072) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6107144219) (lf 13422878792) (lf 1044942878038360132) (lf 6107144219)) (node (lf 11732417495893667069982) (lf 954873084379725878) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810525) (lf 16845537300) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 8560054939110678544396) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 118757322850326) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 8486322014807327686684) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 128655746220096) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369781444) (lf 1130531061228175402) (lf 15369781444) (lf 15369781444))) (node (node (lf 385041) (lf 3391859) (lf 111061412429856) (lf 385041)) (node (lf 97318390292621) (lf 116560446799912) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 1026938377012543574) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 6125012661583527231496) (lf 1925227) (lf 1925227))) (node (node (lf 1745045) (lf 981879282806915079) (lf 8560172046994641551398) (lf 1745045)) (node (lf 34638307581975) (lf 8633941012189639344172) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 136355146301546) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 8781559980984648679432) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477275) (lf 136353670029432) (lf 107764890763326) (lf 33537319477275)) (node (lf 106115691389089) (lf 1026937275487649846) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832738461) (lf 1130525562327777302) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 122055186694156) (lf 3252619) (lf 3252619)))) (node (node (node (lf 882786900221427845) (lf 3440961) (lf 7010510430214329516058) (lf 882786900221427845)) (node (lf 56628540153895) (lf 109961632350236) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 8412679177889687191624) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288199) (lf 1507445) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433735) (lf 3473789) (lf 891806189405683748) (lf 1433735)) (node (lf 11879702699) (lf 1008918473160097832) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 1053967671358210148) (lf 7449731143) (lf 7449731143)) (node (lf 7315742821) (lf 891787497707962376) (lf 7315742821) (lf 7315742821))) (node (node (lf 118209782145171) (lf 1026920779927552054) (lf 12349423658) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 963886880033259564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 138001058430984) (lf 15101272279) (lf 15101272279)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 720662262378037388) (lf 1117012563684425818) (lf 108864805060676) (lf 720662262378037388)) (node (lf 13624713411) (lf 8486511180285328752694) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 1130534358689366042) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293453) (lf 7305631310497920057364) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13490004101) (lf 3342667) (lf 7453340374375221149722) (lf 13490004101)) (node (lf 22542605918217) (lf 9150548916650155622428) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258756) (lf 131954818023496) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 57731273498697) (lf 1130514570432561222) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715081) (lf 1053928084040663068) (lf 909834881834975268) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 1080983764853276712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 123159664394326) (lf 14430134467) (lf 14430134467)) (node (lf 13503521126143666798638) (lf 7305676339897124077576) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14563844233) (lf 1053947875249963072) (lf 104465416306736) (lf 14563844233)) (node (lf 4228210715) (lf 8855464070661142249516) (lf 4228210715) (lf 4228210715)) (node (lf 52232909840411) (lf 1130500272888872972) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956300009) (lf 87970325725196) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805829787) (lf 1117021359777448042) (lf 130855440597066) (lf 10805829787)) (node (lf 125907840311491) (lf 9150485886046581620800) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490593) (lf 138000520839204) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326231) (lf 111060607123476) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 93468555034646) (lf 1335429)) (node (lf 10805813393) (lf 7895981168451274506268) (lf 10805813393) (lf 10805813393)) (node (lf 56629748359235) (lf 8412697187890150195264) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772442819) (lf 1130531060959739942) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 3359083) (lf 96767761055776) (lf 95118293082253)) (node (lf 1053936882281627786) (lf 9150666010240467468316) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 129206375243971) (lf 123158993305676) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803303) (lf 828739306377019400) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1243008891726479364) (lf 128652189450280) (lf 855785095410728998) (lf 1243008891726479364)) (node (lf 1466531) (lf 7084369473998944649260) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 131956428636256) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792527921200) (lf 104462731952136) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 87421711769747) (lf 1035940073810214988) (lf 1071965575314260038) (lf 87421711769747)) (node (lf 105565935485086) (lf 8412616117599299239990) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321741) (lf 1130491477466808342) (lf 6510321741) (lf 6510321741)) (node (lf 17249018097) (lf 855785093665898508) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 720660605190799386) (lf 2483101701)) (node (lf 12013854883) (lf 954868684588318748) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 954875284610973768) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616103) (lf 1130511270421233712) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 3408249) (lf 8560262115688654241824) (lf 647199)) (node (lf 11812577420) (lf 918839882200645672) (lf 11812577420) (lf 11812577420)) (node (lf 121509793849485) (lf 14363033686) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076604459) (lf 84671522357256) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295408773) (lf 1080958477897957420) (lf 8781541983078813581350) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 7527172396562072010796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 138000118751274) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 130851011411976) (lf 2056419) (lf 2056419))) (node (node (lf 18143888187405) (lf 981902375571374166) (lf 8191246185913173721150) (lf 18143888187405)) (node (lf 141300197630113) (lf 1117009268035223606) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690034767) (lf 137999044345882) (lf 53332690034767) (lf 53332690034767)) (node (lf 3482023) (lf 6125012668180596998164) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 3547567) (lf 6494019610548032061466) (lf 319495)) (node (lf 88858040197222780681601030) (lf 8633995046589074866204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 119860189937736) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941383) (lf 1130511271360757822) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 9060024331) (lf 101166881308708) (lf 1695919)) (node (lf 11745452199) (lf 117661971955752) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1080990368634110054) (lf 16040714443) (lf 16040714443)) (node (lf 7584194637) (lf 1044909887320260616) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416376981) (lf 1116992772206690358) (lf 7453340383171314171946) (lf 12416376981)) (node (lf 1515703) (lf 1080980470345105452) (lf 1515703) (lf 1515703)) (node (lf 123709622493385) (lf 16845438984) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712130791) (lf 7305604284502109274124) (lf 16712130791) (lf 16712130791))) (node (node (lf 990879889489035404) (lf 15033491552) (lf 127556503011396) (lf 990879889489035404)) (node (lf 14161600707) (lf 125356540198966) (lf 14161600707) (lf 14161600707)) (node (lf 1004422578034032798) (lf 1130500274231050272) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260687) (lf 9932406804) (lf 3260687) (lf 3260687)))) (node (node (node (lf 221195) (lf 3359067) (lf 8781505947684724785178) (lf 221195)) (node (lf 57727112241161) (lf 8634058096983858167836) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258696) (lf 1026937276964044876) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500755017) (lf 1130534361642156102) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 10470121500) (lf 999907975236206628) (lf 1204243)) (node (lf 106114751783085) (lf 1117015860944044072) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 136353804124246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192090799) (lf 8781415865796572561416) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14564139169) (lf 12886040640) (lf 8560172052492199690288) (lf 14564139169)) (node (lf 532541) (lf 8855491092258906521644) (lf 532541) (lf 532541)) (node (lf 12765561280206010400794) (lf 16845471756) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 136904835801273) (lf 972854491231846412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579287) (lf 16107266160) (lf 127558247841886) (lf 10671579287)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764448) (lf 138001997414436) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277083) (lf 130851816718356) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 7305631311597431685142) (lf 286725)) (node (lf 14966841503) (lf 918820090991149084) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 1008922877649223744) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 138004682096676) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 3318163) (lf 7969903251635556663322) (lf 1400971)) (node (lf 1400875) (lf 9150593952646429409308) (lf 1400875) (lf 1400875)) (node (lf 58829040083011) (lf 14228750412) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129454227497) (lf 1130534361910591562) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403094675) (lf 109960491499560) (lf 828755801064947750) (lf 10403094675)) (node (lf 132503030833297) (lf 1117018059967332392) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330671253) (lf 8634112174264247173210) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913796814) (lf 7969786148149640167432) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 972878684649324680) (lf 1008916276754251848) (lf 118759067680816) (lf 972878684649324680)) (node (lf 4094009373) (lf 7379562420672666271798) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 1130491477332590612) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058409375531192) (lf 91268860657676) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1597575) (lf 3326251) (lf 7305766419586253045782) (lf 1597575)) (node (lf 12953329809) (lf 9150359765465805717532) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 1130511270018580522) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112711552966797) (lf 3309935) (lf 7305766425083811184672) (lf 112711552966797)) (node (lf 59926672416811) (lf 116559775629352) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 9150621000632472748108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 7305577260705321746440) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108525670547) (lf 1105960) (lf 999900283486847014) (lf 117108525670547)) (node (lf 1507506) (lf 100067101294636) (lf 1507506) (lf 1507506)) (node (lf 122610110881991) (lf 128658162139236) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753663541480) (lf 7453376393276635529224) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 8043492070650799079562) (lf 119860995645530) (lf 15570763880) (lf 8043492070650799079562)) (node (lf 35738356260897) (lf 8043699250522946633782) (lf 35738356260897) (lf 35738356260897)) (node (lf 14832853197) (lf 138001058545686) (lf 14832853197) (lf 14832853197)) (node (lf 17248821441) (lf 7453367388276404027404) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 7305631313796454940698) (lf 4630683653)) (node (lf 55528357437477) (lf 8633941003393546321948) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 9150503904843137646664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 1130525564072607792) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302673) (lf 3539321) (lf 891803990382395428) (lf 1302673)) (node (lf 7449485359) (lf 116561654906920) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 1026943874570682464) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407411765419) (lf 828750301493461000) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10256777044238822162438) (lf 864791193341919286) (lf 8560262118987189125158) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 7896125292435443646508) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 1130485978969063432) (lf 66526963769417) (lf 66526963769417)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397525) (lf 1117010364392734806) (lf 122058542137406) (lf 88521223397525)) (node (lf 1153027619828400288) (lf 117659958689846) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025195735) (lf 138001058578458) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 7453178241490100633620) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3260743) (lf 7453277323980437848090) (lf 1630343)) (node (lf 127005875298467) (lf 1008922875233304604) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906183) (lf 9150611991234194735176) (lf 128107668906183) (lf 128107668906183)) (node (lf 8781695141208057757862) (lf 1130531062570352702) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 819740903416971292) (lf 104465953177636) (lf 3288473613)) (node (lf 16040583343) (lf 128657088397352) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 15705210986) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999))) (node (node (lf 12416376969) (lf 900825487919087680) (lf 111062083518506) (lf 12416376969)) (node (lf 1581241) (lf 119858310889516) (lf 1581241) (lf 1581241)) (node (lf 136904298930377) (lf 1130488178260787212) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577650871) (lf 720652908609404940) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375612447) (lf 15301959780) (lf 122059079008326) (lf 6375612447)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348640) (lf 1130514567882424352) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227925) (lf 909828289731313684) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 10066624534) (lf 286731)) (node (lf 10625612834976808796176) (lf 1116978477548240924) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7822338331541218279556) (lf 1080980471687282752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217707533) (lf 3391845) (lf 909815090625413152) (lf 42334217707533)) (node (lf 7181000739) (lf 8855464061865049227292) (lf 7181000739) (lf 7181000739)) (node (lf 99739700883462732043010058) (lf 8412697194487219961932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 16846274670) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 117656804573224) (lf 8781415882289246978086) (lf 12013723795)) (node (lf 1080961229026328720) (lf 15435874344) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990909030104334484) (lf 131956025983066) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1080995317645164718) (lf 12349145096) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2080612379) (lf 1053952273296474184) (lf 972881985465417790) (lf 2080612379)) (node (lf 35738356211743) (lf 9150449851752004452406) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956933029609626) (lf 1130507970007253012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 892989) (lf 7453250294686092181516) (lf 892989) (lf 892989)))) (node (node (node (lf 1335443) (lf 3211569) (lf 107762206408726) (lf 1335443)) (node (lf 1335331) (lf 954863187030097948) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 125357211287616) (lf 118210990497987) (lf 118210990497987)) (node (lf 127558718603460) (lf 16845717546) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 107762877497376) (lf 7527046286980976582794)) (node (lf 59926672416781) (lf 1116987273641295912) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 9150666036628746534988) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 7453160220494521352200) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14295474325) (lf 900814492534374444) (lf 7453340380972290916390) (lf 14295474325)) (node (lf 1499191) (lf 8265006130714777223212) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9150666050922397696102) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753663492272) (lf 8560181037701221892104) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 1286173) (lf 128657088667754) (lf 1071978769453793374) (lf 1286173)) (node (lf 1441187619047702560) (lf 8855355989767643299894) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101304989) (lf 1130514567211335702) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 108861046964236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 909811792090529818) (lf 10000375941)) (node (lf 1368103) (lf 8043681221830785957916) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1026937276695609416) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726957799) (lf 138001998348358) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433739) (lf 3391869) (lf 1044926379994693668) (lf 1433739)) (node (lf 4228243495) (lf 1117002666804314152) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1117015867118256224) (lf 6375989323) (lf 6375989323)) (node (lf 1126030764498567338) (lf 747672307484622856) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12282224791) (lf 116560447496246) (lf 7969786166841337839658) (lf 12282224791)) (node (lf 105015642841239) (lf 8855355984270085161004) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 1130494775062216712) (lf 14564384981) (lf 14564384981)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 88521223348365) (lf 1026940571136852058) (lf 8560262132181328658494) (lf 88521223348365)) (node (lf 5570617411) (lf 8855419040162426601526) (lf 5570617411) (lf 5570617411)) (node (lf 123710025162911) (lf 1130514567479771162) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195149) (lf 6125039689778361270292) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205138888510980100) (lf 3162443) (lf 972878684917268506) (lf 9740205138888510980100)) (node (lf 1035927981531652230) (lf 14228357148) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 9150639012831959007304) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1130522266879852612) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 963856091224653852) (lf 891817184522125348) (lf 9731940489)) (node (lf 62126769446957) (lf 1117010363385823272) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 8634058128869695373398) (lf 14295916739) (lf 14295916739)) (node (lf 61030076833871) (lf 8781397851398063046664) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12416458901) (lf 1026926277485690944) (lf 972878686393663536) (lf 12416458901)) (node (lf 4228358171) (lf 9150593961442522431532) (lf 4228358171) (lf 4228358171)) (node (lf 9150593986187843240136) (lf 1130494775330652172) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1693419988264583272) (lf 7010483400919983849484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 4228112407) (lf 15435874315) (lf 118760812511306) (lf 4228112407)) (node (lf 117111478853827) (lf 8265042170506912530496) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212065) (lf 1130534359092019232) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227927) (lf 8560145015501272629268) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 6494019608349008805910) (lf 1106053)) (node (lf 123705863954589) (lf 7379472334386467536924) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167501956) (lf 8412679173491640680512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772475619) (lf 16845684774) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 91270202834976) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 126454307012636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410416455883) (lf 8486511192379956658252) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789404901) (lf 5460866824533992112136) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7748434236364146507923) (lf 125353654517800) (lf 96768163708966) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1117024657037197352) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 9150621011627589025888) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913457) (lf 7231979435594699227144) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6107160603) (lf 116561923891276) (lf 13289062470) (lf 6107160603)) (node (lf 864796144030826654) (lf 7896107283534492270646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321755) (lf 1130525562193559572) (lf 6510321755) (lf 6510321755)) (node (lf 2056413) (lf 96766418878476) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1089541) (lf 3326257) (lf 122055857782806) (lf 1089541)) (node (lf 3422871587) (lf 9150404801462079504412) (lf 3422871587) (lf 3422871587)) (node (lf 127008023060679) (lf 9150666030031676768320) (lf 127008023060679) (lf 127008023060679)) (node (lf 15571132612) (lf 1130534359763107882) (lf 15571132612) (lf 15571132612))) (node (node (lf 647185) (lf 3539315) (lf 118757993938976) (lf 647185)) (node (lf 11812577450) (lf 963870381587218472) (lf 11812577450) (lf 11812577450)) (node (lf 12249124504285601103884) (lf 1035945576267300950) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 61030211084363) (lf 7231817306008113594376) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10537312389) (lf 981879286095626284) (lf 7453376409769309945894) (lf 10537312389)) (node (lf 65425170161703) (lf 8855301941074556616748) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571222) (lf 136355548954736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 118756383326216) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 136353670062200) (lf 8560172060188781084734) (lf 51129505521691)) (node (lf 106115691323553) (lf 1035944474742407222) (lf 106115691323553) (lf 106115691323553)) (node (lf 8265136760400524181660) (lf 1130531059885998102) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3285391) (lf 127552744914956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3473729) (lf 7453232287984164061210) (lf 1105927)) (node (lf 30239724199971) (lf 954875281658183708) (lf 30239724199971) (lf 30239724199971)) (node (lf 57730333745221) (lf 117661166649416) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608413863) (lf 2056376) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695879) (lf 3506557) (lf 972870983906312228) (lf 1695879)) (node (lf 11879702695) (lf 1080976068271767592) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1117018066141511780) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 909801896485879816) (lf 7315742797) (lf 7315742797))) (node (node (lf 7896026205551422750854) (lf 1035927979182309430) (lf 972878685991010346) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1008922876307046444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 1130507969201946632) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 6272586616372495335436) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889489084564) (lf 14630838362) (lf 111063828348996) (lf 990879889489084564)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973726) (lf 137999446999072) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162383) (lf 7453205263087864905748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 900799099506311300) (lf 3391821) (lf 7969849208440028119066) (lf 900799099506311300)) (node (lf 57727112241189) (lf 8265123215508996046876) (lf 57727112241189) (lf 57727112241189)) (node (lf 972888033719779464) (lf 136352864600136) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731273498665) (lf 16845946950) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456905) (lf 1080949681804935196) (lf 1044942872669356068) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 1117012562409111592) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 125358687682646) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143398363182) (lf 7453250292487068925960) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14564139157) (lf 1116998270033264704) (lf 7969849220534656024624) (lf 14564139157)) (node (lf 1414164371881738282) (lf 9150611975841031946284) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 50033349713947) (lf 1130507969470382092) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775325369) (lf 855760899175383052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805829783) (lf 15704612970) (lf 122060286967896) (lf 10805829783)) (node (lf 125908377182403) (lf 109964048269376) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890961569) (lf 16845832228) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162395) (lf 118757188632596) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 828759098526138390) (lf 1597573)) (node (lf 12953329821) (lf 8043555121041219354652) (lf 12953329821) (lf 12953329821)) (node (lf 47834058006599) (lf 8634058116775067467840) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772442787) (lf 1130534359494672422) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552868493) (lf 3391851) (lf 855785095008075808) (lf 112711552868493)) (node (lf 1053937981793255562) (lf 131951865233436) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129207314784459) (lf 8634103159368411021388) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789404873) (lf 7453115184498247565320) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 151734483853316) (lf 131950724382760) (lf 891813892429758502) (lf 151734483853316)) (node (lf 1466515) (lf 7527091331768779194412) (lf 1466515) (lf 1466515)) (node (lf 65427317907479) (lf 136354475212896) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419363561) (lf 7969849198544423469064) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 120407194837147) (lf 1053954472319729740) (lf 13557497930) (lf 120407194837147)) (node (lf 864796144030826654) (lf 9150485880549023481910) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321693) (lf 137998775910422) (lf 6510321693) (lf 6510321693)) (node (lf 17249018081) (lf 909828289194442764) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 6125039693076896153626) (lf 4630585349)) (node (lf 15235080355) (lf 8043645193033766928412) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 7896125307828606435400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 1130512369932877872) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 3424633) (lf 765703198936973348) (lf 647215)) (node (lf 1433647) (lf 116561117970472) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1008926177526284378) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164705535475786) (lf 8191047997842755108872) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1237015) (lf 1116987274916986924) (lf 111061815083046) (lf 1237015)) (node (lf 11437512784544503578646) (lf 8265042159511796252716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 138000521404464) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 8560262102494514708488) (lf 2056403) (lf 2056403))) (node (node (lf 85837127663781805736280084) (lf 1008923973335646294) (lf 8560181067388035842110) (lf 85837127663781805736280084)) (node (lf 869299194036617376) (lf 14228570166) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690034719) (lf 1130494776270176282) (lf 53332690034719) (lf 53332690034719)) (node (lf 3547567) (lf 6272586620770541846548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3178821) (lf 828755800259641370) (lf 581639)) (node (lf 88859811084653856798556166) (lf 9150503880653881835548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535098123534404) (lf 8412724213885960978504) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131407143297191) (lf 1130512370872401982) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574581133446) (lf 105562176487435) (lf 891809487940616228) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 119860995244072) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1117019165653139558) (lf 14966972615) (lf 14966972615)) (node (lf 7584194605) (lf 6272640657369000624136) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563860629) (lf 1116992772475125814) (lf 7969849217236121141290) (lf 14563860629)) (node (lf 16711622839) (lf 1117009267364134956) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930389) (lf 1130525561388253192) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130775) (lf 7453178237092054122508) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 15033524320) (lf 130855037943876) (lf 1302559)) (node (lf 15235342531) (lf 8634112154473037873206) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 138001058627616) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 91269397528596) (lf 3293455) (lf 3293455)))) (node (node (node (lf 352267) (lf 3391835) (lf 107762474844186) (lf 352267)) (node (lf 26940786647049) (lf 9150566931048665137180) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874296242312) (lf 1035944476218802252) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500754985) (lf 16845979722) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 94567328481320) (lf 1071965570347876388) (lf 1543675923)) (node (lf 132503030849709) (lf 15033172008) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 8634085152666482901082) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192058063) (lf 828759097586614280) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14564139145) (lf 918844284475113544) (lf 7453376415266868084784) (lf 14564139145)) (node (lf 499757) (lf 128654404042796) (lf 499757) (lf 499757)) (node (lf 122610379350227) (lf 1130525561656688652) (lf 122610379350227) (lf 122610379350227)) (node (lf 1153058410315186392) (lf 1044912086343516172) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12819095707) (lf 16644137080) (lf 130857453863016) (lf 12819095707)) (node (lf 125908377215173) (lf 8412634137495366893632) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191840) (lf 138002265882660) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391773) (lf 828747003898052630) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 87970996813846) (lf 548869)) (node (lf 8191210140627843104918) (lf 116558701854748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311429) (lf 1026937276158738496) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1130496976098770982) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 3440993) (lf 127553684439066) (lf 1663115)) (node (lf 58827026571307) (lf 123155772080156) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979623499) (lf 8043744298613848326220) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 16846094424) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013707411) (lf 112159246352424) (lf 7010528451209908797478) (lf 12013707411)) (node (lf 132504104607889) (lf 15301640232) (lf 132504104607889) (lf 132504104607889)) (node (lf 990910679573217476) (lf 8855473103149164445786) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1080995317913796782) (lf 8560081958509419560968) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 972878685320429704) (lf 1026930675532202056) (lf 8560262124484747264048) (lf 972878685320429704)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1130494775867523092) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056427) (lf 6494019602851450667020) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204363) (lf 3457325) (lf 104463671476246) (lf 1204363)) (node (lf 15100813457) (lf 94568469331996) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 8486529200181396406336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 1130512369530224682) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 6346382602072256233604) (lf 3342703) (lf 7453340377673756033056) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 1008900880973791272) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 126457528238156) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136905372803273) (lf 7453151213295266594824) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295408787) (lf 1138728) (lf 1044936279760633894) (lf 14295408787)) (node (lf 12349489300) (lf 7379562415175108132908) (lf 12349489300) (lf 12349489300)) (node (lf 122610110881943) (lf 9150666049822886068324) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731804336) (lf 108860778528776) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 981871590655615114) (lf 123159530496096) (lf 15973417070) (lf 981871590655615114)) (node (lf 35738356162593) (lf 8265060179407863906358) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853149) (lf 1130507970141470742) (lf 14832853149) (lf 14832853149)) (node (lf 1157561459784024256) (lf 107761535320076) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 7453205266386399789082) (lf 9463472261)) (node (lf 10773096719422698307588) (lf 9150449837458353291292) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 112163608428616) (lf 1646665) (lf 1646665)) (node (lf 131407277777123) (lf 1130531061630828592) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433745) (lf 3187075) (lf 909818389160312868) (lf 1433745)) (node (lf 3154468903) (lf 1026930672914726952) (lf 3154468903) (lf 3154468903)) (node (lf 120960037978252) (lf 1035951073825439840) (lf 120960037978252) (lf 120960037978252)) (node (lf 129207851638955) (lf 7305631303900850290696) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10256777044239291965446) (lf 900819990360948790) (lf 828759099868315690) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 8265060173910305767468) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 1130488177992351752) (lf 123709622509781) (lf 123709622509781)) (node (lf 1126035161941164210) (lf 7305577262904345001996) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 88521223397517) (lf 14362402902) (lf 127556100358206) (lf 88521223397517)) (node (lf 1597507) (lf 8265123229802647207990) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 1130507970409906202) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 84672327663636) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3293511) (lf 855785094605422618) (lf 1122313)) (node (lf 819750800901554310) (lf 1026937273742819356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 125357748158536) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076843046387410583718) (lf 1130534361105285182) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731785) (lf 864776899690758172) (lf 111063023042596) (lf 2214731785)) (node (lf 1450033) (lf 131955623329832) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1117024663211278448) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929895) (lf 91268592222216) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563860617) (lf 918839886428602432) (lf 127554758180906) (lf 14563860617)) (node (lf 16711688377) (lf 8486511174787770613804) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 720652914045222924) (lf 15101272265) (lf 15101272265)) (node (lf 1117028512710705334) (lf 6125039685380314759180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2080595991) (lf 1080990363735162982) (lf 127556637229126) (lf 2080595991)) (node (lf 55530505183301) (lf 136351656640566) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315872) (lf 16845635616) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293461) (lf 12349243412) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 828753600967917590) (lf 286739)) (node (lf 10625756950164884652048) (lf 10469310492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412634141899923931268) (lf 1117009268706312256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772459235) (lf 1130511269750145062) (lf 15772459235) (lf 15772459235))) (node (node (lf 42334217805837) (lf 3424613) (lf 10737713184) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 125354795368476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 8634058123372137234508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642281) (lf 1130531064717836382) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 119855827861544) (lf 828759099599880230) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 1080992560946429992) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 990910679573102740) (lf 136354072559706) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1076488969238724782) (lf 972878683709308936) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1946378259) (lf 1080973871060746312) (lf 999903583229689918) (lf 1946378259)) (node (lf 4228309039) (lf 105565330604086) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 1130512368053829652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 761917) (lf 93467883945996) (lf 761917) (lf 761917)))) (node (node (node (lf 1597587) (lf 3244337) (lf 108861718052886) (lf 1597587)) (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 8855473088855513284672) (lf 127007083520195) (lf 127007083520195)) (node (lf 15571132642) (lf 1130522265135022122) (lf 15571132642) (lf 15571132642))) (node (node (lf 7527046286980775231620) (lf 3539313) (lf 8560172043696106668064) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 11543085096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 136353133035596) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465800) (lf 82472499068936) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1220741) (lf 918828891312324652) (lf 7969849215037097885734) (lf 1220741)) (node (lf 34638307680279) (lf 8412580083304722071596) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068439) (lf 131956831289446) (lf 135804653068439) (lf 135804653068439)) (node (lf 974947) (lf 8781541966586139164680) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 131955623518320) (lf 1071984267011932264) (lf 18143888236565)) (node (lf 1441187618913386528) (lf 112162400469046) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832804045) (lf 16845553686) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 111060070252556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 972862187813240858) (lf 13221601413)) (node (lf 30239321546787) (lf 8412616103305648078876) (lf 30239321546787) (lf 30239321546787)) (node (lf 57730333745223) (lf 1117009269243183176) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777095) (lf 111063023394890) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695883) (lf 3416479) (lf 792726996127137828) (lf 1695883)) (node (lf 7449468967) (lf 13422362664) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 15034122336) (lf 7449731147) (lf 7449731147)) (node (lf 1126029114627145898) (lf 792708304429416456) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 14429708439) (lf 963870385144250422) (lf 8560081977201117233194) (lf 14429708439)) (node (lf 105015642742935) (lf 9150503889449974857772) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 1130496974085505032) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 82472767504396) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682637) (lf 1035947770391609434) (lf 8560289153779092930622) (lf 121506840682637)) (node (lf 6644359235) (lf 119858981978166) (lf 6644359235) (lf 6644359235)) (node (lf 122610245099727) (lf 16845586458) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244301) (lf 828750302298767380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 999900282681540634) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 8043744272225569259548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 128656283091016) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243941) (lf 1130525565414785092) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715085) (lf 981870490002604060) (lf 12751192100) (lf 10805715085)) (node (lf 35737416572945) (lf 14362001448) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 119861129461846) (lf 14295916691) (lf 14295916691)) (node (lf 61030076833839) (lf 6494019600652427411464) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14563942549) (lf 1035933476740448320) (lf 1044936280431722544) (lf 14563942549)) (node (lf 4093992987) (lf 123156845821996) (lf 4093992987) (lf 4093992987)) (node (lf 1794139) (lf 765688910319009804) (lf 1794139) (lf 1794139)) (node (lf 1693419988264583256) (lf 7305631306099873546252) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375596055) (lf 15436177510) (lf 122059347443786) (lf 6375596055)) (node (lf 125907571876035) (lf 8412616123096857378880) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345490649) (lf 137999849668644) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277079) (lf 107762072190996) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 828755799991205910) (lf 1138821)) (node (lf 12953329823) (lf 7527046286976412385308) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 1130522264866586662) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017453136398098442) (lf 3457383) (lf 7453250305681208459296) (lf 81000834017453136398098442)) (node (lf 8633859947400709554314) (lf 9150638988642703196188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509478091) (lf 8634085144969901506636) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835916005) (lf 5682227753418909384712) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 126453166161960) (lf 7969786164642314584102) (lf 1220629)) (node (lf 450611) (lf 16107044904) (lf 450611) (lf 450611)) (node (lf 48934106488855) (lf 126458870415456) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662171752) (lf 7305766411889671651336) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 6107127827) (lf 981896878281670732) (lf 999907981276201030) (lf 6107127827)) (node (lf 105565935550638) (lf 8043681236124437119030) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241869901) (lf 1130534358286712852) (lf 6241869901) (lf 6241869901)) (node (lf 2105565) (lf 7969786150348663422988) (lf 2105565) (lf 2105565)))) (node (node (node (lf 872488965) (lf 3359031) (lf 127553416003606) (lf 872488965)) (node (lf 6644097059) (lf 100066027552796) (lf 6644097059) (lf 6644097059)) (node (lf 127007486173379) (lf 131954281152576) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 855780694075883568) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 3252619) (lf 122056528871456) (lf 385035)) (node (lf 96768634470540) (lf 1008906378532012072) (lf 96768634470540) (lf 96768634470540)) (node (lf 121509793849541) (lf 1080981572541087830) (lf 121509793849541) (lf 121509793849541)) (node (lf 59930564976683) (lf 7305604282303086018568) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 117108525670533) (lf 1026915282369413164) (lf 108862791794726) (lf 117108525670533)) (node (lf 65425170161687) (lf 9150449846254446313516) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076770979996205891734) (lf 137998776573974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 122054918258696) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 1736839) (lf 108864402407486) (lf 15944730714125)) (node (lf 106115288670369) (lf 1053958873251921974) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826911) (lf 1130534358420930582) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 82473304375316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 3506497) (lf 91269800181786) (lf 73735)) (node (lf 56628003266595) (lf 7896125283639350624284) (lf 56628003266595) (lf 56628003266595)) (node (lf 48933166948361) (lf 8412697192288196706376) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 138003608961118) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433759) (lf 3539325) (lf 1044928579017981988) (lf 1433759)) (node (lf 12819243183) (lf 1117004865827602472) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 15302557796) (lf 13893198023) (lf 13893198023)) (node (lf 7315742765) (lf 9127100424) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805764245) (lf 1053942377691824182) (lf 999900283755282474) (lf 10805764245)) (node (lf 9076653868811560468630) (lf 1026937274816561196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 1130512367248523272) (lf 14564384969) (lf 14564384969)) (node (lf 7986798647) (lf 828747003226963980) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489084556) (lf 14630871130) (lf 118760409858116) (lf 990879889489084556)) (node (lf 15235326147) (lf 123157516910646) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 1130494776672829472) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211535) (lf 87970862596116) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3457357) (lf 8191210137324945391642) (lf 1138699)) (node (lf 26940786663433) (lf 8412697168098940895260) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 981901280690257996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642343) (lf 1130525565549002822) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 1116978478555529244) (lf 909835981346619428) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 14630469672) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569923) (lf 126458199326806) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090855) (lf 93467615510536) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12416458889) (lf 12886007872) (lf 8781505959779352690736) (lf 12416458889)) (node (lf 1414164371881738266) (lf 125355869110316) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 12765570287955625001034) (lf 1130512367516958732) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303956185305) (lf 909804095509135372) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12819112095) (lf 1117024658312331376) (lf 127557845188696) (lf 12819112095)) (node (lf 117111747322053) (lf 954875284074102848) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345441441) (lf 138001460477988) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195163) (lf 122055723565076) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 96767089967126) (lf 1138823)) (node (lf 15100813469) (lf 8412490002516081475612) (lf 15100813469) (lf 15100813469)) (node (lf 56630151028807) (lf 119859653066816) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 1130500274902138922) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3457387) (lf 891813892027105312) (lf 95118293049477)) (node (lf 1417261) (lf 136349911810076) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 8855464088253328293964) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915977) (lf 76974940848136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220755) (lf 136348502523944) (lf 909828290939273254) (lf 1220755)) (node (lf 12282388643) (lf 954863188103839788) (lf 12282388643) (lf 12282388643)) (node (lf 65426780905495) (lf 8855473108646722584676) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074417) (lf 8560145008904202862600) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407060603027) (lf 1080976070084001868) (lf 999910180299456586) (lf 120407060603027)) (node (lf 105015575691422) (lf 109963377180726) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241755165) (lf 1130494776001740822) (lf 6241755165) (lf 6241755165)) (node (lf 17249018049) (lf 12349177868) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 6272613645666841002010) (lf 1409392645)) (node (lf 12013887651) (lf 8265006121918684200988) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 8043699260418551283784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 1130514568956166192) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 792724797103849508) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1008911876090232872) (lf 3288719403) (lf 3288719403)) (node (lf 120960038027460) (lf 1053962173800071258) (lf 120960038027460) (lf 120960038027460)) (node (lf 13355938164705535279146) (lf 720650709586149384) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 47832446984211) (lf 11543085063) (lf 118758396592166) (lf 47832446984211)) (node (lf 105015777091763) (lf 8633977040986658373676) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348809) (lf 138001460928574) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056371) (lf 666609713080860684) (lf 2056371) (lf 2056371))) (node (node (lf 85837127663781805736280076) (lf 1026938372113596502) (lf 111063425695806) (lf 85837127663781805736280076)) (node (lf 1153027620231119024) (lf 8265105215404137693238) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 105784551419033653416149022) (lf 765696606900404250) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3383707) (lf 828747003763834900) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 3162439) (lf 7010528444612839030810) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 112160655638556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125765) (lf 123158724870216) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805189808295) (lf 1130514569895690302) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 117656804573195) (lf 11811553316) (lf 1187857)) (node (lf 16040452267) (lf 123159530176552) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 15436775526) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 6494001586253917896712) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805764233) (lf 12214255623) (lf 8191210146121038413866) (lf 10805764233)) (node (lf 12953526455) (lf 14228488236) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 1130534357481406472) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 84671790792716) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 1035953267949748324) (lf 111063962566726) (lf 2214846491)) (node (lf 14161633475) (lf 8855473083357955145782) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 1130507970812559392) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 7453250299084138692628) (lf 3326223) (lf 3326223)))) (node (node (node (lf 614411) (lf 3473755) (lf 8560172040397571784730) (lf 614411)) (node (lf 57727649128485) (lf 119857237147676) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 1053958874728317004) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 1130522267282505802) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812111379) (lf 100064886702120) (lf 13556596772) (lf 1812111379)) (node (lf 132504104607919) (lf 1035953265466703912) (lf 132504104607919) (lf 132504104607919)) (node (lf 117112149942421) (lf 123159932829786) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058031) (lf 7010555456314998652936) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828750302433935496) (lf 116561655455816) (lf 108863462883376) (lf 828750302433935496)) (node (lf 499741) (lf 9150666019036560490540) (lf 499741) (lf 499741)) (node (lf 122610379350219) (lf 1130534357749841932) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153058410315186360) (lf 6494001588452941152268) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14966579355) (lf 774704900767809564) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 8633995066380284166208) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564941984) (lf 2056228) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 7453178242589612261398) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p35608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2602d805d1c214c1e26c85daa60b08b414e530384660972980c3cb0a3610aa97dc78925f54bfe016829ca5fb071c6ed52fb8a5a176a97cc7890f0e133c2698e3f24a238f297bc6bb079615cc24952a781064a9a977d2511ced2c3e6e592511b990d0e08087b480134ac400483431ca928761448b0e905b01ac001814085ef0bdc05f47af919220b21a1c2bb255a0b8403187950f121e1c1a183b3073e099c06580d903ba08140fe8031045a075c25592ef0f5e376c6e18d731be6387c7228e3f036215cc1538a1c8f5f016497492f725f21ebc15082a31ad54be61628de51af2373474080eb0362135494f52f78f2a075c3c48d711be237046ec8e2b1c620aac0d8857314394bbe10080cb255a4bbc6d052f3a5da02fa3dac7b5017d4bc645b87eca5db1fb4419c8b70fb11ed63da87da85ef1f7417b87b78f6e20ca975c00708494ba603d807d1b814b2e0748d5aa57b231c3f4400980120b84031873f25da099a94fc05925794a5e02c803b01ce24ce03580bf253e1f02004c2e101024ba415a92b10f2a1e243c3801b005a00c495d8933252e031406c81dd040a07dc05580a70956075425681ad001208049754009805a4aec11682e125d20ad403e82cb25e2016400492f31b86391471f810109aa15cc35d84912596066297ac8a30ff54bce13e82a10f5e39440b88d588f5f0b2c03e87890f0e133c35d8b63051e20743d787d7017e03ac6dc85731bd500266f98dbb1baa38046fe810101d6002294bc2e101024ba415a879307360e7c1a19297078a087405352f185c24ba415a92ef073e0d0c1a78da4a5df00b495d80310f121e1c06c8205040212ac6d18d9d1b3236b46d982a10d7615cc5b152eba5d63682499d2b10e7e24cc976c34306494a5e3c980c501de4a5a6fccdf91a9611346fd4933805a4aec018801b05c2020497482b50f121e1c1cb88ab073e0e8405580a701b20774102820103ee12b40d684ab25da368c6d08d9b1b6636746cc8dad058a01f407584d50ae60a8449992a4a5db016497592ed059601f471f8dfd1bca3a0415080eb09aa4a92976c7870d762c4a975cdd91c3e37047188e2b01d60b1403d8101001313542b98008a5d31e1c11c829ca5cf18dc21552e587420832971c3b106860e5a3dac7b50fde0502970c2c100b602fc95287d907421ecc1cb8815065a096a96fc3a125bb0cb41cb52b7a56e204296dc1e702814b661708354838f071c96252d785e6492412d52d5918e2042969c8c90fed4b46080857303314b3e463885e90e323243eb400983321fdc3fd87af0f6a1f5c43880bf00121232966c1f705ae0ed41cd52cb8ff6228c43852c9841a02fc963d29f10054b163c492c38106069a960c0c506114afe3d587c100d50ece0fb83b307354af608080bf0faa1f5c3ec87ab0f5e1ecc40187f70fda083c0cc85b902854aee0fe9294a573050403587e9256f231c3e052b586ca0e5a959c8c90fc54ac695883651cb14ac61cb835b1cb14ab63c3808525592276467889ca55f206405f87b70fb94a9e3c492a6a55b0b7414c52ab81064a9a954c23304b54a9e08581aaa54b0bcc951c0bf254320ac94fc8c70fa94a7602680a6a5371e243c384d1099a39ec9288e84a5330344069839e91570314063839e8f771eec4555297878a0e6a94ac7892527020c0d5529189ba176a1ccc73d0e6610fc22084dd0a690e5e1cc80d7072d4a3e3c382e50e1e03641cd52598a8a1a3492c528d87ee20f62d785068f7b1ef441e528b847608f43a3469f8d3e1df2944c84f07594a1e3a7867b0ed54a160c981bca4cf499c41f528386320c9a93cc20524f20e6a940c75f06ba1e02932c79b24c91efe3df884ea4ff13a4937527d875a0cf493dc84f106f236441b527981b6176293bc20b075949d610d9273825a0752938c4e90a9a49be2d8812d0a111dbe3a4876ea4db16943cc526b8eba15643cf926986ce1e0243dc8d910f5499e46c88b8a4cb1a6c3be526381ee0c22930c6a70ef91ee63dc883b0679497e18382ff01b9497616e8294a4b7169424e84bea4b31dac92bc5e124ab22f445f8886a4a70064017840c8a730f6429c5251810e135c1ec84aaa49b493479a524f8f3a1e12926cf39089e3c9a925c2f524932044923c8c71055491606280c90bad490e032843f0ec210f2920c143247f219491ec8a30fdd194e21f86498c92194c3a3523b819e035401952398f22223c45f88d0a46f019426b843ca46b1d742e852338e4a1cb416c923189c20372917c5ab098548b639a87410a6948ae3cf8784a45316ac263522781860344115522581ae08aa911c05f08de01d2910c0f7076e0c4290fc2d90e1914e604384d7094514ce29c87370a6517566ac85731ab917462ea80d90ba148763a28324a4371e441d588cd119e214290cc5b30f31485e2cb84870daa48562bb879110f6484e46c88caa4230b7c14c520f84720a5235fc6d5090e1afa906c7490eda1894905c8bb111b233c44648278f22209c45688d2a41316ac3cc457b8b2e121c2bd4ccb8ad21e0265bcccb0a8232da903c7490d2615143b852058e921d4c3b75203981a0e045ad520189da13bc01951ff8dba0bb438d4bed862e0e241bd837497d716542dc84e70aed2e665cc85410a862fb25cccbeb0a8a304a5cacb99172a15145df4b998a82150c5cc476b8e921daa22ec42108b9) (ReplayFast.packedGroup 6 0x9dc1398df2905b035c06587872552096c9828dd8801f015c3f888851032096c007800525711fc602b87c90fe220b29f9c4d5253502de9f980b7254e07f439f8733049a0d5c55c4833906609829fbc789179d4fce1398dfea7e337949288de0a58f201c3f781dd0196015c3c48141028e03ec2dc81a9035a083a242c0e71bcd02de0fe8485066602dc1398df69ac702fc9638210890b062c0d381f303fa4a9c02b87931b36369c07382cd090a0f0c9f38277074e25e495381f31b3607f46d383a703fe36cc9f781dd254a0a7c9b582891b41121695393f31ac600dc0ff8db327de07f46d382cd03e6366c07381dd00ae035c9f880bf0fae23243d687d5118e200c3e087cb0316069c06280cb0f1201ac1278485035206b4106809127eb0e8414f8308890b4a9c0f98d9b01b2032c3c48787005e03ec08284ab002636046d684850376024a9f9d2a703fe36cc9f781fd1b4e0b340f98d9b01ce077402b80d727e202fc3ea88c70f8207246c0803900d609cc6ce53f180fa01e46d093cf1ac54fbe3c48787099a13446d692511b5502de0f981fd01ae032c02b87890f0e0ccc9b38ddf01ce01ac3e087c3118e23243ea87e90f9a4fac05b82c1058e38e4711936b279e0a7414f8d75005a02440d681a8a7d707f40f98ddf01ce07fc73181dd00ae1e243c393eb1b1a03f40a1851b1cba494472f807f27db133405f53eb83fa07cc6ef80e703fe398c0ee8057039235d403c80bf27d313342689370a7cf38e41998da2a5cb077406280d7057237549728308a7cb0b1c119807d0f0e1f6c40b80bf04c618dc376870f25363a429f1c2d726d94f8697887f890e3004c05f88710f59208e4428822a7bf0d1469f53dd85b21c3a9edd3d71ba54f662558dfca7af0dcc71a53d5895638fa9e9c71f24414f464268868a79f02043c382b305314f3638f870aa6274c4c05f53cb8fae02fa9e4c2d90e491f8e3f18118a6bb1e249ae8141010603ec0d453c79c3e0dcc71c53c5810a4e6a9e1d39d075d4f060788308a77f4d1410653bd80ae0384048806d27774d0c3e753b9820205022bcc59509ce16e42bc53b78b72344a9d8c0f727614ed60fe93b385ae0e6a9d8c1f3252a008401692a701061cfc39992cd06ae0b5413480dd06221bf43c98724a53b0e0417483ae834f4e7c041883f0f121cfc94e81f3034e07141ad8326a75f1e1c15d82b9275b0b4c14e539b8f0e4e6a94ec83f273e019c1ad92a70e7e1ccc0bf929d06a521064678840a757015c07381e1041a05049d4d2f110094e9e4518820a74b1e543c487932747180c2e853a1904622143e9539f907e0d6c6e2539d917a214a9cdc23905b60a729ccc44d1b914e5e16a8266a72b1db49c9c7911176233c466483f907e4e4639f8328a71f14ec0b18530a717006402381db035120fe3c4883f010604140d48787025a339241fc83f26ee0d946e253898f2605ac0b883c0a70f1e4c9bfc15b02ae0f0292ad2550bc534fe1d8839690fb0d94192484f919e21f241fc83f0f0e30cc1b2873f26fe392a41fd38707420dec1cb8d3f1c964c8c18b8377107e210c46c88bf109e22e441d938906d24e2a9c6c2f107554e2e3c38d32a7131d4c3b6833b04f20eaa9c3c78716254a2641f88d9251122f645f88bca70b1f7405f53839b8e4a9c6d3538182560c9a9bfc327253a37129bec36507814dee2558e5ea6f30a74711524787424dda40dc81b248e0bca9bbc78726460e2461947bf87561efc41f53758f261caa9b9c7110e0d4dc69978e5ea6df397c2678e66a6d7020c3c3936aa6db07f41cf536b85360a6401680d725294da6338920ca54f07ec95341c981061e240e4536781061e2401b80391aea36340e4c105039206a23f1c7e311921f0a9b2cdc10d7637322eac5d51a8d4ad695a8e54a6c71e4c3c384e10e5a1c2a9b0c4e10bad4cfe26884cd267d4b8613e8deea57703b4988529d820a4aea6c1c0c501964a726b0d2e11b0635840d78d649b0706ec0d88d82a5c336146dc81b71ad1492e17282c100b61e1c11992e109921c3c38586370e22492c981535f9bca07846d65359a6b20e7a993d3271b32077c6cd535d8282040407e8d82a6b70a3c05f887110394d1e463881aa56b0d6c95a5325a68e4c946b8535986b20e6a9abc4d3099e4cbc73e535587420e5a9a9c7890f0e38ac9288e26a6a31e1c11992e105122c4a9a7c08505ba1e1c14c829d053e08b4970534d916e20529a5c1411b414d2613882771a954d1e15582a31be14d164029343916e1f129a0c7890f0e35649288d56a643016c13b9320a66f03ac99b8dd6a67f384c9288e10a67b002470a533b843e175a99cc059017e4bb40a4533781d205dc6a653358f12144428d85db1c314cce46c883ea66303641cf532f8f121e1c996d2511ce94cae07580e91a914ca63c38c32a64f07840f38db88f5f20743d782f4a64b0a846b553238f0e2f8a990c03900d50ece39f873303ee0ecc1aa839ea63f384c31f8e72a63b23243e652a3a5460bd298dc7890f0e36f46e6863f24a2372a909c7310f22484c45853199cea4bec744481380fa016c1199303051e204c98bc8c9103920ce4198814a62b016c98152fb89ba4bea989c7d5118e1f2a988c081008e029a987c4cf09a639ca3d9c7b3261b1f6405f47ab817e1f543ec87ab0f661f0443192eba5d601ba985c8b710c5)) (q (ReplayFast.packedGroup 6 0x31406b805704e609ec1848311053e39e437682cf1c0a1c7c7014e7980f6035c0658787045a001414e8d711bf306c404846ed8fb601ec0ee80bf102e036406b87890f0e098c31b870f1c0a1bb46858db583262a626b4c05703ba4ee43f788a31042205c3ed807b01ce036406280d70f0e08cc16380bf04c618dc184870f053e0a3c9f286ed06e6081473347cd81ce077406280d700ae1f3403d93b90fd21fbc46388a30f821f6c40b88211ad209dc139827b1be64f3c1848311053e37c47018233058e1c7c14780bf04c61bb4702413f841202dc3ca81d71c2a1f3403d8795041202dc0eb805703ba1f349dc87e9118e1f043f788a3102e35a413982770fda22dc3fc8101035a04fc0cc85731be6035c9e78e011be208141b98df69ad3039c0ee80d901ae015c3c3800f00d60b0416382cf000a00ec6f9825f279e18dc3878e348f9b039c05b81dd01ae1f3400782c1058e370c9e78dc08f9b02dc1398dba827f06b407380b703ba015c3c48787027e228c3f788072772051c1078dcd0a22177492885d11b96146c6e8413f8412039c3e3813f0f2a082405b81d701b2032c3c48787007a1f3425384b91cd51f3601d8dfc827f1e5405b81d700ae019c035806d04e637f406c80cb0f121e1c92884a7097237e205bd3ef01b2035c3c393c5027e197494d80b68cbb01f471640b7816e0a1e9e28e2c816f39e405b8db503fa077402b828700064d9c0a082c925e50a1e73c813f016e36d40fe81dd01b2035c06880cb00ae1e243c38287035200b401780fb095605043f788a30fb6219405f82c9059609a472f8e670c6e19749808e5c850f07cc0338287260a07f414392c7035a04fc0c581a703ba015c05f8d6905121f32963c2c9057e38e2143c13f03fa077402b82871cf235a405f82c91cc135a605b8db503e607f495381dd00ae1e2439f87330fb21f6c45b88a30fda050407e8d69258e2f3c1ad83529ad335a40e48d849cf307cc2424287835a4f140c581a703e6077402b808901c21f3414382a7017e1f54463880325c91f36070813f016e36d40fe81dd01b2034402b8091277a1f3c3e68447116e23243f687d7028e02fc288851b05920b2c72e8e670cba110a09fc1ff1d1102de6da80b703e607fc0fe81dd01b2035c06880cb00ae1e243c3832d1cf238647318deb278a039c718807d0592380401d8231280a4a5c03587c1118e217c3d4940b1d0249442558e7700620f1c1e9826f002639bc31b813f089a109aa05c0d901ae1e1c26584cf1cee3a44a04c65d0e1d501673c81ff065a02dc70c8e01278a38c40c581a701b2035c06880cb0f121e1c14082671d1e00c49fd84ab1d221aec7404e799cf24fbaa01c27d25494fbe05b8e14a7d700dc01c8d6d0392361a99fc7890f0e4cfa73cc0d901ae1e1c73c929b89aa134494d870f0cba39d273cd3c51b6a07cc0fe80571cf2217c4318865118e22dc45187c10fb21fbca01803b27de377c71193eb01ce0b2c0358e6705024fec73253efa80600ec73c8863116e1f6442f88c70f824f140f981dd00ae50146ec80e700d60a049f78e3300fe4fec05f940785a238d2a02ce7910c622dc3ec81f303ba015c03e82c9090a02faa01ce7910c622dc3ec81f303fa077402b93f91bee375403e82c901ce02fa9fec3a705f14fe69e28df09cf339e49f752e781b2035c06880cb0f121e1c72f92510956397401883c70a364b9c13753efa78a0cb40f981fd03ba036406b80d10196015c3c4878704ce00b401881a9095606b46f28e5f1c56039c03e82c9017e1f54463880325d70e241064e79a78a0cb46da818b034e07cc0fe81dd01ae034402b807f1cf21aec7118dd905a237c494b828104da38cc31b86552602389a73cc32d1b6a015c73c92eb27de18dc9808e050cba37ea9f7c0d901ae1e1c3878e04a5d701fc9e28db503e607f40ee80d901ae1e1c9f7870f00fe4f1402b86372602197472e8de125d6389a9f7ce671bda38d4975c2c9252d39e606b80d100ae09b431b93011cf239ec702865505023a4a73cc65d27f637ec1408e789b6b02dc0c581a703e607fc0fe92a703ba015c6cf8d9b1b4e36cc9e280e727de368403e82c9017e1f543ec88c7116e1f0443193fd065a500c6d686bb1b6e4fec9758db527f20a0c6d1540381b2035c06880cb00ae1e243c39251095636ac01883c707a609bc6d4863727ff113421253fda54e07fc6d993ef03fa369c05b8d9f278a368416481f31b36039c0ee805700fa02fc3ee8885114a1f6c451884b0fb222dc43187d5118e1f040c581a701b2035c06880cb0f121e1c9fe92eb1b6e1aec1c98dad074e12ac6d1803127fe500631b8268a5d7036406b80570f0e1c3c32e93fb0c6e36ac6da845325d54ff695381ff1b664fbc0fe8da7016e367c9e28da1059207cc6cd80e703ba015c03e80bf0fb6228c42593fd1b460e9c1c953fda54e4ff46ce53ff83ba031406b86f507261c441d08310a7fb4a9c0ff8db327de07f46d380b71b3e4f146d082c903e6366c07381dd00ae01f405f87db1146212c0c581a701b2031406b80cb0f121e1c1408db527f636dc35d83931b5a0e8425384ab061200bc15c80a503514fee06c80d70f0e194438753f9a54e02dc6cf93c51b42062c0d380d901ae034406587890f0e4e5c1368d9d00620a042558db51b5a194435d8db6a60b039c9958ddaa573) (q (ReplayFast.packedGroup 6 0x37cc6ec8e2b27e30e9c2b98c1e979713540ee805700f602fc3ed88a311061f6445b88150f2608040fa83c3255e096c31f832d27fe4fc45e58de50ae604fa9ffc63709aa077406c80d701a2032c3c38e5f1cba388c2b9829d0062111428885c2a7e32f2c1d393f1027d2f2e03d84d50f12307c5e593f18ae638fa4bcc793265208040fa83c309aa02dc0ee80d701961e1c6de8dc71b72370c6e08277074e0a744bc822d17954f363c99329040207d43e683c309aa02dc0ee807d279a36f46e38db91b8608cc13b83a717951f3626a9367016e077406c80cb00ae1e243c387cd034e36f49f892e91b824d9405f86bb24a212ac3ec931b1b960f1c1e988b71b92218c9ff53f1816e077406c80d701a2032c02b8787053a4f3c018822d1aca36ec03c803704e602fc95787d50c6e18fc4638dcb105f1f0441747cd89aa4d9c99481f503ba015c03d80bf0faa231c3e087cd1bae361c6ea47cd89aa4d9c0ee805700f602fc3ec88b710c64f349f787d5118e1f043e5932903ea02dc06b80cb0f0e4fc4a0185731c560a649e7829f0f9a35e2a01d367265207d471680b701ae1e543c493cf03ae29fc0d88d871ad54fc63ca87891c26381c2b993cf03ae35b40d88a7ea7df036406b80cb00ae1e243c3847f095600c41e383d3053a3894703935327ab18fc9ff53cda65208049dec3731cc14de631f8e14a6cf4ca40fa8484a55f4abc12e5329800236ba982c57324931aec6854def81b2035c3c393cc9b2b00041018dae909307744244bcd8f121e1c26784d327e120c641882609093205445b884907252f2e167805701d202fc3ea87d9118e22dc415881505f20974373932891670b0406c80d70f0e1c3c38586370e220974418d24905f100d60fc82051bbd000601a80011cc120be21f844700dd20b609c850c85ef233c45987308003000409e80d70766379a01ac035000204f405b873f0e660e1c199835705ee1bb44168ab904e63802416c333059a077402b81f927721fbc4518817105a09cc6ea46ed9ba207e46dc42f786662f341c3813d016e16dc10393f70326084c51b4035800204f405b80d901ae032c3c4873f0e661e1c6de8dd7076607e41ab8e0d1c3200d409f85731c2612ac018829d277904fe1c493f6806b00046eb81f91c324cfc06b813d0766383405b8dbd00f6077406c80cb00ae1e243c380351c3a1c2c388813f1c0e0a7414c8031053e12ac709857304be0c0c70480e905860bda12fc789183d04fe0008dd701ae04f41d98e0d016e0dcc6de40358002375c06b813d0766383405b8dbd277a00046eb81f91c32035c09e83b31c1a0b4499f80b71b7a01ec0ee80d90196015c3c48787053a0a64018829f095637bc7098573183e382c1db8e0901d2500a000cbcb027e385410280e7016e077406c80cb00ae1e243c3825f0dda20bc01a8805100e22dc45187b10f8a1fb440a87db10620004035827704a2093c6e18e4500f6040405f8013099a0f1c9ea400181ce077402b80010006050c6ca827704a2391405f851b099a37e69978e3e9b2b37cc002800101ce077406c80d700ae1e1c16082f9017e097438886eb0e163a3201ac6ed01ce077402b820d035a36543f487ef118e228c3e0882b0fb6205c95c806b006a000400280371c82077406c80c501ae032c3c382c105e60be405f825d053e1c4437580a70e1635fa6cac1dd01ce0834108879304be0cb41cb82090dda0f1410280b71b2a09dc6e18e45035e177c6c581751c8536560ee80e7042220bc10280b700ae36ec08081431bf23a22417c6ed01ce02dc0ee80d70196015c3c382731b0e1f043e288c7116e1fa4402882f042208346ca8dc305820bcc14f82a1053237026cac1ad040a077408081af0362050c6fc8e451afa365416082f3053e360a6fcc7890b722bda376c25f065a34fc72a425f816e097c0ee8d6901ce015c08093b927561fa40d688c70dda1f046c38df3076237d26c3c05704e600ec0354bcb9cc207749828d8701ce035c0658787059a003c1398bcb05322f341b98df0979b02dc6e74bcb9b0e077498280e7059a003c139813d0e7e1ccc1ab813f016e36ec0ee80e7059a003c139820901b2035c02b87890f261e1c03d810127724eac3f781ad11461bb43ed83c3060602fc38581931c0a2f2c3748bcc9b0f4c1405b813f01ce035c6de8e0d020237e49d58d871ad94c1605b813f01ce035c9828dbd1c1a37e46b693671b0f06b40d78d871b064de49dec3731c0d4de614f8057279e38246f782c304fa00ec179806b268620ba9b3cdf91ada02dc6de813f01ce077406b80cb0f0e0834403838f06e6228c703883105324f3c14f8e091bde09f41794df9816e36f403d813f01ce077406b80cb0f0e06c4106880706e6228c70387d105320a7c01b8090827f0e8409f832d072e37e4982c3331cc14b9606b80cb0f0e08b41199378a537083c28885dd0ba137e61d0813f065a0e5c1c48e0c827f0e8409f86ed1c291f3601b8df88ddb02dc376825f9b76039c05b81dd01b2035c02b878704e608bc00787f1059e22146e9881904bd1bb60ee8d690f9a039c02b93b90fd2231c3e086ed1ae637cc01b827300d535a607382770582003a376c05703ba4ee43f788a3102e1fa446387c10f961f3407380d901ae1e1c6b486ed001e01ac16780050076381412fc25f1cf318dc38746ed81ce) (ReplayFast.packedGroup 6 0x10a47338e23059602fc06c80d701a2032c3c48787095639941e98e5a868f4e642148417016e00049e292e900ae1e2439987870e7a064c0c78347041207d40fb81f91552369c29d8e231cce146c1658ced0d761ba21a3c347040a10a41a392b10402105c00093c50f121ccc39e853b103a4fc61658da11c62360e28d8cee903b0d1c100833700024b8c6e380b7278a4ba40ee8057017e1f6445b87ed1b4a35f428d8e56868f06b49cc8dc7085202dc00093c525d2077402b8e231cce377c16581af036202fc6c68d750fae360c4648df7053e1eb440e8346a73302dc00093c525d2371c0ee805708524b9c05f939927df371c2148001016e036406b80d101961e243c3937b095639941e98dc8a7d34f145e553db86e64f666ec81af1b114e661b98287000135f602b81429af3036406280cb0f121e1c25380a91af215cc6be538387420c229bdc001278a02dc9b2c1a726ca374a9b3c6bb09254c1605b8001278a37040ee80570406368497593b8a5df1e242b98a7ea5cf0b24a034e658fb222dc43183c70062015c22694010849391e19682669b8f10a46cac4d31d1910a600093c5016e10a42688e891c5a373c5e6c205277910a600093fb08523a2a3d5c5110202050a214c0d903ba00049e280b725d2035c3c3870f0c6e10a42298e2d059214741408dfe88530cdc00080b70852371c9718dc4885300049fd8e8b01b21e1c06b870f0c6e077402b84530f562aa45e68ddf03ea369c0808428979b0cdc00092e303ee3772554c0351cc607dc6f547ab8f56081473047ab866e00043d58e6325c6395a3d5c45301b21e1c06b870f0c6e07747308201155204043d54aa984120cdc00080b7040e212e9718da48f57015c2144337800202dc0ee80d901ae015c3c383371b861eac71c8201040a00246d18e450e1e4fec37681010c6e391c71e845309a210a628d8143247e10a23d5c001278a0cdc70f80b706e6370a376c78728110cde00080d901ae1e4c3c383371b2a1c2a2e1c28308a6147602b87aa86870dcc6ec433780024f1400487cd068602dc02b884b27b6015c05b8001068600249e287cd10964ba40ee80d901961e243c38e651c5a1aec19b80bf0fb222dc43183731b721bb46e681f524a212ac6cc8dcb078e0f4c28d939908450cde3c48787179a1354554432f866e0cbc909451987e618ca1b8c1010ae61ae435a81990b82170c1b8859d0a3a14649094e65a73e2f2e1b98e2c9553134c0fc8bca943b4944740484ba78a4ba43c48787006a377c6e38e671c46398c0fa8da702024c14374c1dd27d202fc3ec88b710c61e243c38e5f25ce49441968e5d0727146c99c434780024f1471180b725d2036406580570f121e1c01d823100260a3c1e386bb26f50d0e00093c501b2035c06587890f261e1c10492ef0e1600241e187cd143a4dc41c983a705e2399c7118e4b0e2a39941a1803109560ad472f86bb15510d0e00080b71b8e4f1497481dd01ae034402b826904ce195419683471cba369c269834287274bbc00080d90f0e035c38580090f2608241e18a1d26e24f143e680b726ce4f6c05b8001278a4ba40ee80d901ae034406580570f121e1c37492a504fa0e4c13393f926ee00c435d93d8872702dc00093c525d2077402b86e9017e1f6c451884b065a0e4a9b3c0b700024f1497481dd00ae399c374936725491ba63c386e918654dc617582ed158528763c98209000203643c380d725de1c2c00483c326e230dc9e28787074e0ba450e8e22a6e300049e280d90f0e035c977870b00121f343c98209078630dc1d38e672706133c2699370a7070e9c05b8001278a4ba40ee805725464d9e13e8df6a5df1e4c977872aa61f4c3c73d84cb1d094ca673182031b4d4bbe00087931b294a863ea80be9b2b4fec39647cda58e0b0c71140019c2a365474492ef01b2035c3c387cd0e1e18dc99481f5016e077406580570f124e0c0008db901ce2c3c950829d006208b425592af00fe3732950d2e91b8208cc9574b0f8f121e1c26684d1161d000699481f51bce01ec9c192ef01b2035c3c387cd0e1e18dc0ee80cb00ae1e2439d873301ce00043368667082e4944950822d000a08cc14e9353099a24ca950d2af1c07133473e400181ce01ec9c1800125de036406b87870f9a1c3c31b81dd00ae380c11792af27de37bc7454e0381ce01ec9c1800125de03643c380d70f9a1c2c38881dd00ae380c9f79367017e0e9c95082f8a7df036406b87870e1e032c26684d1279a0e9c459822d04660a749a953cd9c8e193c71e538384ee09cc13d93678f9a3904701cdef1c05000697780d901ae1e1c3e6870f0c6e4ca40fa82011b2a00040ee80572706377c9728e6300f6039c9f492af04ee09ec71c8def1cc94bbe99482011c2a0b3473047cda65208043e692b9a5720b3c1688e0ca57338741668e668f9b1f3474649798076091a3e6d367265208046ca80b70f9a38647318dd112f20dcc7184bcba5de3a024bcc0b71ba201ec0ee80d901ae034406580570f121e1c14e8031045a12ac7008e8104e600ec26792af017e18dc31f87d51cee231c41747cda6ce4ca40fa820103ba015c3c4879309aa1f341e193cd12f201ec05f87d9116e218c9f78bcb1bae383470993f11c1137ce1d38c1e979737cc95c8bca9be71e4c10081f50786035c06587890f0e08b411792e5053a)))) (q (q (ReplayFast.packedGroup 6 0x36c15e82dd05a612ac2148e0d1c720f4c31f80e904ee147472d43359c5a02dc3898de1092200046c6833525720b14167839b1c120ec470543358f121e1c043829d006212a42568299053e1ccc928873b0cd64fcc0f5807b00ae02fc3ea88c70f9635cc6bd84b9279e0cd2712ce151be318fc73a4de1a562399a389c2870922021c3c487870e26036c2558031057a38b4169829b1bc203a47204de1816e1ccc3c387890922494439d866b010e12ac1e984a727e607ac03d8057017e1f5446387c11b8e0cd63ca8793098e1cac05281930f0e0cd26e3c0571c3a39ec7248e7104ee00f4226806e8e27363414387129b1b03a40708e2d1c824f3c6bd4713816e0e1c95c87870f121244928808727e607ac03d8e8d1c5a0a6414e80310952064c3894d73806e0252389c4ad053e015c05f87d5118e1f2c399873b0cd61e4c3c380971af64f3c052872b066b2a7454c86e7152908de05f87dd110a22943ec88b7102a4abc13086f5046e0cd438992129a7709dc9a8482f80ae1e1c042939b053a384c0118031045a0b3c6fe80bf04e600ec3ea92af118e18dc417931e99db4d0c40f45c381d2132c2e1484b84f64aba3d9c05709a21ecc4254bcd81d203846b9484b80ae218c40a8425089a383c71d823304ee097228ec44d0a391f7e11986e984ee4aba248c5731cf902de74480b7256a3982242c2e51cc10dc6042878705be0a74018878909b612aa05bc373016d0cde16f8e2c816f15cc3c487871cfa021c26d84ab006238b416f829c800302dc0008dce832f14440a140079d22146c6db4001800e07dc00093c5006b4ef47164007890a000405b80d901ae1e243c38035000e372c92886ed26f5001e01a80b700024f1497481dd01b2035c02b8197000e07d40fb81f91c4a33b405f87d70fb6232445187f7110637c4376837103320cdc37443718f0e1e246f8925106e238cc1b992491cbd0dc63c487871a76388c9a98da11c6238d4685837f06e10cde0cc81010921001e19b8bcd000d12461b98da6866f212c06b80d9000200d400382051c4a080c9e28de11b8d001e00093c5000e212c06b80d9006a389495882cb066e4b8c71040079096000419b803519da065c05b93c525d2077402b80bf09224b8c10092b1016e00049e292e903ba015c05f87d7119221bc0cb87890f0e1f7c6c69251000e004408093671b59001e6c687df0f0e1e2492880b700024f1497481dd00ae02fc3ec88b70fda1f5c464886f0faa231c3e081971b4a35f4288800726ce3942003c0d901a2015c1e38007087a111c0364d8d806a39323efc001278a3882248c7db1146220c3eb88c910de1fdc97481dd0f121e1c10384910332004471683731cba399c92893671cbd12460ee80c501961e243c381ad0fbe38cc1b98e5d1bbe49440d781b11cbe36346ba86bb009a124425680a89c670dcc73347df8f1237649ec8e310b82082c9c38c1e868f1f7c05f4197806a00049e2819703ee07e42148373068d36a66d985731b59065e01a800101b2035c3c487871b52081471281971c66399492886ed06e64dba73bcdb7099e36b2732c205006a00049e28df09c674f1471386ed1bc1389671282c9059639743768e669c4b4f147118e270dda4b9a0cbc0b700024f1497481dd00ae02fc6d481931c4a1f6445b87ed0faa231c40182050b6e07743c4819706e64a6c6ef4e258fb222dc3f687d5118e200c1028001278a388c9828dd89be3389c1b98e5c9bc34d4c2678e349b8f02dc00093c525d2077402b80bf0fb222dc3f6803501ae03447138dd91b424ee46f8832d252e0a0413686551c6536a601a80b700024f1497481dd00ae0d1c6768da9040e371c95882cb017e1f543ec88c7116e200c3f681931bc236cc7328dea9bc3064c00093c5006a0d1c05b8da9040e371c95882cb19da4ba40ee87890f0e15cc6f092511bca4a7c6d64de1806a02dc00093c525d207746f0929f1b55371e19b8001016e081c971803501b2035c3768e4c9b53000401a93c5068e08041b9842899db036406b87890f0e20749f98e7728162872425c0350002036406b881d8dda39d2214c7890f0e397473192510ae6397a1a3d3530ae638c201ac0b700024f1497481dd00ae10a46e380351ba637049f782cb017d00d61a380348dd304046d04347903a4e64214841700024f143c487330f0e1cf410481f703f22aa47118e670dd2369c29d851b1cbe1aec2b98cec806b0d1c40e93991b8e10a405b8001278a4ba40ee8057006a212c05f8e25082e1e24399873d0a76081c9f892b0909720749cc8337016e00049e292e903ba1f5c46487f7033204044258da6806b0d1c40e93991b8e10a405b8001278a4ba40ee8057032e00d405f8da91c4b081471182cb1ccd36a600093c5016e077406c80cb00ae1e243c3820725620b2c6d08e310a3615cc6be8e2b0fde12ac45183c707a62194211844d1c4900d69cc81dd0f121f543ec88c7116e200c3f68da90b6e081401a929ba6524a6c6be4da98fb222dc3f687d5118e200c40e8337000202dc0ee8057040e4b8c6ee8da91ccb083496f93b89b5320746e3800101b2035c06880cb0f121e1c6d985731b5a12ac73283d31b5120769cc8dc7085202dc00093c525d2077402b813d04024ca47118e67059602fc3eb88c910de1ba497b8e5e8dd302dc00093c525d2371c0ee80572732) (ReplayFast.packedGroup 6 0x1ecc418807b00021e243c38e151c8239d4248827724a2079c73e84cf26a24d3c71648318f661e2405b80011cf220c23d9c4270dca065400287890f0e39743d9925126dd109e0ca8789016e000473c85d70bb600146f088691b1a385472082c1084d36360028e6090d31e543c9823525ee20d629286028f674ae43d948318bae176c3ca873f0e661e4c16b92cd07360e7c30183b10a4e0d523d9c195016e1e240008e790bb61444002807b00ae397497d8da70202079c242c0bf25da050a213c00100ae1e4c3c382e507360e7c385870f07420cb4388872d0c6e19b432793cd1c2209dc41841959cf200143d981951b1a0af63c98787057906563d98e79000a02dc03d8057084e378426992491c1e218c45b87d9032a02fa213c7b30f1239e43c38e3310d2132c213844d1cfa021c25583d31cd5109e73c87b3016e1e2400085db0a2200142428e330002015c3c3870b0e1e1c4431b8e611c2a3904971839b04ee109c1d088349c6738541608e4090d31ecc05b8789000239e42ed8511000a015c3c38e6105ca0e6c385870f07421c4431b92e31c2a39042158277106b21a417c884d10691ece00287b3082e39e400280b700f6015c11a8de109a64a6c9248863116e1f6405f81df25ee38cc6ef52f7a59a3982924d24925c70f1c1e58e7d25bf1e243c3929f810e12aa94dc2cf1c29492626987890002176c288805726f210aa73cc0b71aee001405b84e11bc2137439d87331cc239e472080091c2a19ac31f921384ee2c3273cc00101b600147308e6d87360ec472a4e0f858a0b3c7044005800a03a40708e411bf70dcc4bc4dc78d763a326bbc4dd1ce934de03182d501b925e66bd83351c5908d639d87330f0e08d2425c451089a39b2376c2e30dd91eae328936287330e64248d3191b5d120e02b8637255e09dc13d93cc874739ec97d8db6873307a403d8482866f015c3c3870b0e1e1c7c31b884b1d150af6171870b0e1e1944396423585b21c2c387871f0ccd00161b9800483231384746400583d202dc03d8005032238b41b88d95265d06463c4800109b2176c28880870f0e12ac1e983c7006249441c380571c5a4e6c1b8829d25720b4c05f87d50fb2231c45b87c110c6371c0c889791c21064602b84230856113431f8e0e800b0cdc00284cf1cf90016143833705a201ec0f48057017e1f6445b87ed016e00043c48e2d0322001411b82351ce64bec26e8e791b5908d605b81e905a201ec02b80bf0fb222dc3f682370aea15c411a42378002015c3c48e1125f613746cf87ab0bb508d604282d100ae02fc3ec88b7102a1fb43ea88c710560e1c00087890e7e1ccc3c382bd01a6036c2ed851112f24bec29283571aee09dc1cc829b053e0bcc17a83a3248e1b9c9578261046a0ccc69b823687331f6445b88150faa231c3e08057006208b412e825b0c6e0ccc1cc8d9d088e12426bbc05727ce051c6d149798faa231c3e08d871bf50af604280010f2a1e243c9878705320a7414f8023045a0aec15e84dd0bb6175c06e852501de180a15ec7d5118e202471e8dfb04ee25e2002c2d100f607a402b80bf0fb222dc40a87d5118e1f0420b82bd1c264c7c71f827704ba001403542bd80f638541e5808500ae02fc3ec88b710c600043c487870c7e10ac28885db01b60a74720822d0dd10646042807b00ae02fc05b80010f0e0b4c19a8299053a0a7c011822d032235ac15e8e729ad71e543c4879309ba176c2eb80dd0a4a03dc30142bd8fae23243d687d5118e1f2c03d80571bf635dc01d82bc832301ec02b80bf0fae23243d687d5118e1f2c6b5803b2426384c6b683cb0321484e02b863f04e64aba6b5c7d711921eb43ea88c70f9601ec02b8dfd1ad60f2c01b81918322024219bc0b7066e3a3273cc5db02020ccc28893389ce31f5446387c11c6a02149cd8e1d1b0e381219bc287000213840f48d3b1c760cdc72d92fb1c9a381c70f8da11ccf09dc732c333001d396e73a84cb1cf938ee16182cd1c110cde0008d3b09c207a403d80570f0e02fc3ec88b710c6205419b8e5b1c4e38ec16f8e789cb71e2427085db0a2207a403d92fb1c9a381c2418da09c9b1e4c3c382df0e161c3c327872c9c77015c3c38e111c4e38f404282df053a09dc116825c866f1e2400084e10bb6144402b87871cfa0f2c2158637066e1c3a69dc78909c2176c2eb87950e761ccc3c9878705b21c2c387871f0cce0194292860301ee03740428e2c890704041999338816f02dc744433585a64f3a15ecd730122120c0c8c191002502de19a80b7057a0dcc69d8d8d8012398269dc335057a0dcc3d9ce610e274b8c72a4491807601ba214c0c906210af619a871306e60af40748e6105ae390215ec0b709220cd438983731bc2021c3c4878701b612ac1e983c7057a49449f981eb00f6015c05f87d9116e218c21482d71a761ecc31f933c885302dc6f08057085238349ea8e5a8e271c4c6c68e3981ce03a47308e411c674b346f34d3b9cba384469d8e3c9b1b02dc9f9807b03d60cd43898de10596015c05f87d9116e20543c387890922494473a82cb0002015c70a8e61046618fc1cf832d04c51c4e1b983348a3b0f4c07884c6866b02dc0008713066a4f1471182e1073e0e6c004832d069e0e849668da11bb204040c993aa866b02dc3898de10922021c9f981eb00f61e243c38e2d066a)) (q (ReplayFast.packedGroup 6 0x1c4c00281a700021cfc39e930f1afe4a9c24583570a760b4c164807d1a761aec98f8e811a0a36b269dc789010600040d580fb254e00140048db7000e387419993391013039c070880889171e543c4848a8fef00149b24713850e00140d387890f0e35dc0048d3b278a4b9c6c187f71c5a1aec3894d8381aa4f146bf92a70f12033c00081ab005a03ec6bb84c9272e0cb41cc8e891b5e38b428d807d267135fe0028dce9a7700146bb800901b6033c14380010f121e1c95c8d3b1b9e4a9c0d5802d01f60a74996839915e135de06d80cf000a069c00087890f0e064426c8dcf1cfa06ac35d802d053a38b269dc733050e1cec20b866b000a1cf47468dcf1c2a3a2431f92a71b5e14ec682c51b19ed0b26399873b082e19ac1a782c895e3132400281a700ae0e4c03e80bf0fb222dc3f68a1d0d76384c4088dac943b015c6db88111c390e4e26480db019e015c1c98e071b4201fc19980bf25da4d2a4bcc1ed1b6e36b4457c6bb1b4120461998140901337b40e38d7e869f38d431f8e068593381c6d0833317c10a1e73082d9000a00043ca8789115e0a1c00287890e661cf427084df0592373c40492a712f236ba164c00509c2002426f84c901aa033c1cc82d90002015c3c4834f1b9601f416492a7035602fc6d580fb0fb222dc3f6814110220ccc70849798a76360a143ce6107320b6400280010f2a1e2414388af9b9e122e04192c50356008408288af01b90e66002800101ce03846f38d7b038e373a143c00509c2002426f84c901aa033c14382c900fa000402b8789017e1f6445b87ed073220446e78809254e06ac2458dae9023001400080570f12372c95381ab1b5600b407d8141065a4e5a245c0fb0f550e66143807d0592001427080090992015c05f87d711921eb426f84db019e0e6470a88111cf90e6603e8005034e000402b87891b96384473981ab0466122c07d8105002600e46c74287850e0e62457c0f101ee076a211c423259e1f021ccc2d900021e1c1cc82350e16019441a8e2c873322bc16c8005019e136c27084df07320d3c1c98009059a2042457c0e112f1204603f84c905b2001402b80bf0fb222dc4318dcf1012363495393011b5d0d3e00280010f121e1c6e5834f1c4d0e6600280010f121e1c6de834f1c0d0e4e00280010f121e1c6e68e2b069f4bfc0d5400983da07c46d992a71ba1001600280e91c82002400280e707310be67068de10f121cec39987870cd6397431f8d04816f22bc42d8859075d002600280e101d239046fd8e60800b001405b82f91b2a0d3c00483931aee38523eece3f099a39121a7c0b705f236541a78787099202ec002807b0f12390415e8e1504ee492c1448af0869f0d3c720425f827e097a389ce7524a239f21c9d2f91c910dc626483711c9a396a17cc0b7000a34ec6ca82f9143a1e2457b434f9c5a0b7470142f99b2a34ec05b800105ca0e7c70782bf05f20cb403d8e15069e0af46d78713101204040f3839285f334ec70782bf00023654172839f065a0e6c1d0807b00ae1e1c13b92a91032204444288c70fba20ac05f82f903d61c44404870a9c1f36541728d3b1c0700041cf832d07360e8402b87871c5a02149cd92ad053a385414f822d04ee0b0496b4d959cc20dcc1438e151a7600146bbc78904ee2bda179c085017e1f54463882b0f0e0cdc957832d045a04fc14d829f05e534ee05b8e40943b09dc99e48699c8a146c6d148338f123432417c63726e51fde746871389be39d205bc0b70e261fda404c4e11d111fde7308373050e02da3d5c51b028502de05b82d7000239b21ccc00105ae0e6c1d892cd1bb90cde41980be846f0b1c95440b79cc2001400087890e7e1ccc3c380b7046e34ec6ca8e7524a24bec1ab8e771c2a0ccc5e7423789921e243c3823727e63a4426984cf143a21a211bc4c90f121e1c11a92511c063a2205bc1e900f6000402b80b7066e34ec95c80bf0fb222dc43187ed1d1a492411b80b7066e07a403d8057000234ec95c80bf0fb222dc4318e8d24921e242ed85110b6e0e6219bc0050f121cec39984dd09c206446bb87ab1c2902de70a81e900f6015c05b8337257202fc3fb8e8d06e61e1c3c49251082e07a403d8e8910124d4c169882e9013019400280010f12275c40480dd05a638b2404c18b0f2a03c407b89791bce075c0d892ee8fef001400087890e761ccc3358869084e1fda19bc0010f0e08d416c870b00ca20d470a8e2d059a08cc19b40b783d201ec02b8787019e036c05b92b9017e1f5446388091c2a0dcc7168979053a0a6401b8dff045a0a7c13982468fef0dcc73840b781b607a4002807b0002015c26d84df1cfa3a2470a8e7507960b3405f87d70fb2232445b87f710c636349808425085636bc2288511016e3a1a6c6c7870c6e18f4383871f1d1521be43088c910dd35d604282d301b935b604384a69a770dcc69d48698f121cec39987871cf619ac6848d0b13aa1b9c1b98d0d1c4e0b4c41ac787010a0a64418c30501b902de0b180b68f67381c19a8d6c8f5719ac213c63f1a1106566ba83351c4502de06a873f0e6602dc0aa816906a102de0f480db019e01ec3c3802d01f6040c14e93db033100160028e39016e1e1c73c8427032a363417080090f561c3a0cac1950f1202dc0008e790bae176c00292f70f2a1e4c41a8e74884f065405b85b7084e) (q (ReplayFast.packedGroup 6 0x21744f64197800a00046e98dc31b9a372c6de807f099e065c0f6800925f636620cbc0e900ae02fc3ea88c70f8203a40028d871b75001e1318145000a069c14393c50fee4a9c24589790fee4b9c20b930f000e39f43c48083000206ac07d92a725ce00140d3805700fe0cdc05f87d9116e1fb46bb81970bb50b261d3820c800f1fdc3c48083000206ac07d92a7082e4c3c00281a700ae0b2403f80bf0fb222dc3f6833707261aec00381428727015c3d58e30866f22bc6db42c980ae38ac6d68e8100fa146c24242bd9c7e387c35d8e48850f105c1318145000a0a1c95382bd001235dc28e42bd828a098c95c82870f12020c00081ab01f600b439992a70916105c39e82bd0732098c95c8145050e020c953848b0f1200040d5802d01f60af420b930f00ae109405f87d9116e1fb42538263028a4ae414392a7084a1e240418001035603ec39f873306ae122c20b930f05920e4c9b5829f066d109639e8733082e14ec39d866b00fe3a146d68e81263e146c4e0433784ee015c69d92a50c7e0e2419b43939c7e4f9c6d1886900fe4ce2164c28701064a9c2458789000206ac01680fb057a105c9878057084a0b244048e3f00fa08cc98f86e8857b1e1c06d829d15e10a1e20b87330e7619ac0028dd31b7a18fc00292131b85098e0a28287057a0e4c000826303da07c42484263828a0a1c1c9871301064a9c00087890356041407d80570906176c28887cd1b3e050c3f488c70f82098a3e6c2870f12000424185db0bae05141c98713254e122c55a82df1c761e543c98e4104ee1fc42928603038e0adc9928aae82930ccc0a44263828a098a241c145050e0e4c3898083254e000424587890356008455a82df005e38ec02b84831c12381c70893eb1c3201f43ee933f0c9e02fc70d87d505064afa241c145050e0e4c3898083254e000424587890356008455a82df01f600bc71d87cd04ee1f7c3f887dd090639946d647dd8f0e1f7438247f19cca36aa3eec7330f261cf421f84450a6a11943964483846601f402b863709064c0c26688191b66221419987f08f9b051471f8e3d27ce368c3ee807f26721f342888444956b38ec3c987870e1e1c2c396866d0c9e4f34708851d10cf399c6d547df9cca36823e6ce1f0fba08cc24147139c76001400087891b8637346e58dbd01d209dc38985db0a5a36640f68e648e2700146e58e4d1b8208cc0d3807f1b8609dc07480570f0e00246e88b0f09061c14388828925450e4e1438145057a0a1c20b8d7f254e14740a2848b0e7e1ccc71d835707260b7c2128e3f0b87384c7338dac8a3b001400087890e661cf40f681e30012366c2ed85d70be214da245c00101ce03a497e8bcc884b0f2c265807f1c761e240418001035603ec9538057017e1f543eb87d9118e232445b87c10f5a1fb440a84250916129e6cf93350285122e3c48083000206ac08280fb254e015c11980130072362c6c0827706664aa2212c789010600040d581051c3e36249908e0687271e2404180010356008401692a7082e1ccc3c3873d0e1e037414e863701be0e4c1ccc5db10ce175a1c9ce3b082e0014399873d001214ec1c98e3f1c2636b474082770a360ccc55a439380ae01fc2658e2d1c2a1f7c7204287828a001400080570f121e1c06780d501b6132427084df073200246bf92a7035600b407d8105053a0fa41438e3d1ce636ac6c7807f017e1f543ec88c7116e1f043f693210282391c7084287828a036c3c380cf0f1200046bf81ab005a0a741f4800509c2002406a828704d218dc328839287d34b1c3e68e1e87273a2c7168e7d1c8201f42e1428781b61e1c0678789000205146bf81ab005a0a7408280fb254e001427080090732132402b8e3b072601f405f87d5118e1f04131c3991c2a364c9908e40828b398414380010f2a1e243c38713028a4f1416a848b0fee021c25384ab0a3a34da0a2c713000a00043c4878707d2051404392510956372c01781aa828b0fa414392b90e2600140d3800100ae1e2439f8733084a020c95392c50356122c1ab81ad01f6041416982630bb614444f68d050d76384c6d68d91066600e443181449a0b4a9c7158da103da21724f6cdb71b2e07b401c8a1d10c71fa4463885f8fc2046a131c2d30f12020c00081ab01f64a9c00281a700ae0024404885d26a6384c6d682330666050414487ef164a228c17e881717ca1b9c131485d8f12020c00081ab01f64a9c00281a700ae01fc26786bb1c0e368419981410fde228c3ed80bf01ce03846ec81c71ae1202600280090f12020c00081ab01f64a9c02b8e351d22287403e93f30fde228c3ed8809017d109600281a70002015c6e58dd31b7a37343fb806500fe133c042833505a620d46b58dbb1aca0024117827301c24abc3738b1687d30a1c38980050002015c3c48787084a176c288886308fe021c25384ab095a00bc1e383d3252a37246e9931b007a1134269842b10be231c42e83e890c71c4c3c48001084a176c28885d7082e0a1c95c87330e7a218c95388678aa614da431c417261e001402b8dd31b7a373431f83cb085636ec433822f04e6221440c825c884b1ccc143873b082e19ac95c8713000a000402b87890f0e0024682847f010e12ac01783c707a64a546e48dd326361134269842513da218c45b87d9073202fa682c733050e1cec20b866b2572) (ReplayFast.packedGroup 6 0x37427084df2612059c14382df0f0e021414c829f000235342ea92cb26920bcc41792a281772f2c16f8787010a0a6414f80071c7607a403d80bb1c2638fc6fe8de500b609c41d380eb06e24a9205dc793000e1e1c5e5808505be0a741168023003602ec06280d90e1e1c2c0a28431000235346a4932b2692016c1d388b2828b008c00d80010f2610c46a840bb8f0e021416f8299053a0aec1168023053e38ec0f4807b00020dc405d84e101ba03b42348d50817738ec0f4807b1c8211a407680dd09be4c2470a807b03d238ec05d87d9116e20543c983c30e7e1ccc0a2835704be15cc0cb8e0104e2096a0a2c07b03d238ec05d87d9116e20543ea88c710561e1c24186370e0e1c44245857302ca0512245cdeb1c0203ac13893fc8907097413881651be911a60008d4d1a924cac9a4805b074e4a92219c04708631cb4213c69d00e910960bb8e5086a30dcc7154167800235440b38e44869f1f6c05f42f98e7e1ccc72282bd8ae6051412f816506ad0a1e74481678ae605dc0a2c73f0e661e4c1a883bf04bd02ee7208de71d1203ac9f640079b9e001c730406f808e031406880cb0f2a051201acd5502ee392a003c06f000e035c06580010e7e1ccc3c380351ab2384c0b383571b5a0ccc1b98e2b053a109405d8e82806b001c06b878701962f2c14e8795066a1cfc399816706ae00d4037873b0f2601b426184250e4a198c2134167800e07d401a806f018a035c06587930f0e01b45e5829d02ca10941e08725062100d601a8e7c817737f413a8ab8806b001c06c878701ae1c2c387806f018a034406580010f2a1e2439f87330f2602ec1ab8bcb066a0a6414e83030036097c01a81f903ae0af40b38d4d00ea0a1c70542bd84be064c51b4145828a02a2143c17d086a4e8a0cac5670c0502ee00380d90f0e035c3858def00de031406880cb0f2a1cfc39d873303ea080c5e5833505320a7431781d70606006c036816500ea0d440ac846304be35842b98a8f1d1e38043108e6e80df01ec00381dd01b24c2411a930f257201bc72f8e0d1bc2397497283cb0c7e02ec6d38101050e1aec0ca8df70082004c3d688c90fae218405f930101c62aa2143c7331c1a036411a8de11cba18fc0008d550e7619ac3ca878705f215cc0c98e631522392c0fc826382e2075205dce0d01b208d46f08e5d0c7e1ccc39d866b0f2a1e2409e81f52652377c2b982f90d76388c0ca83350362075c53c406f9cfa001c06c82350e661cfc037835704c6022419a80bb050e0dcc3d9428786660dcc6d040bb86e602ea131c7330e7619ac7468e150f2a130c0b38df1050d01be00380d9046a1cfc399879303ea080c037816506a20f0412f80358ae63a22003ce61000e00d43c3808505a60a74011801b066a1cfc399826300da03d415e80dd06ae0d3c2128e7d0f261c943ca84c3084f36bc7468261050e4c8c3738be4884b03d4011801b084711a403a434f81ea10cc03a42bd806a02143c382d3053a008c131802d00361cfc39980f502ca03741a88155086201d2131c007006a1cfc399826306ae39f43ca833509861ccc39d866b1d1a0af40b38e14857b3894143c7890f0e2f245ee84871755098e03681651ca901be399873b0cd600043c48d4d1abe355c2ea8426800f373c01a806f09be001c730406f8f0e0214169829d004620d438540078f0e00d404282d3053a001c036806f1cfa001c399873f06ae36bc744857327ee09861998e1480df00b4011873f0e661cf40b2835100de05520d3d3130129065e2b98da9066638620b3c3331b5d051625f846300e902ee39d87331c4e19ac1a78be0806b00d46e7406f82ce14c2036c0011ab500262b98e5680034ad4000400789c208d2002d3b527c60ec41aa40019cc2051400287890f0e001c928806d278a0fa4000800909b214749538dce80031e1c3c492511cea1e1c3c480870002015c0378d7f0356122c01780fb0956132426c80bb0cba02fa05dc0570fb222dc3f68daf0f563a22037d2a71afd01b63c38789000e49440a280050002015c03680b10176002426c85db25be147428883c707a64a9c2938dc91b86372c6de884b007a09dc211806e80db051471d87870f12001c928847f000a01b46fc8dcb1c2203a4953886680db001c3c3878924a2021c000873f0e661cf46bf92a703560d5c01784ab09b236bc70a8e890a760ccc28d8bc4800f00140d38263032e4f143fb92a712f239f41318197278a1fdc3c48083000206ac08280fb005e00b40a2848b254e00140d382bd25ce001c02b807f00da0e4c05f406d800a069c9e2833700c6015c3ea87d9118e22dc3e087ed04c21aec7138d89269600e4196806d0286111c288826701b610f2130c7d9116e1fb43ea88c70f82018c02b8d971cf600e4035806d02860a0c22385111d2619542204197800e098c0a2800500021e2495c8197254e4b1413081ed03c600246d58d9b09ba4cea130c14504c6001c95c819709164a9c13085c31bf1098613192b9028a001c0cb828704c20e4e2678e8c84c34dac03f8789010600040d580fb09164a9c02b80bf0faa1f6446388b70f821fb450e839304c24fac970806a84c301fc02b80bf0fb222dc40a87d5118e20ac14f8005034e09dc17a86e7255e09841178399866636721c9c0571b46204470442878f12020c00081ab020a03ec96281ad254e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d40a2c46d097d02fe0a28e610f2600d41e18007254e00043ca87330e7a02fc6ac8e3f1bca36b40b880eb074e05f473f81e303fe3a042fe85350a2a177c60941e39cfe4a9c6d68d9101fa01646f2935f258a06b41068805116e1fb40a185110a2a4e9474040bf806a0b249e283e90f260f0c00380bf02e205f40c8805903da084406b81ff04c203ec6c28de91bd603f428a836c81f71ccc953873d0a6a1e4c3ca85fd03da078c07583a701f50986266940a81f7016403f80830f1203ec0d481ad2591078e72182611c8903ee02c8063005a03ec133832d03c60502108c007006a1e4c1e193c507d202fc0c881ed00b2020c3ca8789258a06ac0ed80fb01da0cdc108835706db078c0a143579bd2144428a93a51bd50cde03184c901ba0b8c1c94211800e4b140d68035278a0fa40c881ed00b201fc10880eb074e4b22108c0351c81078e3f788a30fb60e620c8c07f006a4f141f487930786001c9538d9b1b460e9c10881e3099639dc0c88daa84234f143c3805d12e236ac0c88336817f01fc95380011aa24cac6a28d4900b207b41d383571a8603f41b681ff1aba133405f87d50fb2231c45b88030fda08440a08143065a16e412f436d80024a9c6a2805900fe1e2496281ad041a201440388b711461fb43ed8143017e144426484cd0bb635721abc0011a9e35440e48d41056e0a8c59c42c99cc239f40038035254e1cfc39983570f260f0c12f818b107e12241b6817102fa4a9c1978e3b00fe078c0f683990fb222dc3f6842503fe109c0d682c901fa364a213c1ed254e0cbc041878903524d7407d83330286385c28a8e18884b4a9c19780830f124b140d581ad01f60b221ccc07f017e39040758de6859307b43ea87d9118e22dc40187ed02820ccc7048dd7266e0b220f1d2a71b36368c0f180eb074e02fc3ea88c7100608441068db10bbe06b46d981ff25890db695380011a9a35446a28d4906660e9c9a48ab0832f03f40a04035806a0b540318007254e020c00087890e7e1ccc0cb81f301ee06ac0168019272e09a41a983b727620c442138d5a832f3954003803500c60d6c9cb802d252a07fc39992a70e7a062c41f806d02fa14d40b881dd01b21e543c985ff032e37946d68e7f1d0209862ef851519e5065e9e2836d254e0b546d78e8900b220746c981970a3603f4920419780b21e1c38786370322065c40e93011d1107163c393ac806b001c13092a70e7e1ccc1ab8001006a07cc96281c5038e062c41f92a70e7e0e64193435186a2097a1a1c3431b490e960008d5287330edc0bb825f00021e546a68d591a8a0ccc24384c3175d09861308e6086e30dc412f42879c421aec72c4261800e4a9c39f873306ae01b414392b9031620fc04187950f121e1c1cc936b066a0b4c14e829f005a06a40ed938902e209847284399800e4a9c39f873306ae0a1c0c58399107d0e8e02480830f2a1e249c543999cfa0db66e38e2c850f0b6400392a70e7e1ccc1ab806d031620fc04187950f121e1c1438335053a130c01681a903b64e240b8836d04bd0dc62438da506862eba130c07f04c10a1e16c8007254e1cfc399835700da03d402f818b107e1e543c9828707820c2412f82b90392011c0c1807508da12fc1b6cdaf068639f41a8c487175d0d0e1998e0a850f01b439f817106510986143825f065e12242438da503da098400181a71af50cbe02c805b1b3d098605f87d9116e1fb41308140800f001c6e742f988ce1982179c1f501b90af621a8536850f379c116c0e31af5065e2658e74800f39849f480068323137c3764167810a4842003cdcf000e39820a4c2df0e1d001e72a8007028b05dc036413f89ba19aa05dc6e71a11001e05d80071c761cfc39987930786052409f8e131c7e379402d83a701d6065c740820306ae059c6d6413f8292035c0658793000e0f0c05d873f0e661e1c09f85b704060d5c0c88299028a08b46eb8ddb1b3637541998271157108b614f873f0e660d5c12f85710aea38ec0f4807b045a0e9c075937709120a1c35c86b5057a34e46cf8b8f06da0cba15ec05b254a09c41cc8b8e850f3874702805b04e24a92116c73f0e660d5c12f85751c1234f49f38b8f074a491c90b825f032628dc0528bae83231cfc39983570f260f0c9e38343074e4ddc19b93d70d76381c0b3c333171d04fe3c980070786000409f82f91aa105263c98007078602ec71d81e900f61e240a48e131c7e3a146f2805b074e03ac1a881971d0206442eb8167100e228c3ed9357017d06462648190832f37940f4807b0f124fcc05f8c1f0faa064c46388030419052600380bb1796390409f8de71c76385407583a703d201ec3c4805b0292133c05f87d5118e200c0c881670bad064602d80850f0e036c14c829f254a09c46ff414980b603ac1d381e900f61e240c885d70bb614440b38805100e22dc45187ed0fb602fc26583a3020205220b3c5dd042104fe3c98007078604fc00087891a9217546f9413f8f260f0c09f8e88828b02143c382bb053104fe39f8733057902ee00080bb027e059c2128d58827f001c3c38bcb010a0b7c14c829d057602ec077822d004638ec39f87330f2603640fa870f0e160d5c31b8145086607e40fa80011a9a17549a48d4500b604fc12e83331091059e00387871796021416f8299053a0aec05d80ef004638ec0f4807b06e2) (ReplayFast.packedGroup 6 0x18963a586248fbb22fc43547db917e20ea3ecc8bf111d1636467858c8faf233c43a47d5919e1ff2009c8b700251f3645b880c8f8b22dc3f247b3918e4a82254c8c709511ec6463886c8f5b216c42c47ab90b6211a3d4c85b10511e4e42d88008f23222c4444731911621e2389c88b0ffd1bb6456889e8dd322b444b46cf915a21da366c8ad1121147646c851c8d97236444d46c9909a229a35cc88511491976442880e8cab228c44146219146201a255c8c90955170e464880a8b23235c3c8458f91aa1e422c6c8cd0f21162e46587908b13234c3c8457591a21e422b8c8b50e611476458873080271ec400944ab8f5a004a254c7a900250a1e0738057050d08de02d8236894f040402c92da894b16c493a44a380c64e5a248c08524b9122e3cd92608913021c25140af810202ba055c0810155099e03182668907021c2524471810e12a2234c7870d9509be031826e84d7018c135426980c609a2136c06304d90a76042829c852b021414a4297810a0a5a14cc0850531119e042920e8537021414d44458f12162a221c7870d9d11063c4858c887f1e242c7443d8f121622219c065087d055603081548153020405440a78102029a056c081015910c63c386cc884f1e1c364407580be01d20d2c0830349068e04181a28353020c0d444258f1216421f4c06508810e8e03284428733019421e400588fe00120e2c08503890e4e000934086e31d6c932436d87b248da1abc0011ab90d460008d58868700046ab43378002354219ac0011a990be60008d44858700046a142618002351a0d5c0011aa9003e00781ab225a45c416190a720e60be478c82611fd2056c8c4432f90360a3a130c0eb01fe06bc01c826085f305948c442c382c24622143d3bf00d5097e074803901fe0982108c81f116e1f1411a41ab83560844007825f20c2442c77a81e9050e425c1d382c31fbe056c8a842c98c3600ca161c0e9035e4efc990428782c24542131c0e904c31f8c990425f86e6420a11ac0e926410846007821102ca4542116c22d036206bc7a4422d9ee206dc7ea421186e6078e0b2906881771e94904400f801e46fc05d81aba0ca0dcc8a540bb842202ec0f1906120323e34072822d212e0e9c0d881e903564ea410641e383c60dcc7ff41e3846601f416181ed06660dcc7ae82a3051e078c40f4211817608448b2422d82ee4542108c3731ffe071c10880eb208d084619981ed04660b0c0e39047074e08440f1c8b703c641a2108c07d01da201440f820d051e06b414f931083c7016c3f68197039305c47e241c782ee41a20d5c1e900b60ccc9dc400fa37e003c05dd10b06e64152007c00f06663ffc1b99018801f0b3405d8eb920ca3ffc074827703da003a05dc37303d20b3405d914a832317d42fb8798828b019422240fb83f2176a05dd0191dea09dc074800e80df175c2ec84f10b1d00d69d387fa80131e5c1df4005800e1cfc3998009254e0012004c007259a1e54004833503ae00d40c8939e806b001c01a88ab25320b5c1cf80d90f0e0e5c00492ad06061c2c06581c5003601fc96681dd0402081419a829f01f60514958878900de02ea07dc00101f63512037c00705ae00d41cf82051a7e01ba0a2c73b0e66198c211866a801305149cf800705ae00d469f87890f0e342c003839f040a00220a2c007006a34fc6e28035000e051469f82d7073e03641cb87871c421aec958870b06061e241448b64828b001c16b839f040a34fc004406f8012371201ac06f0e661cfc01a814506a906463c487871a161e1c6da41458e7e05641934115909a21ca05dc0bb106501be1d28035865a001c96682d700fe1e543c383b127be0e6c9938205006a01bc08a8335255a075c14f80fb02e2358454c4115800e0b5c1d8839b018a034406593df259a1e5439f873b0e7a01b40a2804700ea05c412181d5022a00cc05483eb097d051600382d707620e6c06282b9061101be01a800705ae0ec41cd820501964b349ef9327065e01fc1c3879500de0cd495681c503ae0a7c00d80fb042205c49ae8d610fd21fb446388b70f961fe40a28db925a22aa20a2c29f1b9e01fc08081991af2121c071809681f700046a38d490baa352c6a08101008206c4071809103321f2c05fc8c70fe901be00382d707620e6c96693df00da00d410280d9017e1aec958823500de03ec6f3406f800e0b5c1d8839b259a1e54131806e81f70364993832f0f2a075c116817126ba1fbc45193e51c2902fe3ca87890f2637046ec8e310ae605f40b885fd1c5e07549ec85df14e900d600393df1b5d001e05f8e51000e02fc7254007800e4a9c05f80fb03e6062c39f873306a620fc01a93c50f12020c0d58021005a099c1718286806b001c0c5873f0e664a9c05f8353107e1e4c01a83bf01f607cc0e387950686130c1a840fb800e00d405f83a503161cfc39992a706a620fc3c983bf028a392c1b880fb278a0fa207dc007006a02fc1d281450746062c39f8733254e0d4c41f8793077e020c3ca878904be12241b893c503924a540d480d7018a07fc15a80ab03b605cc0c880fb1bb907261d1805f254e1cec399802d020a099c1358183018e0b8c03a847105f1051600383a300be02fc953879503c6031403a8211039205140c142118f2a130a0f1c0070746017c05f92a701061e543c492c5035604140ed818301da)) (q (ReplayFast.packedGroup 6 0x1e6201ec2c700fa016c40f931726864d349e5806b00e24c54264803d006e111c20f86371f4a097c7d541c781fe00e40d787fc808344f400781c72106010406280f505ae0e6c1d88f0a80833cc40f186eb04660b1c11687d30082439a3e9c1b1214108b604482d7076205c4184822d053e0a3c41187d3012200fc7f946eb82ee0ed416b82c7046605ac184829f051e208c3e988291fc9078e42c86eb03c64f7c7ce41e38402017c16b82c7046601f402d808102ca037426490a103be078c9c2834f035a208c310820d27ea0a3a375d19d05ae0b1c119805b076205c4184829f051e01f437590b290b3057c4268177204121360fb83b505ae0b1c1198395065a129c3f58309262e0a7c14741e380be01f404092bb01ba0a7c264935a838f44f442490731d72078c42c8f5d038e411c02d8333109a3f1401f81bb10ba065a42cc1e3038e411c826833310b606b442c804380b6065c021885d81fa218a42dc2c704664aec14f828f103e4bc442d81e383c63ffa42dc05b0666065c42ccfc5109b05c4834484b85b20c22179c06105e521261b991be868b08141a248478e1a1c2c419c615088520862a484e92519205637c80dc9023040c0aa4801901610421d4c03703620a1a1a2c2e524610ab630784428423475412f91de83934d14107411989ba0e62007d19d001e460a020c2a70081039601b80e11021003e1a2800f227a0b0407280eb023241847ae823305460a3c40f934310420b048308f5d0466072407581bb007e084208cc81510023e3401b81b11c5209dc0ef80eb050e01ac1d487c30f8e4c7495986210122024c10782ad0b3616443d581191fbe056c80c8bed0fd1046607f811890030b041198801006e20ca400c27710023dda417c7110d5520568b28815108e20bc74e8ead007e056c753482f82e23fcc01f882e908f205411982c110663a74417c1651e99205611982c1105e211c0758e9d054606c440a828e908f05c40758209058208b44238ff3007e3dda423c2a10082010c7a4482f84660b044198e9d02e220ba419c0eb03620842417c23301d60824160822d1f5e0846151881081cb44f41608345042241847ae904704660a8c072828f103e4d0c0bb88219d7209dc01b806a842344f41a282111f1a425c0bb8ef504ee039441081612031208601b806b0f864acc080881d02da3f7a40ec1b702310d168c1834522c9205e06380c50735205640f882125e20cb425347e5a666162a1a2d13d102a1f9440a8817068a200487f481b8062103a40bceb91002413240ad18322ca420c15f807d008e03b4007913d0422016c119820901d605c40b288170dd7077c40d4345801e44f4108834502e203ac0ef823300b60afc03e88151daa132411982a10fbe1ebc31b87110dd63ccc172870c902b4e144118815051d1f36417881c868b1f3407683448f9b20cc75387cd1da920fe0a193e1033120860ef882090774e1435c86f2904320843108835a6aa0832419c20904660afc02381651066205e147829f102d20ce07581df00b60afc03e881b903e208498b92f125ea18849e581df1fe606bc07f820f033215bc2dd881b105f08148f7481b8bba132481891ef028614442e94345818a031c1cf832d068a1fdc75648179036029a108d13d042209c4846881704e2439a40bc1770fcb09c413b8ed4865f0a7c0554231865a4ce2108d13d04660afc03e800f070e205c07482110462378c7b882a3006e0a3c19787af10461f4c3f280910db6167c0dc880e902701ac01b8f9c878f08cc96a825b065a0e52118c211102e03a489e8233057e08c40b68f9d054600dc40942318422205c89e882f01d208cc02d82bf00fa05840bd823105463d247a68fb101fe00e411a81e70f821ecc95e92d5095213240a19315078e144428b8637028a3eaa118c233057e0a3c40f9343046120be11982bf1f3a3f94151823519da0a3a108c211102e20048464211902e084489e482b89be097e1e88432846308d47f942119002439c40080ef01d208cc02d82bf00fa05b40b0823104223f6480581ad053e03fc11a803903ce029c3e084a90f66007402792bd25aa13248798143262a0f242888637028a43da118c2110542097c7ec421181d208cc15f8231051e08447ec481da3e218f431d91df103a47ca40bd0b3102e3cc2414c03f036e024240ec2e509be03723d7c2bf0f5e0a3a3e6c233057e0a843e6828e903702ac2d981d4902b0a8476a47cd8466207c3e68814903348e4313481782ee467240ac043048d08c6118803b10270a3c676806a80830104118881181224e84147480f8b221eb41d6480d8b5608aa405c3d707aa1d1a404c29f014d201e172839c90030afc01d82a104620a3c40f87cd048d1ffe2c787910bc11ff63f1806a8ff71dec35747f7846e205c91e84a6865f0afc19741a780f2069a329c0650ca51fd60f092968fe3133498047ef8cda49320cbc1e1032d108e03284228fdb07846be47e983c235a23f2c0791ae51f7e16388128bab00042ea406b80ae01aa038c05700e1189e3a5862684b7016c12d409580f20252147c07d051d066603d8198812301e4048448f80fe123a215c05d0855097602d825c828701640a1414780b2051a0a0c0590281123603f848c812701e4049409780f2025a249c07f09251db63a4876c8ee31d243b846298e9618a2311c74b0c45) (q (ReplayFast.packedGroup 6 0xe5416488e5128a0dfc2c987490102020c3dc858d10a20eb41048d5b02b6355483347b9810202144ab82b912510b260b185930e9235a409e8081010a0c5c3a982c911ce0dec19e88390fb621042c6885317da0eac17382a5056e238a164c0cb019a0e546b4802702aa030404380810f72354c164822b1ab6056c6aa808320cd356e04080831ab335646ad4d539aa635da3dcc37f0ea60c5c09e87b882c735a447d8d7d02ba05a46c781631b09363e065802702aa35ec4eb4d599ab23f440db8f6c9aef35a4477837f12a21d4c18b813d019a032c040839512d60e246bb833d1ab20ddc6c6c8411071362e1c4897a9ab7356c8214d79870e35e26bec0cb004e05546be888b137136261e58bc89b0b064c040808320823d5c0dd8fbe9b031ef446247b983260ddc3dc884292af021c04286d70dc236044ab4d83800e1e626a9c15702b635a44a888ef1aa625aa6bec133137135ee04380831ae713c421f4d69804e032c0aa813d0102020c6b98d691b0635ec3cb8d7c9b07032c066808101060e546b8c21d1ae1360615689529af735ec6bfc21d078135f60eb815703b135ee9388081010604ac0e98209129a25a46bbc37b1aed35e6042808320da45541b9918c9aef1d4c18b838924f935ce040808302c2056c0e94d69804e032c6b4815524e202040418d7302ae05840ec87971ad626d26b9c081010635c609581d29ad71d743c04d698102020c0ae816303a5359618a83269ac306ec0d78f5e9abf0334060830c9abb1d742ac879f0f01356e7e081bb1eb135660d781b11e89355e8338f9b036e3f8a6a9c0811aa60e246aacf9b036242726a9c0830712419a6a8c2db047209a26a7c04f01552b165708ad107ce2b126a6c6d70512162c999837490df08fc12087468927132c1e5842b10de124a02dc05b045e12a20f1c3d103c5352e07b83b70611352608084849a8f177c79b424784e608bc1234d4581e20acc0554d4383fa068a6a0c6b3052d34fe0fb80dc9a7b03dc0fc80dc9a77137c1d14d39a4161db269bc381075934260308d089a170e04176921a9a1301942994d0585ae0c22676c2d70739304e04282dd01b92f761708266979b169c0ec4bcb82224a4a5e4c4ab0f85121602c8484961f185c3b1874695e307ec08581548a4b149455ac4dd0745233626b88cc86270784979814686170c4c063830a955316cc05281da95330b5c1cf4a9189c2487a53cc5a90c052876303862493db0da49c049c18b521e62424c5a9109125e62d4850692e31d7c35088d98f361dfa46bc4f10889235608281a291a713ac94648d189d6141a467c4e10e1923361ec8432882b1e6c3cc440b8816007420a48cb8b121eec38d48c9809e12e41e9840c918f1a8442d48bf8e8618ca45bc75d24d122d62d184eb0a1122ce24e82c891631e1c3cc48af87ca496a456c4eb0a19229e351862c914b0d9419548a382a21d9429d489f8eca0d4a44dc3fd112f13a4285489187fa143a447c7a10c05222e27485089113100c31948858f421e62441c60f084d21e62d2849d087921de389858e90eb184c019487385ba0e6a436c7a30f3121ae09b850c90d3184c308803290cf13ac21e483185fa20c2110d39d07590856110821501b9218609c832890bb05d40ea485b8c1e18ba42cd3930ed5213645e876e90931e943cc483585ba4db2006d30d001a0972414c5a5087d209602780a8903f35b494f83d32451204e30a84268fef16b40ed47d3808e02a23e6c5cf09e210f2378c1fb0216068a375c6150e151b262b386018c021e5c2fd465b8222068a32bd22b249e08aa211c0f5078f012c911436f83da0ccc0a042c989e216842e2843c84bf068c96181130879096e10285d8841f1874164415fa3de13448ef40df8cae196c3a340b58ade176a059c08103b1010e2d88798807b0f741ed8746801f4594841803d0086003c42480e7259a42ca021d083007a44f40078043109102c627485068087010c79881712339010e06f804301623a7407180b31d9102c605880b51f3a038c85040b58162057c06f884d204102c60bb90b301c63eba021c0df01623a9c059820f1e16037c0598ec907624f7c7568ed525ba010a059cf0b02c2213475640b1a33a011c04082d7046602d405880b301be0ec40b28309062205f414f8711051e207c41292f10d92017c81891ed04b604040a185150de247bc1a291f284b7017c81891ed0202050c28a85170f9a108c8ef423787721e62107cea7035e3b220e3c22f1b0e4adc12d40e586320c9201ec03d22c9010618687a3078100f689e800f0082097c841803d259a077c859403d858e08cc0e3803d04e6039487341e388c210ca072c0e5018a0ec49d940e587620b5c184829f1f5e03940db81e3036242ca0f1c16d1fe500f60e3823704660b1c01e828f03c60e1c1b788130f8e18843e1931d05ce3e74850803707520aa40d8820f0126166c727921a846f071c0f182d7058e0ed40fb83c70f82204a0f1c233058e00f4147829f05ae0ec49ef8309018a0f1c1ca87c1065a01ac3fb80371e99071e96681e3058e1bac3e08233268e0a3c14f87c70c424b5411b832d0fa6428441481c71fc920a6078804d014e06b441a482380c2080406e47d38dd61f041638233268e0a3c14f80f105ae0ec418446eb9b0e43fa12fc849210508b69dd809283c709cc87f40718e46) (ReplayFast.packedGroup 6 0x4040d7883e9aa703b403a4d4984421dc243fc1d70fee041494946ed8dda21fa665c06100be08a40c04beb9176223431149c98dbe27224eec4ed081d2766304862293af0d6c94149c987ce1a1c31149c3893a13124a6c60d129926fe307829108d1049e18e8127065126e61f78401006526b62af88b49067021c042883291531f6445449ab93d219e4491499d8d1e19dc48b49999b2e022a4c6c75b12ff1e7c3bf494f87ca142a3f2c08101061f921c8d01d221e0ccc8b442238e9215142ce884c81170e440458943044623ec1b287a5129e064c2b4878112ae25fc4c3c28913e925fe042808320b9253e1b2894e92af021c04287350885253e3d289d70b42021c041843f0e6e332a4a6c6990c590e461c8808b811627f24a4c5e50c5d251e1558f8891e70914314439187220d946ae89c8872323cc1c843a983be0ea2479c3650f3e0334065839f1afd0e462888365019e032c04183910ba623cc6a9906e92630f2c43848f393ba16e44eb47ff8052099a1c8c51106ca0b2442487ff126235a404380810056005c04288f3081a23ac4ca897f011e3e3c7d3828907ce0e423ffc2c90ffe26a2479c79f0ad61e023ffc2c912620d9428888490592021c040808511e61ffc3a0844311d626b404782891f1123ce2d282c913291ffe0418087084a16dc2d2818306fa164c1b2879f0f020b24040808511d6023c3ff874b1ade26ac14482ad13591ffe29e87fe9093033c065808701061cdc2ec8424855315446b5408b8116258a0e0c5ab1ad1022e0b18d5706ca250c04581c113720b2447d82a91092272a154c749019a02040428029010616640c9831706fa41747ab8ffd055216443d583770666099c82848b78abe180a3edc22907891e4e11483c08bcb1d0c192408b8116179235ac48717d517960e088fa872326b415689aa871f16cc26141c18102020c6b841838dc622da045c94306fa1d241b281630b3a022c4ab894d0b22162c164879310f625440c98579129e13a40c18081010a020c2a68f6120c60a9c82741838b3a14f42a28947251a252404781c1037e045c1048182811726e416489d90592275c0b1836512860e3c2ce837d0e92022c370858b10f615e44e482c90bba058c06780cb010e02142eb854d245a110a1c7c7490b3a0df404586e10b1621ec2c887ab062e1d4c0d6838f05920e444e888f30af20ddc4e1854d1af215144c6439186fa1b8418b828913b21ad21c7c37d0dc216443d4858b010e020c4d682890c121f6c35a851d070e064c27289a5105210fc4ca8009011e0b9c157408b8ea616741be8749010e020403b80850106367c2c7858d0f2222ec3b7853d0a8a1504045898d055a26ac4c389bf059213a44e6928d032626640478f5681170c5c2ce82890fb6417480b8f8922a20e441c7808b0362352426685e4931b14f40d68081010626b44e1898d059213a4479928d133a3d5a6cfc0870102021437186d7116e279415689ad0b5e100c2624d9d8dee1c9a6cdc60d0c5d36663d5819306ed24e67e78fbf03623d0a49bc087010a1b7c36a8937055a24e26cbc081010a0ae26cac081010616c409c81d88447020404182229b271d8415e4d918b52151c445499d811e26726c5cfcb03623cfa6becd7d122a19c448b4d7d8cfa1a244ef484d909a15d26bdc0cf0196021c0418d7b0bb211026b4c0870102130a6aac7491aa9356e30486249aaf03340658087073e001a6aad39312ab1a3c3b648f39aaa23ca111c5ad0446075a45bc087010a1b5c3708d568593021c04185a305911f9610e81d2859313ac21f416385921f940b18d69004e032c0aa80cd072a255445b836911f125564fe80cf019a032c0608087010a15646b587970f3a1e6c6bd85d70456211c21889551aa723ec4ecc19313ad255604380850106417c839907520ee410c83d85df0d76276245bc16102b6356a3f2cd8b0593058c01380cb02aa1f94164855913f91f963cf89fc8593032c013815502c60b2235ac08501060de46df87e4859322dc4fe41639ad2058c16488fb0d6a25546be88fb06fe354a6c7c5890d9a188a6a9c3870b261d2406780cd010e02144238d8b086220e447289f51aa616443d583790512250a4aac6b51ad2058c16488fb070e164c04380851b1e20e46a98d951afa250c6c8828913ea10c438f89549b2302140418d9092ab0334014826706fe021404189551286249c6c989ef0dee27d41448d919b22058482e49558e92021c042892911fe255c2c485910d9a1eac1bc828913ea0ab4221861512a625543388245143936563cb800902c20f0a6c9c67d04a641626c8c081010a020c7aa903f03763ef26c7cd8b05911ad616486b51a9a362e6c589629b0b0e244a446b582c602146b488fb06fe164c3a480cf019a021c0418847086236144fa8d8f0d6a420a6c7c0831b1e3f240ad90709b1f020c0408f630376412c0b090708d6b1ad435d85910f560de418b89629b0b35a40b188fb1afb064c4eb85a3137135de066808501020adc0608310859335a416488fa9acb0cf46c0876c9a9b02040428303056d1f6e1be8d4c85930b240b180cb019a0e7c3ed4d57933a0ab44cc4d55832627426a9c3651ac925163a1832891cb23944f886dd1271239636886d712751f6e3ed88398f2e4dfa3edcd5b02c202040418d568f731a24340891c8593058c6b480cd0196)))) (q (q (ReplayFast.packedGroup 6 0x942008c5b9138d002e02f83b90672018c03080551bb213447f38f0d204644840f7851b02de43a4851803b04e6039c03587c1259e4af40a387ed0016004412c842a8be31d443b74251820209421dcc3b9067216dc68480651bd237fc2fd816d1bde17c48f1806500c2115c8e9902f0a0a14544d14def8b6e342402f8def08a2144c22489a30a0a3c826f7c5b71a12018c03085f3227e40cc28d9101121b09cc48645fb82da18021dcc33900be0ee46f48dff1bde3cd470085b71a12017c28985fb137a05b46fe4e0180ca017c7934def8b6e342403280611c1214746f7902f22fe145470045fb82da17ea704c5b71a12018c0308451227e40cc70191849c0f034c06887a50739000e074827705821ecc24287c1000601aa701c51b1c0309dc4864dff80ca376c7f884511fe937f62ef8eca87730ee46f4c0651b6a465422891a08773019402f8de9077237e43918deb079e1fbc7964deb80ca017c6a3924c9bd337b43cc4d4788a237a22f9c05f1e6917c62db8d0900ca018402f8ec71e52351c755851513790ce622383390be237ac7018e01089a11442f98dfd23ad17ce7018e01067217c46f585f308a237fc8d04e01867217c46f58e030be6111c0328def08ae474c70091949c0b0b1c98a45f38f4a1e842f98e0500ca37e48bf4e058f421e942288df9230917ce0318e0508a244fc8fa87a501a6034403085f3216a40cc3f4832d06660e748e14e058a3a09dc4924e039bd617c419c806500be3c9c02f8f351b6a017c223806308923b9c7908ed71c021e943d08df91e0609c44924e019bfa37fe0b686029bfb009400a85051bf716ac206441f858208bc15581a7012a107c3e7934d04b90cde02f8ded066d37e606980c3062137b606a806300be009496f8005800a0d426f5cded00be37ac19c4ded800217c419c8ded1bef17ac6f9c5ef0f3137b60ba91a29ba309cc874495b82ea377a2f8c95b13b50f361e691008a3b01940319136879f478c22d91e6867319a46ed895b06723f6c0318fdd079b09cc4894339888e376c226845100c6009400a8ff71fba3fbc7fa85f11fae039c2af84111fb6187c6e8425183620942198c63f059e4c34985842b00220f3c1e6933906720cc43b5851d1171376e02f8ea892b7017c2ee8ddb1d5217744ad4db788963c824adcddb12b536ce3a087350a6d355e6d98eea92b727ac06980d100c6018402f8ee71d5e37b479a85450a7e26cc4e28db70eca355c4ad4ded80be37ae0ba8f0c9bc71ac4357860d0c65376e6ed8de302ea37ac3368ded08a237cc6f8c771118623143c887ad050f179c2f0878f0b3a018c6f882869beb181c311428781ce018c0309033227e44040f0803b045e01ac14387c107424b546fa83ab059b0b347324df580c644fc030903305821fa46dcc25d065a36e26f9cded08a227ac031891f1be34404139913e9bdb378c4f58def0a8a04cc4d94deb9bc6376c6f58ded02ea116c6f7c06523c537b603291e69bd711446ed8de302ea37a622991f69bc7378c33484531ff119a60328ff08ccb19a439a86649bc701946f18ff09bcf16bc4454de39bb6111c22684511fde378c6f38fdb00c63f740308fb70cda27ac1398de91fc2236c48f86b10ee21c7c4618ffb0f22134c16787f50bcd37a60318fdd04e600ec7fa80611f6e27ac6f483a1123e1dc446187910bce17840f0859d050d37a60318fdd058203a4117827300c23edc068817b1fae07843f48d871cca0cb43e08feb25aa201c12e863f1ff5379e0318fdd0cda27ac2018fdb04e6379648f89070ee2166c92b4de380c63f747ed82731215376e7f38ddb02de468403284512329376e030805f030e376c22389eb0ada140c6f0c0651bbf46546eec44d2321376e2238063004a00542a68dd9089a4484851919101ce104430f90e91ba300ec6e84dd980ca46526ebc5110ad9094603c803701261f3c3e5934325e21ecc0358251028137566ea9045036e3dba6eac1bb035e3d6a6e9c4bd0f31374611782731b0e1f0c2e1824a9b9f1274213431386660b341894dcd8a2217626e5c0a5098d20b62d8882c9b93034401092190349371e2d187989b8b37147518e9503623a826e2cdc51d3206dc7584dc5837606bc74b48df890a153446f48f38dc223ca6e1c3030789370606a80d10bb10d863af836112fd09666c387c104b21eca6d4c75f06ba36a26dfd0c504fa444a6dec06300be3b9c864827d222936ee13882731e0936e6068806500c240cc8f183330c7e470c40391f89b6f019403084e90a6d1bae33386eb0cd127ae1b489eb23460354068806500c217642eb875d09e214da6dac05f1e1927ae4f5877b01aa03442ac85d9234527ae1b48db701a203542ac85d90ad627ac6da4db781aa034c03280630eb61dfc33386690f361baa4f5c99313d610844e34db580ca465a6d9c2711e0d36c62d387989b5f018c02f8daf1b62432413d8ed69b63018c02f827505023b9a6d7c06300be3ce48a18273220536b613b827321b536ae45f83249b53018c030831906a9369e30686668d8f1b1436386609b4b079c0f4927c8223044408381d49b4729c42a08a809b4348ec2194d9f89be10ca6bfc0c9018e1c3a6bcc4b91ae30f4c24445858b0a4a4a6b7d28b04cd0f861f087469abb15bc0d6819325863aea6abc32d06660e7c78d47cd8b4a12543e6483f83ce) (ReplayFast.packedGroup 6 0x12b4073803900c61fac91e931d0f8e24340358f8504e63de2001c095089a002c0688021000616cc2d285af034a41f40d788e88007071c0498095089a114c8ed877b00c644c40f080e70b26002c01c80fd088e035402a80250006169c2d884890ada4754288807f09960f2c3f684850fd61fcc25593d104ae10aa001c1c701260254226845323b61dec734806322620784073853d0016030c02a801501523e9c03c81bb11e223dc3b888c30f221784268851b0626000c19891b322f20ec48ee4147889a05ec22380d501a2009401081470b4216ac2fd85ad0bd6069424490ad23b241f48ea851b0ae620fa0a3c55f0bba111c2268453000205ec10e8287028e08dc8ed4147888e114c00080c300c6005411b91432172051c0d681bb1f6a232405391f1056636bc881807f09961fd48b3414783c2039c01c8daf028d0a1e01c80c300c6009400a909b22f2445407381e10822187c86f82731b0e08bc0a387c3035a06ec2e18f951012092210ec21d05ce09dc6de421d82f603f4074803900d61f0495e82110002018c10e8df322810876108800106de37cc10e426389f61d1a10ec5ff216e47143f4832d1c0d071e0058093012a045c2238063043a114422682631bd644fc8eb85fb19960a1c8c280e9046a09dc16087c125aa44040e3822f1b710a1e000823684c70254049828704c616dc28d8d090cd1098e04a8287088e0874228844d001600e400080fd0126045c06880c300c6018402f89eb030237ac89f91d7076e08ac1e681ad046e098c8c243b780c644fc1db918504ee247a1e6c0d10186009400a822b101a37f2143c21d012a114c228806500c20a1c29985b71be2018c1e6913e850f025410e845100c644fc22985e70a36147c3b588c3118a1e443d6910104e60a1c48945e78016087404a84530072114407e811700c2017c4de87710302230c10487910bce17a4108859d10c5087604a800b022e017c2f984490a2e3c84399821d137a15143db421d888e0354068806500c2009400a8533043a103445a85d68f6f19a40494733812a17cc0058517022e20743998d91136d1cce08b80d100c2017c4dd8181043e3574476466986d2271210ec06500c214cc6f385b70e6505061d785e90f22215a049c0931b69004e01f807901fa078448680e30f9e1f2c97880130f6609540a04093812a114c8d2809301d245ac04980e100be0e9422380651bd2377c7cf83bb00e201946ef809301c23e7c07390a300be0e9410e451d8186009400a840f01560b0c30f829f0fce197412443bb804a005425e8df8843b034c0618015062208741dd8dd30151024e03180932242361c87440938f86378428e800b00c2408c07e92b3263a00e4068802101260b0c7cf811b0cd206b43db409381a2008425684b91f3e024c0d681b70f6f068c835451d80160254030902301fa018c89087c10072467403f83cb00b643a217ad1ad233e1aec8ab424b80c20612108c1ef0a36050a04ac065232a37ec700800b00ca08448bf8e0b088e24640058e0100720194012801501d2383407e8095120e147413b82c1046a1f043e187c925aa4acc2e187b721f208bc12e863705ea104430f824a85eb0b0c06180150806046c0d680a7053e20bc17a42c38186005405481ad023502560748039088e019428e8277046a1f043e192bd263a170c87c8fad045e009400a8095055612b4124861f081d02560328023012a0b0c14f82a31bfe12448694e0d80ca01848174e0b82f637ea704c2ab012137fe0328061201243b407e836e923337ec700806502f6382a487d1d308b2479a483c065079d084603281171c1237fc069922127a605ec22380d500ca009400a851d1c160f94206840f116a1a54315848921f2109c1398919120e243c24382109c17478c22b91d29c130edc032805f0686203411b80651bff05ec1e7480d81a2030c2d9880c9bf737ec03290b09bfb16c42064dfb9bf63804005806100ca40bc031913701ce1f8c6c390f88fc703f401c87e29bf7002c0688065004206b40d781a3210137e6280840c9bdf169426147f5858e1fd2127d2f101fa065c12780129bb74eec11a4dd984e64372486c1bb1219256e01f890d81c6024a40ec53d00ca018445a89a30a6616dc2e2873393d6269c2a289b28cd300fc40e45fb804a00542d48dfa8bab1d04286441f8e3a1e621dcc05f1d950966032805f1e4e36dc79c400b8016017c12c8f0c8673018402f8eae84b3002c1dc81751bb507262db80d501a20194030805f004a008439e87330f120be496f92950a76146c2ea89ba828f0724035400b828e002c12c866885870aac04a400b801637820a3c44d00160ee4032895b1fdd002e1dc8447004a0054005840d0a0617ec19c805f0a9a3aa403180611f6e3f747ed851b1219002e00583b902ea17ec19c8061028e146c7db414780be0b0c19c85fb09a2002c1dc806300c2376c2298ff91f6e3f740f781471e9612f425c8ff3046e3f8403f8055000508de11b80711bf1051e02f82c3095a00dc070841f1fc2051c11b80631fba034c06180551bf20c2438f829f1ff60b3c0d3414780c63f740308fb7095a034402a80210b6616940bd81a51fae051c7e3441f81c200dc0318fdd00aa09dc20f8fda938f05ec0ed45fb80ca17ec7f843b187621c7c6fc45fb801609660ba83b884a30a245f6414781ce)) (q (ReplayFast.packedGroup 6 0x1a3458242498a524a42089c1130b0908de07687d2846b13ac222422f83fe235210ec5992509084630c8032841b1e8c39541c78c9e367a0cbcdbf04ee376208dc79b017f0da43bf40b98c36126c21340958b5a2212049c70501b61c1a02dc7350e761d0494582d504d1015602780a6808b01ec08081e710e1004e36f8622801b1d3c3038beb0ed9002e4d385411345000603080950002002c19c84512065002e0008093001601840bd90068017004c030805f00020be404980950016018c05c803908a6016c2568055001a404c81b8f4f046e24346ed901e801b018402f82f90f2e16946e484ad00c6018400690131e9e400425b8079121a03fc81880452019015602d844700aa0eec0064055895a039c229806100be0be406a80d100c601540069013206e12e411b9031203e01fc26583cb058208d43e087b10f6612340f2856f0bae40d202dc44701ce114c01c806100be0be40618063004a00540069013206e103420785010c3e08dc806901f04e608bc6c387c3263a170c02d8249065e3d3a05ec5b303b502e602f800100c23aba02dc1bb1c11004e0008339088e0254000800d0bf6018402f82f90126002c0698063004a0054011803908a640dc809817b200e039c2af8411081a187c256900d04e608bc6c387c10f861ec498e85c3121a09247a7829f046e232480f90310542132c1e5848f1a82406a006c0610672113481640038b5e1432000c1c70016024c04a80010006004c00640458f960f2c02d400d82f603f4031805f00aa003403c803f1e623b9c76584cb079607840dd80e30236093c3f092bd095209540cb400d801a111c0bd80fd00c6017c7988ee71d963a7c26583cb03c20eec0228f030172050c3f993d1085618f411b8f388173017c00685110a363cdc6e083bb1be5011622383bb03c2017c79884cb00fe018c77380fd00aa03ac16080450f6a144428d832d06663cdc78d8dc11c0e1e62009c0030002071c049817b001603f404a8117088e0354061806300be009400a8013081a12242808ee71d96078405e8f0301720b040758e9f015207542c38f3709a2146c46f40bd802600542238003004a103c06a8483038e1034307850125be024c11b862e817300fc2b780fd1d9607840dd811b0fc24af405f821103323cdc2c38eba8027071c0018001012605ec00580fd012a018c02f8055095a12e4106821d1dce3b2c0f081bb01c6256c3e7931d25e202e40a180bd0832004a10ec00100be3a7a106c05f00f23a7a0a3c53b0ad901160f080eb0909003606980d126b2001a001c0950002000c02f800d1e060b040e3809302f60ee407581e1001603f402a81471e420f24022820d043a02e4255822f1dad087602f807d00f6237477b8ebb0f460d7c41a83c2841b034c068805f07420e9c1cd8f1a81731fac05c93ca828f0254000805f001a3c0c0e380930016087400182c102f60ee407581e101fa034402f8021028e0dbc9788805041a06b40d781a31d75051e02f817b07723c6c1b281e101fa015446e814704ba083210ec05f0002003404a8f0304b2071c049817b07720e841d3825709a201b478d8f371bee0872143c5eb0f31095e02f8001001a3c0c0e38093001605ec1dc83a700060b0407581e100be01547908f1b008a095c127825d80be00840d681af1a863aea12bc8e105e2236a127c0fd0f66217a10ec05f00da035406980d109a6134479d8f37119e201c3268647067e17642908746828f201440192f10f6602e620e8142801b00040e38093088e09643bd8de300be0004790809500be00040058093038e096438f8f3b09a6000c31f87110ef636dc0bd83b91bda03f41e482370172003428d8211247e10aa006c001038e14f402f8f370bd600344898de50b5e242a05cc05f002a01f403c807f1dee3a7c79884bb1a890036005809500aa0b3c31f84d30792011412788a10de9000e031805f1dcd000604a8453001600e400081c7012605ec03181470006087407380b9001a450c12b828700d5095e2268063226200e407e80d501a21f043e192bd0f624acc10887ed058645042888419083a12b425c85d3227a15bc246400d81ce11340008055001a095c12e8313046e45e212ec0011b0e0972189c25700aa003401c800101fa1f043e192bd25661fb41618419097208dc8c190df00fe016a12bc0e708a6113401c80fd088e01548ed8daf220601ac11787c10f86147495e84b90fda47c420c807f095500360f080e701fa08d413b82c10f824d0c95e92d50fda108420e800c8173039c229803901fa018c02a831304ae450c05c91028627039c06a80d100c63e147bc8d870f824af410887ed1b9a3eca12bc0e70072000407e81bb04ae1ff4143c2371b79095e0738039000203f402a80b904ae08d412ec23721bd095e0dd87e2817301e405c421d888e1134229803901fa018c02a90ad212a42e410e8f7300f2038484780b9845e02e46c38419179108768478063212a00e4000805504e608bc28e84b9046e42cc84d807f07962f2411a40b9845e09cc03c80e11b0e1f0495e92d500b6050c20d80b904b9000e00580950126071c0a3844d007205ec07e844700c601540128015000642b484a8501077610347b9908f096e01e40708d87045e36248594003812a071c00580fd088e000c28083bb043a08443f689eb1bad08760128015081a) (q (ReplayFast.packedGroup 6 0x3141ce4e4f87a20fa2726c6090d792b2e34386890d022b2a725c21f0c0139266df876a9c8f1d8c3314e458ace223a721c21f0c05385e1228b189b9b04ac6e6469f9c2e0ac22b2c75b0f3a159434f4e418f3a15943014e3f8192176a71ec3e70d1623ca71dc4e7197138e62d885088ddb1bb42bd4e35985a0e045bb4e338a8232ca718c597192d38be3b087470423185c1084e2d87ee12fa467c753119d38ae3448afc9c530fc428648cf8c121b4c4674b538a822d4a70fc6d31c3d389e2a4888a919f1a244674e258d122aba711c43508e538763708e1c9ab709146ad87709c431b843698b589c3f1dac6add20b1ab538763a58d0a817b04d405080bc9bbf377c68d45558b2a330a245c75d0aaa122a70dc5550f05386691c89d89c2f1ea444940b7816e1c6a70ac2ed23fe215642a83aa915322a438d4e138c161d5c373864384a6190a708c15b02c20752707c13903b5383637686bc901300c427d4807900e2022705c03d028938261718d6e9c0f03242ec48558f762152700c12b065137fe26c8d6c9bf713cc3a34df9822e0ca26fbc47f07ca12fa6f9c13506510dae2b5836b245537c66e68ded809e07626f5c9b90c5937a61b187829bcb0bc438c4de185da1c6242ec17b10b9377e3738d16957f0bb41758abe9bb713642414ca9831632a26ecc43508f51f2e21a87ca9baf375c37186d516b1375e63f86d7168537360ea81d901de02aa6e5c01b0062103265eccbd0b36165463b4cbd98f2165c65e4b479b961b5436b8b469b97325c3718b689b931d4c3a78bb49b87333c2a28c509897312c6024dc185d20eaa625c54517d114fe24a84be89eb312c27a853e996316546604c4b996233342a18c4a989f0e64332453f997214fc6274dbf8ea61d3c5f044a58b6204b42528d4f03b136f63a4884c9b6f04e46db4db985a603c41864db78b6236d62868daf8e8a0ca26c4c50d1abb1d043194d53a38a177c85440b3810602ca6a3c21b03b603b40c04d4581b603241864ba58b3616545d2429785a60a5a6a1c7510ea62efa6a0c75324b134e620183d3090532ae65586d50dae2d42655cb7d0dc632aa5a5cb4b0daa1b5c3688b4c9a1316c409685610a1d332e26f8398997f2f1c2cb8ba6995308240ea4c9d8b1a21441d74b7b8b2a32fa5a5cb4b19521b8c5bd4c498b3a166c52d4bfb87a611c25a5c6db0dba2d2a5f5d1d923ca113479b4bc98b3616546474b2f8b3a165453d4a5f8dc2003251fca8b0dc2288a51ec04d01e2029a50eca1d0b2a166c6484a1d9936165c67f4a09947a165451f48598e9221624f5c455089e474a4e2c3e511c1270e3448a0e937b482c3b549bb8b4613ac28388b507a6269e028840e93271d843a3495b8da61b5c50f48a18da6228249bc5610a11244e489859b0b3a296248fc91f17f6167c51f491f8b36167451c49198b3e2822489cc930b3e2a02486c90d1936167c543490d8b36167452f49079986165c64248f78daa1b4c63d48f191e216542cc8a6491e332f42ce8a6291c31b4c69c89d891bf1b842c648dd900a35b246dc6130c65233e122920c91431b5c597487f8b5617e243bc3090e5121d6210867b0a861dbc46086e90c81218e303874f26d1217e31a862f080e21d242bd3c90e5921269ee872c907f03c439448358112070a417c761086a14c240ec69d0e491f4e3a787d287c30f7c1f0480d8f361a8439248078da6201a402c0db01922012404c8090dc21b7c5a5480996e21b8c64e48078dae1b545a4480586121f82401c08f0b1e1cc425947fd8c6618bc351840c8feb1fd452a859b14c91fd62ce859f18f11fce535859f19051fc6105880e8fdf0b9c15a47ed8da62ff23f3c6d50da629623f1c60d0d2a18ba3f0c4db0e551f4e338876c8f971d8433047c387b2135c24147c188e6012c23d47b7a47218923d9c2e50e551ec6349867b15fd1dee3b0866a8e67064c5274707810e4804283850907a60494019470581b20e7237ac5af080a21aa348c389090919a600089928c9700044c8464785a60a722fdd3c30edd17ce1f282f88bcf084c06e41a78ec214c201fc03f034d170e120862e8b0b0fe44a645298b1a22ec3b8452190ee070a28fc75b0cc113d62a085451891096627a874684af095c12c451d9a1e34c463a8cfb084216e48f544d1a73a1db225dc7a10bfd0dbe1b781868047008c069829c89570fe431944a987f6131a247c20b090b08849024467880e18ca215c1f301b90836181820c883b21045f6441b841630d21d9c5ad10fd0036338800c843b0dfc10e435788a636da1a8c5a51385091e01d824686831e84396433780ba1fc219ac23b06810be62d98dca84c31e8c6e142318eba21220e4c789035200bc3c392c301b24a7c0fe80068043008c3c380d3053a0084068929525d2018402f82f904c204040328343004a1e2406a929f06a2132c19b8063066a0b040e483570bb614440f3800707664cac118839e822707fc089405b8c96016a154c79d055110663718936879f04ac4eb43cd808e354a1e4c2db08cd0f0e20785068773156c2fc43b78cea09143708a1c87630b541364341868209aa1b7c81103110ce627082050bad0cc61bd837f14750cbe2d4850886271d543a88d30858703dc300424f8d06093a12ec7630c1a198212bc2570fdd096679c82579a8e0f3a12ac24f18ca1a3c563424f8d22) (ReplayFast.packedGroup 6 0x205c6bf86b70e561e5c67587770ee222ec420838102560f3c19481d5062a062c4df8378910f02040278d410cda15b40958773065205a43a28739063e0f441f988870a75312e1c08377137f0e241448be29323020402786691a8223243158011053e2044496c31b1c0121ce55c83891585204614d85e11105043e0878ed11b5a430235bd17521e20a848ae45558aaa333a0e5c2891a65004602780810022072c078830901a614741e68011009e072c002c0f1015612e418482d5000a1c8c90c42598eca09620e5c1cb0022013c040892d0a39178622186fb0529147631787430c22184c19483d5824600ca0e5c011009e02040e588c90972084e6a780c31a81072e0e58011009e02044968d4104260eee1f98e01063f0c6c18e80328427013c6a780c5019235fc39587970f42084c206925307aa39cc9498dcc8427176493883cf0eee081e5b78b83167232ac1bd89d50e9236fc426414d863e05320e7c71d02121e620e5c62b00221e1c44184430e3a1bec90c82950062013c1dd410f90e6043a0cdce6b08d10536190803282930b8c1344109a51e001a008c04f0102052400888c907a634e406a8c4a80e301c431740258b3617a2008c04f014a042404d8081137e0ad417e80250b620fd40969271029a1e64391862f0e82184c284809507d200440cd80011021066e019819b039e138a008c3e9039616dc2718e730022066e01980dd0426066c0ea41cb87d219a401981cb039f17440cf843e8397138c8d580dd033621720a6c007259a4ed40ea4025937e0ad417e8149009e029408483cd081a00c430882690c5e19b43918005012a1e640e581cf03a2169c2c9804f014a10341ea83d1004a026c1e680810bc216dc27180dd040e0604411814f029a13d460889910a3a13d46df91c306f60dcc1c48859210a1adc5f145e18eee17824dfc1490046013c04089bf1a830fd4625c12d143b049c194831b006526fe0a4804f014a10340188611053a18bc16e866d000e025414289be910f16dc1e78777199e275492b888693ab166c64249bf98220f3c4c8c777022222ec443ce4919d5052602780a50212183c4418469137e23241e982930292049c91d487384fa09c4770445d943a11745eb8d1d0fbb0e241bd848488bb117444385e888bb22f43ee877118ea33ec22e8d308293232404d804f010235e433481488a0704e4195414989d616c406e8707033a140c73c8444821304240a482b50e3e1c84317873b0c220eee6fe879882930b7c0a4829d01b2136c01885c310e6001c206871d008504263c3860f021218bc2d3841e8213042430783bb13131a8c317401193b600444ea49039e22228e8b78277224d0eee08488c70f0e042430783bb0b621e6438e862e9023240c4c4867d13211de62d892010066049428443bb8c1e0eec31746a583b6076410992928777042437c86f71cd60a4430787870e3a1c7c3cc83bb0d4a0aea3bbcdc319d51a962d6866d010a0a1404d809f079a07440e786330ffa078c01280dd06520c640c08203029e13d46088111117639b428ec51d1a390eee084871f05761e1c084871d0f3216b429e85930cda1be437b8e6b05220214307809b013e073c0e586330ffa078c1dd83d501ba081c2db85e0840f15b40a782070d4a0e5a2f0ce7d11861e442f08cce8ee704ac19546a5914615b22fbcc4b181d04464208bed1779042673586c505260a4430787870c6618bc1c781090d2e1a9438680c909c2137c18882bb013e044492985b109de04943cc87770a11044635283cd01b248ec1ea83f5022207440e687990ef21dcc3bb85311cfe20440c3411186d20caa087d10f1b5a3bf2084ce811cd60a44362860f0c5e0e3c31987870212044434c846108d61c34270810f0206041c2998766821f39ac148860f0c5e1e1c31986c5071e04240888e810c1e18bc34c86330f0e35040a5810d021e1d9c3a341118d5e494c32685b109de04943cc87470a121e9c2fb81109cff014473f840c9d0304240918321065135063c3846b08de06140c09221043e0aec3d381cf0f310e3e052838e821304ac08445ef977a2fb460841099cd6021414882930c1e18cc31781090e0235042f787870c9a027c34c8669006639fe18c880a9cf70dec1bc4d41852202143c382bb0622030c06280f71cf6074c2d392928bdf183c3178e6b010a0a44149863302121a64380866d050a1e1c052809b013e0f3419585ef0f4e1e642c985b10396073c206802501ba3a042db8203030214f473f8b8f18722fd46128d41186d3a061cb8207029e05a460884f5177a0e248e145ef8b5a087c3cc81d51d0217bc0ff818100c20372740c21f0c0214f42af8c111cff2ef473f884317d939fe45e8e7d8ee233aa084c70d0d5e03544dc4107820e04243a34e7b8f32076c10a87a6938f16c44e385088bcf086c2f34e679cce443c13d8efc9cf307e40ea4e778b66131273ad29303a539ce2d3843c9cd7183c31782b50e3e39aa738cafb04a634521d9c21501ba026c1d94e6f89f21112736c76d0ea21d3c67b4e6b85720ad404d8e6985b20c42733c27905063b82732c6db1aa9398e05282b89cc30f4c3194e438f4211d62d68e42802b0054012805f00ca104c23a4e5f843e1b2272dc7610cc5396657881809caf18244e4492d800224b2360c2850d8139560b584748d8311fc3604e51818e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c1934f4386ba236279fc1330ac2142a79ec7890b4e105279dc4d909113cde3a287390a69351e09c88b4910304ac6a345bf8b7e066496988809e6716bc2634f2d8c2a198a794d2010a0d1f863f086f9084d3c66250843c9e1f0d6494148a386fe163231fc35901c912363c4926c80cf019c73388a2868f18fc31d9198822b07cc0d140978796132c02e807f03ce0d1c9e58115263a12340c9809685334a2c135424185320a5412084269e17183c23442358b4608d2432c865247a050a784c59b0b193c1e23f84268af3064c2bc49378b6204b449b4f058ac222d277ec31706753bae22691da9dab151492a92869d930c5c1c4833a9d631e8c18187269d5b0ff44a64ea98e420aea753c86f053915463ae855082bf16dc0af4e898b4e3a2273bc0a51ced39062d58e409c9b1b4c7264e2d8b5e38b24ecc6d313b120162d088049cdf169c73748d18b4623423dac0590f6936960ef8da491bf1d2c46f4ea3831649ca749c5970ae915462a8877c9ceb0bc490d4e6182662e4a6fdc051081937360aa831d064d2e4e2af832e844308843b64b0f85b234f22f1c20b0b3a178a424c8490e49260615d82b905f60a7222ec469079219aa12cc081010e1312076c15306a903560a6825880e303b405540238c6a18bc308840c800b2e4c5dd4001800a000415d8305004626042038075057616cc03882fd05723a4c391806d2431008e002800105760ae46cb898101aa01c458780231a810356002800113020f9415d87e31d0e169c2d885ad01aa19b438f862b1cfe074c44188cd1cc2081c6b88df30656036426c83191cea05841048dfb1b9a11746084ea189d613bc949447188e2001a74fc6130c5d3a4e2e1829c9c8707cc9494dfd9bfa30e26fdc17b02c214ca6c4d11b04e63c22587c2b913022c3c31785c30c1e074a587c2b9010a0aec31587231cfe4ebc3cc49858c2639fa4c0c2b9057618cc17e86130c1e0a7246ec7651bf5192e6bf872a83a70ae415d82fd0539044618c8b0e8003044429e81d311ba04e444585090e7a02546c4864b000226142a0898091bb044429e8e430eee044240bc6fb1b3a1caa402c5c511ad073e8758fa1054e4562088c7e302221e847438005039e48a491783f3100a4b7c90c41cf9d2604443d081d31d0e02543c488dd012a1cec31787a1039e205c3954e9d825a26b274cc42119f53a4e088878701293a3e15083aa822319a40888d8983a604e40598d891a8310246a04e7b87ea13b42864c838dee11a240bc723102e360a625c6e30dae2ffa088c11119d5035606a8e8e937f33342cd8c82928f04a402945e9a28e251c86842078c6601447304111822226fc31741119896074c00284c31d0e19b43b886950222074c0028e010632081c2f482090256076a2f4c8c30f2217a474949d593aa333a625ce870cd21a54336877111861e4445d88410222074c0028e01062a1d0c18d831d063218cc745840700a2081c73d81d903b6062c1048c4b1d250446307862f1d0e074c3c387990c1e19b438e877108d222ec1428c11079e044273dc3d3081a01446f981d903b60c540c582091cf63a4a745c0871d15398673087fc9d2b3a548a68f97054e438274ace9505420aac7c84e959ef60a8c86a45e9918a1eb44618791253a17a457e4e93984a17a64ea85e89d23030406683089d1f18bc31a87431be61032744c123033e0762741c6651cb60db233dc6930cf62c32737c19f1cdd0b4e1698298989f396c6274e8181b63a3a6cec2d305b211a2038c60f0f0e01c2426c2d30529074e2d885ad0eee074c2d88cea83a71e5c0e985290b6636742c985b11099074e6ce81d31d0e16cc2d885930f2e498c42b8695109b0f3c4264d9d8b6616c42d387971d0e3a443078e811d1218ca294c6950e59074e0e985b11d0e001474185290b6216b43bb45298f2e16cc396866d0b62164c2944d058d2a36725e5c0d72581074e0028e8717960c2406281d29797001406b81d38256074a294cc11195633ac3a4837b0a51074e2d381d317960ca240bc8171a0939d600c81291ce9212e6bf884a9d23183c319862f0e3e220c23483d305a61224747c0c906113a360fe92929d170f4c0194e8987a61f842444e8786ca1dca426c74910993a1623886111cc13a0e2d985a70c1e3a0431983d324a61ff424481351d053a0674088829d07036473a4e818c1e178473fc01b00621ff20e8c3030575001600287a303a216c409c93910f3107460028e7f03a222920afc4cd02bd21366558dbf16be0df44264e7f8f461e6439d863311924ad40034e7da5be001a73cc3df0911066e307819a97272ec42a28b929b830e046e04e739e1e45b413b91229c7f031471f4e6d82560612735c4dd08651fa685d8f3d230e40e43f491448397072c5c14dfd87122f9a6e6c53d0a6613d26e1c7490a5136b630786329a733c0c8bc844d22fd001600289bf8e863802002c0050c65264671d8cc0910f067422248778fc235b21ddc6e315b10356308862e800b1f8c00240118ec605343a3400580220a7c040804f000a18bc28e860f0186034c06a870f10ed084e635867d159d0016008829f009e0f340028011053e084c46483bb0b5a1e840e7872a8427013c040840304251ade1e8831e8777020402786691a823044040804f0cd2350400888c913220ab4443866d07761ddc14f8d4f01de) (ReplayFast.packedGroup 6 0x564133863f1b2e03340608085061224f414490ce831f16741bf820b193906360428fcd13c619d434289e9190627da0acc8f9218a06340ac80852179063604390c682b301bc040808302b23d4c0c989d3059226d20acc3cb09960a34145805700ee038401b81590106415a0acc18d031e21c2037c0cf019a0214014806f1f9a0dcc0ac826904ba147c4f989e91b2e24f4144870f0dd509760ac825d06e601bc3c2866d0aca0d8406780cd1f9a1c2401480cd04d20d8c48b89e712de0bc478143638c760d8c776470b8512274231dc63b0c7244da375c6eb0c7618e488446eba2c618f488643638c7a3cba12ec15906e619b412e89fd0ebe3d0a1acc1b71ecd097606680c10cda0c441b0878482b30dcc03780cd018219b412e81590dd61f8c037415982b20d8c6cb8fcd010a25c44f98923127a0a2477782e912ea0d6477843639f9a033c066870a82b33f3406780cd0cda219438585650ec61cb43d1897506c60562432c7e3019a0304375cd9706190dce1b98d970dd51e164d589f68dd703340608999061115f66ea8f4086e70dcc06680cb073d0dce037837312c615f4337cd97128515f61c48fcd13ea0214144914905d2249a1b9c97b06bf020404282b7011501be037835f13fa030400b866d06e61e6c03a856b06d21e121b9c0cf019a032c00f80c10ffe15f4336848b06e508c604380830e6e08c42d0843e8afb1d6c1b9435f80de19b41af85658ebe030400b80750ad637a21b9cfd913dd0d7e03789e3010a248c33a868513d227dc3b18c8313e605641b189751a9a0d7c49e8245051243421b1c0cd01960e841cd415993ae0d6c18c815906a501be1b1806f06e6277c4f4851f13ce1a1448b451f8ebe19b47a1437386c619b44f286750cde248c3af8f4313f50d8e03783630a3e0334014826f019602140418edd1d660e7c1b98ee28a3f18f44f7448b819e0334375406f80de0334065839f0c7e0e6a037c36313fa122c0b1806f10ca3aba037c48b02c63c6c067802b1cfa021477b866d11fe0b243ad8087010200ac00b808306e63a5c75c806f0aca104475a84c106ae147a037c083010e23fc06780cb00de17642be85590a6d23fe06780cb0bae15442ed48659e36021404188651d7a0dcc77c4865810e021404188651d720dcc77a48658c6e020c19b8eba8a3f12bc4be433783ce040428d8865066d122e3ad80cf019a021c042866d06ba1dfc3cd88470bca147a1b5c93b051227c21b1c36313fa020c75b80851de6021c7928343019e0334065866d0eb60da43bf87970f3a1e6c419884700de3cbc79584411fa10d8e33689ef1faa3f3c7ec89530cea19cc06680cb004e00a413489051dca122c1b1815511fe3aac1998f1706d60e724a9cfcf019a00a448a82691dca094c1ae89529fb33f6433a866f12393f664f0867912293f564f1867512453f4e27884249f9f020c75b80851de6021c7928343019e0334065866d1f9e1dfc3cb879d0f36211c03784411e5e10c47958fd18d7627427e7c0cf019a00a44ab875f0e1e09bc797863b1dc93d7e39c83248bab16bc20185d5111138c636a859f0b1933f601784f710523d7c21e4c19980a167451d49bd937a276253fca7f0b3a33fa504ca090b3a166460c4bc9979238c467e4fcd810a021c1564fc985723f1607880a8965f2cbc541859919f93f0e3688dbc9f830e142ce858c9133353404547bd8f7a22627dfc6071b1d38663698e1884431d4c1104b0f961e1c927dec3cd03011dee72d877b086a1ac2321c7570c851c9e7a783b10e4d25c61ae8970883b107442847ef86f60e245f683ab050a1fba7ddc38906f6486a11dc23b06493ede1708d6e9f6715fc3cc4fb187be160c94f4faf905208bc21e434b8e8e19ac945834a9daf3b5c22890f89037006c40d434b85c20d2c13340af809a02ba7d6c38107553eae18d83249dfb16bc201850681ab03540194b0f89c22c3a454c8a90c5139e62788e789db7094c77e4d579f56355c76d4fab9f5609dc13990e29f57433413e911880b3015c02c805d1d553e9e2758f5895131a045444dc78f12371a7d2c55f0a1d3ca62d085ad034901c62d88f28808f011c0384fa19cfa0f4c0034f9d9b2216a42a38f9180a2141a4aac75312a9347e2708348990718546414b099f222c2468f4f978b6214327cac6f710253e460dd8d1e9f1f06ec0d78f529f1b12641f14f8585be0a727b5c75704a63b227abcbed07121efa7a3c5af0a1d004e1f380129e833d5c7a34d2d9a5a3d027abcfd303623f0a696cfbb03623f3268fcf6b035e3d5a584c1b720812bfe57f8d2d160a2c543378b0a95ff347c5848b030cee2bfa584c6710d022c2268fc67d0d121a3c68f4d2d9a5a349c33c8d209a5b19d43428d2c9ef71a2c69347ff8ffe03727b1c03b1ec50d26172870a84db09b4134834925153de6015840e828704040a1486f90de0a52795cf2b0ae63c927bbc4d91ae13dc62b781a49edf0f5c207449190de12427b6c7690d613d8e13e806a916f16a445b4f5d80323d727b0c31706ed3d7e0ff81a280f701f403d8f549ebb00bc2074d539aa6470a16dc60d0d2e18ba11cc23905b6099a02dc05b0c651fee23587fa9eb719c43224f59893a20a27a7c2e304d93d36173871a82a305440c34f4982660caa2a8c79d0aa1386e3ae8e1a9e8b0c7c7a28032877316a43d083b89e8b)) (q (ReplayFast.packedGroup 6 0x1c9437b8335011a019c229872d066e00a43ba8f0c80531e6c39286f7066a0234048820500d6019c2298f1b10ae0dac0148ee70c7a0ccc7a18be081231e6c39286f7066a023403384530e5a0cdc1b586f910ae1acc16680291dce18f404885110aa2175c2b7885b0926102c24e8f3081231e6c39286f90e5a1bdc19a808d066e1e1c1ca406b80d61e6c39286f7066a023403384531d5d01ae3cd872d0e4a1bdc19a808d066e1be43c382030a4e0e52033c6690f361c9437c88570e5a1bdc19a808d066e0dac0338d3d1e7242e407391a500d648cc1a2820303fe471c81b908704da129c91e87c72206361c0609142806f04040738037036208b4048829f27064eaa136c32d06661c9c8a1422d8f9e1f44978862125d6129a035c79b0e5a1c9437b8335011a0cdc8d286690df2215c1b580671a7a42e407380c501e20b340608fb504da450c01b805110b6440c7fc840b04e606ec256822d00d50e562ec83738bd610521b5c79b0e4a1bdc19a808d06d60d5c8ed844d1e710dae3cd872d0e4a1bdc19a808d066e05f48d2844b23210cde12b80f500ea012c19b844f0896475a19bd1db089247da19ac525156a14ac3be408d811a479a166c55d0a961762136c85b081610441e9922f1bde175a033c01700563f34033841081831e1c01484fd04d902363cd872d011a0304137c0f50307012c03a40c1818205f48ca40c193d6478a046c2571e4e19a43cd87250df2215c396801f1a7a1bdc3c3890f2162039c3cc85010bd600a489b827b011a175c19c81dd040646dc166902e811b169442d840a80ef12dc2bf8f7680531e1c42d802904de006c018841080531d7c3bf8269066a006c400401f8f0a007c0c1833700522404349836a8053030406687850cde0a7c184801f00ee060c19b8fcd011a249c34982e913ea021c04282892296121c3f1898b0052266a1b5c96f12ca3ab44b44337803e19f4493421d84160872187c4e913250b262d6821f1c890a363a4921a80ef007c14680771362023400f8fcd1b2e239418785970e920cdc2c586cb05920334060830d003e1a3c1b5828911f90dae0468487010e021435f871522950cde00f868f1b2e1bac09587e506f62402187c337133e0dac2c2830e86d70f2c00f4337866e19b400f868d0cee18d46cd83f913150cde1b9801e861f007c4ce891d0cfa279a03bc2591f9a02342b780cd0196030404380831b2e04cc2bb836b061e0e540b182c9066e0d7403b8b511252238c2438389032641ca1aec56512550cde2d880b285933f3400f89f10d1e1ee203bc087010a0a2403b899f12b2121c1c4915a811b02341648911011a0b2400f86890d2619f44e689831d5a273a046cd970119070e09580b28307007c493868913c9023606080cd0f0a060c37583090119060e0958709134902363c2897b128623ec046835d09161e1431d8183003e1d2406680cb010e020c2c78713066e12042d0839b087e1d144d0808f130e02040428f8b1f0e0e9c6fc81c289030234245801f0e92162c9998081010a0cdc3858bed090225421aec08d0f0a18ec06580c101020214115833706ba1e5c6bd8997126a23bc38589cb12d6023c1058f6889030d6c2f4435d811a19b439643379f9a0d72046c63b003e033406580c1066e365c3c2830f06d60e540b189b10d1e1ee448088fd00ef0a24043808100ee021404182ed011a36148a4408d8512452c82d90151f0e452424081e7020202341c583890f690dae06080cd1b2e0c3c7e68081010a0d6c1e78639133e23d41b5893b011e3e2231cc35b003e021434789010f7218e41768289228d1ee67e6891a8f0b18fc4cc46eb86fe0df4471463b803e1bac31d4783810e021422147098102020c5e646eb8b4a07046bd463b8c76273401489830d26244231dc01f0d12244231ccd9711f9174e902926717d915de78789988acb239c4b9896b12ce0a242b2435d810a320c1ae456581020214041808f03263d5228fc7a11381122e475859f0b3a26540e089a88833156c44742598b5e100c12c43cb931e1a4c48e4373933e1a3c48443638b52156c44843618ab60cba1aecd7d003d060e0c1841916a10cde00f828d851a245434789e0851b1ee400f42838a9a04cc6f34145890e1b5470685768053021c04083f90981007e4fe801f019e00ac0138017005219b41418da1028a0a2e1b48e1a8507007c067802b0cda1d6c14583990ab20a0a145c56b0eb619b4141c3690f05097639c87430cc101be36e8d0a808b19b4229890e803f01bc022801f04630c641ae8324831b362c7dc41599eca40ec0db8fca803f0da400f4067819e032c164855d0a96174a00fc01f0196033c06080cd0ffe05640438027010619b40c680670efe1d744ab823102aa176c387892704f64494807911f20a244748948639066d019e33680cd01821e6c1888067124d06363ad88d90915056633683611331038613d8283050242fa022c06f124609ec0c689f302b218fc02b80cf019a032c00f80c1010e020404280830ffe058c1b2911f1f02414488e9105201e038401b84cb07960a34145804482b3248c0c689f300de09ec02b80cf019a032c00f80c1010e020403b8085010625d40ac87ff12ba058c1ca8389220e414c7c1912d202244ac146828b01c200dc0f38101099624c20acc3cf124606344f9806f05020a0c13d80cd0052) (q (ReplayFast.packedGroup 6 0xf7e2bf858703a904461ef811093eb0d941de49f3962a2ab41768ac093e313842ed49ef82e246924f4c60303f217e2447ce55111d279e25e88249233166c48c49e5996e339a147c233058e0a3a4f1c61d052611a24c7c7492729196e0fe865a801300241e282250555171e4c7922c857f42e42ef91f683eb127c2d085c70881010606b80c5040207d40208bca80fb01f415f930c93c31e842d5872d098603c402a49df8d4618d474f89b88c4b0e0437082e9048a1892289c5130a2a40924e9c7390e86198a02ac4c300aa12fa4e8c9d119421b8c5ba49d18dc21b7c5a746bd89ce064c35e44db89b635c24e7c2930485273677e87411111272e2b086be9393121c25848ff91fe0eb24e3c74b0db2228a4e1c97b1b1a3daa4dac74b1c3126c61c4928912f5250e34386df1285005e00b8f7893571d3c33e876c93531a646cd49a599c21b54640499f93862a3a4cec4db0911266e1c48220932f0e6c16b87b2932b1b6c36c8ca293270a44218498f9cd636ca4c5c7031025261e74f8dea859b03340a682cc92e725cc52442cd8eca4b64166498389d225e23f8c59d0fe125f669a8b1905e230e24bdc3891ec125d6536859d199d25ce1c48a3692e331fc3688c8092df21047b0496b8416088220dcd1908362a6a19fc33f072d08be39c873f0e8a3a9a086c10d05e5045611781150c01068e0d1843e92cf1d4c5e24121824204c401949658dba378215ec7610579258e24c8cfc866b1d3c19a49278ac2249a4aec13b1b5d0ace1598db88a57021c295489b8b5e38a2438c3030569219e2a4889a839b168c433407b839a21c203cc07900f525662748f9c83f707ec95549579cba1e24003878724a121d61c08e148f631d4443a4707825a271a329c5b10e0d06562d581948a7f169429f45278d0e1ec2291c36d0985135e077882483cf135c466836d0a46149c3298c4e8287079c0a1444f92ae113c22884491e41255e8f191d308ae3c9a4a9c7350e861cec42b49518b560fe425f487f8f4221fa1b3c79f06cd195e32b836e928b04cc38549438e9215d442c87d90e5e27220a0c20b02811d6634587590842181c12986449277162c9998f6092731d5c76d49359d3e09a2498c7a3060e1a8c396492b8e9e19c437088588be349542f8492989d624da493c13107fe142a38bc6db0e2d248e1f68506923b157c937491b8f1a3d341e246438c0e190a48bc3831ce924561c1857492231e842d585fe8c83181c3398640921f34340c98a9c8dcf34c469a86e71a6524263b08536904f1b4c3708b3285630e14047859f104e0ac2482c6e31f81240e307800107f2229a480c443084e0b7c386454b961e1cb21aac6791c250d4e350862e85c30d4c1aa82e10a950c3616b830d018a2a621b3c3670ddb0c9439c87808d7b121c37686bc91ff49ec19d48fd8cb21d047ac48f98a8217c247acc7518be150462a428184e60a0489948ef86321d1a475c7a311611c8639087988ae3181c3aa857091cf13ac24e8faf0a1923963288f4e91c70fe431a48d986fa0dec509478589b21e1235bc0650d6d068e0d181a903fe10f2091c1350246084245fc4c70b4a4a7c260489f8d46216a0ebc38917e901360eb804d03a922462e586008f7b3b6c3de8642910f21a4319487181de219602680a890af00f41f44855862a0ca240ecacf0d12319a384c709102b22fc19448038f4222c215ec5570579172622182b909b635e213fc5c904fd2006018829505360b7c05c469f8d3e200476182732121200613e82711d811a7e8458ebf04ee4222312c69f0c491ffe1bf8dbc8fcb1e8490446c79f2a320c29c86c68fa31e8c181872c8df71bec40a47cf863e0ca23e4c9450c61000e20280028f8f1bdc40e8797098d1ee61ad80e48f6b10d46d3471990aa1c623c2c3d3253d0a8e1768fac85430a8c7cc8f7d05423e4a3bec5b919f11dd60ff92928ebf052423445219ace1482393c8831ede109a38ac4e91df91c2e2a6888a8e130fd4204850514391bae18e812306511b2e1c286e310051afe1fb8f468cdf451419990388cbf0e0446f465d9c56344a32cc49d088518ee09d83288c7332c466642ab85ca34fa151c2a3229e0a9c87142a385560a8c86b46218f2e076a2f4c04f1d1515de24b88128acb1504601455d8e3e39a22acc65d0f91152e94582688a57136c16c84a689170f4424545278cb2197c3a3452586f63d5a280c0e91ec50bce100815481ef03dc17944fd85ca071c26f802b01b9129e02f80f501b9124e26c8fb0891711840e344818136076a227d1d7089a3cd21e5c6e10dbe2d421cacb0912710dce618838917c10dae5ed838918590cde59c838916490cd63038f5a859b053444f427f8b4e221a11ec031047a39fc20940fd81fa1ed213dcd51057105061c1859d028109e637b8f2c84eb09d4875912704e63c4213ac27904f609d47684279a1820a04770426f84321802136ce6712050386070908904f63afa070c28104ea3b02048c5d71af60372035cd57012203840358d5701220384767422d977a03061c48c108123355c13f828104ea3b7a035c2791d9900a63c3879b00d61df401487991b8e16a491a402980523142046c37b17e901ae3c3837300521e6c2ac85d11b8e3142033c38107062852014c79b0e5a0dac137879b0e4a1cb437b8335011a0cdc1b587870052140420a40298f36) (ReplayFast.packedGroup 6 0x125462d448597ea294c3a99205090a22ec104855f10821cf47b08c47036a1b7c3ff49c7a69a381239ec7a10e79123e5298bf5091e317a39ec5ab0c0510ae2158733961e3142348c689159d18961be88de8bfb1284213442b83ae06bc5cf8c5117ea10ac2fe927111e917f61bd85b1240a1a4445d820910823a8c7b0442b8f4217f20d7cc75049e31445878b9f0856315c0eb87330a7a06bc39e88bb1a3106be0eb839718a2293c31281330d6206ba399c1d7173e1d4c2158c5718a21dac45d88411ec21ccc39ec8411ec231cc5298bf5138e06d41104733973626b4399442b849e31445878b9f18a2315c09c85b103ae348429e8d470a1210ac39e8d0b1a7b1e9c90c4d218ea616c43b588bb10823d840c581d504121a445fa4cfd84723a0a632c42b014a31923edc7a50fb5315e62b837f14a5315e7438cfc8e671ccc62b4d198eda1d4c5cf41af84123fb40dd81af1f4641e41e686f1030133f6358824f03ae0e5c8e34b858e021c0c06e41d799fa075c5c24d0b8b5a087c3fb81d5079a07ec0c04cfd87122e7a4d7c9af10251486047852080173d740054cf98b3a263a2f8c5410be1318633e8c6098bb04cc44b4c3f8b32167c61f4a4b8b2e292a5f7c13313ad2e6e0468bef149e31745cd838904161892666c0c7244932c62af822a98cb16c445a850909de1a92585ce9b1de20a9c768442b8b6222d4284850f09de13b42078b0b009e10aa585cb0b081d18966328bef04422e6a2fec5b1123a04b42af821f0bfa044c0ea4517811e1892005c00b0a2d035600580d493f7002c4fd457f801615fa004c00b00110486005812093bf002c4ef42cd80160b324c3c00b130d152e005854a8f9f002c3e748878016221a108c00b042132760058e2e8247002c091470980161c2237dc00b0df513f600584fc8bd3002c2f442ab80160aaa008c00b002121a600588688123002c0484071801601c2638c00b1e89179e00585e68a3b002c28e4c6980163a2a3bcc00b0ef10c7e005831e9827002c6a04a1d801628720a6c00b02990ece00583b290bf002c42f46538016194a4dcc00b13712b2e0058d749593002c69e49f98016304a418c00b106108560058214868b002c1a249db8016497a4dbc00b2465037600580dc8067002c01949b3801648022f8c5b90be126be1b6866a84bf097c22049a382562aa247fc25311fd25ee23f8f9488bb185422e497787121fc24b0c753131d25563448671159120260168808924b3ecc441490b801615fc78c8032841f002c107483d8a9a22d238cc2f10e310abe14282ae892b04cc45a442b9c86076a1eac3f110790bf6005813507a9076600580a500ca0bf418285b315520764215838f092e12540e9802d1c8523a63d08724915b099472348538ad60d9a3c9c44d226119a61b287a50f25002e00589248a371b7c749405f8f2e0f12005c00b06ca017a031c73910f9017e02f8f0d00c643a428ac27322410e461388f0281c30384194424b8cea37d2070c745065d03462d088028187168c45640618316034a00ac38107123a3c5f6400b80160d6c00a8668804314548154015802a26dc030805f0ac2092a00ac51b001605b406880c30456252c00a851b12c225dc4748383135e002c104890b05e20ebc42988bd12aa0da44d9401592ee146c4bd88e9070625841c889b30ea6018c02f890b002a276c913820b0d3e0b9c1d78853117a03843b64015804200524bdc5610a360344061806100be04cc0c0822b129736bc5c948ed8ac2195e937874510c1146e09583290e8a24dc4db439d8ea62b2a032c0a5057500563f2856700ca017c23d86a300290e461b4800a849704cc0c040d386f625ea005c97701a6195c4ed89f90496268c005875111f2230c3c8839111d2082c28d85e28723018402f839113b6268c47c88c50f5a08241e788ed1295092e32b866901a2030c2ab839d049604ac11549f98cd20344061806100be15841258187025a08aa32bc9b70cd2159c32b40d38cd2034c4d985610caf04cc125451b80ca489c84f80612006146c32b48ed86f60e241d6465792ee0194031806100be489c4769003213e424c76283831c0617ea1cec06100be155c0c34391825605fa069cda90cd2034c32b86a701860c444bb80d100c601841ce89f912c2249417883908caf19a470d80d10186018402f856b1cda195a631c7a10e55313e2d485f8980716644514bcd9b9e1d0443c4b7584fa3ba25a9c515205126b609989ac883316a420c4b0b80a237b233fc37d06fe2892339c6730cfe34843458c688cff19fc33a8c648ce72b3458286731615199e79c8eeb23cd09763a187390e7e1d143338e0904b9092e02f824a85bb109c22182df10dd08be16e822e962b036c1cf4b0f82662292584c5b10a1d2b2e1c48edb1b0226aa556cb5316a906362a9826e82b305640c64a9d953a06dc0d88fd6953b3d2c0d78f728857020c215415982b206ec0d78f50942b109c4c044d58ada095627a91a8849f093c565825518c61a4c581424f849e31c47bd8b14849f093c12a86851599133e26a84cf23dd07b622591e283c307840f690a881ab1d9429b8db30e7a1d1406a4a1385d20bc45bf49678e96335246ec75112cd145e900850c81ab237406a45158a2e146c28a91b88a2f46ec28b91ca93f71e243a3857f89f215fa4fbc21f0b5a07522bfc4f70065)))) (q (q (ReplayFast.packedGroup 6 0x29942a08a609b030dfc1be8a189a5b0dfc5084d2586f60df45954a2994520e1458d4c139b2a304a66dc37b06fa2cca51dcb2b070a28ea65dccbb16660e145224cbb87020e0c5114a3986f60dfc51c48d58ed622ec4468e5706f62fda226d1bd1e3e11348da44838ec21d0c65d831e846b35e424180d911aa08d2663c80b00a2104a27fc747101613fc6fd473d83821cf2662c85912c22e52543ca8718a132ee21c866a992f33242ce8a68950f150c65d4a7f94fe16542cc8a86991f499c1bc4c8d948216746104c499482166460d4c47942216745904bd19752166c5e8400386360484001831e96f72dec6644a7b988e29ec2cb8a5a988f16642cf8c8e86c331241b0859f192d30be46e898e985704b42d881d495030df41bf8a1e94cf2a041c18c208cfb0dec1bf8a408c2f16c453344f79946167c547442f8c2e10bc1f584f71f19084e1098c8d0cf920be2a7882e97832b7c2cd8ad0951b3394608825116bd084e1098a8d1b5119f633e8c4717822c5a33ecc4704262a3433e421384260ff466d4835985619c461745fb8ede17ec45d82e70faa20d415d4c8d8d1e1a045834103830e040c1794c7784ba0c92549c165064d12ce00f866d09652a3669f866d1b3512ce12e842f063d06e60dc84b295132a3433b8a88905332342cf8828905f13c42e2882e832b1e941148194951b2a4c3388a8c94ab29542cf859918ed2f7e3dc8bd90ce22f7a531ca690b3e31fa52aca6314a9315e5e8859d14612f063448d2883131d443a98bc0820706240818186988f084c6238c56993b0ff431a4c478426311c3dc801f0cda32d412e842f193a0c7a65ac133065132761ff856100e611f2630c7450e7235bc4e949238ac214242b089230241315e563801f1851311e109801f1a7e30a64ef88a7167f047c19443599a5a3e3c1ac903c95c332d46634a838e9e2cfa453c74306360c744dc88a694cf04e471347338e66331251fcc6114cd15fe2bf8a03070227fa510ca3f14420e045214a3f87060e1459848d79b022b82378c4f111ae10f437887c30a65281632d81fd11aa0c9a4cfc3ff07da0c7a48ccbb10b362e8215ec14f0579228602083c1040a14ea41fc2fd065119861be837b1671080610282010a6511de1bd837d16350e4e330859d0b3e2e9a0c7ca6d0b3e321207dcbb10b3a28b206fc18f0b26084c48c8ead01be22842ad866d01f5037e00f866d07ee38b4263847f257611dc20b842f24a20e4c27580c302760c7c05380df107d24663f18d3e9143244c344891915a61674502418f8fc6063a413c1331e09197641388a11851063e4cf8c9d0cba2a0c46c818e8cbb19b41a0418f8f721d24623865d18ae28fc105880f031e0e241748ab8993b34fc109866d193a156c07dc13301f5327654182e70e92311c32e8c57031e28fe37086d71a49256e4ad8a3e9507084c1b287b9003e19b4192832b04ba10bc515c12f063d1986515859b145d0d866248a8281f722d43d08419077216a44f483611b2203ec12487370e821982621ce2116ae1b5c66947b58ec21ed240ec25d02963272109c81d04252f0e105929c967f1d443a98bc2967716a44a2435786ae2cec36a8b3e86af1b5c3718c42808b01141ab8f269bd73c342299194991b29dc2cb8a5890531664646481d903a20a4639868f159d20a640e868d0d262c5a2bfc38507062a820d1c5a1034506862bf81a1105120763f1881c9bd30dfc1be89fe9967150c6594de18ba630b26ecc7a3077e0f0410b89da95c705bc0ba83c0934b0274261467d8cfa2b8a4b8c9710db626926eacad10b3e281a66dc01f0cda18c43e487158c221c5233ec67d19b52b8e573867715c50eee1dd8aae9963153c6ec45ff8b5203642708c4f196217fa011c6350c5e008c3a180510651371e5fb86e316551d7e6a8875e9b730ff46844daf8df235c26d4ccdf0cfa2baa6d3cccf0a8232ea2b2c56518093686081832890bf007c33685d98c6a0fcc42f453f8a7e176238ac613024119ee2a687148b8f18442e342138cf6084a6c6c0c901b208aa65ac54119691de61f687789b171b7c7844d858dc215d2668c01f0cda20c43964ae195c233426c0c6710d122b8a46cc37f11b131862cf8c7a95c319f45704235846a13646bc4ac792aa2c1c33e8d2292ab19c43448b0c8a4f149c4aa852718c22b1a6bec241086135e627585a3020b068c082843e9aeb320c37b82791d620f22531c59714c5359e0628e068dfb013c0ed46618dfa19826abc3610a1614342a485a30ba1351e3c484eb0e8d35064d980109a7f2bac3448cd69a4338cc6624d1995b6150456f4c579c4a2dda623cac30d1230b261fc5af187e142428383f1024130fe2d784ed13660484202850e973717640ff843e949f060c0c0481d903a1a4c3438b06949b0bf40ed4a4b9f2214224c1d2630c051cf643f854b0e7925664ac8547081e260a2f8c5950be11a4634888f58d121a0458b486b8b621d140a683ff10d503560a980d485631b8c1584123826a048c45689fa8e67166c63d46919a521a3c5834495987e292c526448f87ca36da242c1af18e9075e2a38982835f1ccc21581af03ae31445cf808d0e92319c5298bf5090a123c62f88f50fe2082c27486df0da626c46238c6f0316064c7ac8c5a890b2fd45298753090a14f424a82090e7a311c36f859f0d22263a24ac9b10326) (ReplayFast.packedGroup 6 0x14c3a287390e860bdc3e7436384261dac45d888d0f1a49c409587690c12188c1f287731c021d1439c874311aa10ac2ab82f700a6365c3e74053813e01cc02942f7885a14dc29883e302c20f7c6ff41b98e921dac42c88bb0fda1f9a046c21f02561fdc0ea8af112a23ef2033c2130372023403382f7151a29da1aac21f02562aa2197c21f13450bde17b81330a7a038217bc53d0ea6084c3b688c10dd222ec42082f706aa273446742f785ee3484546832e85ef14f43a981330d7e3d1c4e284e480cf023429e81b914ce0bdc1fe840500ce375c0dc808d14ce14f41fe840505ee019c38a885480cf14f41098133116a0d8c03384950dae1b541ab85431689019e1c1838100ce150c50d44958ea61db445e88bb0e92258424a854314ae38c42cc8c8687fb299c04687530372084c3b688bb10820ff4467c25115590ff617b808d0a7a084c099865712ba0ff217bca67011a14f43a981b904261db445d874905ee252c2028715177e28fc5038dd51c62233c5a14405843e16b409587f7080a075217bc2f71a420cbe55688cf1a310bde29e875304261db445d874902662b8417b832e95c314f432b435598361da427a8c29135232dc68c835515c1306e099894e9833084c3b688bb10822e6260ac74902660bda197c7491b460e0c718832e811b299c0468a778ea6084c53b4bbf8426375c38a898e9733087c09585ad155301840ea4a19836a2862503ca07119e2862546c7531471101e7008743063a0c6c31983f3080e00ca53bc76d117621045464a7584121f72538c9d512c1299e0dc8a418ea628ee1098a398eda285e46287ad117621043f7408d811a252e099894a9423157c32b4405808e3962046c08d04b210124c3c389271910160dc8753042602344b1895d0266253c4c3898f0dae1b545a38405142d261e04689631219259e73d8db5081228724aec13312cd101610587dc811b023409981e90b5e35a42028db4811b257409981b9042602343a982130d6a244c4c786d519451ad63a986d3137a25841f285931b6902361c181330ea61db445d884f011a209c2b0898714e2296453386b514ed261e3a482f6811b0e0c3a9808d151d25b66ca813303d2000c9c089cb155205ec632495d8372084c3a9876d1176210406987dd0316082461548558426063c4b043fd8a7a22d447183fd10a9238e3a9876d117a22ec3a486d51c623a4c4b0859b14e9215642a85450a86322242acc3d0a823102322c3cd08460aea2bdccb3189913962728cf10a8a314a272c54318cd0cbe6498541191506e66f6864503720cbc608435d9b2e36ac19283ef08020c7a197c55f135a16a4099894f065e39ec287895d08060d7450e41b9982219146f6855f026616a4284850f135a1d4c1f284ed09ca04cc10987490eda238445d896d1482312460d81b9080b10143e741b9909e1f5c5fe87ed0daa121c0dc857a8c8b305c4718ded0ea621545cc8987183219141988fc3181919164718ded0ea621541098b990ed6261c46086e90fc62fa460486451579261e0998a11130e084c4b38cc49423282448f84030185261e4a782591639259e46c894f977e365c4b383291cf6102418f48e398221d4c42a8ded042604cc4c38b9911c6253a4c3ca0901860f944708c8c929f084c60a8cc491c704cc33e808d8ed622ec44688e107ca36d42d7808d1cae28e242ac8551bda084c4a7856511c630643a9876d11821ba44c38a111476261e6cb898706521d0c18e8df2930f04bc08f898691c730643a982131852238c6aec8d9131d238e35188e3163930a66cb8c28929f2154285c1330ac20ff61fe8d5d0a1521566f6875304261d243b688bb10aa30644a7858d182b1b4c616494f8ea60cc442ac76d1176213c3a481330ac2209c4e58c1505ef215417b47ed8b1a38c43f642f78c12223417b89d909ca253a701c3f3063d254609585ad043e07540ed85671bf2060402389510d92161c0ff930693bb087c2d681db013e2aa448e855f13ba2c226f7cdef180d378e6f186349bf3365c37583290e8637ce18d89df937218ca4c3c96910d2277c4c38c0d157a1a641aa8c089bdf2fdc72b8be89bdb30444b18dec982b2ff46108c150d6a306a6f6cc2d0ea6084c24788e094df26d45ed4a5794de3a4c12c8a569ab71a8c47148858f1216844424c1396b20e246e04ab78dae356a500cab718262802323c2b90c8e0aea664c3f5063d191630582530842191264ec6a3000122b6456800098ff2af41228b2a982716746e14b3598fe166c6644b298f4e123258ec6d70daa2ca2508c98f1f861b5c59a451d9b2e18bc3a1851c93871b5c36a8b1c8d830f9436048898b36258238ac3830702286228ecdf30a3917561c183811421096644482590e2a17524b3c127110e18cc3a1863a80071d1400145c78c1a171a0d7c769035d19ce1bd89c28a4f149c3394963982636da456c6a319391ed634c87b491371e1c05d46198c3222b20c6c5cd03191ef62d28962869b1d244b3410d869a04320f4c4ed1135071615d81c5057100de0f4803683cf0f640f345c98b9211a22bac74b0ae91d5e3ab87bc9267015c49946cb8b3e1b2a2dfc1eb0b7d24d616a89348ae31d2c2b848e78b4a239a11ec01b047905162cb81449b5316947d74491a55a12425dfcd970e11221e6cb888694cb2e8c2cd8bbe8d83398c3608e7694c3)) (q (ReplayFast.packedGroup 6 0x311c55b8a00816704cc059406780ce086e5de82830266272c5ca40678b261dc403388bb026625b44468c5713b20f946da40678ee222ec44e888d0f1603ec5d986090d822762030c3311b2e36ac192812f1c050016029801504261da4033825900c211dc1aa80050b0a2ed43a7821b131d0d5600a821300a6019c030847704b2370c10dc6d7163d018612c87690662045c095811f025e221c03083f9000a370c3688b89176228b45dc820b0bf61f8c6e44067854a019c029801504260a0c09989cb172a370c3698bda80a70054029821b1232258c1c9421b84360a9600a8bbc8437086c029801504260a940998c1b1386370c29e88b5185e219c44b83e506aa2e442a28ba686ab1d241aa8a2f16422f1c24386ca86ab1d2436a858f0e6215144e48b96854b1da46dc9271172a370c36886d5115a2eb210dc053002a0a9460d821a854b0054096894f08ed014e00a821300a624641c99271025a29943a882a5116a030c29e83e5137a2f42152cba5197d014e00a8bbd0426005403380531b8614f40998c2f112e0f94537421b8baa28a2033c01500c30dec5c740538da61b545d4401580a60054030825919c90186033806100a61d4c109821b0eda22ec42082a514c626b453d42a58b260d5210dcbff0b2e167c60e8a451d3a302a033c015054a09643a9806704261db446287ad0436014c27242a5843632ac10d8053094a1d4c03382130eda22ec4208b9900c300540298061054a0d8412c8c96854b086c0298061197600543a98213054a019c3b688bb118a21043d6825912c2101c5b48389092a2fb2203c75304261db446287ad14d22d645e18ae4854b086c029806119761d4c10984070eda22ec46288410f5a25845a3838917da0eb41d5820b054a288a203c21b00a6018465d875304262ccc625898e80c3014c00a8061080e258c59a40618436014c66d801502560184203875304261db446287ad117621044b0838901a60eb40c5820903aa16c46eb40618436014c66d80150ea6084c599898f080e312a00ac21b00a61d4c109874900ce1db445d88c510821eb4030842b197600545458b7108ce0e245f688a3092b0a941d544678b32334c4d68d00802b086c029842b00c21d4c03382130eda23143d688bb1082223424a85750b26119c28c81330abe143c1f280150c5115d6029821b0856129665d848088cf288c2cc8b59135a2d8a215c42b00c31d4c03382130eda23143d6821b00a601842338a8b16e23444105929d1601119e65d875304261db446287ad117220dc45d884108ce1294597856f062e0e240698bed1d920eb419e8da5036a04045118199002a37043fc8863138d119e10986e112b6119c5b444a599761d4c25244958dc22df2030c21b00a6019c095875304261db446287ad1176210403085b3092a2d641c480d3195234da28cc75304261db446287ad09cb304c57244a5842611d224ac12b00c202ce2d980b3000707a4001886080c30dec3a98213100e018459a898e80c3201c1bd812b0ea6084c3b688bb108212045e480c300c21292240c21312c111d63b688bd0ae9119e105899a8857019c3a98c1884372904033cc3300a7019c029842b043619ec53b442d82560cc210dc21b00a6019c3a98213085610b446c828308ce310c4c744678ea61db445d88410712034c1288a19044110b6033927114ee10ae1098a8d0435101e2d983e3825602cc203433186520cc43a185188663365c19487cf0e86119a10dc06700a60a0c60841b984361202029c06700a606e4215833107c62d2c3a982131ab910ae2a9821f0b5a04ac1fec7f703aa011c0c081fb0aa61714725433180a6019c59d81b90aa60ff419888d9120e084c655896087fb1e842a9847483731d4c51d81b887c72cec0c742c9859200021b1c37f14910d5e06280a8866316842e286f0837306e460842f787ce2fa20dcc0531676019a029c067042606e402982f711b20cc46eb87f512c10cc610983310a8a2d1c4b0859312890cc61098133128a164c4b0880710ce0d5a17bc05300ce1d4c10992711a4a0bdc3b688bb10820cc41288b5486631d4c3b688bb10820d8c1288b4285ef014c109806724e234943a982f680a706e4033821300a60cc41f187f512c21b544b88c790daa151461d8c2911ed0f8e109853d0266306c4a2883d112e164c47183e5136a328a198c0530372019c3a98331042614f40998c1b112e0f94470867c80a71d4c1098a390372019c938812b0ed217dc6fc8c0700ce49c43a9821312d223841f2805286c71b5444441b980ce1d4c1098363037223641f187f5195621621f1c753042604cc4a2883d0b26238c1f188590dae24bc38441b98372019c109927106f629c41b1806724e2375a1f1c1330d6a20f44718ca286c706e450b920483731d4c10981b9163a0d8c48f88d910b10d8e0dc8b1d00ce1d4c109927106c621641efcbf70b3630121b1c1b900ce49c469241b98372306c60842f7980a2fdc36a859b131d06e6033875304260bdc32e81b918422ff42cd8e3510b106e63a9821306c6247c46c81b886c71d4c109927118fe387a17bc75304260bdc48f81b905ee019c1098c2d0ea61dac45d83310a9a305217bc06724e2301c17b86d300ce49c4095875304261dac42c89bd1176164c1f2888d0166014c6f742f78ea6019c1b18c2c80a7155c09587731c02) (q (ReplayFast.packedGroup 6 0x104165cfd3058f16d4436404186ca003c3d1830305fe022c18380dd1cf23d7c02042ab884a1ada153c7c319062332020c04111422b2429d425b8c7e1e8c1b283c5077e07dc3d9839e84ab0b546b742478b9a172c4ed40a7814e3712117c2d71621085e1e892428207085c081845b08aa3c82112c7870c2a0c3a0dac761036a14ea10bc10303bb476c22b8f3883631cb4245872a83471b4c3688b02830b00bc208417f8e12259a0acc1af1599003e743800e821b18fc1cf4103a3ae3cd422c91f6801f2c3c00740fb8dee3e5467e8c8281c71bdc22e40dfa39a19bc3f440a782b209cc1ac409794161d246018af280f31d1427681210651018e11c88e51e1501666d68c690559003e05d80790f46003c3c383a106ca038c02c812f0c7e037c43e806310b61f440bf83c507821d1439c874306362264502856d060e128c6ba82dd18e2226c05382750a4e0f4c562809681c70d9400780790f4622c431f887d114a1d0c18e831b025e226463880e3044a08a410b86fb084e02e425085b481c71e8c13083c50e3e213403040798c7e003c1d0836510fa229418d812f01f601e442d824f04aa040c251827509aa226c334840b1f8a2b14502809680f303ec1b2863f00f2003c07d86b10f0e21f439c87450e860c6c452812f063a36b463482dd11060a7c45286af0ca2038a07dc8a506ce1e7c0b7863f06ca03ec14f887d063618fc4528ae317ba038e1b283931e1a039c89090e91b0e156412340a985be0a52030c4690862021c1074045808a36ec76c827721c1011688b8b752195003e1b280a9001e0d940308059023e04bc31f83250e720c6c08d804501bf08941b2832506360164097863f113231c43a1862f0e72046c39f874504aa149c12e84371bb23edc15589d2808b1d0c31784850e7e1d143d183a104c20f141e0817f060e128c32d856d014e09d43f2840b158a01141b681a3012e149c40389d30dca037c5828aed141a2c4456b8af50c121af204bd0af20fe3ea41d48f2280b30d943d183270e72046c02c8217045215b40c2405986ca04341e0400f86ca02a41b280610f46003c31f832506561d1439f8739025e01643ed83c5077e13d42b682251f6e08bc7398871014e3a54552405986ca18fc007805900f30c3412d405986ca0cac192831d0c7e1cfc030886d058e04bc1838303014e0b4c18d84a305fe1c7c44c8c71001e1e8c1d0856d02de2b8c2f585dd0b420a9c1cf840703ba207c03c81b107a2016407182cb1ba2025a165c3db1625038e02c8079212644a47c09105099e0b2c0714185a5060612153c3650f460f040c382a70ad90b1e1798838812f025c7658f131d36133c07141b19f3e428c2609191233a0f6c0d884af14b50a9e0e481fd1e5221b2071c0e31ac5025e16382cf1df5003e1b280610f461a6c350863f064a0cac1b387450e7e1ce418e831b113204bc0b78ae302ba0a640198261078a08bc32d83070e3e029c21583f318de0f8c20583d3095a003c1aa90c1212644a47c0900f1dc2441488e905101ce0a9c165809687e710ac1f98b41159e12546e88b0a892b43047c082a7220910ae20383a287e70f8c1e983da86df3b9c2289136854b10ac77341859b9a0612030c061054906ce2638d6c80c3018405dc365015101860308365129206cc3b4821306ca0cac03080bb04ab08a40b7825481770d94195812f064a0c6c07282130ed20e8408184a3017609d426a840b1f8a2b1433490af1f523c8c32d83a920fd040e1b287db13ea15b408140bb86ca0c9439f82130ed202ec26a406186ca01840d98769045213d4195816f23410bd61b2832b025e0c9418d80e507e501861b28325065604bc07281b31eda01843ed873f0f4a1d0c05d82f501f501861b280e50ed215b40818061077905fe081817f077902a6072832b009205ac03a80c7018a03d41cf89f480c30cac0978325063603941b7817f018a0184054898087e7378c03083f3011631c20bfc18700820dba086c327021a05fa23bc3b501f510ae3c99136808b0114333442580a20caa1f1d1951bba3c321edd1a7233a1aec8a942d795ae121c57a41b383660b5c67542f59f8a0d946d582f51b963e1415c434985122d7217ac3651b5601841808799081a0f4c4f38dcb14290b5e1b287a50ad21bb20d9c365036615b412dc4f5234106ce1b3863f14da0f8c66783650f3e10ac203834904b60d94502898d0cda1d6c3cf88a5023e04bc0b78173078a0e9417382d71532032c108846706da0e641ed84251d4e0bd423b86d1036511de3be8d0c88cf48741a5406386ca018a215cae306550f8e1b283e300c7018c4bf43e386ca024c35583e30f3e0d941e280fb065636ac0308301025e2194315840d1b960f4c50a440781b64cc212dc205162a096a1f1c16f065506ce0d990a2836b347c1a541b39ca641ac0d981b5119506c683581b11f3d0e4e0b790a286c3466c894863d235d0d565db8ae504a63362186c3650452040c33442a5961e3392124cdeb2349086e87485151e1903ee1e2830d078102ce2d4850f12f21e841dc888f13d20922033c88d113a27646fb8e4c802b04b44ee4005800a00545f140538a861ffa002c2a51296019c002859300a6005412c83e301f5019e02980150436084c00a8053000a019c0598bb3163e2adc55940b384260054029800500ce1e2c3c780b318ae) (ReplayFast.packedGroup 6 0xed64d98b928753094c0478f7e874333045dd8cdd15d20e7e0c9867287271694436433986722d3c36d8b7e870b1b7436d8aa281571a940558df086bf0dec1bf8a4685a70d7c19442999776303c5ae8ce705320b4a1afc5b30e8a1ce43a1831d021a0b74050849d0d490d6674c8c7484a30944607426384c618ca1a4c1a3153632b41a48b7e86af036496143558e96206211ac23507c235e2128cbbb198232e466e8cd504a238ec18b87ab0ae109465dd8ce304a22d721a5c29303b90d2620d852086731b8c36e8cac82430fd409042639016098a100c3cb040101860308085041e17f4019430f8e5e05ba0efc4e1120104063a481df15120404340867117be16446838317071236620efcdc9131d0666069830f17d9040641a86810cee309a055c04f015500d60ef8101033200d414743338e9201ba193c6f70c2a1f2a187c285031623f2186c373066e0b3c49543079afe318a180c0051a55080665186e316ed068e0d18201166d0bfe3a58fbe8403068c10042fb87ee3cca121cc6d188a121c62c40598c1e090c02c42e59a6a37f469582e517050bd618b8b8e85e71db445d898f11be1b645c042e59c3a30e216bc8cd1056109a167c2cf12e50b4e1768524859f166460f8389179d0a9e1be82a685971b8c52c426d859611320aec8cd02ba00c413642cb85963c5422991b0859711642258f1681df187407742c7800a2e0c0028d33187209445f342b388123322155d1c3236611248db40ef841e03bc0428060807b00f491d8e0a81571a9405580c525250aa606d8704854f0dec59b42998692338a0fbc7891b61061e0c381f71a4d02ee30d8801017509d6612838917ad03be049820f0d860334077426d8c36056212ac6c5053508061c18a2483db07b44f5820123b507b60f691f6836b06d436f86e1168507b60f691d6840311248f341f78db21b7c65641dd9f920ad20dacb570dc631ea0d9c96117b502a622180a9084d06c66d68c6905b9068e1c28381148d061e36d86d91941043618f8801021905be3a587b682bb10cc6cf88cd01b635f20acc5e1084d055e63485e10e4d054625b8798821b1d0c05d831e820f4edc68140ef8c36018491d870c8177126c2214097812e1b7436d86d91691025e04b8b730dc6327a04bc6df0dc22d3202fcd1d1a1e16e467d400f8176003a015c82b04ad003e7438365001e1cfc192400f805608a402f802b06ca003c2a9815080bf00ac1b287db005608a402f830301160c1c17f802b0f4a0d9400783c10aa6061c448882280bf00ac3d283650656025c904805f078a01ec15d405f80561e9404b920906ca0c9400782a905f6017c1da8041058e36ac6cb855305560804086409786ca00ac3ed836500561e9423b805f8cd200aa020c54714f100ae1b283a5005500de3ca87890f0e001c7d081b28057003c935863f00560d9401b80410f46017c0d883c5077e07dc04b88cd01de041c27e872a820f1e8c39640ef81de130204bc0410f460d9402f83bf078a07dc1cf86ff0e55017e1b2832b00820c0c51e805f006e2334045802b06ca0c9415584c080bf0d94195804106ca0c0c01b802b147a003c21c843b0ec20c0c04582ff064a1d14155886f190622fa020c03700560d9404b804106561abc466835f06ca0c943a182ab0c5a121408184bf02de017a020c09706be0d94020832a812f0d94195802b161e00dc4cc80410d5e23341b2832504da1d143a1831d055636a42ec88f1049e056426084bf02060774159879702de110c5748b131b7e39240d188bb1182216404b87bb1235010601b800f08720d945158324806f00ac1b2800f00821e8c2468037078a0efc15387a306721caa01bc02b00821e8c24683650606003c19583250e8a1ce40ab8037078222840ae4041961e266402086af00560d94007832b064a1d1439c831d0532055c2ec812f006e0c7c3de8107077a08140aec4070bad041e3de88f10b6e121412786af04ea2a4405c91fd0dce2c5c5898dbf24b2377a020c36500820c9400787610e8a041c0ab832a820f09743a187a3078a0f0438f8466808300ac1b2832504ba0bd4358402b8c7e003c935802a806f057429d402b836a00ac0208b0f0d5e0d9413682ca80570d94195800f06ca0b3c587802b087237ec6d5402b836a003c1b28041161e1d8416783250e8a09540978fc506361834083866b02ae36ac6fd8c6900560b4c1808981170a053c29d81ff040a19ac16c906b20463c348c58f9f2242428c199803685a70b646a2884d108d0b3e58781b500820b1e1b286b1058e09b619282750636128a0dac36506562c3c02081b50d5e0d9419287450e720a6413682cb92920b1e127840b158a476a0dac04106ca04bc192831b036a0d7c63841b5864a0c6c3a18745025e047c00787610872096c3588157077a0d2c0da82e505760d5c1cf415782de055c29b41b58ec2124402c8d1f036a05760ae853084b710e412e40418c7e1e8c1b2800f0082096c1e082c709ba0cac0ab816f1e6e0c92163c0410f460d9412d83c1161e003c15385cf058d0a9e15383270e8a1ce49c742a782ae05bc299425b8082036412d82ff021907f63b082110cd5010612d83650606022c6ec804104b60bfc183830301160374587800f040a07f41658e7907b20a9c92184908083096c17f83070606022c06e8b0f06ca003c6ec820503fa))))) (q (q (q (ReplayFast.packedGroup 6 0x18c31987430c22184c0c7c42b0651018e0298063023f003c1b2835c80df063c6428a6d15d633a41bf8e6480c7014c3dc800510b6183c037806318360e5c0d8811f045a0c8c8c5411f8f0e047c028862f1b2e273c2158c691016193444141b180a6306c4eb8331031e29b43a48c8518222bac674822d0db6245a037c0530c5e365c3b4841b0d5e0fd420083ef06b61f3c0ee842b05260012029c76900de0f3c095877306ca014c1948005125a04bc3a2873f0e720c746d6885b05a626e40a181b105ba1abc027816f0b4e02dc3808d7082df1e640ed821f0f4d050e4c48000825f1d0c3088613107d01be3dc806e811f30445af8a6d1786333a037c0530ed200f4037800f07f20d946d5406f8ed2014c01e8259177a084c3b48053007a096457587530eda23143d6822d16be370460840539f9a022c002403d807a014c0378213015e08040478115025e2c3c0c7412f931e1cbc3a9816f048a2c9208ac201150213dc0d9408f9bd208045078ad91572167c240406f800a01bc08a808f0b2625140c7408f91b2023a08ac66d158e1a4c344868f035e0c9c694408f8402263c3978753175e2e3c51b8bdb0a2e2c92037c201000a23643a48aaf15862c1c5078ad91572167c3a98389131e01bc3368ac70d0e2c5c19381ae80a700f42888053011e003c43e836506360c744dc8daa815f0df41bf8a26811f063c3a488d9000a36b442d83e50cda02bc08a8baf171e28dc592808f05d21b2c371847f0b220ab43d482ae822b00143598753062e1db44c788bb1172231442088370f5a04bc1f9837506ee0cec0a187eb262e0a3c6e08114825f0cdc1c481158dc63002057cab907762582029c03d02661c244a2403d80a600f43a280af19d634ac3a58caf17061b8c54f867f161e04cc6fe8c3917261fc468e40af80a633ac01e8743056618ca029c115114a04bc00780af007a014c2598ac680a7014c057818f1b0208046174115815e014c1008d3f0229056e33680fb049d056637b869d11d104560c788d9185d014e057803d0e8a2c3c09988d91726045424288dd040224340298693131d014e507805315dd04563a283a0815f00f418e831b0e8602bc4ef800e815f00f405788dd063a0c6c46c80051b5a216c4dc866d022a1f8c0c783bd131d045646c88dd031e2a1c3b588b9106e263c1dd8dc719be3dac5de41019b124392057c349161e001201ecb3f0079016646b898e807b00f41948cb5020221f4097821100b202bc1cb8dfd153e32bc5c18115011e3dd202ccdfd072e1fcc33f87e300b20c2c1e583391c6e16443d582c6820332d4194803d10fa04bc002821100b2001446c88dd031e080408086f719063e5411c81590d3a23a46d38dbc82b32364741866d185d04060c7820111b21d242c6822d10a2040202cc7871b5a216c4d480631b9613fc02c8c690c9a262c12041418dee320c7ca82390a72199209dca0f0b322bda08acd2b1c2e2e0a080cc1116be0ccc6e08ae6816f3c2c441829501b635c201ec767007a0ca409d80b7020221f446c8301000a1fcc0a08b18820321f41948767007a04ec05b8101022a303c0688dfd0fe6274446c834d04a10456192839711b208b446e87670f12331c0ba817102b6034423e87f50cda06d44c7410191b2056205bc87d016d037e88690d904e63bea05bc767007a0ca409d8397016e00146fe8101130a04bc22640b78ece00f4194813b0f12183c6d6874709fe0c9444f8dad10b611ac307816d016e045436481f501bd04ee3c4813b1a8e083c11a425195d20f6c174843282b71d9c42b84850a4e1ab413691bd236a05f422491cc82b305643f982e482b3025c57f834d11ba1db445d818f0b190406185809307961b9c8bb40df8b06240201ec87d04c60ca43b38cb5007a04bc06f800504a1037e3c3820f02b100f619487670d522bfc18582990f0e331c097820f0e8e2024135803d064a025c1cb88d902b605b40ba817114aa037c23c82e5020215ea131c87d04c50f86351863484c70ca43b3813305321e1c13141598e8e13ec40483e102b1115614985c887970f2c4f942638c1e098a0a0c807069a1624366814116b9113643489fa8837106c317444b8d460d0221dc54d112d10e60cb8ee504e23c0221bc3830fe110ce1a6921b181d10c630a89ae8797284c61a8a13079510ae08f812f0065106e25586ae8823353c6db43bd877a32043718b5a88130dec4d843f586ba1abc4a443f38ea60c5c6b243d986fa34b21e5c2eb166d0f16122816e80130d940044299800a0a621e0cfab04d50efe14285d285330a6460743a1933e3cfa1c2c8bb032625ba1a4cfcd056636b214cc3a114d505061db8cdc816f02dc0028298816f05b446c81171b5a216c357806307f202bc3fa814106722ba41a483cb016e291a0a0cdad10b61abc1fc80630cda0c2c541876d1176230445e87bb02820f041df8a6082831d243fa88d907b20f141c28858816f050453580b70cf2337205bc30b016d0506185814114d50e161c28af91556241456a43db91b22c8c5128b3712ee2db21eccd1915d10ea60028ae8828334d4178814107510f2e185885b079619b40318c0f016f279419c82f10752082c05b43a996da2f5468a83a919310f2e42d806307810f1650589ff23fe280a1e0cdad0ff611bc02243bf8e921fd42b289e5122a0ef636e86db1685) (ReplayFast.packedGroup 6 0x22ec4208bed02bb237c592411f801223640048a0916720abc14640af99063e5430a86f710661e1c2d587a1102e1cac14a92630612047c00d802d063612ec0f381fd1c7d023e04e8dbf0eda22ec44688c10dd202bc0c688c50f5a084c047834916f1023e53f8009007a197c5a08aaf0eb2057404742139b7e1db445d888d11821ba4181818d9b7e002401e8225031a0c3c111418d964e2cc45508759165605761418b60815f187c3b486ad013a00f4004800511d20d044f088d9035e0e5c0ae8bcb0a56095c8e3853d061902760048005007a12747ca80af013a0772057c009000a00f424e8f95015e084c0488dbf0eda22ec4208009000a00f40c68199031a187c0d78dbf0eda23043748009186200245618759182d063630f81af178a2f843038009000a00f424e87b10dca063421340af8012001401e849d1f2a36fc3b688bb111a02bc1a5830f8afe0edc51040af861e0024002803d093a187c3b48f950d5a27846df876d11821ba41a88b41155e2dbc5bc8009000a00f4193878b144e0b7410586e5015e3b521a8c00916710d2e24e861f0ed23e5435689e10eda23143d688bb111a1b84111832706932a545868bc31a2d0c9e457800c84471b8456183b717e2290c1118c22861f0024002803d093a187c3b48f950d5a27846df876d117622341128303964a36fc3b688c50f5a22ec4468ab9076e4a74519820b17a508965c58b1b076e2ac204ec8d30ab60892048c49d0b4a35ec27887cd1ae621e40ff84c3013a024437d899285e7181c3d842138f4212320cac6ad11d102be2db8bcc8013084c00440838c2a1694119849d0f7a204c32c82930066020c4d28b84801300f400780090ea623744108bbc80132c3c0ca876d11760024369830f0f1e02ba004cb0f19ca00243c6878f0eda22ec057c74b114629b2004c19500120c3c36c8ce8801302bc3d18d4d0606083400488ea815f065405782af8e5e1d4c5928bd7146e0f6455c86e10b3a0f12057cb0f015e065415782f3061f29b467c8cce85e71e2c17942af832a00f415788f10eda22ec46f8b5e80cf1b9403342cb8b56200a146c6e1131d065601e8195001d08ce05183fb06a1089624e84eb10420fdc0e68f5903fe14fa0c6c49d0e821d0c6d4832880131be4004411586f60d8a059c55b016500f6029830f19461ee41878053031a0454037803d0e9230b4547834b1a2506360378053061e19f208ac11500de0d2208ac7b9061e014c08a8a3f135a20a208ac053061e00f40d986910f0e045201ec7b90db600f4193818d061e014c5478bdb19ea344c10585410fb90636037830f000a1e1c0298d29022b147c66b408b877e320a035c2330f5d00f60378349064e022c3dc830f00a6045401e806b1676244a08ac053061e28fc01e806b80de014c187867d06d60a3417382bb056a08dc11c81b30cda01ac583403d8ed2045400f803c822b014c18781148117022c5f7808b0ed2014c0c6866d158e1854112815a81170c3c045418d80a601bc18783270f1a0634547836b17b625ac689418d8f721b6c187805305960d74694866d0f4223a40c686f919a10d7600f876900790b2e36d878d064e0c3c037805305962f6c6948753110a1db41b583851a050d2e1b587f085970c3c0298a31151a0b2a1a4c7b900090c9e0378053185a0c3e3dc830e80231854008430f861e0dec187806f06c50c3e1a48327061e1a245d787530eda22ec46288410f5a26845d7876906950d362b7853886930c9c0378c00864f0d242cf8327061e1a243b48a370ea61db445d88c510821eb447d834b8fde00f21a4c6df061e1a2418083e512c22ef44c788dd066704cc21d432780de0c9c2cf8a48864f0c3c36f83270ea61a244c7432780de2e3a187cad9061e1a04343806f000a014c3368b17158e2b3c0a0882715d50c3e187859f141d0c3e36f896115710c063a484750e5e363a172c54512850b860c98c8e8187012c06142cb8596287a16ec6750c850b1e60d896c8567006c3e740838032020a157c7890725098634e832683a313b41ea41a1819217fa041c0cb034101ee041890a80df3a1c587807b0c7e01ba045c05319ad01ee04581d106ca229403d826080df01bc14cc75317790a3e187898e811718fc0454225886a0974112426d87ce3142131c4350a9e2422059c8d10165020e04180870881097e1228ac48117022c3b488a5025600f212cc15305c1094604f8946825304a437e42418e2e12c43728f06846b183c2218daf1e15065e0cb84391da508067278bfb09c506d60da85410a8a31520dac1b518bd07d62d88019026e1a920dac54319e506c62cd88ca82df08a436441318b5203d40c180750abe04c42874147893a373c2d2890109c2036412f4143a1ca446c1389168825f086411386fa823f1e846ce898280a7014c08f8063079e014c6cb8063025e18cc3b481430dd614744b18e01000a24b43a2873f13721abc0d8853d0ed21ddc2d6812b02de342c13f81468363018c029800503360a144b182130ee222ec42085ee828f026c04f8061970a0182090c169028d018e03187e302420c640298d970e8618cc15988a7001e0772090c05300c60ca40da83250362014c0318329036a1f8c09087b903bb304466f8aeb073a2ef20dac00f03a224c46ad886483630d6c00241219b5a01446cb825906960482031c0531b2e)) (q (ReplayFast.packedGroup 6 0x1a840e3848b05ba0bd6223800f06320e5c177cdfd05c3470c157c2af1e350b76192816d0651071e2238633089e18440e342d18f4217e42d6887f0079040e22382d10816040a168c44708161ab4327844e859f040c167844e804300845a942cf84d2071c6b5875d09e6058429a42cd8b0e3cea157c451236d0a562b785d0851b15cc2df4279803a00dc0364223801e0e5a01bc3cd00ea0324455803683cf1d6c111411b8d36046a0dfced72201059e07983c682770d5c24441258c66108c395407b81ce42a202ec05d00fe132c986407189d606fc038803300f6117c0928d5680d701ac1e7810c815716c445a8e39161213bc055410d813a0012035c06b021a059c3b186150f0604ec4358d47028104ee09d86150ec61e1c477413b8ec618543c186f709d613a413c813a82cf18543c186f71f2a320c6e7849b03ce09e41e4828d0d3a059a146c6f5002109e630a878713c609e20f3cf950936185437b8dcf0f061e1c0f3861904f304446a0406b80d6320c37b82758472274c700406b8c3e021c03541678e6e13a4218406b8c2a3e5437b8c8304721a740b385b1027222c4281927102f610c4310873700d614320b3c5b1137614e433587371496141c40d8652816f059c05b41418d3a1b1c3b18140820f041c67a426d86da393c25f40678f4216ac1a0872b0cda019a134c64f1a7509969388de71049096606b82588043144c0104259818a0c4212ac291057108f606d8428830b00640c242258b5622c209fc4e1027d088e34b877e81db10041f780ed1371054e46d8152843b2a748248a9d1ac23f1a0a9cdad0c8d05363a0873b0c221d940a68259006503b60a980ed059a09a2076c76501d9055e5e58e810bb503563da82650d3210d471187c101aa26e202dc93500b608f4134402f8c1e26143fe8633005e055a0a2c60b0289059e0b386c304aa2042109c60f1b9d07f634e813a8173128405c807a83eb1d2c6c541e78ec6320c1e4827883bf2b7c2ca8adc83bb15ac00741c38f361a9c3bf40ed864203b20dfc13707fe3e5a061c137018506e6064849700a906d668a859b194906861368c84831f1e840d0872a831b0d64698415d9a3a166c6574147892e35f209dcf9506da038a08fcb8508d100463c38010822b3424494893707fe1d0422a89b28223027c0fa410d8f0e04447ca410581460fec91440bd8b6204b40dc40af81ae036438740718ef201c2043c009017a02bc2d9809d000a1e1c1c780870936019439089e305fa076207dc5270c2a03ea05ec09d001200142d98787038604ac16940a18b66028425440af801202f419780ae817b02bc04e80050382002410f80bd021a380205cc1df084d02be04e80050f0e00243b48d3c80f7169c737807a813b3a1c004408f8cd61194331406b90363d742f4403f8dc20f12004c61f007e1a4401f8769001200f4047806b1651023e0048115007e1d2c047809d0ea61db445d88c510821eb405786d901721632057c90f01a502760048115011e00fc3a58be5157228dc5e786d905e21664465408f807e00245c78753013901ae004800500d6185401f803d1b9e196445986e5050a23743b688bb118221043dd808f0332210408a82f506f230440c58fa6811f2f945c78ab90db23792035c08f001200fc6df876d117220dc45d8005007a0454035810514fe02744c786d9015d04160048769007e023c3d3848d0079023e01e8009007e36fc3b688c50f5a22e441b88bb000a0454035808f013a02bc36c898f017304ec167938c815f2c5c7b58d2e813b30dc5618a49183e1b642cc8d54811f16ac24e81470e821d0c082832880d722343a58be517c228dc36c8df518060f945de88e7179d00fe01f8769007a0024002861f0cda007c34489550dee18540ad87291b3a01ac9e082fb15d501ae30a86f70e52367405c878713c602ba01fc03d001200143c384ad0c3e0274047829f0fca01ac41986f7190602e44f18285052202bc0d78115023e05742a287710ba600fa0aec76917ae174c0da82830eed047e08a8ac31492307c61282f505c2481a057c69d18c2063a035c009022a36fc3b688bb001200143c3803d011e1f9414f809d0e2202bc0ae818d118a1eb445c88371b7e002408f806b06e649dc54a406b918a1eb445c883711762104004806b0009047e08f8d16831b23143d68bd7179e28dc10583ad0be22f14410822c82bb00f40048a49183e30944278579182e20840ee40af813a00240028787007a023c3f28dbf0eda23143d688c10dd20a7c256861f035e02bc01f815d06e62a5493b8d1682bb002400288c50f5a22e441b88bb10820a7c388806b8d660e241d583ad01d601aa08fc27512722bf201fca7f118a1eb4461879111761f545eb8bcf1572257c51b8545041608740c985e31a920ebc0df85bb0b7a0e2c177803e815f30c45618b8f0eb2305c14181dc811f00f40048005011e02bc37b861519060564130869d04721ca44e98d9d27820c941cb832905f605d46d3822d239902be00488d9015e36fc3b688c50f5a230437488bb111a02743888009000a1acc53f815d023e197c5b78b79155e289c49f894104a60b74105833504420ebc269838d05a20bbc41d411f98622b0c1db8b3880d72fb4764893900d502be004803d05960012047c09d0012001401e808f190608e4057811f11b20a141578a7f0eda) (q (ReplayFast.packedGroup 6 0x643d0802b008200a44c282971096073c02d8b190396037a024c6a30f4203d4092804900e9029e3d080190fc6172c42486a3060e029c0c180750c6601262a980490e862a4c2e340a78f421cac01480191bfe1f8c2e5870f05c604240e788490d46014c58c813b014e17ac20f40a78d4601140e3882b032e06fc1b784510721007e2e585cd00321e84418801f0a520c1a00fc5cb0b9a20c43d080dd056a0b7c395401b9b2e0064053801f001e1e8474887e300361caa00fc0190d4623a400f8cb10035029e06780cb0bb502863728053014220343d0802b050e180c2d48cea80b70b5402d402f805e003a050c6e5005e00a400c8dff0f42001c102800f132d00be35188e8805300ac488802f1c820da4014402f859200ac48885ab00321e843f188850f321cec03686330f0a03c2015c02b06a61a843d08735017d00ae114821900321e84050802f0b5616842fa85ed00561c9435180530fc6265c63a918b014e05840b683291e6e014602883a2805f00bc0bc817b074a0642017c7a101421f8c0298229043217e44cb89fd0a961a8c63a80a709ba00ba053c2ab02ce0b82050c0530452018e3dc8dfc80a33a14271820112a618ca017ce6b03c60f7431940218eaa33ea00dc0cd019e1c3a00cc7a1044a00843d08fcd0e5604bc05b802108961e84682860f0fc20e8c01788c700a6006c3af8d310c66012c3178c9d01da013c028801d00323f3407c8063024612ec2d081a880c7029c0e1857c805f00843c3806301420aec0318021089601d407987a1116e00ba09dc05318e9018e03186a10042112c3d08d05016e183c3f083a3100616a402989850ebe06340cb8b1881db2834076819681a3112c00740638682008606880b70c1e1e1c3d0809502e21a84351871f001e0db409281df0036006400e80631b5a17a40288799110a04ec19480771ae20c6406c840702aa37f454f8d5903220bd40108c5483bf05c4351878701a2183c3d0863307a62704206417181a2183c31688e9110a136a068c8830e3e216a05bc5530f72183c3f1863313120b5c00781cf00a634c43178787012a034428f8171046a261405b864505ea077a0b8c7e30c1e262400781cf00a637f41cb863305ae34c43c3809501a20c94194817123860abc0efcc5917e629445ce839f159907662a98600839f1a842a841c39a622bb42108acc81e3130c02a80f10c9505be3b0875d0d59053661c8d1d04162a7a076ca730842294206ac3c12241024e2d585ad0079007e14580530386024c04280810572007c04080851abe0a8449e40938126035420083ef02e21f3a06ac09302e21f22049c0930bca18c2049c28b00a603543da8d312242070c42d8463012605ba06ac0730aae053423180ed01aa31da076c073029a08ec076826a829b18c44a68613029a09aa0e1c3e11312118c200846d0e8636cc0e18da110d1070e1f0846d1312118c6d9805305160214040801f057224f40b281ce83330afc8fd416f868e0d82091c1ff059a1bec44140ff81fe06dc14640a997361742050c095046d019622f836c80531a8440680290f3613840f38848806b048c01a8199051205bc050852505d201940e18ae680cb0284196806501520ea20e1c03501420664144852505d225d479e81de833305bc050832d00ca02a4002897516f6338479e8ce282df02843888035053e02a41968065000a0e5c09182ed071214941448ce306160da48b4412380ca3042054c9d50142019401a829f12ea048c2aa849d036a304466b81990426183c15688450dca02a43dd85c310be259467486a11205048e2aa80a113aa019401a849d02463e546088cdf0332210c3ec83b715d5048e67480a113aa019401a878f18220bb4081c3890f7e0662050c1c3177900d601a80659d0e25d201ac1c300ca32f42b783df02de26fc5af80a112ea06b43c7800512321acc3a9876d117622e4420883707120fcc5f680d31d9200d41104065820605bc0e18bbb181e25d45af878f1bfa0192081c23116bd019618b8e6300ca0a1417387bf06e902864ba826f137e10b466a897504de26fc31c8789003e19b42c980a11a7a1e6457486751a621d8c18c80a503b23aa409140a184de25d44df80a5085a18e400f8e8915d219d43458103090a10bc17c838f014231a409582b284df19b44ba823104de1474399426f84621a245e042318f7225d4216808719ad05be0b78b5e83870f3c4ba41b5833e13e47ac416f8aaa05bc4ba89d5085a335c5758ce912ea27541188c1103861a144ba878b0f1e08b49c68851111a06d43048ce4838712741c741b58be6188a0b7c9750b26105439f89ec80db1cec317873b0c660fe4322806c82d716a47d24103836a0b1c66e402b8f4217e4015810302d60dc4940800f17ea16b452985a1159e2e7c62d839f18d505ae081802b05a231d2081c1030c0205ac0b7871f05b2352c23d847d09be18043d085f90b5a21fc26b82c304de2b2c15c416f82d60b443d086e50e5a112c33686a70d3a05bc1ad8d2b1bfa34c43038be70eae2c620b5c32506321e840b5872d11ca1ce40e1810305a2043e0878b1882d7040c3d08c4f10fe1c7c23d847d07a210944a48412820705ac300402b8f42313c43f8601005605ac223840b059e040a0b5c16b02ee0caa015c44705a218043f182fd05f600ac31a42fd81e6060c0bb8daa85f7) (ReplayFast.packedGroup 6 0xd41bd82e4802700d40538087021a02743b485f717ee2e245f486df05ee1d4c343800d0ede302445d88c10fae004c258897b1819029e05380df010e043406c8008814f00240538087021a036606c8081001103666ca811481570dec5f68ec9130e1f7a053c0a701560364043868915a1036634480350e921b7c56d8ccf11f222ec1bd858c8157029c1bd8035010e23740778c84814f043405380ab01b203b40748261177a0dec30f86910ea600d4077c6df131d03b600d87d31176231442087ad16be1fbc5de40e999be036630b80088157002493880de814f002430b80871909006e00d80a18f72021a00dc01b016e006c05380a10156329c2cd80d90c4a22ea06cc8f924e233da055c01b00d6028400d829f0c3e1a4405583e501b222ec44688f315b207d4037866081b31dc43b6853d24fe0f3c46e40ab9b6e006a050c0a70036326c68b806b1a362bf412282eb014223b462f40a78036123c52f408182721584055405981b6051a00dc01b053e198400d80d9053e1ee4004810d010e016405380810dee320c11c8e010e7207f44e940d98f7200d4370829f0c3e1da4004810d0f0e03b406c80e900b2185437b8c83106638040ad8239090604d4169830104be0a3a076c09d0102021c05380e98702037e04e8c10814f1a0401a86e1051e09149b88afd014e2b6206cc10d04c2016604e80d91b7e00d4370861f00b1036637083811812218c1228abc8103027401a86e1053e2c5c344824524060a3a03bc7b9001101061708c74802f04cc00b402787a2269a00bc54d1b22009c93880e117de13a444b88b51eba010404081a5002e036403b401781c2225c7ae9271116a13a45f780271b22010404081a5002e03661548d8d007a37f46ac8d531509005e07088971eba13a45f79271004e22d40208081034a005c06c8161057620c467686b1049e08744b991c681b3225c45a8d7101c213a493880271b220104040801701b2333407b82ba81b3038444b8f5d24e222d40d28bef0a220e5406f897320ce463484e918f23123f8c7cd85df099a03fa040c0d9029e01de29982170a69010645a88971b2203849228041040607e4527404181c2364445a84e90a12225c03b881b004e175c9b084dd008236cc2138646808322d46c885d709ba2fbc1549361248a49c411580e1112e3d740d284e90a1201dc3ca80270a5e0104207804b007a0bbc242404187ae202c21380050082059463a800505e901061ca80412339009e0999271046e02040708bef09d236442a6883d087603a4013881b009e491401983d1034e1214356825681d7038400740e984ca10ea073caff05fd038627480e11e7d0346018861d01cd021604280d081cf0a4c06840e1928a0fb427489270a0a365c50e40df9156101c54c882513f20ada068c469133a110a067cac1141a082c57d40cd8c0e19d401f4027804e3d72065c227116d02fe0998b0f13ae001205bcbef001102be0678211027d02b655f8aa6804f00b40138c3f0309029e3a481b081431b6434183e71151015e1e78056811b156c070407f8b5606e203ec411015901d6196808680431d3c01040698e0215da02dc46f0c89015e2d6808c80a30f3c20240498c2a03ba01dc7870f1209e4238402f81f6093a015c3cf010d00a67388bd480271b6c3dd86cf0d9a004c1f386050481008e1859180803f23b401e401b8c7e027200cc88500a6008c35080190d2a007c00d802b03b2063200cc02b0036008c017860100521a5401d801f0032154c028403b803e008c00d802b03b209a2017c01b0052006401784c91ada057c8f2402f80461a8434a80531a620124017801f003600a4015801900ae1c7c0508601007601fc121822f00b634e40348beb07c60a9403a816902ea09dc16082531d5603f475240698d2a26140a4405b9b9605240cb403b805600bc01180570e3e02843d08029003221dc02986950d42006c8be8f2523c201d403e913504ee0b0487b8921007624ca02bc0290032015c74291de80af00bc79380190052008c3508053045e012434a87a10e56016c00d8057227209cc87d4057804600a402486950f421cac02d8019003e1a84029822f00d234c42ee807500ad01a689d827321f9015e350822f048601a402b86ef1a65015e02b807f0e224e141a786b90caa17043798487195d01f602b8d5122c201f49a1850121ed02860508ec701d63c02050c0e901ce426203ac02b03ca07ac0f881ef208a4294802810b1d19012600d802b0b5212ea020ca9714fa121c52e4023803e01042af80290045010600d802b0c0100be00d802b0c0205cc0be832a803f006c01586c8803700a400c8dff0f4200bc1028007050e006c024802f0d2a0064057801f0d462ad405080290b6e1e840298d3113d2010467d402f803e006c34a86a3156a012405085b7005200644f880531a6233ec01780418b522644020842123d100be00f89f1005e08342ed80db0f4200a400c8dff0736360a020cd3118da31140a28c588037007c00d87a1008200643d080d91b362122024c6a1003e006c00c87a100821f8c057880c805f0064017801f0f42055c024869500ea02bc395407593e21caa024c01f005e055c1a0402f805e007c00d8e3f068a1e84015937c808338fc4db401f8036007c12380d0803f029c00c801b003e1e8405085cb0fc6212442580530092)))) (q (q (ReplayFast.packedGroup 6 0x30487740318ea61a24196809d001200342d6810d10061db445c883700ea09144768047045a16b44018d77065a38043a183150ea61db445c8837072e0cec19e824d04e204f40189169020208f412c8d9d094d00c62d688031aee380418e831b0646159c10f888113ee01cc01980310eea397a023c32d1c020c541cb830b066e0cec126827304e2050c77f8323008e05dc3fb40578ab6195a002c0c319ae0e2401a8753000a02e4069818b100a2d7c0568057008902e64208851017100161968005033602e4142841c81871d4c340876d118a1eb405cc78f130e2baa058c009013d00b6099801d0769002e016800a80c71534058404198722c6454f838300c6123424e80b9029a1e9c0208f9519f634c418987b917ce37f418b88fe817330e41c1888512fa040c05c406398722a7c58c874b00d6166406185ab100634d436c8063122d030e54f806b187205340c9840901731ee45f340b785321db2049c769008a003c05380090d0e003405c80930d62021c05b840b0342464c10f812b0fee42bc1e68f2321ea380418d833f236a21cc1d38281094645ea05cc00f182202de05380090272029c00680090b5a157c48e821f03aa044c30040ad8d1a134415140a799ae003c0028769005e02b4053809f0b6204e49388c6511ba14f43b688bb10822f6c53a8aa8814f02b40078769000a00bc0538bda815b003c61640a786d61d4c3b688c50f5a2ddc6e08b06813f01b45ed402f8cda00ba048c133139502369ba87e481130024616406d865a0024616832d001201b41ce8b0680db0cb4004800500da19b40468a8f007a1a4430a832d1f2a320c37b88e9093a344c044820b0be233d411c8e5a811b0cb40048d2280db1d4c19680090eda23143d6806d0cfa0dac1d5406d8ea60cb4004876d117621040028b071a460bc46948c83050a2fb202fcd2119a9016e2d380a509320fac262404580be011402d879d06d215a43c0875b18d5016e3dc800f17ea01b4022875b0236016c0468c670e962b3c5cf8c7305e21b647dd408d80da0b6c022405b80b600d2036cc6b00bf18dc3dc8acf173e094c3dc805f0089016e0308045827631d43dc81ae808322cc0484029963209146954001800200a402282b9047e0104198817506490106022802911b61a5400082bb08460ae411f827b008210b435186a1013e006402987b905ba37f41cb8777215643c478e912f04e6033a022c029000201b404f82bb03a6054c182855d0e4605444414041800216bc20184c6805301043dc8028808300040368dad097a12e420f888280531a8c1e6800100da00a43918dd3014d00a634a80291aa20ad2014c6a1013e001400080190d4600a40878175066100a600289cd0eee011458c40018f721a8c35080a70002306c4c280290e3a1c8c15a82bb009e209446480c70e4e0a72014c0190d421a8c04f80ad0002306c4c280a700520c1441281c50f3216d42ae805b0c56014c34a8647072e37f444182d7124a081c2c083290e7204840204029814e027c350805b0d2a014c3518001003202dc15d882509ae39446fe8b190d3e00a4861808d222100a6698802904a62e341058a34815b1a5405b80a700b602b205bcd5107620ad2056c21b00a61a8458c40a78c66184446d8d970856205204fc00f0d461f4202bc56700ad024e3dc810d0f0e1ee404a800880e7024c039809f020a00f204fc12904a1023613e8ee28117031c06483b280d702240358d0e8113014c681808918b6330c47680b68113330c0448bef179d02260468d0315ee022c687869301121dc445d888d088e0cb403a800d0012324471e8cc3002a2d92046c08b00a6343a045c08b0ac6330a045c08906d24682044c06b1a1e15142a18cc319fe2cec677406b998601861b48f4880bf0da406a40498ade0384024805f02660232024c1930ade0384587813317de37f41cb808d0ba241da00bc0eb002d00c60cf8049033a00c403080b8804b0a6c00ec31b0651004e0ee8366801b187c3b48009021a021c05380130b62007436f806b1b2a037c41683e5090a1a1c006859b0a8a00943b8400d8c3e029c3b4809d021a01ac0098009010e005c6ca80df105a1214343801d0dbe0f940068d430eda22ec46288410f5a022c61187ef17a501ae00e86df003602740048013014e02245968b21167a1d4c34383e70eda00344608b670f7601ac5b5871b05e202b2044c01d0036002400980a7011249c446e408980122d042cd86df0b621a1c1f385450eda009645d88c30fae1e4425a802501120824707401d8036021c5a880a70c3e1da42428009021a021c009809d1b2a037c2d888b10ed2029c06c801d013e04dc08880c31496095415d81db0bce05ec24f81cd011639ac3d38723049103660048769014e004c04e80870c3e005c0868d9501be20b406c854510363d74634820f084e110c372828501d20bcc600808b0ba62eaa045c013001216c408688b1013a1da404540e997f2174c5d140df89de13ac27680d1022200ca06cc09d00261a1c043861f0ed2005c6a1876d11821ba46448ba701b21d6456940d9813a00240868013010e1da42d888b1192a022e03587a68027333c00980a7010e006c06c8c3b1742022c1ce8ad0811715140438ba1240a23143d688b9106e22ec4208753021a1acc63e808b0156320206cc0d9014e187c0d740d98026) (q (ReplayFast.packedGroup 6 0x1b7c36a80050036000442d4017816e376c035400f80ea0184057800501ae0a0c199806124e2019c02280af000a01d41f28017001e1ac40b786ad011626d400d80e3015e01d4013848b0e1602b41a68812808b02bc03a804b015a1534385806323ee009c8f3804513de3ce2025c075015e013c1a6854d23ce47dc050804507a6103c0258f38809f0184057800500ea2fbc8f8804f001e04cc4a2832904b60292027c54d009e02bc03a80d8809f317493891f7015e01d44ac80610a0a3d742078ff90096013c79c8fb5008a479c061806501720604296819881730304843857323f6137405c40c3837606dc85c9087018307cc7b8408982660222057c13300c20226037817e80eb142c09984e90a9201d46c98bef02c6022434e80c080eb01842a4927f01c201d4587808a80eb0184070802900c2152493f8067000a025c303809101c201d405781d707ca0d52057c54924fe018400280970c0e0244070807509d22c3c05783e51e7d02be31388930f5a017c006805701364a72044c133015e152403084e91c72019c44b83e510ce03840488089161e022c061806f0181030e00280e7012d03062a4888b0f2a225c1ff8bef09d210d440e8d92815f152444580ad0f2a0184274889707fe219c6c88bef08c21aa40d389090ec20af40a580af018102e60fc80c0815f036c6b780ae814b037c04b80e9014a01442d7803280831b4c020801a814b017c05285a90065029633a86df095a023c2c980c3019a0bfc0528127017200c4024800c81d302b401940df8b6200ca06cc4e914960f0a014c029001900ae056802a81af033c02f40d5801202b428440d3807a16e4026406d8b2a165c036404588a20112068c4530089033e34580448193108402240c78d060112061c56f0b6903062b785d6817f15bc94940b98ade06a2035c44500d502de21f806a8163127403540ad8b4601aa055c5a100d5029e3c4806a813b1ee403940678066029c01885990139006600d8045012e00643d08195000a2124372871f0c82019c44a40a7807a167401840a587ce0112050c47303da011204fc03d00ae10dc018409d935a01aa002c0051a5501060028040805300140144049800a012204dc0050299025e0028d30812b00140ae4093800a0d62047c00506bd022e00281a28113001419c4087800a061a042c005054d020e00283ca80ef00144be4075800a2742039c0051bf901c600281ca80df00144fe406d800a3262032c0051509017e0028b1880af001461c4053800a34d2028c005195d01360028cfa807b001468e4035800a2f9a019c00519d500c60028a9e803f0014576401b800a34ca006c00517050026275806a800b014c0048005001a348c4d588b9106e007c1e78bdb04a624e406a836506d50036006803d00a600143dc80a7003600cc3a285ad006220bc13181fb1c221dca019ce01003d00c60298031001a00143dc80a70036159c028401f801a00f200dc0530062003400d80050f72029c00f8261012e10d4037803d11da380401a825d1c6a19b40d9401f801a014c00287b9014e007c0298005001a1ee43b4805f006a0624053801b007a00cc64186f70d3a09d2019c00d00de00c40298005012e38d46de400d80a600143dc80a701220032018c053000a1ee405380310122335a018c06f006200cc00d8053000a1ee4053814101a2019402b836b009a00140c4829f0c2a18dc35984270a721994336876d118a1eb445c8837117621040028d29185a02ac5ed40658c2a08e4133870308d1015e02980050f720dac00d86150ed21dec026c6e500ad00c601987b9072e014c002836b0036029c3c38769012202c490c80a500621e9c64186f71f2a1a7413087c704721994083806500be17448e54031814a00c4419815900e60c4415d4033803620cc02980050f72029c30a804d0cb208cc0198082809b014c3dc800506d6006c02686e50dee015e00480051a5230b4348899506f61c62026c053000a1ee400d8833014e185400489e308d2109c14282910472128424f804d0e6e1d343b080750cca015c0ac807700da01c46908de080ef00145ed40578f72014c0268737000a027c00d8615084e127c25084690522278c419876900ad01d6002836b014e1da4336869d0eda23143d6807500af169c0fb87a7042a09fc06e809b1499013600d8615084e127c25087b908d208e41488053000a0dac41980a70f0e0024331866b011e19b434e843503121db446287ad00ae168403a82150c02160c1668649009a0c7a03ac00500da022433e938d17b1015e3b487a703ee00f2018c6150f06031c06b8291023d006e02980bf001b001466b4009800a014c58340058f72001400684eb09da1d04050801b021a002404280de801b001430f8057012624dc00440058f72043400680090f0e025447a800501421ee404e8075170e00c455d4075800a1ee400d80a1151a2eba002c7b9001204340068787012a23d43dc809d18220dec36f8009021a00343c380950e9202dc45d88bd0b1a146c0358bbd000a33a2039c0c50115016e1f4836d1f2900ce02d8293036a00ca023c3a50fc900ae21e806a8037015c015801b010e011a015c02b0bba1ee4006402b80ee2dbc015804780ee011c02bc3cf00ed011e30f80930b5a159c10f812b07fa0142018c61f065a024c04e800d001200c402b832d072e) (ReplayFast.packedGroup 5 0x7e000809d049e1ac48de4007800e136473e40198066024400f80190262011a00cc0330b5e1e842af89e90196024416581c1001a0004031800f031e023406e86ff012e008400c401f80660244007855f03a221fc08c85af0f4222dc165800102da05dc5c9816b0686124c6e984c2802b0034031808b00ce00cc0488005026639840b583e5003e006c050855f0b5e005200fc033026607a42af80910f720034007807f005e0e6400f87a100d21ab439e401f8002018c04186b1004500563d0887f0196124c02a400d803e00cc015800d002a002437a882d07e2365409c8a1c802b0274019800f01a60a5403181390f7200941cb807122bd00360158033002a0032015c2c700650056019800f01a60a5400a8091013a000403180bb00b646ec014c7b9072d00563c380631a790036032806b09c20162001c12d043e24744fb801502261b22000c003001a00cc00081391b2a16c400e8079124600040198db700c602743dc8397017a0b1c0c18f5d005200ac8e380d11e3500ae01b80431b6e02f40c185b1083e1c8c09c8d95003a01e471c8db7035a0cac78d8feb239245cc383817b02d200e403d82c50bd2409c08e91bf03c21f1402e4029849e1ac48e3401f942200ca001c033000204e414f8d95003e000c005c0330a06003c50881391b2a16c432b817b10ba076c03e80c51ace0264750800b105a02fc40d8c690055007e01980910101000600f80510062017c014805700660004022851f03920122000c063006600143a5802900ae0004029809e80bf007c014805700c600143a58001006602743dc83970076147c04f4057803e010601f8063011e021c03380330082014e5f780728083018c002874b00ee486a01fc06300ad00a600f8031001a0144014806300ae00143a582b105d2017a00fc041013a007c006806300660244002805700a6031c43a401f80820034020801f003600143048063011600cc048806700be033c01f401f80c6022c019809100ce00140078093001a029404b80c9076e007a052c0050dc21d2c019800f1f2a01a423f80b101a64854273804c81271f64031808b00ce00143a58d85001901a63d080330b5e018c00786f71f2a18540348817011a02c45e59263016a12ea01bc7b90e7e06ac31d803680830274049803301221ac43dc80350062018c04780050e9601040338063013e24ec0c98044813b018c04e4093882e024c04b80330f72097465a40938066024400780928143093c4da407580d201ae2d7800f001202c40548065816200ae004802a80c72c3c019404f86f624ec654880e8097025c125805e808b029c3d080ab0f31009e36f80508003))) (q (ReplayFast.packedGroup 4 0xc4003803d001e013403380050e96023c00680510dbe162c43d85790b1e1c4c04d8001001606f408b856101a9002e01f800d00a2001436f80030062001c01e806700c6023c3a58033001e01342c5887b0af202b400483e500020fb41ff809b101e01cc2c486cd00de062c00b80110095001e0008033001610641048003007e018c04780050e96003402886df00ce02cc1dc83ed101e0e1c003851e8017000c0068040800700cc4768001800a035c0318033001e000c00580d3052a0034036803f000200143dc809d072e46ec8e7836d04d21ab400a88131b6e006c1f2837b1369002e00580158006027400680050e96018c013809e801700cc001800d0f7204e404e8095006602b401f800d000a1d2c02880350dbe013a001c00d00061e8401985a900c61ee41cb803b0f31000e005800d0066000c020400b813a00340438063007e00143a5800b010a020c033921a801b00cc0078015001a034c14a80910b5e000403187b9026607a400e809d072e255c8dd879904da0db41cc8ccb0f4e3e548e080db23a2006c35d829d22bd0036002874b001a018c00a801900361b4c04e809e803300cc048809d002a16bc0008063001e019403a92790a4e09b435691bc802b008400c801500c600cc04885af001e007c6bb8523014600b2010c0630051) (q (ReplayFast.packedGroup 1 0x8b2000c0330112001c01e80030062018c0478067000a003402886df0066003c02680010e96162c43d8579015a002400585610a0d002e01980630006) (ReplayFast.packedGroup 0 0x836901ca0004001822310a60e5a001d18b0002004c3dc800100c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35608 : (runProg 6 (evenMask 217) (s35608,get4 s35608 0) p35608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h40 h42 h63 h64 h76 h82 h84 h90 h93 h94 h104 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s35608 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R (R Z7183 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R Z4906 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,(R (R Z5607 u63 63) u127 127),Z1754,Z1754⟩,⟨(R Z2505 u104 104),(R Z6392 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3752,(R (R Z7378 u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z986,Z5036,Z986,Z986⟩,⟨Z1874,(R Z5714 u42 42),Z1874,Z1874⟩,⟨Z2677,Z6664,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),(R Z4140 u84 84),(R (R (R Z7557 u40 40) u82 82) u104 104),(R u1 Z398 1)⟩,⟨Z1222,(R Z5179 u84 84),Z1222,Z1222⟩,⟨Z2173,Z5824,Z2173,Z2173⟩,⟨Z2863,Z6832,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z594 76),Z4478,Z7716,(R u76 Z594 76)⟩,⟨(R u62 Z1515 62),(R (R Z5311 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2326,Z6104,Z2326,Z2326⟩,⟨(R Z3120 u122 122),(R Z6961 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3522,(R Z7251 u28 28),(R u65 Z25 65)⟩,⟨Z799,Z4932,Z799,Z799⟩,⟨Z1773,Z5632,Z1773,Z1773⟩,⟨Z2576,(R Z6456 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z291,Z3821,(R Z7447 u28 28),Z291⟩,⟨Z1077,(R Z5060 u84 84),Z1077,Z1077⟩,⟨Z1914,Z5741,Z1914,Z1914⟩,⟨Z2703,Z6732,Z2703,Z2703⟩⟩,⟨⟨(R u76 Z470 76),(R Z4183 u84 84),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),Z5215,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z5855,Z2216,Z2216⟩,⟨Z2913,(R (R Z6858 u40 40) u104 104),Z2913,Z2913⟩⟩,⟨⟨Z638,(R (R Z4552 u63 63) u127 127),(R (R (R Z7759 u28 28) u40 40) u104 104),Z638⟩,⟨Z1606,(R Z5454 u42 42),Z1606,Z1606⟩,⟨(R u126 Z2377 126),Z6188,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3304 126),(R Z6999 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7297 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z4985,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,Z5656,Z1815,Z1815⟩,⟨Z2634,(R (R Z6516 u40 40) u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R (R Z7491 u28 28) u82 82),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5125 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5766 u42 42),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z2744 u61 61),Z6780,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4251 u63 63) u127 127),(R (R Z7624 u40 40) u104 104),(R Z514 u12 12)⟩,⟨Z1369,(R (R Z5257 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2248,Z5956,Z2248,Z2248⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z677,Z4603,Z7784,Z677⟩,⟨(R Z1655 u94 94),Z5475,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2425 u63 63),Z6248,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3351,Z7059,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3644,Z7337,(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,(R Z5012 u42 42),Z942,Z942⟩,⟨Z1847,Z5693,Z1847,Z1847⟩,⟨Z2660,(R (R Z6584 u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z335 7),Z3963,(R Z7518 u82 82),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z5151 u42 42) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z5783 u42 42),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2790 62),(R Z6808 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4366 u63 63) u127 127),Z7667,(R u76 Z578 76)⟩,⟨Z1427,(R (R Z5284 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u76 Z2283 76),Z6032,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3058 121),Z6928,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4684,Z7820,(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6324,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3412,(R (R Z7123 u40 40) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R Z7208 u82 82),(R u1 Z11 1)⟩,⟨Z758,(R Z4914 u84 84),Z758,Z758⟩,⟨Z1758,(R Z5612 u42 42),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6408,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,Z3762,(R Z7398 u82 82),Z247⟩,⟨(R u29 Z1032 29),Z5042,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1885,Z5718,Z1885,Z1885⟩,⟨Z2681,(R (R Z6680 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z422 65),(R Z4148 u84 84),Z7571,(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R Z5184 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2185 u122 122),(R (R Z5831 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2874,(R Z6839 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z598 76),Z4494,(R Z7735 u28 28),(R u76 Z598 76)⟩,⟨(R u29 Z1554 29),(R Z5433 u42 42),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2342,Z6124,Z2342,Z2342⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,Z7261,(R u65 Z29 65)⟩,⟨(R u76 Z803 76),Z4953,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1790,Z5639,Z1790,Z1790⟩,⟨Z2586,Z6469,Z2586,Z2586⟩⟩,⟨⟨Z295,Z3828,(R (R Z7456 u40 40) u104 104),Z295⟩,⟨Z1086,(R Z5069 u84 84),Z1086,Z1086⟩,⟨Z1922,Z5747,Z1922,Z1922⟩,⟨(R Z2714 u84 84),(R (R Z6743 u40 40) u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 Z477 76),Z4196,(R Z7596 u28 28),(R u76 Z477 76)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5236,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2226,(R (R Z5861 u63 63) u127 127),Z2226,Z2226⟩,⟨(R (R Z2927 u104 104) u118 118),Z6865,(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4564 u42 42),(R Z7764 u28 28),(R Z650 u93 93)⟩,⟨Z1620,Z5458,Z1620,Z1620⟩,⟨(R u126 Z2386 126),Z6204,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3317,Z7014,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,(R (R Z7302 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z887,(R (R Z4990 u63 63) u127 127),Z887,Z887⟩,⟨Z1820,(R Z5663 u42 42),Z1820,Z1820⟩,⟨Z2642,Z6532,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R (R (R Z7496 u40 40) u82 82) u104 104),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5133 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z5770 u42 42),Z1977,Z1977⟩,⟨(R Z2766 u118 118),Z6787,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z519,Z4328,Z7634,Z519⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨Z2270,Z5972,Z2270,Z2270⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6895,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z683,(R (R Z4620 u63 63) u127 127),(R (R Z7790 u40 40) u104 104),Z683⟩,⟨(R u1 Z1663 1),Z5483,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,Z6264,Z2431,Z2431⟩,⟨Z3357,Z7067,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z160,Z3651,(R Z7356 u28 28),Z160⟩,⟨(R Z966 u84 84),(R Z5017 u42 42),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,Z5700,Z1854,Z1854⟩,⟨Z2664,(R (R Z6609 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z340 7),(R Z4082 u42 42),(R (R (R (R Z7526 u28 28) u40 40) u82 82) u104 104),(R u7 Z340 7)⟩,⟨Z1193,(R (R Z5155 u42 42) u84 84),Z1193,Z1193⟩,⟨(R u121 Z2112 121),(R (R (R Z5787 u42 42) u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2828,Z6814,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z582 76),(R Z4432 u42 42),(R Z7688 u28 28),(R u76 Z582 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5294,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2287 76),Z6044,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R (R Z7826 u40 40) u104 104),(R u7 Z719 7)⟩,⟨(R Z1734 u42 42),(R Z5588 u42 42),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6336,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3422,Z7139,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7218,(R u1 Z16 1)⟩,⟨(R Z783 u12 12),Z4922,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1762,(R (R (R Z5616 u42 42) u63 63) u127 127),Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z6424,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z3780,Z7412,Z268⟩,⟨Z1053,Z5047,Z1053,Z1053⟩,⟨Z1895,(R (R Z5731 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2685,Z6708,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z430 65),(R Z4160 u84 84),Z7579,(R u65 Z430 65)⟩,⟨(R Z1233 u84 84),(R Z5188 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2189,Z5839,Z2189,Z2189⟩,⟨Z2878,(R Z6846 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z606,Z4506,(R (R (R Z7743 u28 28) u40 40) u104 104),Z606⟩,⟨(R u29 Z1565 29),Z5443,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2347,Z6148,Z2347,Z2347⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6978,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R (R Z7278 u40 40) u104 104),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1796,(R (R Z5646 u63 63) u127 127),Z1796,Z1796⟩,⟨(R (R Z2610 u82 82) u122 122),Z6484,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3833,(R (R Z7469 u40 40) u104 104),(R u7 Z304 7)⟩,⟨Z1102,(R Z5089 u84 84),Z1102,Z1102⟩,⟨(R Z1945 u40 40),(R Z5754 u42 42),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2718 u84 84),Z6764,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4216 u42 42),(R (R Z7607 u40 40) u104 104),(R u76 Z481 76)⟩,⟨Z1355,Z5242,Z1355,Z1355⟩,⟨Z2236,(R (R Z5868 u63 63) u127 127),Z2236,Z2236⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6869 u40 40) u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z654,(R Z4580 u42 42),Z7769,Z654⟩,⟨Z1637,(R Z5466 u42 42),Z1637,Z1637⟩,⟨(R u126 Z2393 126),Z6220,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3321,Z7023,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z7322 u28 28),(R u65 Z70 65)⟩,⟨Z922,Z5000,Z922,Z922⟩,⟨Z1827,(R (R (R Z5671 u42 42) u63 63) u127 127),Z1827,Z1827⟩,⟨Z2646,(R Z6548 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z327 71),Z3876,(R (R Z7502 u28 28) u82 82),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5138 u42 42) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R Z5774 u42 42),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2774 62),(R (R Z6796 u28 28) u82 82),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4340,(R Z7646 u28 28),(R u76 Z529 76)⟩,⟨Z1389,(R (R Z5267 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2274,Z5988,Z2274,Z2274⟩,⟨(R u57 Z3021 57),(R Z6918 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z696,Z4636,Z7795,Z696⟩,⟨(R u65 Z1689 65),Z5488,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u127 127),Z6284,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3376,Z7073,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3666,(R Z7361 u28 28),(R Z166 u12 12)⟩,⟨Z971,Z5023,Z971,Z971⟩,⟨Z1864,Z5705,Z1864,Z1864⟩,⟨Z2668,Z6628,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z363 71),Z4094,(R Z7535 u82 82),(R u71 Z363 71)⟩,⟨Z1200,(R Z5168 u84 84),Z1200,Z1200⟩,⟨(R u121 Z2121 121),Z5796,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2848,(R Z6819 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z586 76),Z4453,Z7699,(R u76 Z586 76)⟩,⟨(R u29 Z1459 29),Z5299,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2304,Z6056,Z2304,Z2304⟩,⟨(R (R Z3097 u28 28) u64 64),Z6940,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4712,(R (R Z7835 u40 40) u104 104),(R u7 Z725 7)⟩,⟨Z1743,Z5593,Z1743,Z1743⟩,⟨Z2487,(R Z6356 u82 82),Z2487,Z2487⟩,⟨Z3428,(R (R Z7153 u40 40) u104 104),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7232,(R u65 Z21 65)⟩,⟨(R u76 Z791 76),(R Z4927 u42 42),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1767,Z5625,Z1767,Z1767⟩,⟨(R u121 Z2548 121),Z6440,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z284,Z3792,Z7437,Z284⟩,⟨(R Z1073 u93 93),(R (R Z5053 u63 63) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1902,Z5736,Z1902,Z1902⟩,⟨Z2695,Z6716,Z2695,Z2695⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4174 u84 84),Z7586,(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2202,Z5850,Z2202,Z2202⟩,⟨(R Z2900 u64 64),Z6850,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z621,Z4532,(R Z7752 u28 28),Z621⟩,⟨(R (R Z1602 u93 93) u127 127),Z5447,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2358 62),Z6172,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),Z6990,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,Z7288,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z4980,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R (R Z5652 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2619,Z6500,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z314 7),Z3858,(R (R Z7481 u40 40) u104 104),(R u7 Z314 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z1957,(R Z5759 u42 42),Z1957,Z1957⟩,⟨Z2731,Z6773,Z2731,Z2731⟩⟩,⟨⟨(R u90 Z485 90),Z4240,Z7615,(R u90 Z485 90)⟩,⟨Z1361,(R (R Z5246 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2240,Z5902,Z2240,Z2240⟩,⟨(R u121 Z2957 121),(R (R Z6876 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z660,(R (R (R Z4588 u42 42) u63 63) u127 127),Z7778,Z660⟩,⟨Z1650,(R Z5470 u42 42),Z1650,Z1650⟩,⟨Z2402,Z6236,Z2402,Z2402⟩,⟨Z3333,(R Z7054 u82 82),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,Z7330,(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5006,Z935,Z935⟩,⟨Z1834,Z5685,Z1834,Z1834⟩,⟨Z2655,(R Z6568 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),Z3881,(R Z7511 u82 82),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5779 u42 42),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2783 62),(R Z6802 u82 82),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4360,(R Z7650 u28 28),(R u76 Z574 76)⟩,⟨(R u90 Z1421 90),(R Z5273 u42 42),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2278 76),Z6008,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z3034 57),Z6923,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4660,(R (R Z7809 u40 40) u104 104),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),Z5496,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u127 127),Z6304,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3385,(R Z7089 u82 82),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3677,Z7368,(R u7 (R u1 Z195 1) 7)⟩,⟨Z977,Z5031,Z977,Z977⟩,⟨Z1868,(R Z5710 u42 42),Z1868,Z1868⟩,⟨Z2673,Z6648,Z2673,Z2673⟩⟩,⟨⟨(R Z386 u104 104),Z4116,(R (R (R Z7547 u40 40) u82 82) u104 104),(R Z386 u104 104)⟩,⟨Z1207,(R Z5175 u84 84),Z1207,Z1207⟩,⟨(R u121 Z2128 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2854,Z6826,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4467 u63 63) u127 127),(R (R Z7707 u40 40) u104 104),(R u76 Z590 76)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5306 u63 63) u127 127),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R Z2318 u61 61),Z6080,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3115,(R (R (R Z6954 u40 40) u82 82) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4726 u63 63) u127 127),(R (R Z7845 u40 40) u104 104),(R u71 Z740 71)⟩,⟨Z1750,Z5599,Z1750,Z1750⟩,⟨(R Z2501 u104 104),(R Z6372 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3445,(R (R Z7165 u40 40) u104 104),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R Z7192 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z4908 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,(R Z5608 u42 42),Z1755,Z1755⟩,⟨(R Z2506 u104 104),(R Z6396 u82 82),(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3754,(R (R Z7383 u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z989,Z5038,Z989,Z989⟩,⟨Z1876,(R Z5715 u42 42),Z1876,Z1876⟩,⟨Z2678,Z6668,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z415 65),(R Z4142 u84 84),(R (R (R Z7559 u40 40) u82 82) u104 104),(R u65 Z415 65)⟩,⟨Z1223,(R Z5180 u84 84),Z1223,Z1223⟩,⟨Z2177,(R (R Z5827 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2864,(R (R Z6834 u40 40) u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z595 76),Z4484,(R (R Z7718 u40 40) u104 104),(R u76 Z595 76)⟩,⟨(R u62 Z1516 62),(R (R Z5312 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2332,Z6108,Z2332,Z2332⟩,⟨(R Z3121 u122 122),Z6962,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,(R (R (R Z7252 u28 28) u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z800,Z4933,Z800,Z800⟩,⟨Z1787,Z5633,Z1787,Z1787⟩,⟨Z2581,Z6460,Z2581,Z2581⟩⟩,⟨⟨Z292,Z3823,(R (R (R Z7448 u28 28) u40 40) u104 104),Z292⟩,⟨Z1079,(R Z5062 u84 84),Z1079,Z1079⟩,⟨Z1919,(R (R Z5742 u63 63) u127 127),Z1919,Z1919⟩,⟨Z2704,Z6733,Z2704,Z2704⟩⟩,⟨⟨(R u90 Z472 90),(R Z4184 u84 84),(R Z7593 u28 28),(R u90 Z472 90)⟩,⟨(R u90 Z1317 90),Z5220,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2217,(R (R Z5856 u63 63) u127 127),Z2217,Z2217⟩,⟨Z2922,Z6861,Z2922,Z2922⟩⟩,⟨⟨(R Z646 u93 93),(R Z4554 u42 42),(R (R (R Z7760 u28 28) u40 40) u104 104),(R Z646 u93 93)⟩,⟨Z1608,Z5455,Z1608,Z1608⟩,⟨(R u126 Z2380 126),Z6192,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3305 126),Z7007,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,Z7298,(R u1 Z43 1)⟩,⟨(R Z859 u82 82),Z4986,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1816,Z5659,Z1816,Z1816⟩,⟨Z2635,Z6520,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z319 71),Z3863,(R Z7492 u82 82),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z5767 u42 42) u63 63) u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2758,Z6782,Z2758,Z2758⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4252 u63 63) u127 127),(R (R Z7625 u40 40) u104 104),(R Z515 u12 12)⟩,⟨Z1372,(R Z5258 u42 42),Z1372,Z1372⟩,⟨Z2250,Z5960,Z2250,Z2250⟩,⟨(R u121 Z2962 121),(R Z6891 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z678,Z4608,(R (R Z7787 u40 40) u104 104),Z678⟩,⟨(R Z1656 u94 94),Z5476,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2427 u63 63),Z6252,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3352,Z7061,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,Z7339,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5013 u42 42),Z943,Z943⟩,⟨Z1848,Z5695,Z1848,Z1848⟩,⟨Z2661,Z6592,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z336 7),Z4056,(R Z7520 u82 82),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5152 u42 42) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2024 u104 104),(R Z5784 u42 42),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 Z2792 62),Z6809,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4368 u63 63) u127 127),Z7672,(R u76 Z579 76)⟩,⟨(R u76 Z1430 76),Z5288,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2284 76),Z6036,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3059 121),Z6931,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4688,(R (R Z7823 u40 40) u104 104),(R u7 Z713 7)⟩,⟨Z1706,(R (R Z5505 u63 63) u127 127),Z1706,Z1706⟩,⟨(R Z2477 u64 64),Z6325,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3413,(R Z7128 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z7209 u82 82),(R u1 Z12 1)⟩,⟨Z774,(R Z4918 u84 84),Z774,Z774⟩,⟨Z1759,(R Z5613 u42 42),Z1759,Z1759⟩,⟨(R u57 Z2518 57),(R Z6412 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z261,Z3763,(R Z7400 u82 82),Z261⟩,⟨(R u29 Z1038 29),Z5043,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1888,Z5719,Z1888,Z1888⟩,⟨Z2682,(R (R Z6684 u40 40) u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4150 u42 42) u84 84),Z7572,(R u65 Z424 65)⟩,⟨(R Z1230 u84 84),(R Z5185 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2186 u122 122),(R (R Z5834 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2875 u127 127),(R Z6842 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z599,Z4496,(R (R (R Z7736 u28 28) u40 40) u104 104),Z599⟩,⟨(R u29 Z1555 29),Z5438,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2344,Z6128,Z2344,Z2344⟩,⟨(R u62 Z3191 62),Z6973,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7262,(R u65 Z30 65)⟩,⟨Z808,Z4955,Z808,Z808⟩,⟨Z1791,Z5640,Z1791,Z1791⟩,⟨Z2589,Z6472,Z2589,Z2589⟩⟩,⟨⟨Z296,Z3829,Z7457,Z296⟩,⟨Z1088,(R Z5070 u84 84),Z1088,Z1088⟩,⟨Z1923,(R (R Z5749 u63 63) u127 127),Z1923,Z1923⟩,⟨(R Z2715 u84 84),Z6757,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4204,Z7598,(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5237 u42 42),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2232,(R (R Z5862 u63 63) u127 127),Z2232,Z2232⟩,⟨(R (R Z2928 u104 104) u118 118),Z6866,(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4568 u42 42),(R Z7766 u28 28),(R Z651 u93 93)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5459,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),Z6208,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3318,Z7016,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,Z7306,(R u65 Z65 65)⟩,⟨(R Z888 u26 26),Z4991,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1821,(R Z5665 u42 42),Z1821,Z1821⟩,⟨Z2643,(R Z6536 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z324 71),Z3873,(R Z7497 u82 82),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5135 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R Z5771 u42 42),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2767 u118 118),(R (R Z6788 u40 40) u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4330 u42 42),Z7637,(R u76 Z523 76)⟩,⟨Z1378,Z5264,Z1378,Z1378⟩,⟨Z2271,(R Z5976 u82 82),Z2271,Z2271⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6896 u40 40) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z687,Z4624,Z7791,Z687⟩,⟨(R u1 Z1672 1),Z5484,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2432,Z6268,Z2432,Z2432⟩,⟨Z3372,(R Z7068 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3654,(R (R (R Z7357 u28 28) u40 40) u104 104),(R Z162 u12 12)⟩,⟨(R Z967 u84 84),(R Z5019 u42 42),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1858,(R (R Z5701 u63 63) u127 127),Z1858,Z1858⟩,⟨Z2665,(R (R Z6612 u40 40) u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),(R Z4084 u42 42),(R (R Z7529 u28 28) u82 82),(R u7 Z342 7)⟩,⟨Z1195,(R (R (R (R Z5156 u42 42) u63 63) u84 84) u127 127),Z1195,Z1195⟩,⟨(R u121 Z2115 121),(R (R (R Z5788 u42 42) u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2831,Z6816,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z583 76),Z4440,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u76 Z583 76)⟩,⟨(R u76 Z1439 76),Z5295,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2288 76),(R Z6048 u82 82),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3092 u64 64),(R Z6936 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4706 u63 63) u127 127),Z7827,(R u7 Z720 7)⟩,⟨Z1739,Z5589,Z1739,Z1739⟩,⟨Z2481,Z6340,Z2481,Z2481⟩,⟨Z3424,(R (R Z7140 u40 40) u104 104),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R (R Z7222 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),Z4924,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1763,Z5618,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z3783,(R Z7413 u28 28),Z269⟩,⟨Z1056,Z5048,Z1056,Z1056⟩,⟨Z1897,Z5732,Z1897,Z1897⟩,⟨Z2686,Z6712,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u84 84),Z7581,(R u65 Z431 65)⟩,⟨(R Z1234 u84 84),(R (R (R Z5189 u63 63) u84 84) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2194,(R (R Z5842 u63 63) u127 127),Z2194,Z2194⟩,⟨Z2882,(R Z6847 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u29 Z609 29),(R (R Z4510 u63 63) u127 127),(R Z7746 u28 28),(R u29 Z609 29)⟩,⟨(R Z1578 u63 63),(R Z5444 u42 42),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2348,(R (R Z6152 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u126 Z3195 126),Z6980,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R (R Z7283 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z4961,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z5649 u63 63) u127 127),Z1797,Z1797⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z6488,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3835,(R (R Z7474 u40 40) u104 104),(R u7 Z305 7)⟩,⟨Z1105,(R (R Z5092 u42 42) u84 84),Z1105,Z1105⟩,⟨Z1949,(R Z5755 u42 42),Z1949,Z1949⟩,⟨Z2719,Z6766,Z2719,Z2719⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4221,Z7610,(R u90 (R u76 Z482 76) 90)⟩,⟨Z1358,Z5243,Z1358,Z1358⟩,⟨Z2237,(R (R Z5871 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u121 Z2954 121),Z6873,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z655,(R Z4582 u42 42),(R (R Z7771 u40 40) u104 104),Z655⟩,⟨Z1638,(R Z5467 u42 42),Z1638,Z1638⟩,⟨(R u126 Z2394 126),Z6224,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3322,(R (R Z7028 u40 40) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3616,Z7323,(R Z87 u82 82)⟩,⟨Z926,(R (R Z5001 u63 63) u127 127),Z926,Z926⟩,⟨Z1828,Z5674,Z1828,Z1828⟩,⟨Z2647,(R (R (R Z6549 u28 28) u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z328 71),Z3877,(R Z7505 u82 82),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5141 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z5775 u42 42),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2777 62),(R Z6799 u82 82),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z535,Z4348,(R (R (R Z7647 u28 28) u40 40) u104 104),Z535⟩,⟨Z1390,(R Z5268 u42 42),Z1390,Z1390⟩,⟨(R u76 Z2275 76),(R Z5992 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4644,(R (R Z7798 u40 40) u104 104),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z5489,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,Z6292,Z2449,Z2449⟩,⟨Z3378,Z7075,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3670,Z7364,(R u76 Z182 76)⟩,⟨Z973,Z5027,Z973,Z973⟩,⟨(R Z1865 u104 104),(R (R Z5706 u63 63) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2669,Z6632,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z365 71),Z4108,(R Z7540 u82 82),(R u71 Z365 71)⟩,⟨Z1203,(R Z5169 u84 84),Z1203,Z1203⟩,⟨(R u121 Z2123 121),(R (R Z5801 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2849 u63 63),Z6822,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z587 76),Z4456,(R (R Z7700 u40 40) u104 104),(R u76 Z587 76)⟩,⟨(R u29 Z1461 29),Z5300,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2310,Z6060,Z2310,Z2310⟩,⟨Z3102,(R (R Z6941 u40 40) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z733 71),Z4716,(R (R Z7836 u40 40) u104 104),(R u71 Z733 71)⟩,⟨Z1744,Z5596,Z1744,Z1744⟩,⟨Z2490,(R Z6360 u82 82),Z2490,Z2490⟩,⟨Z3430,(R (R Z7158 u40 40) u104 104),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R Z7233 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),Z4928,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1768,Z5626,Z1768,Z1768⟩,⟨(R u121 Z2550 121),Z6444,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z3801,(R (R Z7439 u40 40) u104 104),Z287⟩,⟨(R Z1074 u93 93),Z5054,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1903,(R (R Z5737 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2697,(R Z6721 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4176 u84 84),(R Z7588 u28 28),(R (R Z462 u12 12) u42 42)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5209,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2207,(R (R Z5851 u63 63) u127 127),Z2207,Z2207⟩,⟨(R (R Z2904 u40 40) u64 64),(R (R Z6851 u40 40) u104 104),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z626,Z4536,(R Z7753 u28 28),Z626⟩,⟨(R (R Z1603 u93 93) u127 127),Z5448,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2362 62),Z6176,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3301 126),(R Z6992 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7293 u82 82),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z4981 u42 42),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R Z5653 u42 42),Z1808,Z1808⟩,⟨Z2620,Z6504,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),Z3859,Z7484,(R u7 Z315 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z5116 u84 84),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z1959,(R (R (R Z5760 u42 42) u63 63) u127 127),Z1959,Z1959⟩,⟨Z2735,(R (R Z6774 u40 40) u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u90 Z486 90),Z4244,Z7617,(R u90 Z486 90)⟩,⟨(R Z1363 u28 28),Z5247,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2241,Z5906,Z2241,Z2241⟩,⟨(R u121 Z2958 121),(R (R Z6877 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z663,Z4590,Z7779,Z663⟩,⟨Z1652,(R Z5471 u42 42),Z1652,Z1652⟩,⟨Z2403,(R Z6240 u82 82),Z2403,Z2403⟩,⟨Z3335,Z7055,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,Z7332,(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z5008,Z938,Z938⟩,⟨Z1838,(R (R Z5686 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2656,Z6572,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),(R Z3903 u84 84),(R (R Z7512 u28 28) u82 82),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5148 u42 42) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z5780 u42 42),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2786 62),(R Z6804 u82 82),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4362,Z7654,(R u76 Z575 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5274 u42 42),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2279,(R (R Z6012 u40 40) u104 104),Z2279,Z2279⟩,⟨(R u121 Z3046 121),Z6925,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4670 u63 63) u127 127),(R (R Z7810 u40 40) u104 104),(R Z704 u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u127 127),Z6308,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3386,(R (R (R Z7090 u40 40) u82 82) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,Z7369,(R u7 (R u1 Z205 1) 7)⟩,⟨Z980,Z5032,Z980,Z980⟩,⟨(R Z1869 u104 104),(R Z5711 u42 42),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2674,Z6652,Z2674,Z2674⟩⟩,⟨⟨Z387,(R (R Z4120 u63 63) u127 127),(R Z7549 u82 82),Z387⟩,⟨Z1210,(R Z5176 u84 84),Z1210,Z1210⟩,⟨Z2131,(R (R Z5816 u63 63) u127 127),Z2131,Z2131⟩,⟨Z2855,Z6828,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4468 u63 63) u127 127),Z7710,(R u76 Z591 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5307,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2320 u61 61),(R (R Z6084 u40 40) u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3117,(R Z6955 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4728 u63 63) u127 127),(R (R Z7846 u40 40) u104 104),(R u71 Z742 71)⟩,⟨Z1751,Z5601,Z1751,Z1751⟩,⟨(R Z2502 u104 104),(R Z6376 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3446,(R (R Z7166 u40 40) u104 104),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,Z7195,(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R Z4910 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z5610 u42 42),Z1756,Z1756⟩,⟨Z2507,(R Z6400 u82 82),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3756,Z7384,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5040,Z1023,Z1023⟩,⟨Z1877,(R (R (R Z5716 u42 42) u63 63) u127 127),Z1877,Z1877⟩,⟨Z2679,Z6672,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z418 65),(R Z4144 u84 84),(R Z7568 u28 28),(R u65 Z418 65)⟩,⟨Z1224,(R Z5181 u84 84),Z1224,Z1224⟩,⟨Z2180,Z5828,Z2180,Z2180⟩,⟨(R Z2872 u127 127),Z6835,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z596 76),Z4486,(R (R Z7723 u40 40) u104 104),(R u76 Z596 76)⟩,⟨(R u62 Z1520 62),Z5431,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2334,Z6112,Z2334,Z2334⟩,⟨(R Z3123 u122 122),(R (R Z6966 u40 40) u104 104),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,Z7258,(R u65 Z27 65)⟩,⟨(R u76 Z801 76),Z4935,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1788,(R (R Z5637 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2582,Z6464,Z2582,Z2582⟩⟩,⟨⟨Z293,Z3824,Z7454,Z293⟩,⟨Z1080,(R (R Z5063 u42 42) u84 84),Z1080,Z1080⟩,⟨Z1920,Z5745,Z1920,Z1920⟩,⟨Z2706,Z6741,Z2706,Z2706⟩⟩,⟨⟨Z473,(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7594 u28 28),Z473⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5221 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2220,(R (R Z5859 u63 63) u127 127),Z2220,Z2220⟩,⟨(R (R Z2925 u104 104) u118 118),Z6863,(R (R Z2925 u104 104) u118 118),(R (R Z2925 u104 104) u118 118)⟩⟩,⟨⟨Z647,(R Z4560 u42 42),(R (R (R Z7761 u28 28) u40 40) u104 104),Z647⟩,⟨Z1609,Z5456,Z1609,Z1609⟩,⟨(R u126 Z2382 126),(R Z6196 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3306 126),Z7010,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7300,(R u1 Z44 1)⟩,⟨Z877,Z4987,Z877,Z877⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨Z2637,Z6524,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z320 71),Z3864,(R Z7494 u82 82),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5128 u42 42) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u118 118),(R Z5768 u42 42),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2761,(R Z6783 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z517 u12 12),Z4320,Z7628,(R Z517 u12 12)⟩,⟨Z1373,Z5259,Z1373,Z1373⟩,⟨Z2259,Z5964,Z2259,Z2259⟩,⟨(R u121 Z2963 121),Z6892,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z679,Z4614,(R (R Z7788 u40 40) u104 104),Z679⟩,⟨(R Z1658 u94 94),(R (R Z5480 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2428,(R Z6256 u28 28),Z2428,Z2428⟩,⟨Z3353,Z7062,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3647,Z7347,(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z5014 u42 42),Z958,Z958⟩,⟨Z1852,Z5696,Z1852,Z1852⟩,⟨Z2662,Z6596,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z337 7),Z4064,(R (R Z7522 u28 28) u82 82),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5153 u42 42) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R (R (R Z5785 u42 42) u63 63) u127 127),Z2083,Z2083⟩,⟨Z2825,Z6811,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z580 76),Z4424,(R (R Z7673 u40 40) u104 104),(R u76 Z580 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5291 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2285,Z6040,Z2285,Z2285⟩,⟨(R u121 Z3060 121),(R Z6932 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4692 u63 63) u127 127),(R (R Z7824 u40 40) u104 104),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5507 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R Z2478 u40 40) u64 64),Z6328,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3415,(R Z7131 u28 28),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R (R (R Z7210 u40 40) u82 82) u104 104),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),(R Z4919 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1760,(R Z5614 u42 42),Z1760,Z1760⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z263,Z3776,(R Z7405 u82 82),Z263⟩,⟨(R u29 Z1041 29),Z5044,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1893,Z5726,Z1893,Z1893⟩,⟨Z2683,(R (R Z6688 u40 40) u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z427 65),(R Z4154 u84 84),Z7577,(R u65 Z427 65)⟩,⟨(R Z1231 u84 84),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2187 u122 122),(R (R Z5836 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2876 u127 127),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u29 Z602 29),Z4500,(R Z7737 u28 28),(R u29 Z602 29)⟩,⟨Z1559,Z5441,Z1559,Z1559⟩,⟨Z2345,Z6136,Z2345,Z2345⟩,⟨(R u62 Z3192 62),Z6976,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R (R Z7267 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z811,(R Z4956 u42 42),Z811,Z811⟩,⟨Z1793,(R (R Z5642 u63 63) u127 127),Z1793,Z1793⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z6476 u40 40) u104 104),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z297,Z3830,(R (R Z7463 u40 40) u104 104),Z297⟩,⟨Z1092,(R Z5071 u84 84),Z1092,Z1092⟩,⟨Z1924,Z5750,Z1924,Z1924⟩,⟨(R Z2716 u84 84),Z6758,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u76 Z479 76),Z4206,Z7599,(R u76 Z479 76)⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨Z2233,Z5866,Z2233,Z2233⟩,⟨(R (R Z2930 u104 104) u118 118),Z6867,(R (R Z2930 u104 104) u118 118),(R (R Z2930 u104 104) u118 118)⟩⟩,⟨⟨Z652,(R Z4576 u42 42),(R Z7767 u28 28),Z652⟩,⟨(R (R Z1629 u28 28) u64 64),Z5461,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z6212,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3319,(R (R Z7017 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z7314 u82 82),(R u65 Z66 65)⟩,⟨Z917,Z4994,Z917,Z917⟩,⟨Z1822,(R Z5666 u42 42),Z1822,Z1822⟩,⟨Z2644,(R Z6544 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z325 71),Z3874,(R Z7499 u82 82),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5136 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z5772 u42 42),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2769 u118 118),(R Z6793 u82 82),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4332 u42 42),Z7639,(R u76 Z525 76)⟩,⟨Z1379,Z5265,Z1379,Z1379⟩,⟨(R u76 Z2272 76),Z5980,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨Z689,Z4628,Z7792,Z689⟩,⟨(R u1 Z1674 1),Z5485,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2434,Z6272,Z2434,Z2434⟩,⟨Z3373,Z7069,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3661,(R Z7358 u28 28),(R Z163 u12 12)⟩,⟨(R Z968 u84 84),(R (R (R Z5020 u42 42) u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1859,Z5703,Z1859,Z1859⟩,⟨Z2666,Z6616,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z361 71),Z4086,(R Z7532 u82 82),(R u71 Z361 71)⟩,⟨Z1197,(R Z5163 u84 84),Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z5792,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2837,Z6817,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z584 76),Z4448,(R Z7693 u28 28),(R u76 Z584 76)⟩,⟨(R u29 Z1450 29),Z5296,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2289,Z6052,Z2289,Z2289⟩,⟨(R (R Z3093 u28 28) u64 64),Z6937,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4707 u63 63) u127 127),(R (R Z7833 u40 40) u104 104),(R u7 Z722 7)⟩,⟨Z1740,Z5591,Z1740,Z1740⟩,⟨Z2484,Z6348,Z2484,Z2484⟩,⟨Z3425,Z7143,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z7227,(R u65 Z19 65)⟩,⟨Z788,Z4925,Z788,Z788⟩,⟨Z1764,Z5619,Z1764,Z1764⟩,⟨(R u121 Z2544 121),(R (R Z6432 u40 40) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z270,Z3786,(R (R Z7418 u40 40) u104 104),Z270⟩,⟨(R Z1070 u93 93),(R (R Z5050 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1899,Z5733,Z1899,Z1899⟩,⟨Z2693,Z6713,Z2693,Z2693⟩⟩,⟨⟨Z436,(R Z4168 u84 84),(R (R Z7583 u40 40) u104 104),Z436⟩,⟨Z1235,(R Z5190 u84 84),Z1235,Z1235⟩,⟨Z2196,Z5845,Z2196,Z2196⟩,⟨Z2885,Z6848,Z2885,Z2885⟩⟩,⟨⟨(R u29 Z615 29),(R Z4516 u42 42),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u29 Z615 29)⟩,⟨(R Z1600 u93 93),Z5445,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2351 62),Z6160,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3198 126),(R (R Z6987 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨Z35,Z3551,(R (R Z7284 u40 40) u104 104),Z35⟩,⟨(R u1 Z825 1),Z4964,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1799,Z5650,Z1799,Z1799⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z6492,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3841,(R (R Z7479 u40 40) u104 104),(R u7 Z306 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z5093 u84 84),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R Z1950 u40 40),(R Z5756 u42 42),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2722,Z6771,Z2722,Z2722⟩⟩,⟨⟨(R u90 Z483 90),Z4224,Z7612,(R u90 Z483 90)⟩,⟨Z1359,Z5244,Z1359,Z1359⟩,⟨Z2238,(R (R Z5872 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u121 Z2955 121),(R (R Z6874 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z656,(R Z4584 u42 42),Z7774,Z656⟩,⟨Z1640,(R Z5468 u42 42),Z1640,Z1640⟩,⟨Z2396,Z6228,Z2396,Z2396⟩,⟨Z3324,(R (R Z7029 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3617,Z7326,Z88⟩,⟨Z928,(R Z5002 u42 42),Z928,Z928⟩,⟨Z1832,(R (R Z5679 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2649,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z329 71),Z3878,(R Z7508 u82 82),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5145 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R Z5777 u42 42),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),(R Z6800 u82 82),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z545,Z4352,(R Z7648 u28 28),Z545⟩,⟨Z1391,(R Z5270 u42 42),Z1391,Z1391⟩,⟨Z2276,Z5996,Z2276,Z2276⟩,⟨(R u57 Z3032 57),Z6920,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4646 u63 63) u127 127),(R (R Z7803 u40 40) u104 104),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u127 127),(R Z6296 u82 82),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3382,Z7076,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3672,Z7366,(R Z190 u84 84)⟩,⟨Z974,Z5029,Z974,Z974⟩,⟨(R Z1866 u104 104),(R (R Z5707 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2670,(R (R Z6636 u40 40) u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z366 71),Z4112,(R Z7544 u82 82),(R u71 Z366 71)⟩,⟨Z1205,(R Z5170 u84 84),Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R (R Z5806 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2850 u63 63),Z6823,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z588 76),Z4464,Z7701,(R u76 Z588 76)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5301,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2313,Z6068,Z2313,Z2313⟩,⟨Z3107,(R Z6950 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4720 u63 63) u127 127),(R (R Z7843 u40 40) u104 104),(R u71 Z736 71)⟩,⟨Z1746,(R (R Z5597 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2493,(R (R Z6364 u28 28) u82 82),Z2493,Z2493⟩,⟨Z3441,(R (R Z7163 u40 40) u104 104),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R Z7238 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),Z4929,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1770,Z5628,Z1770,Z1770⟩,⟨(R u121 Z2551 121),Z6448,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z289,Z3803,(R Z7444 u28 28),Z289⟩,⟨(R Z1075 u93 93),(R (R Z5055 u63 63) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1905,Z5739,Z1905,Z1905⟩,⟨Z2698,Z6725,Z2698,Z2698⟩⟩,⟨⟨(R (R (R Z466 u12 12) u26 26) u42 42),(R Z4180 u84 84),(R Z7590 u28 28),(R (R (R Z466 u12 12) u26 26) u42 42)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5211,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2208,(R (R Z5852 u63 63) u127 127),Z2208,Z2208⟩,⟨Z2909,Z6852,Z2909,Z2909⟩⟩,⟨⟨Z629,Z4540,(R (R (R Z7754 u28 28) u40 40) u104 104),Z629⟩,⟨(R Z1604 u127 127),Z5452,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2364 62),(R Z6180 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3302 126),(R Z6995 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,Z7294,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4983,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,Z5654,Z1813,Z1813⟩,⟨Z2623,Z6508,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z3860,(R Z7489 u82 82),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5117 u42 42) u84 84),Z1129,Z1129⟩,⟨Z1968,(R Z5761 u42 42),Z1968,Z1968⟩,⟨(R Z2740 u61 61),Z6776,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z493,Z4248,(R (R Z7618 u40 40) u104 104),Z493⟩,⟨(R Z1364 u28 28),Z5251,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z5910,Z2242,Z2242⟩,⟨(R u121 Z2959 121),Z6879,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z675,Z4594,Z7780,Z675⟩,⟨(R Z1653 u94 94),(R (R (R Z5472 u42 42) u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2405,Z6244,Z2405,Z2405⟩,⟨Z3339,Z7056,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R Z7333 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z5010,Z940,Z940⟩,⟨(R Z1839 u40 40),Z5687,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2658,Z6576,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z333 71),Z3923,(R Z7515 u82 82),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5149 u42 42) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z5781 u42 42),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2787 62),Z6806,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4364,Z7656,(R u76 Z576 76)⟩,⟨(R u90 Z1424 90),(R Z5275 u42 42),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2280,Z6020,Z2280,Z2280⟩,⟨(R u121 Z3047 121),Z6926,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z705,(R (R Z4672 u63 63) u127 127),(R (R Z7811 u40 40) u104 104),Z705⟩,⟨(R u65 Z1701 65),Z5499,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z6312 u28 28),Z2454,Z2454⟩,⟨Z3388,(R (R Z7102 u40 40) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R (R Z7372 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,Z5034,Z982,Z982⟩,⟨(R Z1870 u104 104),(R Z5712 u42 42),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2675,(R (R Z6656 u40 40) u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z389 1),(R Z4124 u84 84),(R Z7551 u82 82),(R u1 Z389 1)⟩,⟨Z1212,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1212,Z1212⟩,⟨Z2164,Z5819,Z2164,Z2164⟩,⟨Z2857,(R Z6829 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z592 76),Z4472,Z7712,(R u76 Z592 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5309 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2322,Z6092,Z2322,Z2322⟩,⟨(R Z3118 u122 122),(R Z6957 u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4732 u63 63) u127 127),(R (R Z7848 u40 40) u104 104),(R u71 Z745 71)⟩,⟨Z1752,Z5602,Z1752,Z1752⟩,⟨Z2503,(R Z6380 u82 82),Z2503,Z2503⟩,⟨Z3452,(R Z7178 u28 28),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R (R Z7197 u40 40) u104 104),(R u1 Z7 1)⟩,⟨Z754,(R (R Z4911 u42 42) u84 84),Z754,Z754⟩,⟨Z1757,(R Z5611 u42 42),Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6404,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,(R (R Z7390 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,(R (R Z5041 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1879,Z5717,Z1879,Z1879⟩,⟨Z2680,(R (R Z6676 u40 40) u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z421 65),(R Z4146 u84 84),Z7569,(R u65 Z421 65)⟩,⟨Z1228,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1228,Z1228⟩,⟨(R Z2183 u122 122),Z5829,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2873 u127 127),Z6837,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z597 76),Z4492,Z7728,(R u76 Z597 76)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨Z2336,Z6120,Z2336,Z2336⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6971,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R (R Z7260 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u76 Z802 76),(R (R Z4936 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1789,Z5638,Z1789,Z1789⟩,⟨Z2585,Z6468,Z2585,Z2585⟩⟩,⟨⟨Z294,Z3825,Z7455,Z294⟩,⟨Z1082,(R Z5066 u84 84),Z1082,Z1082⟩,⟨Z1921,(R (R Z5746 u63 63) u127 127),Z1921,Z1921⟩,⟨Z2709,Z6742,Z2709,Z2709⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7595 u28 28),(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5235,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2222,Z5860,Z2222,Z2222⟩,⟨(R Z2926 u118 118),(R (R Z6864 u40 40) u104 104),(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4562 u42 42),(R (R (R Z7762 u28 28) u40 40) u104 104),(R Z649 u93 93)⟩,⟨Z1614,Z5457,Z1614,Z1614⟩,⟨(R u126 Z2384 126),Z6200,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R Z3315 u127 127),(R (R Z7011 u40 40) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7301,(R u65 Z62 65)⟩,⟨(R Z885 u26 26),Z4989,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1818,(R (R Z5662 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2640,Z6528,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R Z7495 u82 82),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5132 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5769 u42 42),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2764,Z6786,Z2764,Z2764⟩⟩,⟨⟨(R Z518 u12 12),Z4324,(R Z7633 u28 28),(R Z518 u12 12)⟩,⟨Z1375,Z5261,Z1375,Z1375⟩,⟨Z2269,Z5968,Z2269,Z2269⟩,⟨(R (R u121 Z2964 121) u122 122),Z6894,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z680,(R (R Z4618 u63 63) u127 127),(R (R Z7789 u40 40) u104 104),Z680⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨Z2429,Z6260,Z2429,Z2429⟩,⟨Z3355,(R (R Z7063 u40 40) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z7353 u28 28),Z141⟩,⟨(R Z964 u84 84),(R Z5015 u42 42),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,(R (R Z5697 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2663,Z6600,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z339 7),Z4072,(R (R Z7525 u28 28) u82 82),(R u7 Z339 7)⟩,⟨Z1182,(R (R Z5154 u42 42) u84 84),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5786 u42 42),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2826,(R (R Z6813 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z581 76),Z4428,(R (R Z7680 u40 40) u104 104),(R u76 Z581 76)⟩,⟨(R u90 Z1433 90),Z5293,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2286 76),Z6041,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3069 u127 127),Z6933,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4700,(R (R Z7825 u40 40) u104 104),(R u7 Z716 7)⟩,⟨Z1724,(R (R Z5508 u63 63) u127 127),Z1724,Z1724⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z6332 u40 40) u104 104),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3418,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨(R Z780 u12 12),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1761,(R Z5615 u42 42),Z1761,Z1761⟩,⟨(R u121 Z2538 121),Z6420,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z267,Z3778,(R (R (R Z7406 u40 40) u82 82) u104 104),Z267⟩,⟨Z1046,(R (R Z5046 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1894,Z5728,Z1894,Z1894⟩,⟨Z2684,Z6704,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z428 65),(R Z4158 u84 84),(R Z7578 u28 28),(R u65 Z428 65)⟩,⟨Z1232,(R Z5187 u84 84),Z1232,Z1232⟩,⟨(R Z2188 u122 122),(R (R Z5837 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2877 u127 127),(R Z6844 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u29 Z605 29),Z4504,(R Z7738 u28 28),(R u29 Z605 29)⟩,⟨(R u29 Z1564 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2346,Z6144,Z2346,Z2346⟩,⟨(R u62 Z3193 62),(R (R Z6977 u40 40) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R (R Z7273 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z5644,Z1794,Z1794⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z6480,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z298,Z3832,Z7466,Z298⟩,⟨Z1100,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1100,Z1100⟩,⟨Z1931,(R (R Z5752 u63 63) u127 127),Z1931,Z1931⟩,⟨(R Z2717 u84 84),(R (R Z6759 u40 40) u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4212,Z7601,(R u90 (R u76 Z480 76) 90)⟩,⟨Z1353,Z5241,Z1353,Z1353⟩,⟨Z2234,(R (R Z5867 u63 63) u127 127),Z2234,Z2234⟩,⟨(R u57 Z2939 57),Z6868,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,(R Z4578 u42 42),(R Z7768 u28 28),Z653⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5463 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R (R Z6216 u40 40) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3320,(R (R Z7022 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7316 u82 82),(R u65 Z68 65)⟩,⟨Z919,Z4996,Z919,Z919⟩,⟨Z1826,(R Z5670 u42 42),Z1826,Z1826⟩,⟨Z2645,(R Z6545 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R Z7501 u82 82),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5773 u42 42) u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2770 u118 118),(R Z6795 u82 82),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u76 Z526 76),Z4336,Z7641,(R u76 Z526 76)⟩,⟨Z1384,Z5266,Z1384,Z1384⟩,⟨Z2273,Z5984,Z2273,Z2273⟩,⟨(R u57 Z3020 57),(R (R Z6912 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z693,Z4632,Z7794,Z693⟩,⟨(R u1 Z1675 1),(R (R Z5487 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2438,(R (R Z6276 u40 40) u104 104),Z2438,Z2438⟩,⟨Z3375,(R Z7072 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z164,Z3663,(R Z7359 u28 28),Z164⟩,⟨Z969,Z5021,Z969,Z969⟩,⟨Z1860,(R (R Z5704 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2667,Z6620,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z362 71),Z4092,(R (R (R Z7534 u40 40) u82 82) u104 104),(R u71 Z362 71)⟩,⟨Z1199,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1199,Z1199⟩,⟨(R u121 Z2119 121),(R (R Z5795 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2838,Z6818,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z585 76),Z4452,(R Z7695 u28 28),(R u76 Z585 76)⟩,⟨(R u29 Z1455 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2295,Z6053,Z2295,Z2295⟩,⟨(R (R Z3094 u28 28) u64 64),Z6939,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4708 u63 63) u127 127),(R (R Z7834 u40 40) u104 104),(R u7 Z723 7)⟩,⟨Z1741,Z5592,Z1741,Z1741⟩,⟨Z2486,(R Z6352 u82 82),Z2486,Z2486⟩,⟨Z3427,(R (R Z7147 u40 40) u104 104),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R Z7228 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),Z4926,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1765,(R (R Z5624 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6436,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z271,Z3789,Z7428,Z271⟩,⟨Z1072,Z5052,Z1072,Z1072⟩,⟨Z1900,Z5734,Z1900,Z1900⟩,⟨Z2694,Z6715,Z2694,Z2694⟩⟩,⟨⟨Z440,(R Z4172 u84 84),Z7584,Z440⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2198,(R (R Z5846 u63 63) u127 127),Z2198,Z2198⟩,⟨(R (R Z2899 u40 40) u64 64),Z6849,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u29 Z618 29),Z4524,(R Z7751 u28 28),(R u29 Z618 29)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5446,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),Z6168,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3202 126),Z6988,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R (R Z7285 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R (R Z4965 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1803,(R (R Z5651 u63 63) u127 127),Z1803,Z1803⟩,⟨Z2613,Z6497,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),Z3854,(R (R Z7480 u40 40) u104 104),(R u7 Z309 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5095 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1955,(R Z5758 u42 42),Z1955,Z1955⟩,⟨Z2729,Z6772,Z2729,Z2729⟩⟩,⟨⟨Z484,Z4232,(R (R Z7613 u40 40) u104 104),Z484⟩,⟨Z1360,Z5245,Z1360,Z1360⟩,⟨Z2239,Z5886,Z2239,Z2239⟩,⟨(R u121 Z2956 121),(R (R Z6875 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z657,(R (R (R Z4586 u42 42) u63 63) u127 127),(R (R Z7777 u40 40) u104 104),Z657⟩,⟨Z1649,(R Z5469 u42 42),Z1649,Z1649⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨Z3326,(R (R Z7048 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3618,(R (R Z7327 u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z930,Z5003,Z930,Z930⟩,⟨Z1833,Z5681,Z1833,Z1833⟩,⟨Z2651,(R Z6560 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z330 71),Z3879,(R Z7510 u82 82),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5146 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R (R (R Z5778 u42 42) u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2781 62),(R (R (R Z6801 u40 40) u82 82) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4356,(R Z7649 u28 28),(R u76 Z573 76)⟩,⟨Z1393,(R Z5271 u42 42),Z1393,Z1393⟩,⟨(R u76 Z2277 76),Z6004,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u57 Z3033 57),(R Z6922 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4648 u63 63) u127 127),(R (R Z7808 u40 40) u104 104),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2451 u127 127),Z6300,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3384,(R (R Z7077 u40 40) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z194,Z3675,Z7367,Z194⟩,⟨Z976,Z5030,Z976,Z976⟩,⟨(R Z1867 u104 104),(R Z5709 u42 42),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2671,Z6644,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z368 71),Z4114,(R Z7546 u82 82),(R u71 Z368 71)⟩,⟨Z1206,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1206,Z1206⟩,⟨(R u121 Z2126 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2852,(R (R Z6824 u40 40) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4466 u63 63) u127 127),Z7704,(R u76 Z589 76)⟩,⟨(R (R u29 Z1470 29) u61 61),(R (R Z5302 u63 63) u127 127),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R Z2316 u61 61),Z6076,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3114,(R Z6953 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z739 71),Z4724,(R (R Z7844 u40 40) u104 104),(R u71 Z739 71)⟩,⟨Z1749,(R Z5598 u42 42),Z1749,Z1749⟩,⟨Z2499,(R Z6368 u82 82),Z2499,Z2499⟩,⟨Z3443,(R (R Z7164 u40 40) u104 104),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R (R Z7243 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u76 Z797 76),Z4931,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1771,(R (R Z5631 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2560,Z6452,Z2560,Z2560⟩⟩,⟨⟨Z290,Z3806,(R Z7446 u28 28),Z290⟩,⟨Z1076,(R (R Z5056 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1911,Z5740,Z1911,Z1911⟩,⟨Z2700,(R (R Z6726 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4182 u84 84),(R Z7591 u28 28),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 Z1276 121),(R Z5212 u42 42),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2209,Z5854,Z2209,Z2209⟩,⟨Z2911,Z6854,Z2911,Z2911⟩⟩,⟨⟨Z632,Z4544,(R Z7756 u28 28),Z632⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5453 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),Z6184,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3303 126),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7295,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),Z4984,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5655,Z1814,Z1814⟩,⟨Z2632,Z6512,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R Z7490 u82 82),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5120 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5764 u42 42),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2743 u61 61),(R Z6779 u82 82),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z509,(R (R Z4249 u63 63) u127 127),(R (R Z7623 u40 40) u104 104),Z509⟩,⟨Z1368,Z5254,Z1368,Z1368⟩,⟨Z2247,Z5918,Z2247,Z2247⟩,⟨(R u121 Z2960 121),(R Z6887 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z676,Z4600,(R (R Z7782 u40 40) u104 104),Z676⟩,⟨(R Z1654 u94 94),Z5474,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2423,Z6245,Z2423,Z2423⟩,⟨Z3341,(R Z7058 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,Z7334,(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,(R (R Z5011 u63 63) u127 127),Z941,Z941⟩,⟨Z1846,(R (R Z5692 u63 63) u127 127),Z1846,Z1846⟩,⟨Z2659,Z6580,Z2659,Z2659⟩⟩,⟨⟨Z334,Z3939,(R (R (R Z7517 u40 40) u82 82) u104 104),Z334⟩,⟨(R u71 Z1171 71),(R (R Z5150 u42 42) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R (R (R Z5782 u42 42) u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2789 62),Z6807,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4365 u63 63) u127 127),Z7657,(R u76 Z577 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5276 u42 42) u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2281 76),Z6028,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3048 121),(R (R Z6927 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4676,(R (R Z7818 u40 40) u104 104),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5500,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6316,Z2461,Z2461⟩,⟨Z3390,Z7112,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3738,Z7375,(R u7 (R u1 Z207 1) 7)⟩,⟨Z983,(R (R Z5035 u63 63) u127 127),Z983,Z983⟩,⟨Z1871,(R Z5713 u42 42),Z1871,Z1871⟩,⟨Z2676,Z6660,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z392 1),(R Z4132 u84 84),(R (R (R Z7552 u40 40) u82 82) u104 104),(R u1 Z392 1)⟩,⟨Z1217,(R Z5178 u84 84),Z1217,Z1217⟩,⟨Z2171,(R (R Z5822 u63 63) u127 127),Z2171,Z2171⟩,⟨Z2858,Z6830,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z593 76),(R Z4476 u42 42),(R (R Z7713 u40 40) u104 104),(R u76 Z593 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5310,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2323,Z6100,Z2323,Z2323⟩,⟨(R Z3119 u122 122),Z6960,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4904 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,Z5604,Z1753,Z1753⟩,⟨(R Z2504 u104 104),(R (R (R Z6384 u40 40) u82 82) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3456,Z7182,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35608 ok35608)
