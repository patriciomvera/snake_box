import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s14801 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 87970996813846) (lf 155659) (lf 155659)) (lf 127007486189767) (lf 110620845065368920025317422) (lf 1117002666804314152)) (node (node (lf 1319063) (lf 7305703380186586021930) (lf 1319063) (lf 1319063)) (lf 6107619411) (lf 17181802716) (lf 7896125307828606435400)) (node (node (lf 57727649128457) (lf 122059347443786) (lf 57727649128457) (lf 57727649128457)) (lf 1008928926440472734) (lf 3490145) (lf 1053959967663112276)) (node (lf 12550750362) (lf 9076870067985174806694) (lf 16643981323) (lf 131957099724906))) (node (node (node (lf 9740061023700435124228) (lf 130851950936086) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 57730333745221) (lf 13577312605488510992432) (lf 1080989262411497512)) (node (node (lf 4228128799) (lf 118759067680816) (lf 4228128799) (lf 4228128799)) (lf 118211661586583) (lf 3260687) (lf 117661166649416)) (node (lf 1351139265865924620) (lf 1153045214564941984) (lf 3252619) (lf 1080992560946430036)) (node (lf 864796144299262110) (lf 66527500738601) (lf 1116998268757737500) (lf 6272640657369000624136))) (node (node (node (lf 647215) (lf 118757591285786) (lf 647215) (lf 647215)) (lf 113813212455107) (lf 2023651) (lf 109963645616186)) (node (node (lf 1318945) (lf 118760409858116) (lf 1318945) (lf 1318945)) (lf 66526963769417) (lf 3522857) (lf 128656283091016)) (node (lf 12819226795) (lf 1876069) (lf 3383707) (lf 128657222615126)) (node (lf 5033746499) (lf 1080992019110461640) (lf 1117004865827602460) (lf 122054918258696))) (node (node (node (lf 3288473609) (lf 7305793446681575456800) (lf 3288473609) (lf 3288473609)) (lf 5302214727) (lf 206716307161192) (lf 1116998268757901376)) (node (node (lf 1400995) (lf 127557845188696) (lf 1400995) (lf 1400995)) (lf 6241869909) (lf 3227975) (lf 1026932871938129996)) (node (lf 131954281685136) (lf 131407277777123) (lf 688139) (lf 136354475212896)) (node (lf 125907840311491) (lf 893035) (lf 1026943867054456860) (lf 91268860657676)))) (node (node (node (node (lf 1597603) (lf 6494019608349008805910) (lf 1597603) (lf 1597603)) (lf 7896134315035445444742) (lf 132507192090799) (lf 117653516222504)) (node (node (lf 1777825) (lf 122057199960106) (lf 1777825) (lf 1777825)) (lf 1531274456747122770) (lf 17248952545) (lf 112163608428616)) (node (node (lf 90068884532267569981440010) (lf 130856380121176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 122609909481630) (lf 3457381) (lf 136347495645268)) (node (lf 532541) (lf 57731273498697) (lf 900822184887795740) (lf 76974940848136))) (node (node (node (lf 106507) (lf 118757322850326) (lf 106507) (lf 106507)) (lf 119310502125765) (lf 132507057856689) (lf 1117019159478976552)) (node (node (lf 6375596059) (lf 7305793455477668479024) (lf 6375596059) (lf 6375596059)) (lf 9076770979996205891734) (lf 3277079) (lf 9150593976835685220424)) (node (lf 3288719399) (lf 7181475939) (lf 3449251) (lf 16107044948)) (node (lf 1441187619047702560) (lf 62129453998121) (lf 963880277192015900) (lf 7969741112153366380552))) (node (node (node (lf 1433745) (lf 6272640670563140157472) (lf 1433745) (lf 1433745)) (lf 113263389532354) (lf 2023543) (lf 125356808634426)) (node (node (lf 10625756967207516225552) (lf 118760544075846) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14564384969) (lf 3457325) (lf 112156226519116)) (node (lf 16040583343) (lf 1603340847750594628) (lf 117656804573224) (lf 1053967664244621402)) (node (lf 15235326147) (lf 1925227) (lf 123151745450012) (lf 7969876220142187741192))) (node (node (node (lf 11879456909) (lf 122056528871456) (lf 11879456909) (lf 11879456909)) (lf 7449731143) (lf 1153058410315186392) (lf 12885639232)) (node (node (lf 15235113123) (lf 108864805060676) (lf 15235113123) (lf 15235113123)) (lf 6510321741) (lf 3490125) (lf 8855464088253328293964)) (node (lf 16577257623) (lf 131407277777095) (lf 14362402902) (lf 8855491123045232099428)) (node (lf 125358017388738) (lf 7315693645) (lf 15301640220) (lf 107761535320076)))) (node (node (node (node (lf 73735) (lf 96767089967126) (lf 73735) (lf 73735)) (lf 8486466157489704943750) (lf 1080995317913796814) (lf 688168)) (node (node (lf 12483543195) (lf 8781541985277836836906) (lf 12483543195) (lf 12483543195)) (lf 52232775721031) (lf 3318163) (lf 1053952271081701448)) (node (lf 128654538793122) (lf 12986944728738600517664) (lf 3457387) (lf 1117015860944044116)) (node (lf 11732417495893935505438) (lf 62129454243881) (lf 12482723868) (lf 6124994647185017716744))) (node (node (node (lf 1155085) (lf 87971265249306) (lf 1155085) (lf 1155085)) (lf 1044953874296258756) (lf 1153054011731837104) (lf 16107044904)) (node (node (lf 12819112095) (lf 118759067680816) (lf 12819112095) (lf 12819112095)) (lf 48934106603593) (lf 3244321) (lf 8855464086054305038408)) (node (lf 7449468971) (lf 15772459235) (lf 3187075) (lf 8412724221582542372950)) (node (lf 141300197744801) (lf 128108608659657) (lf 13422362652) (lf 8781415865796572561416))) (node (node (node (lf 1433759) (lf 8191102054232423186464) (lf 1433759) (lf 1433759)) (lf 42336231399437) (lf 16712130791) (lf 7896107289032050409536)) (node (node (lf 12953329809) (lf 1654858) (lf 12953329809) (lf 12953329809)) (lf 16711885001) (lf 3309887) (lf 1080976068271833164)) (node (lf 7583834161) (lf 15638241477) (lf 12482723851) (lf 16107044954)) (node (lf 14161633475) (lf 1071986469458690250) (lf 136347495596060) (lf 7969903241739952013320))) (node (node (node (lf 792721505079361672) (lf 127554489745446) (lf 792721505079361672) (lf 792721505079361672)) (lf 16040714443) (lf 140754200363224) (lf 125357211287616)) (node (node (lf 10847144907794593103878) (lf 127556503011396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6241755165) (lf 3490133) (lf 126457528238156)) (node (lf 16510140566) (lf 128108608413863) (lf 1080987063388209163) (lf 131956697071716)) (node (lf 56630687948871) (lf 15906726117) (lf 1026926274868150312) (lf 7305793435686459179020)))) (node (node (node (node (lf 1122439) (lf 104463671476246) (lf 1122439) (lf 1122439)) (lf 40136939708425) (lf 1076488969238724782) (lf 737320)) (node (node (lf 85837127663781805736280076) (lf 107763951239216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 119311441748167) (lf 3178761) (lf 8265105225299742343240)) (node (lf 1351112876781551628) (lf 123710025179297) (lf 3375473) (lf 1053968763756265556)) (node (lf 12953575599) (lf 66528037642341) (lf 1026926274868150300) (lf 84671522357256))) (node (node (node (lf 13691388045) (lf 96767358402586) (lf 13691388045) (lf 13691388045)) (lf 1044953874296258696) (lf 974931) (lf 105565599039546)) (node (node (lf 14966579355) (lf 127556100358206) (lf 14966579355) (lf 14966579355)) (lf 66526426882121) (lf 3326247) (lf 9150620998433449492552)) (node (lf 11879702695) (lf 15504007363) (lf 3416479) (lf 8634103164865969160278)) (node (lf 140750441922720) (lf 136905372803301) (lf 1026932871938015260) (lf 108860778528776))) (node (node (node (lf 1187857) (lf 108862389141536) (lf 1187857) (lf 1187857)) (lf 1062962225558880396) (lf 2023655) (lf 8633995066380284166208)) (node (node (lf 1008911880453079184) (lf 1818718) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 12765570287955625000986) (lf 3473729) (lf 8634040108973627719756)) (node (lf 105564995960976) (lf 61029942616103) (lf 117656804573268) (lf 8634112177562782056544)) (node (lf 55531042054213) (lf 1941613) (lf 1117010363385823260) (lf 8781623031379431981064))) (node (node (node (lf 10256777031044682629126) (lf 108862791794726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1071978770998051014) (lf 208914457788476) (lf 9150666030031676768320)) (node (node (lf 1035923583015338118) (lf 122059079008326) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332690034775) (lf 3473755) (lf 131955086458956)) (node (lf 11584834534455803985946) (lf 9076870068535266394278) (lf 15436144742) (lf 9150666050922397696102)) (node (lf 98531217821735768159698950) (lf 15906676941) (lf 1026930672914726952) (lf 84672461881366))))) (node (node (node (node (node (lf 548875) (lf 8191075027137100775446) (lf 548875) (lf 548875)) (lf 127008023060679) (lf 13503516619794991923246) (lf 13422362664)) (node (node (lf 1237129) (lf 96768432144426) (lf 1237129) (lf 1237129)) (lf 14430134467) (lf 17249018097) (lf 918844281186779208)) (node (node (lf 1333122667527872550) (lf 130855440597066) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 123160269340830) (lf 3514795) (lf 1080981565829988436)) (node (lf 4362575931) (lf 1908841) (lf 102258474024988) (lf 136355146301546))) (node (node (node (lf 9740205138888510980100) (lf 104463671476246) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 48933166948361) (lf 1657386792527921200) (lf 1117018059967332392)) (node (node (lf 6375612447) (lf 122057602613296) (lf 6375612447) (lf 6375612447)) (lf 135804653068487) (lf 3293455) (lf 1117002666804461640)) (node (lf 1351139265865973772) (lf 1153045214564909216) (lf 3375481) (lf 1117021358502264916)) (node (lf 1581121) (lf 57731139051561) (lf 12885426204) (lf 91268592222216))) (node (node (node (lf 81605370723245044590002182) (lf 122056126218266) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 129206509478091) (lf 2023635) (lf 1116994970223018042)) (node (node (lf 53330676293661) (lf 122058944790596) (lf 53330676293661) (lf 53330676293661)) (lf 123709622509769) (lf 3195179) (lf 9150666034429723279432)) (node (lf 16040452267) (lf 13134568226422340206660) (lf 117656804573212) (lf 131955757547606)) (node (lf 13356277955) (lf 1117020816129425608) (lf 13690830876) (lf 127552476479496))) (node (node (node (lf 3288604689) (lf 107762877497376) (lf 3288604689) (lf 3288604689)) (lf 6375989323) (lf 206716307161176) (lf 12885590080)) (node (node (lf 1859747) (lf 130856380121176) (lf 1859747) (lf 1859747)) (lf 6241869901) (lf 3260743) (lf 13690945612)) (node (lf 12819161239) (lf 128108608643271) (lf 1008923973335646294) (lf 8855473108646722584676)) (node (lf 125907840344261) (lf 7584194661) (lf 1053965465221333020) (lf 7231871351402665394188)))) (node (node (node (node (lf 13020446854) (lf 93468555034646) (lf 13020446854) (lf 13020446854)) (lf 8486430125394151096454) (lf 132507192058063) (lf 123151745450024)) (node (node (lf 1777801) (lf 127554758180906) (lf 1777801) (lf 1777801)) (lf 1531274456545771588) (lf 17248952513) (lf 963880277192114248)) (node (node (lf 129205167055019) (lf 130856782774366) (lf 129205167055019) (lf 129205167055019)) (lf 1843297) (lf 3506533) (lf 737364)) (node (lf 4362575901) (lf 57731273498665) (lf 963872580610506780) (lf 76974940848136))) (node (node (node (lf 221195) (lf 122055857782806) (lf 221195) (lf 221195)) (lf 128106595147913) (lf 1153054011731837160) (lf 15435874344)) (node (node (lf 6375596055) (lf 107763951239216) (lf 6375596055) (lf 6375596055)) (lf 9076798002144061472918) (lf 3326231) (lf 123158724870216)) (node (lf 4228259887) (lf 6778806339) (lf 3473785) (lf 16643981396)) (node (lf 1441187618913386528) (lf 66527500509225) (lf 109957203165212) (lf 8781397851398063046664))) (node (node (node (lf 1695889) (lf 91270202834976) (lf 1695889) (lf 1695889)) (lf 128656686547147) (lf 8121147495) (lf 126456320278586)) (node (node (lf 12953329823) (lf 122059079008326) (lf 12953329823) (lf 12953329823)) (lf 16711885015) (lf 3506477) (lf 1008918473160163404)) (node (lf 1450033) (lf 1603340847951945796) (lf 125351036780555) (lf 15301640282)) (node (lf 13624729795) (lf 61030076604459) (lf 126450682986524) (lf 108860778528776))) (node (node (node (lf 10805715081) (lf 96768163708966) (lf 10805715081) (lf 10805715081)) (lf 7449862223) (lf 140754200477928) (lf 9150593972437638709312)) (node (node (lf 1876131) (lf 7969885260326791331908) (lf 1876131) (lf 1876131)) (lf 6510321693) (lf 3391829) (lf 9150611993433217990732)) (node (lf 12752044182) (lf 131407277777063) (lf 14362001419) (lf 9150639028225121796196)) (node (lf 125358017413317) (lf 893029) (lf 15435874332) (lf 108861046964236)))) (node (node (node (node (lf 188423) (lf 96767089967126) (lf 188423) (lf 188423)) (lf 1646665) (lf 1080995317913796782) (lf 1008923970718318632)) (node (node (lf 1294491) (lf 111062083518506) (lf 1294491) (lf 1294491)) (lf 48934106488855) (lf 3449251) (lf 1080973869248577608)) (node (lf 128655344099490) (lf 1585320401323098144) (lf 3285391) (lf 15033172052)) (node (lf 12953575611) (lf 66527500755017) (lf 918839882200645660) (lf 5903651732698609958920))) (node (node (node (lf 5167620109) (lf 91269800181786) (lf 5167620109) (lf 5167620109)) (lf 972888033719779464) (lf 1153054011731804336) (lf 16643981352)) (node (node (lf 14966595743) (lf 8781623053369664536624) (lf 14966595743) (lf 14966595743)) (lf 66526426882133) (lf 3277089) (lf 9150611991234194735176)) (node (lf 7449468967) (lf 15369789635) (lf 3219847) (lf 8634085150467459645526)) (node (lf 141300197630113) (lf 136905372803303) (lf 112155823800348) (lf 96766150443016))) (node (node (node (lf 1695903) (lf 8781397864592202580000) (lf 1695903) (lf 1695903)) (lf 100344827939107644646129676) (lf 16712130775) (lf 8265042170506912530496)) (node (node (lf 15100813457) (lf 122059347443786) (lf 15100813457) (lf 15100813457)) (lf 1117015867454570696) (lf 3350935) (lf 1117004865827668044)) (node (lf 62126769446953) (lf 15906676933) (lf 12886007872) (lf 16643981402)) (node (lf 15235375299) (lf 1071986469458690218) (lf 688156) (lf 118756383326216))) (node (node (node (lf 1812127763) (lf 130853024677926) (lf 1812127763) (lf 1812127763)) (lf 14966972615) (lf 893021) (lf 8855473088855513284672)) (node (node (lf 11745419427) (lf 8560262135479863541828) (lf 11745419427) (lf 11745419427)) (lf 15101305037) (lf 3359063) (lf 8855491109851092566092)) (node (lf 135252682260630) (lf 131407143526567) (lf 1117015861950873696) (lf 136354743648356)) (node (lf 98530627489893313900199942) (lf 15906726093) (lf 1080969471201902632) (lf 108861046964236)))) (node (node (node (node (lf 1237127) (lf 108861718052886) (lf 1237127) (lf 1237127)) (lf 57730333745223) (lf 1974385) (lf 1117015860944044072)) (node (node (lf 1302559) (lf 108863462883376) (lf 1302559) (lf 1302559)) (lf 122610110881991) (lf 3227913) (lf 8634040106774604464200)) (node (lf 1351139265865973802) (lf 123709890961569) (lf 3408241) (lf 1080990361923141716)) (node (lf 12953575583) (lf 62129454227529) (lf 1035933474257109020) (lf 6125039683181291503624))) (node (node (node (lf 1671309) (lf 96767358402586) (lf 1671309) (lf 1671309)) (lf 1044953874296242312) (lf 811091) (lf 7527172404258653405242)) (node (node (lf 12819095703) (lf 108864805060676) (lf 12819095703) (lf 12819095703)) (lf 53332287332425) (lf 3408169) (lf 126457259802696)) (node (lf 12819243183) (lf 15504007331) (lf 3441021) (lf 125358687682646)) (node (lf 140750441808032) (lf 132506789388489) (lf 1035940071326973980) (lf 111059801817096))) (node (node (node (lf 1140957193) (lf 1310752) (lf 1140957193) (lf 1140957193)) (lf 1062970472097464460) (lf 2023639) (lf 9150503900445091135552)) (node (node (lf 1335331) (lf 1900648) (lf 1335331) (lf 1335331)) (lf 12765561280206010400794) (lf 3522881) (lf 8855401037858544992332)) (node (lf 131954281685166) (lf 57731273252903) (lf 123154362794068) (lf 126458870415456)) (node (lf 55531042086981) (lf 7584194667) (lf 14362001436) (lf 6272586616372495335436))) (node (node (node (lf 1252047977422446598) (lf 118758396592166) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 1728595) (lf 2105581) (lf 131954281152576)) (node (node (lf 26940786663433) (lf 127556637229126) (lf 26940786663433) (lf 26940786663433)) (lf 123710025162959) (lf 3318163) (lf 136353133035596)) (node (lf 11584834533905444192282) (lf 8781695141208057757862) (lf 15435874315) (lf 131956831289446)) (node (lf 118210990497987) (lf 1957999) (lf 1035937872303685672) (lf 8559982887014198624278))))) (node (node (node (node (node (lf 548883) (lf 8560009908611962896406) (lf 548883) (lf 548883)) (lf 127008023044291) (lf 132507192090855) (lf 1080976068271767592)) (node (node (lf 1777815) (lf 107763548586026) (lf 1777815) (lf 1777815)) (lf 14363025602) (lf 17249018081) (lf 8633995070778330677320)) (node (node (lf 1400875) (lf 122060286967896) (lf 1400875) (lf 1400875)) (lf 123160269275294) (lf 3391845) (lf 1117010363385823316)) (node (lf 499771) (lf 62129454243941) (lf 136347495235612) (lf 136355548954736))) (node (node (node (lf 13490069641) (lf 8560145016600784257046) (lf 13490069641) (lf 13490069641)) (lf 57729259970569) (lf 132507192107185) (lf 15301640232)) (node (node (lf 2080595991) (lf 127555160834096) (lf 2080595991) (lf 2080595991)) (lf 8191327264458147414166) (lf 3162391) (lf 13422510152)) (node (lf 1433647) (lf 1153045214430691488) (lf 3408249) (lf 15704342612)) (node (lf 35738356162593) (lf 66528037642313) (lf 918844280247222300) (lf 7453232278088559411208))) (node (node (node (lf 1187975) (lf 127553684439066) (lf 1187975) (lf 1187975)) (lf 129206375243971) (lf 1859795) (lf 9150548933142830039098)) (node (node (lf 10625612834976808796176) (lf 130855037943876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15101272279) (lf 3391789) (lf 131954818023496)) (node (lf 12819226791) (lf 1603340847951945826) (lf 131948911755275) (lf 136353804124246)) (node (lf 13624713411) (lf 1117024664621465800) (lf 117653516222492) (lf 130851011411976))) (node (node (node (lf 9731940489) (lf 108862389141536) (lf 9731940489) (lf 9731940489)) (lf 7449731147) (lf 206716307046488) (lf 8855401031261475225664)) (node (node (lf 11476983971) (lf 130856782774366) (lf 11476983971) (lf 11476983971)) (lf 6241869853) (lf 3293511) (lf 8412724216084984234060)) (node (lf 16577454247) (lf 128108608643239) (lf 1008923970718318603) (lf 9150621013826612281444)) (node (lf 112163609419970) (lf 7584194637) (lf 1117015860944044060) (lf 7453250294686092181516)))) (node (node (node (node (lf 872488965) (lf 8560054944608236683286) (lf 872488965) (lf 872488965)) (lf 8486466154191170060422) (lf 132507192058031) (lf 131948912214056)) (node (node (lf 118757994446984) (lf 130853293113386) (lf 118757994446984) (lf 118757994446984)) (lf 1531274456747122756) (lf 17248821441) (lf 109957203263560)) (node (node (lf 129205167022243) (lf 8781695132953935151192) (lf 129205167022243) (lf 129205167022243)) (lf 53332690018337) (lf 3539301) (lf 1026943867054456916)) (node (lf 499741) (lf 66528037642343) (lf 1026922976333217820) (lf 5682272789415183171592))) (node (node (node (lf 352267) (lf 130851950936086) (lf 352267) (lf 352267)) (lf 128106595131529) (lf 9445818464107210014896) (lf 15704342568)) (node (node (lf 10805829787) (lf 108863462883376) (lf 10805829787) (lf 10805829787)) (lf 1777753) (lf 3490077) (lf 8486529204579442917448)) (node (lf 7449485359) (lf 7181492323) (lf 3506553) (lf 1117010363385856086)) (node (lf 106115691323553) (lf 132506789404901) (lf 1053952271081603100) (lf 93467615510536))) (node (node (node (lf 1302663) (lf 7305658338692754096160) (lf 1302663) (lf 1302663)) (lf 128656552321218) (lf 8121147479) (lf 136351925076026)) (node (node (lf 15100813471) (lf 127556637229126) (lf 15100813471) (lf 15100813471)) (lf 15101272265) (lf 3522861) (lf 1035940071327039564)) (node (lf 4362477609) (lf 15638241507) (lf 1105960) (lf 15435874394)) (node (lf 14161600707) (lf 13355938164705535475786) (lf 128649974677532) (lf 7969885227341442498568))) (node (node (node (lf 11879456905) (lf 1359910) (lf 11879456905) (lf 11879456905)) (lf 13893198023) (lf 140754200477912) (lf 123158187999296)) (node (node (lf 1867938) (lf 8560181070686570725444) (lf 1867938) (lf 1867938)) (lf 6241820749) (lf 3424597) (lf 125358016593996)) (node (lf 16510337190) (lf 135805324288199) (lf 125351037190155) (lf 128658162139236)) (node (lf 1630279) (lf 893005) (lf 16643981340) (lf 1146892)))) (node (node (node (node (lf 319495) (lf 8560081966206000955414) (lf 319495) (lf 319495)) (lf 48933166964805) (lf 1080995317913600174) (lf 1117010363385823272)) (node (node (lf 1523867) (lf 118758665027626) (lf 1523867) (lf 1523867)) (lf 52232641372183) (lf 3482023) (lf 1117002666804412488)) (node (lf 1053944579064422562) (lf 123710025212121) (lf 3309935) (lf 1053967664244621396)) (node (lf 106115691405487) (lf 66527500754985) (lf 105558753935388) (lf 6125012661583527231496))) (node (node (node (lf 1179789) (lf 93468823470106) (lf 1179789) (lf 1179789)) (lf 1044945627757707400) (lf 1153054011597586608) (lf 7379562422871689527354)) (node (node (lf 10671579287) (lf 1556542) (lf 10671579287) (lf 10671579287)) (lf 53332287348809) (lf 3211559) (lf 125357748158536)) (node (lf 7449600047) (lf 15369789603) (lf 3375485) (lf 9150593984532266614870)) (node (lf 106115624206496) (lf 132506789404873) (lf 112156226453532) (lf 96766150443016))) (node (node (node (lf 1695919) (lf 96767761055776) (lf 1695919) (lf 1695919)) (lf 1062970472097464516) (lf 2040055) (lf 9150485886046581620800)) (node (node (lf 15101075617) (lf 127556905664586) (lf 15101075617) (lf 15101075617)) (lf 52232909840411) (lf 3408193) (lf 13690896460)) (node (lf 132504104607919) (lf 1062977070778040516) (lf 12885426187) (lf 8634103170363527299168)) (node (lf 8338874188302428700867) (lf 1062978719843958954) (lf 1008923970718318620) (lf 127552476479496))) (node (node (node (lf 1237015) (lf 7305793449980110340134) (lf 1237015) (lf 1237015)) (lf 16040714439) (lf 892989) (lf 126456722931776)) (node (node (lf 15503515811) (lf 111063962566726) (lf 15503515811) (lf 15503515811)) (lf 15034196172) (lf 3359067) (lf 9150639015030982262860)) (node (lf 1531963) (lf 131407143297191) (lf 15033491552) (lf 9150639029324633423974)) (node (lf 98531217785703672605851654) (lf 16175177957) (lf 1116998268757737512) (lf 122055186694156)))) (node (node (node (node (lf 1368199) (lf 1228822) (lf 1368199) (lf 1368199)) (lf 48933166964745) (lf 62129856913457) (lf 15033172008)) (node (node (lf 2214846491) (lf 111062486171696) (lf 2214846491) (lf 2214846491)) (lf 119311441649815) (lf 3162383) (lf 8855401035659521736776)) (node (lf 1351139265060618252) (lf 1153045214564942040) (lf 3457393) (lf 1117019159478976596)) (node (lf 12819325103) (lf 62129454227497) (lf 1053947873035026460) (lf 87970057289736))) (node (node (node (lf 139275) (lf 107762474844186) (lf 139275) (lf 139275)) (lf 1663051) (lf 811059) (lf 8633977048683239768122)) (node (node (lf 14966579351) (lf 111063828348996) (lf 14966579351) (lf 14966579351)) (lf 66526963769429) (lf 3424553) (lf 8855491107652069310536)) (node (lf 16040468655) (lf 15772442819) (lf 3473789) (lf 126458199326806)) (node (lf 1597507) (lf 136904835899593) (lf 1053954470104891420) (lf 1114120))) (node (node (node (lf 2214731789) (lf 118757993938976) (lf 2214731789) (lf 2214731789)) (lf 1062970472097415308) (lf 2039929) (lf 963875879145603136)) (node (node (lf 2886000675) (lf 1949806) (lf 2886000675) (lf 2886000675)) (lf 1810525) (lf 3547567) (lf 9150548943038434689100)) (node (lf 131953275027600) (lf 61029808136231) (lf 136348502523988) (lf 8855491120846208843872)) (node (lf 112713432342723) (lf 7315742821) (lf 125351037190172) (lf 6125039685380314759180))) (node (node (node (lf 1302679) (lf 96768432144426) (lf 1302679) (lf 1302679)) (lf 5839167571) (lf 2105565) (lf 136352327729216)) (node (node (lf 57727649128487) (lf 130855172161606) (lf 57727649128487) (lf 57727649128487)) (lf 123710025162911) (lf 3408225) (lf 1008923970718318676)) (node (lf 12752216234) (lf 9076843046387410583718) (lf 16107044875) (lf 136354877866086)) (node (lf 127007083520195) (lf 62129856929895) (lf 1053952271081603112) (lf 6125039690877872898070))))) (node (node (node (node (node (lf 1597575) (lf 91269531746326) (lf 1597575) (lf 1597575)) (lf 127008023109831) (lf 132507192090831) (lf 13690830888)) (node (node (lf 1319049) (lf 1392682) (lf 1319049) (lf 1319049)) (lf 12544200349672429731908) (lf 17249018049) (lf 9150503904843137646664)) (node (node (lf 7181131819) (lf 127557845188696) (lf 7181131819) (lf 7181131819)) (lf 1008928926440472734) (lf 3424613) (lf 14362001492)) (node (lf 4094124061) (lf 66527500755045) (lf 327708) (lf 6124949611188743929864))) (node (node (node (lf 109960827576454) (lf 107762206408726) (lf 109960827576454) (lf 109960827576454)) (lf 57730333745161) (lf 132507192074417) (lf 1080990361923141672)) (node (node (lf 4228112411) (lf 130853695766576) (lf 4228112411) (lf 4228112411)) (lf 9076798002144061571222) (lf 3227927) (lf 8634085142770878251080)) (node (lf 3288719403) (lf 6913040483) (lf 3424633) (lf 1117024657037197396)) (node (lf 1441187619047702576) (lf 66528037642281) (lf 109956800512028) (lf 91268592222216))) (node (node (node (lf 1302673) (lf 130852219371546) (lf 1302673) (lf 1302673)) (lf 129206509461699) (lf 16510632146) (lf 12482986042)) (node (node (lf 10625756950164884652048) (lf 1622086) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 136903762043081) (lf 3440941) (lf 136352864600136)) (node (lf 16040452263) (lf 1603338648727339076) (lf 229387) (lf 15033172058)) (node (lf 14161584323) (lf 1117024664621449416) (lf 6040485916) (lf 107761266884616))) (node (node (node (lf 10805715085) (lf 118757993938976) (lf 10805715085) (lf 10805715085)) (lf 6375989319) (lf 136905775456473) (lf 117660629778496)) (node (node (lf 15235080355) (lf 130857453863016) (lf 15235080355) (lf 15235080355)) (lf 6510321749) (lf 3342663) (lf 9150593979034708475980)) (node (lf 16577454231) (lf 135805726957799) (lf 1117010364392734806) (lf 126459138850916)) (node (lf 125357748953282) (lf 925805) (lf 15033171996) (lf 8560054939110678544396)))) (node (node (node (node (lf 4630585349) (lf 8781415873493153955862) (lf 4630585349) (lf 4630585349)) (lf 8486466157489772093574) (lf 131407411994831) (lf 136347495596072)) (node (node (lf 50031738724379) (lf 108863060230186) (lf 50031738724379) (lf 50031738724379)) (lf 1761367) (lf 1157561459784024256) (lf 1008916274136907848)) (node (lf 102266259726498) (lf 1585320401457348696) (lf 3359079) (lf 1053965465221333076)) (node (lf 1564735) (lf 62129454243913) (lf 1053944574500093980) (lf 5903633718300100444168))) (node (node (node (lf 614411) (lf 6125039693076896153626) (lf 614411) (lf 614411)) (lf 128107668906121) (lf 1085498367919587504) (lf 1117024657037197352)) (node (node (lf 10805829783) (lf 8781541988576371720240) (lf 10805829783) (lf 10805829783)) (lf 53332287348821) (lf 3178785) (lf 8634103157169387765832)) (node (lf 3154468903) (lf 15504023779) (lf 3539321) (lf 14362034262)) (node (lf 141300197744817) (lf 136904835916005) (lf 1117002666804314140) (lf 7969759126551875895304))) (node (node (node (lf 1695879) (lf 91270202834976) (lf 1695879) (lf 1695879)) (lf 128656686538946) (lf 7986798679) (lf 900825484228100160)) (node (node (lf 123708011454623) (lf 130855172161606) (lf 123708011454623) (lf 123708011454623)) (lf 16711950553) (lf 3391803) (lf 1053954470104957004)) (node (lf 7583703081) (lf 15906709733) (lf 327691) (lf 15704342618)) (node (lf 15235342531) (lf 131407411962027) (lf 131948912214044) (lf 111059801817096))) (node (node (node (lf 11879587985) (lf 118758396592166) (lf 11879587985) (lf 11879587985)) (lf 14966972619) (lf 136905708339416) (lf 8855464081656258527296)) (node (node (lf 1368103) (lf 118760409858116) (lf 1368103) (lf 1368103)) (lf 6241820701) (lf 3473749) (lf 9150621000632472748108)) (node (lf 16510337174) (lf 135805324288167) (lf 1106010) (lf 9150666049822886068324)) (node (lf 56630687899719) (lf 16175177963) (lf 1008911876090232872) (lf 130851279847436)))) (node (node (node (node (lf 581639) (lf 8781442895090918227990) (lf 581639) (lf 581639)) (lf 57729259987013) (lf 1080995317645164718) (lf 14362001448)) (node (node (lf 18143888236557) (lf 8781623050071129653290) (lf 18143888236557) (lf 18143888236557)) (lf 103367511405016791359471638) (lf 3514795) (lf 13422461000)) (node (lf 3288686605) (lf 123710025212065) (lf 3342703) (lf 15301640276)) (node (lf 106115691405471) (lf 57731273269289) (lf 963875879145439260) (lf 6272586614173472079880))) (node (node (node (lf 13691388045) (lf 93468823470106) (lf 13691388045) (lf 13691388045)) (lf 8560262138234951729288) (lf 974947) (lf 7896071256936496496698)) (node (node (lf 12819095707) (lf 118760007204926) (lf 12819095707) (lf 12819095707)) (lf 66526963769431) (lf 3309863) (lf 8855473093253559795784)) (node (lf 11879702699) (lf 15772475619) (lf 3391869) (lf 123159664394326)) (node (lf 140750441922736) (lf 136904835915977) (lf 1008918473160097820) (lf 107761266884616))) (node (node (node (lf 927837191354318982) (lf 96767761055776) (lf 927837191354318982) (lf 927837191354318982)) (lf 990904631520952460) (lf 16577781975) (lf 109964048269376)) (node (node (lf 123708011454609) (lf 1769560) (lf 123708011454609) (lf 123708011454609)) (lf 12765570287955625001034) (lf 3440961) (lf 8412679180088710447180)) (node (lf 132504104607889) (lf 1892455) (lf 13422878792) (lf 125359358771296)) (node (lf 1613893) (lf 1071985919098699946) (lf 1080981565829988380) (lf 8560262102494514708488))) (node (node (node (lf 1252017190627065862) (lf 107763280150566) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 16040845519) (lf 761917) (lf 128655746220096)) (node (node (lf 15503581351) (lf 118760544075846) (lf 15503581351) (lf 15503581351)) (lf 1826911) (lf 3391835) (lf 128656551526476)) (node (lf 34638576050203) (lf 9076870068535266394310) (lf 15033171979) (lf 128658296356966)) (node (lf 98531217821735768226848774) (lf 16175177933) (lf 12885426216) (lf 6125012669280108625942)))) (node (node (node (node (lf 1630343) (lf 122055857782806) (lf 1630343) (lf 1630343)) (lf 57729259986953) (lf 1657386792662171752) (lf 1035953265466703912)) (node (node (lf 2214846487) (lf 1441840) (lf 2214846487) (lf 2214846487)) (lf 122609976631495) (lf 3244303) (lf 9150548940839411433544)) (node (lf 11068532865974057385996) (lf 1013431976714764448) (lf 3482023) (lf 15435874388)) (node (lf 12819325087) (lf 66527500738633) (lf 1080969471201902620) (lf 87970057289736))) (node (node (node (lf 385055) (lf 1261594) (lf 385055) (lf 385055)) (lf 58829979623499) (lf 679987) (lf 9150485882748046737466)) (node (node (lf 14966841503) (lf 1605700) (lf 14966841503) (lf 14966841503)) (lf 66526426865737) (lf 3457321) (lf 9150639012831959007304)) (node (lf 11745452199) (lf 15772442787) (lf 3506557) (lf 8855491115348650704982)) (node (lf 4765294659) (lf 136905372803273) (lf 1080976068271767580) (lf 118756383326216))) (node (node (node (lf 2214731785) (lf 122056528871456) (lf 2214731785) (lf 2214731785)) (lf 1695823) (lf 1693419988264484952) (lf 1008911876090396736)) (node (node (lf 1368227) (lf 122060286967896) (lf 1368227) (lf 1368227)) (lf 6510321755) (lf 3162439) (lf 117661435084876)) (node (lf 1080969475564880016) (lf 108203214782563847118798918) (lf 1106004) (lf 131956428636256)) (node (lf 125907571876035) (lf 7315742797) (lf 737308) (lf 87970325725196))) (node (node (node (lf 1761431) (lf 7010555475006696325162) (lf 1761431) (lf 1761431)) (lf 6107603027) (lf 1941725) (lf 918844280784126024)) (node (node (lf 57727112241161) (lf 8560262136579375169606) (lf 57727112241161) (lf 57727112241161)) (lf 123160269340878) (lf 3440993) (lf 1026938369496236116)) (node (lf 12752216218) (lf 9076870068535266164902) (lf 16644104312) (lf 9150666053121420951658)) (node (lf 118211393167559) (lf 13503521126143666995246) (lf 1080973869248479272) (lf 87970996813846))))))
set_option maxRecDepth 524288 in
private def p14801 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x196032802689f3144427c4a378896117a51ac45b088d28ce194834293bf0f8c17382bb073607644ef4a25865e28920f2c1e506a928c60ef800a945f0b441e04a2d88a228ae243846a945304c44bc4a2785e6123429b4a2587620d52511c0d50375288606a81b8943f13c41434a1d87ea120227fc40508590c4627f83109397272c29d4a1b874e118250cc27f05110d861b08446942f12344c54a15924e06ea509c49705112846229846c941f125429e49d593aa14ea506c52f08c1282e09f80e501f1282609c8a0781be03e2059c06f0166015a502c275041d280e09b80e1021d28061f189ea93ff0ca448f49fd86520d224fdc42113f3125429549f78282015a4a7c94f055627d61f983d292f3004c4bc49f3867227c622c844693df012c024841492f7012c013429b853609cc1074161813e25ec03d403780d200da0adc1610092056a4f6c19302f927ae193834493d309f4157828893cf11541dc89e5890611aa4f1c3ef0901278629e8495084507960e281e493bf13ac282834308760a1a4eec3bb06a9276e22d816e93b3122419241c7888a0d540e381e493af116c03f816e89fb0cc41e8430f89fa0c3a4eac4ed0511274e0a081a093a3122c24044ff89fa13fc2758527051210e42314335866a0ccc005409985d6026208fc151023d273e4c2845e939b03840884099805600a40c580c30131272e29384628453070c11482089393092c12781c51255134619b83d0832304ac0d284a309a20642257c00f043207d4257802286470b3418fc32308fa0c7a242c92f090a03624d6c3f1135908be117802693570cfc4d549019202099c47a49c7839e073422349c5839207920d9c1b30901270e09d806f035a05624e0c27f05ad26fe0ae848b037126f600d80bb00ad12961f983d4818f129406349bb86620d524dcc13d02b126de09e842702b926d60cb8056926b02fc49a49b3837e07ca4d8c40700ad26be0e481e6926b052449a49ad86620f524a5c3ef07a9251e1398208921f012402381a08b3f070c0f245418386084228bc2a10a2d14fe13a81c3041514e60a481a08a6f0fcc240453186a2079a294c48308e1147e23c8501061d145e00f89468a2b0e0c4a540238022008a0fac01703e907ce00b81f283f3005c0fc41f7802e07da078c01501e101e6009807880f7004c03d4077802601da084c02d0211144e0c6859e8a0f062448744bd8a5212f2281c5290a0d137629c8536898b14e4262449d8a62127226dc4dd09b5133626e84cc8983137426045018a061402278c50309e113a628184e8895b140c25645118a3e1442284c51f0a11143e2a0850e89a7134c28b44fb89f61452259c513096511e629f84788a6f14dc23c45358a6a11e229ec53d08f114ee29d847889bf01cc00984de81f3007407c420b803e082a106c01f0419083e00f820e8413007c104446988a211a249dc1cb127526ae19e800a8993147c26449a9891a246a108c01f0421134627d84d083bb077412a49a781be03b24d2c203055112860a18418804f006401340438942010a4d1c2cd064903160d280c4895f12bc24c498f931e03224d0c13700ad25e6021897900f1044e0708112933f012c0af499d82ee18e24cdc14f02a217da24ec49d008525de02189770191266609e841889cf134c2734997827a10aa4c4c9890355265617c8756932704ec0d04991831205340d544cf8a72133a4c7c4a70961263603480349317035419249898a4e135a08ac0e5027e04524c3c461130b11e429285390a6d12fe28f84be930702040dc4497892e13c24aec95d062112de02884b689ef14e427b498182a6069a293c5290a4d128e251804289d714e4275497f837614ce03380348a43019401a449b8a42126a261c5330985127e24f804289c31484270497d828204524bdc9790085129e29084a692f3129c290849e894b14c42524021804225d602189750931137e0528076895f14c426f40c7895e031a4bbc975095d12de02381588923124425b49758a62127228ec01d028a037c07c4495892a14724b9c0530341039e0738446892f125c296497180fe05c24b7c45508d9259622a896488d3120c23441a988ee06a24b6c07f055125ae49e800a92d30154183496788a60b2c4b2c48708d913b629484ec89eb150427a4469876611a24b1c06f02b113ce2a084f292c3055c0aa805681d303a40a18110892711e429d84930a0e0d124afc13f02212576293852909fd256e158895984fa0a1a4abc0e1030125560bf818112a703844a8c14102210aae0e582aa929f09b40e5824e929b219c10d88649297252c3e94485890a11c24a5c7d504361f2a4a4c4e30953144c2544947841625161b1836d088d250e027800a92830d2c49fc4790a0e14a429d493d81c6111a49dc01f04da082249cc26f049d24de2158435027a24d613b805692670bcc12d493181660c02497c48708e124b6228846e8393071c0e4844692570bcc12e4045808a013406c492980a20362493c01900da009a181c13d082d0aae1368248854b0aac22182a485ff0c0c02982fe924b11e40d385370a721352491c0eb00152486072810e923f11841a285250a0b14e4282491d88f2132428f853c92370bcc2404919888602d405b816e922f0b8c11f82da922b1214167846c8b3f06242cf491385be0be4488c28105ad243e0a883e70235) (q (ReplayFast.packedGroup 6 0x24e61f686068c7306140c4863892670fb409148718d760e5430142df85be2a5a435c783020e19323e1c14701f114c62ba85310add1ade3e188a501f621c2160c86b0d6e0b02335c07f054e0a94141820a8cbf116c4b846538ca6195433082bb0cd5194e32f82bf057a194a435c6c70e560aec3b046b7857e0af435545ff916e22840d2885c816302c40d040fd81fa21ac07f87b28a2b14542ff86b7072a1b0a2a6c57f0a9a0e542bc4101889a112c39e40fd81fa04043d14195832a26d236ac5b50da9090649989c9048224e232ec65d057e0acc34d465d8d220ae4380464f8c9e0ae432e493f83b224fa565c9cd02f92b260e1820c95730e7c1d083990bfd27661da82c3157114d622c837886bf0ff41af450b8586276216cc2d90a6908ee166823a873707641cd850a922f012c184470584fe0a0438244f989f2245a563c2bd0e2d2b1615b86fe9587122c4b081ba92bf0ce44af473785661cda560ca9f00152afe1d0861c957b00240764abb8742185a55cc20304612ade1fb825c956b131426a4a79850627ca4feca7913f92ace1db892c952f2a5c38945038a06248252eca5d0ebd0b7e17382df0e151cc624184550e6128ce0a98a32858f0b1c2374a33873a108249fc93f1465048609084cd0a192ac60048284955f271c108428783b60a1c556ca7906952aae1418922955309bc1254aa7829e1082531c283088d13d61d3814f14c50b6627a82d89547062432b451982a21082287c50f0a3129761fe875a94a7104445349dd87ea277251bc203047127c60708aa282e701fc0b94711865e27c2278c4f1146d1bf61f08a5c85831c4c16086968d1f053c08d465f8d1e197a354c14d034d1a3e160864e8d171a3c529868b154d1a3e3478aa90d511a3e37e871105721a3a554c2b3057e1a62354c6a905621cd2553c705056a1a52180c04b06012a9602a804b02b92a8e09b81108a3f0ba428f46f787c20fb437b46f387c21bca357c3e10d5d2a861be837904ea0822512c3f914491da6168892c8357137426a81aa8de70f9c3c046af87ce0fb437943a58ed20e641d286ae8ed31da41cf86bc953f116419d844691d3111422188e892a306044a8817e91d303d41c0421b8442086c474495d92ba118a54ec3f5065e0eb41aa4a9b88961bc22f0c5e105d20bac2dc45e18dca0bc42f04925829a249236ac70b05c61b5250fc3eb09b9142e5198a1f0a152a6613f872d84fa1cb2489c91308bd135e28184d6952f0b841738746952b2a1c0c04a9384e210aa548c2f3063911c61688470851b0a342854997932e10d24ccc99908692a3e22c8170854f116c03f82a68e630ecc23541d383a2074a365c2b3057a1cc2274c19302fd11e648e812084a700cc23c84e904a516de2db86cb0b660ba42e446cb85d60bc436545b785da0b9c17785b68da7174417886d28dd70f7c1ee86ea851b13c41464a8d876a0dea545c27108612a2604981808bab0acc2ea419f833e05f2543c17d016f02dc0494a8586520f742494a83829210c2489c52509ee244a540c3ab0726187a53fc44d0e81155e1cc839b0d7d001e00385569403113450049899312118a53ec07f14cd29ee1458a7989e2142a306c3950c1928960f18a2494ef05bc05ac0b5012529d61cc842094e71374292846494e3067c0b7468b856e0b04345407980f2138a4ffc3dd13fd29be1fe871e86bf07bc1af495b83b2256a536c2bb055e1a6a0b0c01302c127860a989e094d7050c2174a69856a1c02529c2bb057a0abc34f4a01856e272a063c05f018d27f61ee89fc852f113414b48eb843e294a3e7c7cf11d527a6244843492430e14500456385ce27a227ec3f109f90f3e1b2856281d30f3c074413f827e2482533c2c9054929961c583eb13d528de2968a3694c7108c4fc846494c309dc05f8304886703742194a5f8306061c2cb45b585c216d246ac8d511ce0f2c44549fd83b627f252ec3e70e410a5e159827d052d16d617782ed0b69296e227844d0ef92966037831e8e3b0e6c38e4a5788b611641064a4b8d760ff43604a4188b20cbc1bb45158a2a0e341d385fa8a2b18041c886b880f301e428a44e38faa01e6271807894771c7435983a70bf11c761d483a50c451bbe38e81db0ddd286607080ec92bf0cec00548d3891610c2209c36914750396072895e818f029406384de8823104402a84128ac7110422280e70ab704e407c434387d20d0a2acc5630ab60adc2ac4563857a0acc2b1428785c209fc143488991ca234c1e5888891ff05440c481aa91e723a411288fa82e7116c0b940079482001c525453185f215a2003c019042614c43de821f000d22ee3dc822311751ede10e82150f6d23b622684628a930a5407d854891d723cc475822711d923ce111822511fd1f3e10c821f043a23ca271c21d043e241a270c7cf04a21e2a254c2e1143101e647b822711f5000627184e10952127c000807894ab0c141524a53842e1f1a528c32907ba0d121bfc44508820aa21bdc37f08820dea527c09f105d293600680209497007c4638a49843222fa003c00711b514c600f88c6800f001c2984a4787ea0d52515c4551455291622a8a3e895f06fc2574a43809e01341824a4180321ef251fc01d003605c251ec32f06f928ee13a820a9473012c02484188a23071412441d383a6111a219c12f01e110be217847b0865) (ReplayFast.packedGroup 6 0x2d2c07c805100aa202c18580831026116c1838087169e20aa409c08301be2d2c54b816e9017037c5a587c3152e282c2ad820b010e020c40d87ff002e206441688131016208c1348063005a02845734819903206944084b4f90520c344004b4d83162a123fbc7f700152d2e1d889a696172694141800a8fef07444f9461f83fa002a116c22d11b6037c00c87f70ab61f0c21789b11462187a527c0df0f1f2a5c4bc45f3872a17ca03bc78f00ed263e15982bd0c251fde00c845916151e4e22c80df06ee0ce400541f784d207dc03d478f852607da3c6c073131d08ae115809d014a1ff2115ca4f0fed027e3c78793013e1e32105c22b04160dc40048027009203e25a4c2f90d412d1e00c800a937f0bc417685a68da71b4c17782ed0b810f36484841d116102be0288047017602bc4df84b684b71224179843504b601a41e6428d85da076c1468342879b00d412d42818502023c1e64b4584e214425a1c1e3137501ae03580268e431c841ef86d0849309c41244a83834204ec5414b1b88b62c6a5a0c0f702e52c6e1548b1b028a1eda59dc6cf07b61b42545c44d0e5d14661f38518934b115c4d2497b84ce25ea08dc3e102352a061f78a8a90af121c59d406180c2215a006c05b001926ee1f889ba8edf0fbc3b747db80521f6a1cdc3dd073506460318190850f0fa414344f587ce13d2328c3ef0ca1268e17989a291770e7c54041af835e12023dbc44302e1086645d87b7043122ee45d88f6967f0bcc1fc81e304a92a462448a90967b122c0ab83f5077610d24bcca0b02f9051e1978a3d06ee051c4bc42d985ca023c16c49fb93f6118259dc45108d92ce60c683e70a752cde16282a4966b122417983208ed30edc3b44b33875e28aa347c3e70d1d1fbe44687ef022e229a598c77d0f0a0ff43c14a4d8052004402d8a4c923b063401982f1123a048a3e7c1e313b9105e1ea83d10286105a27cc7cf0869039e0b78171028a039a1e6c23f09f20f32597c19313ad2cb61658a10961b2c341bc494b9356252a595c48b13c515ce13e844d0ae524fe1ee893e80cf271c104403980ce00e2594c24f04ad2c9e25087cd02f92b064f98ac0815b02b40494b258c060e8435a4b238312048c0a8814d0c61269616489a494e30fdc244891a93630b44237c45508dd22e603e8a70911710244d8434383b60d0a12ec47d04b921163a3856f88961d34226872f0ade1124102c07f058a197c07a800b0506081415441779172222c0bb884496430cbc4374b1f81a60c8a2d5c2ef0b552c7617c87429637110c0b74b198f860f4a58bc01d1615094e0c683ed04a511e60c683ed00660bc423c4b1587f62b82589c3a10c252c460c48a1e957f2afc3ab4b0f88fa11ec12a4b0d888205b224fc063093d1346208841704e20f52121c24307e61342585c0df15fd2c2609b815c960f28241d689a681cf039c07c4b05828e281a24fc12d093d2c0e2448aee953f09dc18448e991d22a7a0fac26906ba07d20f9c05f0045000600081f296030dc407c41f78956139c0fb4949929201ea4bdc29503ed084613a821080e30094038420b84560dc44bd820a95ff0724005497984ee105235bc0490096105a1b3c13702b10d861b38360843323bc10c87d2800b25e4000800503e51626066831e81fb03f435b41838cae062c0c1858895fb07940f546cd85de0bc43664afb88fe10d257cc27d05660a22479c383043e23ca0d5c2eb030e030c0d547ab88aa27923d0c7a107961eaa57bc3f906a92bd61ef82f109b90f3e50583cf07a52bce0c682eb09b92bc618e8aef88fe10aa53ac3e314e9159e06a82d28ab315642b347cf8f9e10aa4fcc10d01d9046e0c2811a92db06240d347cf84ee1f3a1afc38f06bd200e052809d0152200a3c7c0a5013a1e3a42bc05f10ad1de622d896c8edf1014268476385de137230fc61f0ede188c31783850c51189e4fc84228c3f1d8c3138621071a187a313c3870732189a3b1c39507420e9c3b1476f8ef21dbc1c887648ef30e2c1ce877895db0e8c3b74aeb82921052574c45d078d2b9e0958976801b003401147db805a00ac3ed498f813e263c03b4ae584da072c1084ae187e22b82229c07f01190b1e22982c688e3120c2384ad995b2276a137c26f04912a2e545840707a123360c780ef02d90d661ae835911992b8e3b583e90de906c60d8848095c30cc41e94491892203c22b4c45b0ad1284e10c88f092bb0b9c15e895c93f327e423047a38f460d743dc45739426117a2aec459147d0a3e14785590aba0abc2b9491586ea1f0a131c2f704c5096622a8914832302840c840018026000212bc25908fe095a4ccc203059208e23ebc2e30a751f3e09e80b28f93266421547098f9e1f2438487d695bf116c1544add888205ba56dc0bf03410df622c837c94c7116c5314ad981be197a328c40915a610c208dc1070235193e32782b3057e194256bc1ef0e8919661f683e10cb12b5651c842e86270b9c189439387560e4c3154acd80aa2b32569c137027a0f4a568c1e509f92b3e09b810e89ff0fd41d684fe959b012c0ac4901838a002a131c26312012aae0e8824890df2aac51a46a983121aa23dfc7bf114203ec4374917808e245a4edc07f0cbe276c54bc14501f11f360a484188e5b0ab4152868a8e13085c3e647058e0a1cb438449b586ba12ba4b8ca8b0495))) (q (ReplayFast.packedGroup 6 0x1c322c4c609056e182a206c6cb05660af4589437f870612241668b1f15e21624206402588b20e0c101807f004a0dfa2d5c44d0b532aec39d437d87060dcc1be45a78672002a1cfcb2507560e7c312457f95ea1f5c2e3457989120fdc21545758912296457d831c881b103402b4569881608041bd437f859229f41bf837714c2275a2b2c19314ee13a22a9c55307420e64318402580fe0e0c4d28203088a29f41be82fd05f603dc02b80251331157e1f6891c8abb0bbc17085dc8ab7245c58f413d88b204ec09e8b0c8ab303d41be45578336015a2a9c771074e1892116c22d137e19fa2a6c0d5064b122417983248a93123451145358c82061c2d84217842e14d42d3454387d60f9c35844e789ce169a29ac2ef05ca1a32298c2eb130d13e61ca86ac89e3012449444e189c21f1a128c7ed11a2094445f44e78b5e0acc2d444cd889a261a003c0070c3d0dd600383748957001c3fb4497800e2c2a23ec00712d5107e00384f8874b001c4a54205800e08121c4c00716410dce003895e86df001c5604365800e222a1afc00715fd0cd600389008623001c19a430d800e21ba0cac00703290c1e0038ac28527001c518428f800e2682059c007016509b600389f684cf001c49a424f800e2582117c007126d015e00380568017001c005422d85de0bb42d2421785c216aa009ca5100261432105c3a1070e17ea0fcc6a90cad07060038922837b001c4d541a9820a2c52060c3f91255013e1fb892a809b1224215401f81ea14d2003ca45000d0076196835e80371234510401987f226a2003c007003215d400d82ad147e15742bf85690abe15e42a684f10ac5006e00c801d0182007c00d8a4314cd007600c804f009a0074183853111bd03061478558803b007400d87b70181048e0a7862680330b3400c40458066048a00cc0450036006406a808c82c311f4218413587fa1462098c38d08960f6c1fe89fa8183007c00d82c915bd01162af8a450afe006400d8007008a15d4166808d0182154c00e816b147e063c2b482b311da149429784eb09b606a457c40458aa6001c17382bd008a030406181350262150a022c2bd0616001c0b08a3f0892257400f804510b2006c3ff82950aa6007c00e801b003201142a187ff10b2212c3ce818b0a9226220b0c2bd05ce007c00d8a6705ee0c4209ac01b00320b24046413191da125c57c4127891210c207cc3db07fa107a072c10d030101ee03d80e50eca0e8c35c40e5872e0e2c359407b8c02188c1c4862880ef1f5450988fa80cb0e943b585570efd0106169803f8d162382009c4cd023500160028ab914761ac41d58620800b00143618aed0c5d001638e8a3b073a1802001c26d1555000606f8001004e0124503800308b200644e3800a8007037c00080270092281c22c8357003200141b5837300260dd4041891715fe022c01e88c9120a000c414403d920e230410b88f68027000401380050092281c1b9836b01be01ac156801906ea24b401f400581be00040138049140e01ac03280190f260d94002801300ee020c01e82ad0cf20d5c025804700f62004431821500060104434407b855a19e402c804b008e039403d8041860e0964020407b855a0c7c03d829104ce1a642b2821502c2209a072c30b061a0c1c03dc82b12161fd414982690052058201ec001004e012450380190f260d944938065115a1fcc08b803d111d01de04588d680270d444d340058002249c0028013004e012450380190f260d9401e4041855a0dd401fc71b0d15001600c8001004e0124503879306ca269c493803d15c2001401f8131025a220a01fc08b1166049c44b403d8002009c06f89a70092281c22c80e50be613f2002c001004e012450383570096249c002803d0106203c0938816807b00044938135026204b4404816310fd0016020803f052601ec25584e703f206f40e0824f120604c44494001842608bc0458025083a082c0008125140e0dbc1da836506d60012009c013115e04c44404013824e04b4448400586ae010401f8447093e00f4098812d00262c2445688b1000a20ea01ec8471212001447e4013912a20dc447800580e601da001c0ab052a25244bd400181be10740008b4b152d0006117807510261074105822f01f2022c043822d0426037c2ad87c311ba227c463826b01560a54000807b007a018c25584a710ce139c0094001800a000c00045f3888e07445a3449f9232024a07cc41d1696022c1178075083a082c06f80f91636015402880870be60c2418f4013802609a414989b3093e218a2f9c30711b1107629087fb045e01d406f822d152e2b744ed808b04622b9404387c314160f5c402855b1362236c3f7889f166206d430b841d0be6183415985fe900b206c3fdc0df045a022c00c800b03fa08c2393c631029a19ea38dc917063d19e61bf83748ce700b4014802f0fc9185e3a1866702a6185a1baca63001508be041822f01be202c1ba855b141603e454b87c3149e26c40288087012220840da8679104a20343fd8673133919e60da86790be6204233cc8190ffd19ce4028825034a2052306c71b0c1a1c9a2f9c41d0ce617cc33c437586ea037c11780190c3e1e4a1bac08b045a08bc1ba82309017022c405481b81be156c3e1842e902711640b7480b845e08b406f801904622454217861f141108be01280df045e) (q (ReplayFast.packedGroup 6 0x27242fd46c381aa0102359c00708ba00fa358c21d000e2ba446d46ad8102204a09ec459027a1a5c0ae89ef14811a9e22c8695810605c2146c6c30d2a1ae4359828d0d0d1a661b6869780ce271c4a141af931a03ac22c84ab02da095c17a81ae866b0cd40e280eb03cd1a4e243830e8d1b1a945a486aa850f1a5c35a8689050e1a9223bc48712de0f04243846708ed19e617a81d104ad0f2e3d787d907961f42317ca4b0d8917e63d087a48193017c06440778bf201da314c8c714921ef22fdc8dd11a20f2c44342b1966210441e282b112190f361e689068a670a54467439b8c5e1d7a158c3a9071e18a210ec21d04b21b1c12c839b05621caa1cdc54904b214cc1cd814b00321b4c39585ed0bf61d121cdc72b07360ac615887448bf709f414484ef09920f6c37d818d00890e6e39585ed05de2a641cd87728a6709643c2421d843a108616982b58d16235a10ec4870c82215c208830f056a297447187c50d56088c10e88c51592233a15ac4870c82215c208892f070619e41ed82b5149614cc0a584210bf6146a299c1b7037614cc4a987ee856b235c15d82b50e0d19e636288d705760ad43814641890e11540448085037605c45048b33134d18de12b82f48c5f2c743a845c5907e025c3f643938cee17141c945cb919e21cc1ad88e68b8b17142e587828bc70bbc0c389d48b970b4446b43938cee0e4c2e2c783055a25922d9c5b30d361a4415786a68b6716cc53682b10e6516ce534870e87271e0c167c967090e0b3c516892f0112022c1c981bb02761b040ae804b041e087e10f88da859f0b3c46b430f810e2852167c6c10b660e0c1678487011206ec0a5878105ce259c18787330e1e1d541f1842383b22ab44ad430f92ce108c1f187150e72158c3a484eb05f20c3a211c4230a3613ac2e285630e49171638089df0e7116ce2338487075e11de075808507262a5c0b8438591b61ef411288be851b0e14193828c87bf11dc1ef85cb0b65170e2e982e50e150bae2448a9107ee0c941da841e85cf0bac17382ef0bc50c4e06183128aff2c44292457185c2177a1efc3df0afd15161ee891e89cf1c5c159873a857311742e282b909cd148638182b90d25115e1fc82cd144a078c59f892b15ca1484119444f83c2070204cc57101321512171c2e505c6170a105c3e115e504f609c813c80f7082c03d401f8676007a0f0c33303c1081622b820480430044010425385e2094a00ec44f0039169e2d382bd056e17122c7c18d030a163a012ca5f004a18ba2cbc18d0b2d18be52f86368b2b06342ca4593831206342c94627831206342d1459d831206342ce45cd8c4e1a84159869685d71c3c17585cc8abb157438b462785720afc3834583830a06342c1458d830a06342c645c9859a285a2dcc5b905e2172230fc48d01aa268a2e5c2e50d910e1e2e586cd070d16f630f85cd05da16f230fc2ef05e21b3a1cac3950c3d188e36d83df0e7d187e36882f10b9d16a62d482bd0e6d01c6068815700e1171e36585c68c1b0a4c4ee45cb8d9a172a2ccc189031a1662305c71f057a1d6a2cdc18d0312166a304c3e10ed90d2621d83488bff0f841f686848bf71aac57985b08bf323cc47587ca843f1ef410f88c68bbb041c01987e48b73177417185b88b930b9437045bf87ce0f8435e439585de0bb42df430787c2272a0cac197032a03441834393811206e20f0c1e115ed08de11b8a3c86f32cec1f28720846b01fc59b4147832606d2003c393000e0e541bc4007800e116411a8393070603ac2e4847b08fe0fc4388800b039a051c1908089063917ce22c832c8b1311fc23d898a871306640b54235846a0e4c1c48395874e0e543bd4389846a0e4c1bcc631071a18aa1a9c98f0b1108d600383530b560d4c1c98007046a0e0c19789bb08b2000451e837904022bac0b64235800e0e0c1a9823503fb07f40e04353800e11641c9845d070617241ec83f107f20d4c1c485f300aa012c02989cd004e07044f989c70b6e09ec544868b05a61c2429a845d0d16275434b45f388b2019c5208a3d01ee10522e4c007065e11641c18355065b07240e042c3858628da140c32d050106ce0d983208727001c2e483928bab282c58c4137822204dc53545c9870603ac1888293148d16ee0cd807d02d516ae0ef81c08b531c4c15b87068b4f17542e4439f806a263456a4393873e0e4a2c5c111026e10d22b4c38306220d7c523455396522a4c12b44f985f21d6a206c1710a3a05ba1c9c39310e10e7e00383f5073e1032231c04b00a603621cfc007153a078422c8383065e0e7c1c4c389000d10361c181c706dd0e7e55080f500150e1e17685ba846f000411b430192f205ca003c007060218941ca876686ff06e44d3837d810205aa180c387074218aa105c8bb041622ec27c85f8817b011c18040258316162a003c39f0aa600941be8007017e02f42058308817b001c05f8383061208042d38568800f11640b7816d017a001c184840b0b4d0df62a9839f004a10342d5838306fe118c29284eb06fa001c2d485f3157e0b9c4ac81d7083b107411a437d8aa60e7c01285ab081a118c29184f308b205c403a837d0b5217cc0f682968b4f03d422c83830b4e0dda003c0f5000d0dfe1c18489059a0dfa206c383055a1034244837f86fe102c57845f38c220e8438b440d881a16241d085c7958a) (ReplayFast.packedGroup 6 0x2c02ec9f3093e13a2020c03f075e11da01fc005002a27e44f6401f93760fc419889ad15c224ec57e8271144e24c403c81c4800b007c00a800501d626ec19a89ad09fa008e0a1810e800b008c00f8a2b000a1b0a011c05d003e28ac046803f037606d42a4847b02ce1a2c020844f038e008a020c00511c100fe02e801f14560054501803f06620fc42278072807f280c00289a701da002419f8041007e2b4c04ec4d100c900fe2c4803e80ef019418184d1067a250a02ec01f145600541698a270a92280c02e833107e201ce0f289ac80bb007c51582d3002a289c156800503d601740768009041a01dc2a1822d051a04040d74065837a0f4a02ec337134e03b4004804188b22a8200fc04100ca159c1e3835101d600541e2805d01aa002c345869900e604fc3df801e80e726b457081d106c101964b280890081017600a806f140601741e3806f0112215c1e0805d936e2b82022c4870375010600a8041037606d424383c7078a03ac0cc84ab021e26b2020c01514060104022885708ed01065018015008201161e383c5135a03ac255404188ce11dc1d78534803f0864301401580820054245830e802b005400f80cb01a2035404484850569007e00a8041091606ec0dc80450a52023400f805d0d1601943e68277063d0196294868b09162bbc50b405d82ce14a4470807b01d615a200fc16702c605540ab801f081626f200fc37b003e1a5a022c041091606ec0dc804500ba01941fd8425013e2554039809d04e21f3204ec04104b2005412d85ff11b6001c31f86b90d7e1a7c2d7868705021a8a039c06500ba281403940658082122c022801500ba09641568579160610ac19083f5053618dc03d8077050d01760208015091606ec0dc804500ba0194205819b049d01ce00a821e80cb0dec581842b06420fd413980ed0012082202eca09134e05941fa8a9d066a096c4e24045808a0b4a027c0ff10d9011651580158082122c1878045036201045838015013e020403940158082122c00a80810372059c02789c700c9013e0208015010a020424581b902ce02bc02e821d02aa2734583898d084e01140d180c706160c7c0278aa90612097c04e80c909c21a1c342867f0d020acc1e5409d813a02dc2fc80c10f510276419809d109d031e10e8b07131a109c21489d1004611141c083c30cf20702011c93d088e11f419980ec802b01044aa805d043a05544e68b07131a10a402281a300e6023400a82d312760c2c02789d1062a008c27086850c7616943418107011e1e5a011c85b0046200c41f40b7816e213a039c1ad02d50056020805d043a05544e68b07131a109c21480450346023416980c700e604e418587db1392097c00a41399392097c064c0c900b7016c02f87de819322fc46e89b5118d01ce18581a313a20c544e4825f0f4e08ac3ed80b7109a20bc3fe885110a61f744248073052a016c51440c78082011404682d3009e0c2c21384290346274418a8279049e026c06384e10bf61a12063c85b0047017c06484b10936008c00788be816f017c06484b109360034011800f0fc501760208b07084e011402e8228813f122c05b81b880bb26340208155139a122c2dd89ed0122017404081b902ce271c34b82851279017649d8673034605c40b58459035a083c046825f05a60c2c02e801510b620fc40e85c5018d005600a809f02721e2c09e879e80bb0ac43cd87870f221e5402e878c856308ac42780c90962129c41984df100d08a6314821d86a218da09ec05d12ed04e609781330f610196142847c808b01042458045055a25ba022c8d70082119c1dc85348083011402089270a9101060228693027a16cc16980650d26249c01380410092012c3bf8415079901960228693078a00043534045808a01942a4801b0276066c0ae804b06122962032c139027a16cc10e804500ca08a4003890684531dfc15886be80cb04f410e8139008a16cc22c806501d61c4434b827b093e01e44aa85ad0d2216fc2f1863c80cb01944704139808a08741e383c5070604f42d9871104f6127c4aa858f04521ab409c81b484530b9c3c082290e461bf4317422987ce275210ec13d034611741c940c18cba1e0a022c2ad027a03040eb821d0c6e03ac11485ad0d7a1a6c34885fd0b7e0bbc0058959029e06340f084ef0d0a132402242298182087416782d30a92006c09d815d009608a410f4637957a079a167c2ad027a0b3a10ec0c1027a068c1a88ae907250306060813d070a1b02060c2ad027a0e0c10e845d15d20b4c2a4801b131a03042de86af0c5f064c2c78a7f139d14d64d3851f810a05c210ec13d03460e4a020c00708ba249c2a48040827b087409e845d0843249c0d8c549084106be29a89ce827b0874003845d027a06bc0d880d5007d06c628f86b2835f087422e81af01aa1ac40688035078a0d3c1a880eb0d5a12ac31b81b0835f04f40d7851f8a92006c09d831f122e05720d7c6b101d6087422e83c5027a1a2c34c83510e2212ac24f8955027206ec58786af04321aac34485350d1a147a09cc3c501d61a2c34c834f06a206bc10c813902ba02f40e2c68d120904f6358821d08ba0b4c00d85490276057436481c10096254c0758007027a1044107862f038a2352317c41100ee18bc47346c98d62087422e82d30a92263400d813b02ba0d3c025895313de)))) (q (q (ReplayFast.packedGroup 6 0x1dca01cc081091210d41b3816b029202c200ac48915220c7c109801500d6084c0f582f700e50056109808709122a4418f803900d601e4044821d06ce0eb41098089043209d421380c7002a0334250863301f6027a043ca91063e1174043821300d601cc044834d042608741b5407384260da40f58072810f021c06b8004810f044454a8a9109120c7418f83b308fe10d41b3838305ba18e40668143010e2af40f483d1076a08cc0548211150605ca1e8c6b5150a1b020a1c38307760eb408b85ff130904460708143063e033408843b394b20ecc1e6ca5901ae26e21d9c00513710dae10c830d07250da610981eb07860da410c4087810e0c7a1b3c36b160901e623482f703d614fc1a8807885ef01cc10c8a1107250b364dd8a1880ef27b417b807713f10a8e3f087eb0f1226d43f4407787e200141168076853f00240cf428f87ce2a9a12ec0850f7d08e63508a5b00f61aec35a86c10d8e0c9c2a2422b86a60f020dac3b313c904de0da866f029e17c208bc46108961aea089c5a70455043e1dd83f5124e10c2074c47b04b9033e0c489248173038424480b913c6067c08940b981720eec50c40b988fe1224070810f13d2013409b80e9059a02e205fc7bb0f820b543cc40b9880e02fc05c836700da15d411c829f0546111a05cc407049e033c08b80b9063d02fe1588367017e0a3a1e5c0070389051e0a3873a821f03840878a03022610241f7842c856f0adc489422587c608921dec1e306621f3c51283f9082e012c01a825687270da450240f3941603cc2ea41df924e077c070800a85230a4442f415f80a2011c0af4389829a053c332436580aa267a199c2f30a6d09ae1fc891a816f122405b40178022005c3dc426984d609a4465431187e20d92055c0ab0cbd08860758333061906d60a681510c4101de18880eb016a088409f8077010206640da43878caa0e061bd8686844304fc110838886f716bc1bcc14d0abd0cce199800a84ef102c13a827714fa0f0a1bbc4b7159a0c221b2c331013900761c7801c84bf0ef44d8422987ce283c553422181be17520d6c22104be0ca411481ad0df5097e1a0825f0da6250424983270ddd0886391877504421bd203bcad300ed0d864c1816a816b064c05a82f788b215920c3c2f7030d0d4e22a84830e6211b419ec08508190ce63208964866b120c1df846a81f327f4145401d81f2143c00e4227844e1df2190c07f134a125c07a87b6842b0fbc10a43158506002a055c00108a502a602880530831029605280ab0ff1029605280a9103d08061f5849281a7102c1008a8c819f033c069430f8296152217cc18d0ba50b9e4fc8a9485b308f408283d48517076c14542cf85e207120d9c48d036508de1d88236830f061c16c40bf819e014c18f80bf091a06e4067824e816f10bc05b8a388563245c52c428d851a0acc1bc428d851a0f6c1f286d8853701544b940b593da13a450580b4851b0de4159862282bb156c0ae40b5816a05aa079c0f30139035e06a832281a7035c1b240cd819a034c1b24287830a06342c841c5838a261a140c00505ba17242db427987de10141da804c84e70bc4249427187ea0eec4f4426d839207a208ec14f0239097e3758ae284b7084c002422d81d608b212ac3e707da1812123c3530c361854157860e845b0c44306422b8bca174415785d8845319840c585d0844f2b5c36342258a0614ea110c3270359086e10d844b070d086e4e7845f0b7a16d4292852707bd01a601a8069036108561b283d2835f0fac0d741e58e820acc39241d58a420acc15f869c82af055c0c482b30b2d074633382b30cc5071621b84928377170c1778570836f0b5c488827f0dfd06c651c8126835f0fb4376419f92a2067c049416182c209520cfc0510222067a0d6c1db14f60d0a0d1c9c712862aba0cbc723020e190a020c33900820dda0cac001043d05fe3948a6f0e49042e085875a807b00f410d88f1042a23ea0b3c3f3094a008c1e84157831216520aac18d031216820a3c9950e9501de5018076827f043c04e40ab8156210a09ec37d036904e61f383eb07da1ba208bc19702fd042e3a682f90e7903fe000865e8193012c0238a54800b001456c80c9000903461a883c2819329e432f80df0015005600a887a818f22c43da8223115503060c680331265022603c859f00e70224039822704421f1a05bc3ef086902be53c800a813f1ed43c581170f59022603988f104461f52039c8ef0fa60894483405d9276281427e4045931a25fa020c44303a900fe17f81c4802b1e9c1118876800b00143498420800b001401f801507de011406880cb06ca0102022c005007e122c00a83ef037606e40ab804103360d92020c065143206f42278ad0807f0054002803f09160fbc02280d1019601040db805d07860d341b283d3150209b202ec3ef080a234a020c3ef084e01940708a19051e0104005404589160fbc0dd81b9084e01940708a031432002c0ca8041848e13f201fc3b909160fbc01f80d101960224236844106ca0f4c4fc8a0311a500fe1dc83ef008a109c00fca1900c9001602e8041000a005406880d501960204044892f0d1600fc4dd8335003e13f40858057081e281c0c9816a80bb00140a38015037a010401f89bb03820cd44d6810b00ba0fc44dd815d066a012c20b4041800a00fc0758041078a) (q (ReplayFast.packedGroup 6 0x15542a3818b0b0204040158029005a115404c841b02a2013c0ad84c909b2069c0c78a77107102662a3818b0b0200a4016811f0c62053408c84cb095a096404c411f8b0211542a3818b005200b44f387310f5615ec1c1811f07d60c9c0908344823f00a4016854b029a046426384c9097a136408188cd034d042e0a6854e82030ce42c040c181821df41a9810101da286408f410181821df422a807301d608840ad878f02e2020c042835f0346096412f821905fe042c05688a28183001c060846115b20402060c1c70a4a13140ef862b0bd6053406041df8a5e136c0ef81c708ba1d9c31585eb0de2264435480c3031e1d6c18081c108ae00341e281e083bf01cc2cd80070bd60fac0e282e50e99075621b8a9b0b3617ac1f48272838f01cc33a41b9838e0d0450c89ed050e06e20e8c9a70cbd071e31381b9800e0b7c1f581c4836706cc1f480070372063416741b98366179c1f482e90c4e0f2a0d9c6250eae19c42f480c3029a264455a80c0836306642ab418186b623220b0c3f7086105762e0865b01861b9a0acc3d304920f520a5c5f50b0a030c30d414388b6080c11b83b100c20a4a09dc32707160802094c1ff062a0aa208fca8712ad043e49d825681f70d0c21d806c8007000c13782a4819b079406680fb0e82033408781bb000e07445a685da819b0334273410f819a139c2d480050c3e06ec3a087070dbe03e413f872e819b033408f82bf0d42043c2d4800d024e176c36f86170abd049e2a4801b0276057208fc707019b16a4006810f051a06ec06682b305f1043e0f2811f0b52115c08783db089a0acc09382b8823f047c3834127800a06ec003864f0316261a08fc5a9057e115c350410f8b5200340ea84570b5200340dd828d021e0acc2e7818d0199043e00685d70db60034318855f029615241c440fb800e11344ff40e18bb60bbc38340ad8c06053c36240a982660452052ca5d0eb1028e0038460813f027c3544093814202b2037c44d056d01b6176828a809f0624027406985c22702030c33b0ab10166207824280af0acc2b9404f87ce047a026c3f702c1011e57c871280731184292852b098a125401bc50703521462010c47905b2094a00acb0f04d5003e1dd8b42801b011c006804d00ae0e0c010800f0b7a005401b865d0dee29ca01bc057075a03ac4ed4015800a1672007c01500ae011c01083ad070601340068005006e18e400784730435003e00781ed007208d40068021009a001402b83ad002a00dc31c8101060d00de14f81c0802b00e400a82ad063d008602b83b9001e0eb40268039002a050c113400f802a00e402b800f00420c7c1d6804d058a01bc1074021809e013402b8039002a050c1c9400f812601b402b804706a200e400a83f5091223e401b826308620d9c00788a910ea218407d81290146293401d87f0801f0184131800f10f222b447a886501f604a401780a3004100de0498047006e015c1a88069009a016204bc26311f1024e023804d001a0fd42448971049601be02a804b000a0562036c0690f95015e026804707ea071c388800d0912015c51c806d137210d2036c04d000901a6034804d07ea1224493843480d3013400683f5075a009c49381b0809b00e400a832280730034026806907ea12241bb8039075a01b4054843080db2a7c218403980d201341bb8038809b0134034891704ce122400a81b880d30bec006806d09120fd43e482fd00d101b61d682fd008e0fd4244822f086a01b4161832f038e28d2026c00507ea0eec0264069869a0c34184405789120fd42154047802a2cd4179800d07ea1224120898d00d210d200ac04707ea0eb4244805706360c5c00a84311412270c1be405984a218a4344405789122872023c48907ea011c4cb843506360c640d98962808f0fd4244841f07ea122400a842a801b1224199800d04e2015c02380270912043c0c089170116005202bc00d04e2015c3018047091200341dc84ff04e2015c0028aa307060e1c2d881170a4e1a2417883ed0a75015e244800d008e09c40c084ff06622a0410783510c51013e1fa8126808f003401cc3f513d10036244804f0662109c0878181008e0eec49d8005075a0fd41e78ad30792106c01b8acd02b212dc02c830905621444049886d002e18a404286a10072029413482a3026600a424e84a3093213ec00680e10801013e023833107ea0d545a2804c808f0cc41fa8ad303021dbc1ea84fd080e109c1aa8a09006e077c2a0804700ae01bc05c80930f56236c10f80070efa18040278096808f0fd41988ad3008e05640d6c22d00090606198830c82870b1418f406987ee0d441d68069156d025e3ce87990f121ee404b814282e719f43b080c30bd9050e2ec81ef0b5d04560fa835d09221392088c7c501f6229a070c7a30f89035e0a9839d07c6137425d84d5020623344c040cd800e1332063c3e107ce1d72053c5ab014d031613a8230814f0b2411881fb0381017e43683590b950046008822300be25d405340ad80c60312053c00f03e5027e26b8a64811311542358a2f12dd021e05080a7106101e608a80e113e225f409e407380ee064c4f68a0b13e204f201cc8e50a66208200ac48912de00e400a80870d8d00e60438489063a0b7423f8a91063e0f3406b80ad091210d41df83b5070609c401c818113f22c9c13b8705035a) (ReplayFast.packedGroup 6 0xd622a8005006a056c241873108da282428f4035801200d435a80270706180c002803d02ea286407689a702fa036c436818f06a60f04056835710fa10cc09784b509860424528850d09b607e201ec00900820024002803d08aa009c0258171102214740a2836706ae0dc40d08adb114e226c04d88a3052a07da025c03500122af4002803d121e0a6c22a802702c602ec4de886d13a6052443e80dd0096013c28b8066809f229c44d88e901520d7c0df8898809708ac013404186a602b201ec03508aa269c0b64035844200144f3815b001202b4004825905fe1a344514027806a236c013846f0012180c002800700f619542278380806b009c23780090c06001422c88db000e0dcc32a837b0d0e113c4d38abd0cbe2a82013c03d004e147c01a8b17153a269a01ec0270a3e00d407b80df004e12ac042816f00160dbc58b81cd008200f445c8079151100f600482170d8a180c002818305362bac4dd86b501ae195a01ac33d004f009c22a845b0012180c002808b01fa0b4c0ad845908aa003403d88da804f002422d845908aa11040028a0914160594503817d009201441698091004e08540068238804f180c3628515114a05dc0a986348013002401a8629001200d4000804b004e020c0458a8f007a01361e1800d0789012e22a8694804f009c000865f017a00d4041808b0e5a235a004c04b001200d40418085135e115422c83c300f6138a025c0090106002403f80350be607040e4845502d221b404280d109c6001c025877d0d160602004c035000a013422a84590012013c487802701a2087a027c16b009a116422a803501a20652025c00700ba1df2004c04d08b20024025878f02d5012e026845508b203440608035000a059402f804b004e249c03588db01161adc05b8007072e052c4a6404b806a087a004c0090095013619689ae806b00d40e1804b8382079a01ac057039e00240e5807506ea07341b7820f0096009c0298055140a271c22a8449000a0e141c1804f078613f40068acd006a2b2c06c889f009a22d4128863910b606942db815d0ca619644e7407580ae073c0e681cb001200144e3837506de1154502820f00960a6c0138385078613f40cf405d871e0e5c03d800d0c61015e02b8027009603fc1044057870a015c03a805d128a0dc43db82a1128e0204042831f0569017603a805d078501d652b84830e6225bc106829d0532039a02bc38500ae0f0402ec2210419015e02b838508260e0c52b8005075e25141b18371151e0a84033893b04b2012c55282df113e04dc50c8085006a0f5c46b8251021e16cc2c98a8480af0e140e083c6809f11541b683c4805f049c002401d884e031200cc0190ea60ce433480190ea6115400e86a5066a013a00cc019003a1a9402b844b15161d340dc802f0e95015e00c805703721d2a02bc01d0d4a015c116875080af18641d383e70245006630c856f00ba1d4400c866902a6286c292852f098a136c03a80570e9e25b4283811b031e04140be864680eb0064334845d00ea1d2a02bc0190cd2186402e8751074e15bc01c4019812a1d2c385861900ba1d441d3801904421b5402b872e812b186402e8751074e15bc1f180a3123e1494194850509d61d3c51386e301f61c2a02ec00d0e96117404a8619001a1d2c1d0856f014614942828a5100ba1d3c1f48a270dc5017600e86a513d629443a682790e9d007602e874b003a084c00280958cd201d604c870a80bb01743a68619003a1d4c1d5810108ca14bc26d852309e614ac25f8213000a19a40a6896d0206063c077865f0e5e05ac0f78075052e1c2a02ec05d075a1d4430c801d0ea6040427a405d803a1d4c12d86690c320eac080821311c208840a682d3114a00340ad401d803a11440da8213000a1d4430c83a90e16007433480950e960ebc46d401d803a017410983c10e9628ac33480950e150176241801d0e960fac30c874d072e0964596872f0e160b7c211401d803a279c3a8401d803a09643a3401d8e9a084c085872f03de00743a7805d118d042e185841b0c3204041098967059619a40a988b102be0d94182866a820304043a982bf0e15040612c874705761c2a04ac095013302643a94095812a04043524095812a0efc2384101812a18640dd81d90746040408584ef0a120d1c19387310e99042e4ad82cb0e5d0406241896e813306ec00385df013221142bf846081330af4232852d0a020c4a04ac1bb0ea202543a9839907c6177c0c581c4812b1d4430c839d07c602543a785df0376062c3b1893f0a361a9451983fd0ed21d3204ac5df0ea218640a983e306820b9c323825903561d1a027c75104b21d1c2ef83e701862bcc0274079859a2732027c4d511fd00b60c282288057063409d4029809e00a429280a3089615ec226800708ca15ac2b082bd040a15da014c4c5005600a4016818902160462017c2c9028500ae027802b0146013c226844b0af6155400283210ad500ae2aa8099020215f429284f7099e14140158a1913d900ae017802b005a01e404a402f8aa22cac16e848b009e00ac017802d000e269c1b0818f02f205ec23a843d087e0d1416d856c820315f402780eb000a00a4016848b07ea274459e83bb006a0404003858b0fcd040600683310f9e0bd204cc525098a0f9c04c854e812b025441a4099805200b408e404f8202))) (q (q (ReplayFast.packedGroup 6 0xc600a804b00620022025c0150012000c29284f70a4e001c16f801900720cc41de830d047a012c59c839b00ad012e2f3806f0bb500e60338771167217a2018c331061a115a017c0b91529009e16f823d0032051c0db401d8096013c013801d027200bc0188038809b019c0d986ec8073019c0d985990bc21b5c50086e4806300bc0258027003a04e40278007002a019c03b82810b1a171c539402f803a013c017804b003a009c03385990b72023200ec027009e012c00a804d08b20cdc223876f047a09ec001852509ee019c00c85e10039009e004801507e6013c19b8459088e009c0368284804f0b7c00a804f066e1164223827b0006149427b804b00ce0064558814705ae08f41738166803b051c16b4015802a0024013803500e600c400e80030a4a13ac16f828709ba014c37e84a9003100760238026802b009c003801d07ea0d3c0ad801511490076013803905ba01ec37b8627003901ee16e80090006149403a86f30c4e137201cc027006200e4023c22d001100e622e848f090100de2db801c8063009c006803707f21bcc00481e3125600c430f8015000614942628b230cf6009c33b8131009619d201bc6f7003200dc171801c806f0a1c05a862680530b9400c402780ce00e403380950bd2009c03d8b38804f001c0338027006e02542f480090eda011c3b8801900520bcc376803b157a02e411f824d152a1774324402980ce00a4539409580ce1572023c2df00ce000c29284dd0b1a2cbc2cc403780ce00e430480368073163405a8598806f033403380070aba29ca013c0670c11008601380210c5a161c105852500050086004803906620fc40238007000601dc292852b0bee131424a80370c6227743e7858703ae008430340478b0e160c0338625004e011c3188611057a0c2c16f8095001201d449c40478c22019c3128027057a011c20d830b05be025412a8a25001102560038a72808f18ac013844b071a0f9c298403980ce1892013c0670c4a00e4001852509d6001c00480eb004e276c04a861305be011a04ac00d005d00e62fb80670c4a187400686310072012c31540398896000c2958495000e00e409a862c80db0bcc12281dc80cf0254036806700061494282800706820fac0dc8009157a03b450c89eb0696038c0eb80990eee022c1da8083047502661f78a2702b1025600185250a0a001c528401b8326006a036c09500da0fec1f580030a4a141400383410012084c4d380ed14322484528834510da036c071832b0266045407884b909a6100c13288c7129e234204ac06d000e000c292852b097e14141a08631134e03b45288a65012a21b406d80f10972134c1ff406d80ce001c001852503720fac2758505013229443c08a270df201b4394409980ce06e4001852b092a0c3c53a40678006149403381bb143d023609c801c80cf0d0400380030a4a141431c8abd14a2002c033859c8053139c3b880290a15013e014807f0cbe00241648001011900a60148ad900fe116c00380a1151e2cbc02788b901ea118c06c80990146026c06440a18142028c32f80cb15b2235c07a807f08b60264094800881470b2400440a189e202c44eb409b9602238204cc2ad0012080c52a4095825a04cc0814093918622f416a883c8117269c547407b8a4e000a03cc1b1027901663138058807300e4318406d83b60d24036407587760fd43e78a2503c60784198839f01d2154a035c769001101a6501813c80cf043454380e480c32acc004405f8eda0ff43b8405d835e137202dc3eb019d016614781a90d1d015e03489110e05014e06382bd0df900fe050812b012612cc01f404387da010a025c035001100764c28003803a001c051844d08ca17342d4844b0e7a000c21b802f02ae038401a82010e75010e1f386f8803b001c23282ad0146112c22e801d0053081456c401d8582182c0a181b9158e012a001c01d0006010c003802908c900760018043000e007423240038086001c23280a30896113400180cd0e7a013613c80088007010c0518007009a000c00c844b001a1d9c21b871f05c2166c1004003808612240038465055a1dbc19b840500fe014c02d800315220c9402c805680b7101419b876f09121de415382ab040e0c9402bc1610ca202ca029c28303961de2026c009009a010c0038465055a028c2258449018200344ec82eb04d9013e0ce8b40809b00240268043000e119415689d905d6003453c81e8809b010c00680a308961d9c3bb864b07ba028c2258007008600343b38465055a10e400c81d50bd6061c5484043800e119402185a8809706e43ab4043800e1194051844b08ba0b04305807f076a080c030849680530ab406a80aa803b03341f782ad001a1534002801b0a922af400f819b03d20074127401180520042020c029032100fe0148042807b066409e40358b5600d40fe83b1083900d61d8845903fa28f2013c3b111b500564cd872680130054013800901de00d41c18603000a00f436381170a5612fc081814d0cad00f600a8009004e0e0c01e86a101de00d430189a7075a02b408186c709821134506403d802a275c06f80af0a39005632f8005004e00d401e804d08b22a3c1ab80090106020410e836f007e03ac00686970956056c056889d002a1ecc44d88990076098402d84ae807f2af4142403d801200d4169868b007d) (ReplayFast.packedGroup 5 0x4c00a89f5003600da014c3fb00860014006841b006a03ac039805d07e20cc457080f3027e0504034402380860014006841b00462a94014803501d601cc1818acf111a2b8402c4029801a010c02380290059008e0218047001a053c01488a7114a0d9c011802d943227b401680308047010c023800d029e001420d803501d601d40398023007a0c42013c05112d1006e176853d0a76142427680fa801b00fc006801b05be010c002848b009e009c12381c1008a044c00189a7007201c40c681b101a60252013c01b00860b7c00280270e260124029802f04fa000c4d3803900960a22013c0210036010c0028047004e00bc2b18003134e00e4025c4ef03361424532806d0116034c127804a805f06b4021401b8086001403d81d0801b00fc00681d1007e006c021802f0009006e02180050c3e010c01f800d157a286407680e30132005400d800303d2018c02b804d020e076c4424063802a00fc006800304fa01dc01b401b80860014006801b009e286407680e30132018c443404380ce00fc00e80430316011c014800f00de01b41c889e080df00240148459006a035c0014067811229c4021806705be003c02384dd09aa01bc4c84095827601b2044c047003a00dc1bc8042801f0fb401b800f07d6000a007c00f07c20052007c089007e003c004408988360222046c4f90e7901d601a807481130f9c01f407b8776029a03cc353011101de17680f8805300a400e407580ba294a001c0030ee501be001817280db000c3be406780060552031c003032d01760018b3080b3000c435405780061912029c0030e69013600186dc8093000c30d4047800618ca021c0030cf900fe0018784806f000c37d403180061932013c0030e890086001872a803b000c2f6401580061e0a003c063007d000e013801d008e005401883f1066203ac07980370092000c29584950a4a131400380590041009e02180470062005400e83f10662009c07580f3006e012400185270a260e5429d404980ee123409f819906c100de00e8015008e00c41f8833101e603ac01b8077027e012402a8ad300f100de01380430c4e00da021c047004e010a018c03100ce000c2928095009a166426e404d808e009c09c403180ce009c0018527002a01dc01883d90b1a16e429d4031802a009c55e8a190061012e041825c808f012c0138053008e0132029c01507de002403b89d105ba08b401380030a4a019c2c6805c809f08b455e404b802a0fbc0138009001a2af405c803182b20cfc0054027806229c401880090006149427b801d002a019c03a8ad9004e28641d2403989160dfa018c0030a4e019c018855d0071)) (q (ReplayFast.packedGroup 4 0xb4445b82af0e3d002e001845502e2002c04280608017000c22a816d02e202ec006886d0022003c003800906a61cf406080790a72264c168847b0106007c00581108027000c003835308aa0d5c006807908f6004c0de80f302e205b405d801f029214e44fc809c8027000c0048357001e097c1a98411000a0b7c00384550002056c4d3817110da020c088805f00b600ac2d140118006002416383b715b1003e001800904be000c00a800706a6056c00986310012115400280ed05a22b6406f800f02e2020442e885502a2004200ac06b0005004e002861c8023198c33382af0bdd003e2fb80c30b0d002e00280a502fe0abc450867502a61dea000c00306720002003c3390005000600180090ed2000c0c7845502de0034002835302da0024505817d00fe26c403e82d101220b7c03c847b0002282406f8a0706ce015409284f1004e002c0e48aaf010e01940e98017003202fc049800f0026005400d8011114221744208007011e0102008c0110521006e464801110b100560f8809680271d0c39d80250449003e002873d011a222446f8719055e1d62006c00304be0022002c2590007011c006800f072201b40218005073a000c51280370076007401987ec801f011c010800d029e010c007802307f600a40018a1901da27b40718031030a) (ReplayFast.packedGroup 1 0x1a000c002800f000e00044d3800b0eae027c33640038006004c00880090002002c00a873d0a3a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14801 : (runProg 6 (evenMask 217) (s14801,get4 s14801 0) p14801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h40 h63 h64 h69 h76 h82 h84 h86 h90 h91 h94 h104 h109 h127
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u76 Z1423 76) 90) 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R (R (R (R Z6549 u28 28) u40 40) u92 92) u104 104)
  have u122 := (R (R (R (R Z6550 u28 28) u40 40) u92 92) u104 104)
  have u61 := (R (R (R (R Z6551 u28 28) u40 40) u92 92) u104 104)
  have u125 := (R (R (R (R Z6552 u28 28) u40 40) u92 92) u104 104)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have good : Claims4 f s14801 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7197 u40 40) u104 104),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1797,Z2848,(R Z5136 u84 84)⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z7636,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,(R u57 Z2095 57),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z5654⟩,⟨⟨Z989,(R (R Z7834 u40 40) u104 104),Z989,Z989⟩,(R Z2449 u109 109),Z3762,(R Z5757 u106 106)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z2665,(R (R Z4731 u63 63) u127 127),(R (R Z5870 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z7256 u28 28) u92 92),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1832,(R Z2900 u64 64),(R Z5180 u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R Z7693 u28 28) u92 92),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2230,Z3386,(R (R Z5679 u63 63) u127 127)⟩,⟨(R u22 (R Z1101 u18 18) 22),(R Z2504 u104 104),Z3854,(R Z5783 u106 106)⟩,⟨(R Z1603 u127 127),Z2681,(R Z4989 u78 78),Z6806⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z7358 u28 28) u92 92),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1898,(R u121 Z2955 121),(R (R Z5531 u63 63) u127 127)⟩,⟨⟨Z758,(R (R Z7744 u28 28) u92 92),Z758,Z758⟩,Z2259,Z3515,(R (R Z5704 u63 63) u127 127)⟩,⟨(R u71 Z1169 71),Z2560,Z3881,(R (R Z5813 u63 63) u127 127)⟩,⟨(R u1 Z1672 1),(R Z2715 u84 84),(R Z5010 u78 78),(R (R Z6845 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z7461,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1990 7),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5615 u106 106)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z7764 u28 28) u92 92),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u62 Z2354 62),Z3645,(R Z5726 u109 109)⟩,⟨(R (R Z1234 u84 84) u86 86),Z2640,(R (R (R Z4587 u63 63) u106 106) u127 127),(R (R Z5852 u63 63) u127 127)⟩,⟨Z1744,(R u62 (R u22 Z2781 22) 62),(R Z5036 u78 78),(R (R Z6961 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7227,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1813,Z2855,(R (R Z5148 u84 84) u106 106)⟩,⟨⟨(R u76 (R u74 Z585 74) 76),(R (R Z7649 u28 28) u92 92),(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,(R (R Z2159 u10 10) u58 58),(R u126 Z3304 126),(R (R Z5662 u63 63) u127 127)⟩,⟨⟨Z1049,(R (R Z7845 u40 40) u104 104),Z1049,Z1049⟩,(R (R Z2453 u109 109) u127 127),Z3780,(R (R Z5766 u106 106) u109 109)⟩,⟨(R u62 (R u22 Z1515 22) 62),Z2669,(R Z4967 u78 78),(R (R Z6721 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7283 u40 40) u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1846,Z2917,(R Z5185 u84 84)⟩,⟨⟨(R u7 Z720 7),Z7705,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2239,Z3427,Z5691⟩,⟨(R u7 Z1135 7),(R u57 Z2512 57),Z3861,(R (R (R Z5787 u63 63) u106 106) u127 127)⟩,⟨(R (R Z1629 u28 28) u64 64),Z2685,(R Z4993 u78 78),Z6814⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7411,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1919 u69 69) u109 109),Z3018,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R Z783 u12 12),(R (R Z7750 u28 28) u92 92),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u76 Z2277 76),Z3531,(R (R Z5709 u106 106) u109 109)⟩,⟨(R u71 Z1175 71),(R (R Z2585 u18 18) u58 58),(R Z4154 u84 84),(R Z5824 u109 109)⟩,⟨(R u65 Z1695 65),Z2719,(R (R Z5014 u78 78) u106 106),Z6859⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z7480 u40 40) u104 104),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1996 7),(R Z3118 u122 122),(R (R (R Z5631 u63 63) u109 109) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z7798 u40 40) u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u62 Z2362 62),Z3677,Z5740⟩,⟨(R u91 Z1387 91),Z2645,(R (R Z4618 u63 63) u127 127),Z5857⟩,⟨(R (R Z1763 u66 66) u106 106),(R u62 Z2789 62),(R (R (R Z5046 u63 63) u78 78) u127 127),(R (R Z6993 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z7238 u28 28) u92 92),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1817,(R Z2872 u127 127),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z7672,(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z646 u69 69) u73 73) u78 78)⟩,Z2194,Z3326,(R Z5668 u106 106)⟩,⟨(R (R Z1072 u69 69) u86 86),(R Z2477 u64 64),Z3806,(R Z5772 u106 106)⟩,⟨(R Z1574 u27 27),Z2673,(R (R (R Z4978 u63 63) u78 78) u127 127),Z6751⟩⟩,⟨⟨⟨Z247,(R (R Z7297 u28 28) u92 92),Z247,Z247⟩,(R Z1865 u104 104),(R Z2928 u104 104),(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z739 71),(R (R Z7723 u40 40) u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2244,Z3471,Z5695⟩,⟨(R u7 Z1145 7),(R u121 Z2538 121),Z3866,Z5796⟩,⟨Z1642,Z2695,(R (R (R Z5001 u63 63) u78 78) u127 127),Z6828⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7420,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1931,(R u121 Z3046 121),Z5589⟩,⟨⟨(R u76 Z801 76),(R (R (R (R Z7754 u28 28) u40 40) u92 92) u104 104),(R u76 Z801 76),(R u76 Z801 76)⟩,(R u76 Z2288 76),Z3611,(R Z5714 u106 106)⟩,⟨(R u22 Z1197 22),(R u82 Z2602 82),(R (R Z4419 u63 63) u127 127),(R (R (R Z5836 u63 63) u109 109) u127 127)⟩,⟨(R u65 Z1703 65),(R Z2766 u125 125),(R (R Z5019 u78 78) u106 106),Z6870⟩⟩,⟨⟨⟨(R Z386 u104 104),(R (R Z7595 u28 28) u92 92),(R Z386 u104 104),(R Z386 u104 104)⟩,(R u71 Z2019 71),(R (R Z3123 u92 92) u122 122),(R (R Z5642 u63 63) u127 127)⟩,⟨⟨(R Z943 u27 27),(R (R Z7810 u40 40) u104 104),(R Z943 u27 27),(R Z943 u27 27)⟩,(R u62 Z2368 62),Z3713,(R (R Z5746 u63 63) u127 127)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2649,Z4663,(R (R Z5861 u63 63) u127 127)⟩,⟨Z1782,(R u126 Z2803 126),(R Z5121 u84 84),Z7009⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7248 u28 28) u92 92),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1822,(R Z2877 u127 127),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127)⟩,⟨⟨Z676,(R (R Z7689 u28 28) u92 92),Z676,Z676⟩,Z2217,Z3351,Z5673⟩,⟨(R u22 (R Z1097 u18 18) 22),Z2487,Z3826,(R Z5779 u106 106)⟩,⟨(R u91 Z1584 91),Z2677,(R Z4985 u78 78),(R (R Z6769 u28 28) u92 92)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R (R Z7343 u28 28) u92 92),(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,(R Z1869 u104 104),(R u57 Z2940 57),(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z7739 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2250,Z3506,Z5700⟩,⟨(R u71 Z1161 71),(R u121 Z2547 121),Z3875,Z5803⟩,⟨(R (R Z1655 u92 92) u94 94),Z2703,(R Z5006 u78 78),(R (R Z6841 u28 28) u92 92)⟩⟩,⟨⟨⟨Z334,(R (R Z7446 u28 28) u92 92),Z334,Z334⟩,(R Z1973 u104 104),(R u121 (R u91 Z3059 91) 121),Z5604⟩,⟨⟨(R Z808 u78 78),(R (R (R (R Z7760 u28 28) u40 40) u92 92) u104 104),(R Z808 u78 78),(R Z808 u78 78)⟩,(R Z2318 u61 61),Z3617,Z5721⟩,⟨(R (R Z1229 u84 84) u86 86),Z2620,(R Z4554 u106 106),Z5843⟩,⟨Z1726,Z2772,(R Z5027 u78 78),Z6880⟩⟩,⟨⟨⟨(R Z515 u12 12),(R (R Z7613 u40 40) u104 104),(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z2024 u104 104),(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64),Z5650⟩,⟨⟨(R Z966 u84 84),(R (R Z7824 u40 40) u104 104),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2402,Z3738,(R (R Z5751 u63 63) u127 127)⟩,⟨(R Z1471 u61 61),Z2661,(R (R Z4706 u63 63) u127 127),Z5866⟩,⟨Z1791,(R u126 Z2815 126),(R Z5132 u84 84),(R (R Z7178 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7199,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1799,(R Z2851 u63 63),(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R (R Z7638 u40 40) u104 104),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,(R u121 Z2123 121),(R u126 Z3301 126),(R Z5655 u109 109)⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R (R Z7836 u40 40) u104 104),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,(R (R Z2450 u109 109) u127 127),Z3763,(R Z5758 u106 106)⟩,⟨(R u62 Z1504 62),Z2666,(R (R Z4907 u78 78) u84 84),(R (R Z5871 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z7260 u40 40) u104 104),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1833,(R (R Z2904 u40 40) u64 64),(R Z5181 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z7694 u28 28) u92 92),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2232,Z3388,(R Z5685 u109 109)⟩,⟨(R u22 (R Z1102 u18 18) 22),(R Z2505 u104 104),Z3858,(R Z5784 u106 106)⟩,⟨Z1606,Z2682,(R (R (R Z4990 u63 63) u78 78) u127 127),(R (R Z6808 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z7359 u28 28) u92 92),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1900,(R u121 Z2956 121),(R Z5549 u106 106)⟩,⟨⟨Z774,(R (R Z7745 u28 28) u92 92),Z774,Z774⟩,Z2273,Z3519,Z5705⟩,⟨(R u71 Z1171 71),(R Z2581 u58 58),(R Z4086 u78 78),(R (R Z5815 u63 63) u127 127)⟩,⟨(R u65 Z1689 65),(R Z2716 u84 84),(R (R (R Z5011 u63 63) u78 78) u127 127),(R (R Z6846 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7463 u40 40) u104 104),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1992 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5616 u63 63) u106 106) u127 127)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z7765 u28 28) u92 92),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u62 Z2356 62),Z3647,(R (R (R Z5731 u63 63) u109 109) u127 127)⟩,⟨(R u91 Z1384 91),Z2642,Z4594,Z5854⟩,⟨Z1750,(R u62 Z2783 62),(R Z5038 u78 78),Z6963⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R Z7233 u40 40) u104 104),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1814,Z2857,(R (R Z5150 u84 84) u106 106)⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R (R Z7650 u28 28) u92 92),(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,(R (R Z2161 u10 10) u58 58),(R u126 Z3305 126),(R Z5663 u106 106)⟩,⟨⟨Z1064,(R (R Z7847 u40 40) u104 104),Z1064,Z1064⟩,Z2454,Z3782,(R (R (R (R Z5767 u63 63) u106 106) u109 109) u127 127)⟩,⟨(R u62 Z1516 62),Z2670,(R Z4970 u78 78),(R (R Z6726 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7284 u40 40) u104 104),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1854,(R Z2925 u104 104),(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z7707 u40 40) u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2240,Z3430,(R (R Z5692 u63 63) u127 127)⟩,⟨(R u7 Z1137 7),(R u57 Z2515 57),Z3862,(R (R (R Z5788 u63 63) u106 106) u127 127)⟩,⟨(R (R Z1632 u28 28) u64 64),Z2686,(R (R Z4994 u78 78) u109 109),Z6817⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z7413 u28 28) u92 92),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1921 u69 69) u109 109),(R u57 Z3020 57),(R (R Z5580 u63 63) u127 127)⟩,⟨⟨(R u76 Z790 76),(R (R Z7751 u28 28) u92 92),(R u76 Z790 76),(R u76 Z790 76)⟩,(R u76 Z2278 76),Z3533,(R Z5710 u106 106)⟩,⟨Z1182,(R (R Z2586 u18 18) u58 58),(R Z4167 u84 84),(R (R (R Z5827 u63 63) u109 109) u127 127)⟩,⟨(R u65 Z1698 65),Z2735,(R (R Z5016 u78 78) u106 106),(R (R Z6864 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z7578 u28 28) u92 92),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1997 7),(R (R Z3119 u92 92) u122 122),Z5636⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z7799,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R u62 Z2364 62),Z3708,Z5741⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2646,(R (R Z4619 u63 63) u127 127),Z5858⟩,⟨(R (R Z1764 u66 66) u106 106),(R u62 (R u22 Z2790 22) 62),(R (R (R Z5050 u63 63) u78 78) u127 127),(R (R Z6994 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7243 u40 40) u104 104),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1818,(R Z2873 u127 127),(R Z5158 u84 84)⟩,⟨⟨(R (R (R (R Z647 u69 69) u73 73) u78 78) u109 109),(R (R Z7673 u40 40) u104 104),(R (R (R (R Z647 u69 69) u73 73) u78 78) u109 109),(R (R (R (R Z647 u69 69) u73 73) u78 78) u109 109)⟩,Z2198,Z3333,(R Z5669 u106 106)⟩,⟨(R (R Z1074 u69 69) u86 86),(R (R Z2480 u40 40) u64 64),Z3823,(R (R (R Z5773 u63 63) u106 106) u127 127)⟩,⟨(R u91 Z1580 91),Z2674,(R Z4980 u78 78),Z6764⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R Z7327 u40 40) u104 104),(R u22 Z267 22),(R u22 Z267 22)⟩,(R Z1866 u104 104),(R Z2929 u104 104),(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z740 71),Z7729,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2245,Z3472,Z5696⟩,⟨(R u7 Z1148 7),(R u121 Z2541 121),Z3868,Z5798⟩,⟨Z1652,Z2697,(R (R Z5002 u78 78) u106 106),(R (R Z6829 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7422,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1949,(R u121 Z3047 121),Z5591⟩,⟨⟨(R u76 Z802 76),(R (R Z7756 u28 28) u92 92),(R u76 Z802 76),(R u76 Z802 76)⟩,(R Z2289 u106 106),Z3613,(R Z5715 u106 106)⟩,⟨Z1200,(R u82 Z2605 82),(R (R Z4466 u63 63) u127 127),(R (R (R Z5837 u63 63) u109 109) u127 127)⟩,⟨(R u65 Z1704 65),(R Z2767 u125 125),(R (R (R (R Z5020 u63 63) u78 78) u106 106) u127 127),(R (R Z6874 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z7596 u28 28) u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z2021 71),(R u62 Z3191 62),Z5644⟩,⟨⟨(R u91 Z954 91),Z7813,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u126 Z2388 126),Z3716,Z5747⟩,⟨(R u91 (R Z1393 u89 89) 91),Z2652,Z4666,(R (R Z5862 u63 63) u127 127)⟩,⟨Z1787,(R u126 Z2806 126),(R Z5124 u84 84),(R (R Z7017 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7250 u28 28) u92 92),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1826,Z2878,(R Z5176 u84 84)⟩,⟨⟨Z705,(R (R Z7690 u28 28) u92 92),Z705,Z705⟩,Z2220,Z3353,Z5676⟩,⟨(R u22 (R Z1098 u18 18) 22),Z2493,Z3827,(R Z5780 u106 106)⟩,⟨(R u91 Z1585 91),Z2678,(R Z4986 u78 78),Z6780⟩⟩,⟨⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R (R Z7348 u40 40) u104 104),(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86)⟩,(R Z1870 u104 104),(R u57 Z2945 57),Z5521⟩,⟨⟨(R u71 Z748 71),(R (R Z7741 u28 28) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2253,Z3509,(R (R Z5701 u63 63) u127 127)⟩,⟨(R u71 Z1163 71),(R u121 Z2548 121),Z3876,(R (R Z5806 u63 63) u127 127)⟩,⟨(R (R Z1658 u92 92) u94 94),Z2704,(R Z5007 u78 78),(R (R Z6842 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R (R Z7448 u28 28) u40 40) u92 92) u104 104),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1974 u104 104),(R u121 (R u91 Z3060 91) 121),Z5606⟩,⟨⟨Z811,(R (R (R (R Z7761 u28 28) u40 40) u92 92) u104 104),Z811,Z811⟩,(R Z2320 u61 61),Z3619,Z5722⟩,⟨(R (R Z1230 u84 84) u86 86),Z2623,(R Z4562 u106 106),(R (R Z5846 u63 63) u127 127)⟩,⟨Z1729,(R u62 Z2774 62),(R (R (R Z5028 u63 63) u78 78) u127 127),Z6920⟩⟩,⟨⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z7623 u40 40) u104 104),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,Z2083,(R u126 Z3201 126),(R (R Z5651 u63 63) u127 127)⟩,⟨⟨Z976,(R (R Z7825 u40 40) u104 104),Z976,Z976⟩,Z2432,Z3756,(R (R Z5752 u63 63) u127 127)⟩,⟨(R Z1473 u61 61),Z2662,(R (R Z4707 u63 63) u127 127),(R (R Z5867 u63 63) u127 127)⟩,⟨Z1793,Z2825,(R Z5133 u84 84),Z7186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z7200,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1805,Z2852,(R Z5145 u84 84)⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R (R Z7644 u28 28) u92 92),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,(R (R (R Z2131 u73 73) u106 106) u109 109),(R u126 Z3302 126),Z5659⟩,⟨⟨Z1023,(R (R Z7843 u40 40) u104 104),Z1023,Z1023⟩,(R (R Z2451 u109 109) u127 127),Z3776,(R Z5759 u106 106)⟩,⟨(R u62 (R u22 Z1509 22) 62),Z2667,(R (R Z4919 u78 78) u84 84),(R (R Z5872 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z7263,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1834,Z2908,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z7695 u28 28) u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2237,Z3422,(R (R (R Z5686 u63 63) u109 109) u127 127)⟩,⟨Z1129,(R Z2506 u104 104),Z3859,(R (R (R Z5785 u63 63) u106 106) u127 127)⟩,⟨Z1614,Z2683,(R Z4991 u78 78),Z6812⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z7360 u28 28) u92 92),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1903,(R u121 Z2961 121),Z5557⟩,⟨⟨(R Z779 u12 12),(R (R Z7747 u28 28) u92 92),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u76 Z2275 76),Z3528,(R (R Z5706 u63 63) u127 127)⟩,⟨(R u71 Z1172 71),(R (R Z2582 u18 18) u58 58),(R Z4111 u78 78),(R (R Z5816 u63 63) u127 127)⟩,⟨(R u65 Z1692 65),(R Z2717 u84 84),(R (R Z5012 u78 78) u106 106),(R (R Z6847 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z7469 u40 40) u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1993 7),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5622⟩,⟨⟨(R u65 Z849 65),(R (R Z7767 u28 28) u92 92),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 Z2358 62),Z3649,Z5732⟩,⟨(R u91 Z1385 91),Z2643,Z4595,Z5855⟩,⟨(R (R Z1760 u66 66) u106 106),(R u62 Z2786 62),(R Z5040 u78 78),Z6976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7236,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1815,Z2858,(R (R Z5154 u84 84) u106 106)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z7651 u28 28) u92 92),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R (R Z2162 u10 10) u58 58),(R u126 Z3306 126),(R (R Z5664 u106 106) u109 109)⟩,⟨⟨Z1067,Z7851,Z1067,Z1067⟩,Z2461,Z3783,(R Z5768 u106 106)⟩,⟨(R u62 (R u22 Z1520 22) 62),Z2671,(R Z4973 u78 78),Z6748⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7286 u40 40) u104 104),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1860,Z2926,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z733 71),(R (R Z7713 u40 40) u104 104),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2242,Z3456,Z5693⟩,⟨(R u7 Z1139 7),(R u57 Z2518 57),Z3863,(R Z5794 u109 109)⟩,⟨Z1640,Z2693,(R Z4998 u78 78),(R (R Z6824 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z7416,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1922 u69 69) u109 109),(R u57 Z3021 57),(R (R Z5586 u63 63) u127 127)⟩,⟨⟨(R u76 Z791 76),(R (R Z7752 u28 28) u92 92),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u76 Z2286 76),Z3534,(R Z5712 u106 106)⟩,⟨(R u22 Z1193 22),(R u82 Z2590 82),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z5831 u63 63) u109 109) u127 127)⟩,⟨(R u65 Z1700 65),(R Z2740 u61 61),(R (R Z5017 u78 78) u106 106),Z6865⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R (R (R Z7592 u28 28) u40 40) u92 92) u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z2016 71),(R (R Z3120 u92 92) u122 122),(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R (R (R u82 (R Z913 u66 66) 82) u84 84) u86 86),Z7801,(R (R (R u82 (R Z913 u66 66) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u66 66) 82) u84 84) u86 86)⟩,(R u62 Z2365 62),Z3710,(R (R Z5742 u63 63) u127 127)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2647,(R Z4627 u109 109),(R (R Z5859 u63 63) u127 127)⟩,⟨Z1765,(R u62 (R u22 Z2792 22) 62),(R (R (R Z5056 u63 63) u78 78) u127 127),(R (R (R (R Z6996 u28 28) u40 40) u92 92) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7246,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1820,(R Z2875 u127 127),(R Z5163 u84 84)⟩,⟨⟨(R (R (R (R Z650 u69 69) u73 73) u78 78) u109 109),(R (R Z7678 u40 40) u104 104),(R (R (R (R Z650 u69 69) u73 73) u78 78) u109 109),(R (R (R (R Z650 u69 69) u73 73) u78 78) u109 109)⟩,Z2207,Z3335,(R Z5670 u106 106)⟩,⟨(R Z1075 u69 69),Z2481,Z3824,(R Z5775 u106 106)⟩,⟨Z1581,Z2675,(R (R Z4981 u78 78) u106 106),Z6766⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86),(R (R Z7333 u28 28) u92 92),(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86),(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86)⟩,(R Z1867 u104 104),(R Z2930 u104 104),Z5509⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z7736 u28 28) u40 40) u92 92) u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2247,Z3500,(R (R Z5697 u63 63) u127 127)⟩,⟨(R u7 Z1149 7),(R u121 Z2542 121),Z3873,Z5800⟩,⟨(R (R Z1653 u92 92) u94 94),Z2698,(R (R Z5004 u78 78) u109 109),(R (R Z6834 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z7434 u28 28) u92 92),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1971 u104 104),(R u121 (R u91 Z3048 91) 121),Z5596⟩,⟨⟨(R u76 Z803 76),(R (R Z7757 u28 28) u92 92),(R u76 Z803 76),(R u76 Z803 76)⟩,Z2310,Z3615,(R (R (R Z5716 u63 63) u106 106) u127 127)⟩,⟨Z1217,(R Z2607 u122 122),(R (R Z4467 u63 63) u127 127),Z5839⟩,⟨Z1706,(R Z2770 u125 125),(R Z5022 u78 78),(R (R Z6876 u40 40) u104 104)⟩⟩,⟨⟨⟨Z493,Z7605,Z493,Z493⟩,(R u71 Z2022 71),(R u62 Z3192 62),(R (R Z5646 u63 63) u127 127)⟩,⟨⟨(R u91 Z958 91),(R (R Z7818 u40 40) u104 104),(R u91 Z958 91),(R u91 Z958 91)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3733,Z5748⟩,⟨Z1447,Z2658,(R (R Z4670 u63 63) u127 127),Z5864⟩,⟨Z1788,(R u126 Z2809 126),(R Z5125 u84 84),(R (R Z7028 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z7252 u28 28) u40 40) u92 92) u104 104),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1827,Z2885,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z7691 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2224,Z3382,Z5677⟩,⟨(R u22 (R Z1099 u18 18) 22),(R Z2501 u104 104),Z3829,(R Z5781 u106 106)⟩,⟨(R u91 Z1590 91),Z2679,(R Z4987 u78 78),(R (R Z6783 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z7354 u28 28) u92 92),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1871,(R u57 Z2946 57),Z5528⟩,⟨⟨(R u71 Z749 71),(R (R Z7742 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2254,Z3510,Z5702⟩,⟨(R u71 Z1165 71),(R u121 Z2550 121),Z3877,(R (R Z5810 u63 63) u127 127)⟩,⟨Z1659,Z2706,(R Z5008 u78 78),(R (R (R (R Z6843 u28 28) u40 40) u92 92) u104 104)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z7449 u28 28) u92 92),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1976 u104 104),Z3071,(R Z5608 u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z7762 u28 28) u40 40) u92 92) u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2348,Z3620,Z5723⟩,⟨(R (R Z1231 u84 84) u86 86),Z2632,(R Z4582 u106 106),Z5847⟩,⟨Z1739,(R u62 Z2777 62),(R (R Z5030 u78 78) u109 109),Z6933⟩⟩,⟨⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z7633 u28 28) u92 92),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,(R u57 Z2086 57),(R u126 Z3202 126),(R (R Z5652 u63 63) u127 127)⟩,⟨⟨Z977,(R (R Z7826 u40 40) u104 104),Z977,Z977⟩,Z2434,Z3759,(R Z5754 u106 106)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z2663,(R (R Z4727 u63 63) u127 127),(R (R Z5868 u63 63) u127 127)⟩,⟨Z1794,Z2826,(R Z5134 u84 84),Z7189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7222 u40 40) u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1808,Z2854,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 (R u74 Z583 74) 76),(R (R (R (R Z7647 u28 28) u40 40) u92 92) u104 104),(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,(R Z2157 u58 58),(R u126 Z3303 126),Z5661⟩,⟨⟨(R u22 Z1032 22),(R (R Z7844 u40 40) u104 104),(R u22 Z1032 22),(R u22 Z1032 22)⟩,(R Z2452 u127 127),Z3778,(R (R (R Z5760 u63 63) u106 106) u127 127)⟩,⟨(R u62 Z1510 62),Z2668,(R (R (R (R Z4920 u63 63) u78 78) u84 84) u127 127),Z6718⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z7267 u40 40) u104 104),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1838,Z2911,(R Z5184 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z7696 u28 28) u92 92),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2238,Z3425,Z5689⟩,⟨(R u7 Z1132 7),(R u57 Z2509 57),Z3860,(R Z5786 u106 106)⟩,⟨(R (R Z1628 u28 28) u64 64),Z2684,(R (R Z4992 u78 78) u106 106),(R (R Z6813 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7391 u40 40) u104 104),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1909,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R Z5565 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z7749 u28 28) u40 40) u92 92) u104 104),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2276,Z3530,(R (R Z5707 u63 63) u127 127)⟩,⟨(R u71 Z1174 71),(R (R Z2584 u18 18) u58 58),(R (R (R Z4119 u63 63) u78 78) u127 127),(R (R (R Z5822 u63 63) u109 109) u127 127)⟩,⟨(R u65 Z1694 65),(R Z2718 u84 84),(R (R (R Z5013 u78 78) u106 106) u109 109),(R (R Z6858 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z7479 u40 40) u104 104),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1995 7),Z3105,(R (R Z5624 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z7768 u28 28) u92 92),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u62 Z2360 62),Z3651,Z5736⟩,⟨(R u91 Z1386 91),Z2644,Z4614,(R (R Z5856 u63 63) u127 127)⟩,⟨(R (R Z1762 u66 66) u106 106),(R u62 (R u22 Z2787 22) 62),(R (R (R Z5041 u63 63) u78 78) u127 127),Z6980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7237,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1816,Z2863,(R (R Z5155 u84 84) u106 106)⟩,⟨⟨Z609,(R (R Z7668 u40 40) u104 104),Z609,Z609⟩,Z2189,(R Z3315 u127 127),(R Z5665 u106 106)⟩,⟨(R (R Z1070 u69 69) u86 86),(R (R Z2475 u40 40) u64 64),Z3784,(R Z5770 u106 106)⟩,⟨Z1553,Z2672,(R Z4975 u78 78),Z6749⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7294,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1864,(R Z2927 u104 104),(R Z5190 u84 84)⟩,⟨⟨(R u71 Z736 71),Z7717,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2243,Z3469,Z5694⟩,⟨(R u7 Z1141 7),(R u121 Z2535 121),Z3864,(R (R (R Z5795 u63 63) u109 109) u127 127)⟩,⟨Z1641,Z2694,(R Z5000 u78 78),Z6825⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z7418 u40 40) u104 104),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1923 u69 69) u109 109),(R u57 Z3032 57),(R Z5588 u106 106)⟩,⟨⟨Z794,(R (R Z7753 u28 28) u92 92),Z794,Z794⟩,(R u76 Z2287 76),Z3591,(R Z5713 u106 106)⟩,⟨(R u22 Z1195 22),(R u82 Z2599 82),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z5834 u63 63) u109 109) u127 127)⟩,⟨(R u65 Z1701 65),Z2758,(R (R Z5018 u78 78) u106 106),(R (R Z6869 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z7593 u28 28) u92 92),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z2018 71),(R (R Z3121 u92 92) u122 122),Z5640⟩,⟨⟨Z917,(R (R Z7808 u40 40) u104 104),Z917,Z917⟩,(R u62 Z2367 62),Z3712,Z5745⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2648,(R (R (R Z4646 u63 63) u109 109) u127 127),Z5860⟩,⟨Z1773,(R u126 Z2800 126),(R Z5120 u84 84),(R (R Z7000 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1821,(R Z2876 u127 127),(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨Z654,Z7684,Z654,Z654⟩,Z2213,Z3337,(R (R (R Z5671 u63 63) u106 106) u127 127)⟩,⟨(R u22 Z1079 22),Z2484,Z3825,(R (R (R Z5778 u63 63) u106 106) u127 127)⟩,⟨Z1582,Z2676,(R Z4982 u78 78),Z6767⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R (R Z7338 u40 40) u104 104),(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1868,(R u57 Z2939 57),Z5512⟩,⟨⟨(R u71 Z745 71),(R (R Z7737 u28 28) u92 92),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2248,Z3505,Z5699⟩,⟨(R u71 Z1158 71),(R u121 Z2544 121),Z3874,(R (R Z5801 u63 63) u127 127)⟩,⟨(R (R Z1654 u92 92) u94 94),Z2700,(R Z5005 u78 78),(R (R Z6840 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z7439 u40 40) u104 104),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1972 u104 104),(R u121 Z3058 121),(R (R Z5597 u63 63) u127 127)⟩,⟨⟨Z804,(R (R (R (R Z7759 u28 28) u40 40) u92 92) u104 104),Z804,Z804⟩,(R Z2316 u61 61),Z3616,Z5719⟩,⟨Z1228,Z2613,(R (R Z4510 u63 63) u127 127),(R (R Z5842 u63 63) u127 127)⟩,⟨Z1712,(R Z2771 u125 125),(R Z5026 u78 78),Z6879⟩⟩,⟨⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z7607 u40 40) u104 104),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,(R u71 Z2023 71),(R u62 Z3193 62),(R (R Z5649 u63 63) u127 127)⟩,⟨⟨(R u91 Z961 91),(R (R Z7823 u40 40) u104 104),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2401,Z3735,(R (R Z5749 u63 63) u127 127)⟩,⟨Z1461,Z2660,(R (R Z4671 u63 63) u127 127),(R (R Z5865 u63 63) u127 127)⟩,⟨Z1790,(R u126 Z2812 126),(R (R (R Z5126 u63 63) u84 84) u127 127),Z7175⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z7254 u28 28) u92 92),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1828,(R (R Z2899 u40 40) u64 64),(R Z5178 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z7692 u28 28) u40 40) u92 92) u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2226,Z3385,Z5678⟩,⟨(R u22 Z1100 22),(R Z2502 u104 104),Z3830,(R (R (R Z5782 u63 63) u106 106) u127 127)⟩,⟨(R u91 Z1591 91),Z2680,(R Z4988 u78 78),(R (R Z6788 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R (R (R Z7357 u28 28) u40 40) u92 92) u104 104),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1879,(R u57 Z2947 57),Z5530⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z7743 u28 28) u40 40) u92 92) u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2256,Z3512,Z5703⟩,⟨(R u71 Z1167 71),(R u121 Z2551 121),Z3878,Z5811⟩,⟨(R u1 Z1663 1),Z2709,(R Z5009 u78 78),(R (R Z6844 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z7450 u28 28) u92 92),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1977,(R (R Z3092 u58 58) u64 64),(R Z5610 u106 106)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z7763 u28 28) u92 92),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u62 Z2351 62),Z3642,(R (R Z5724 u63 63) u127 127)⟩,⟨(R Z1233 u84 84),Z2634,(R (R (R Z4586 u63 63) u106 106) u127 127),(R (R Z5851 u63 63) u127 127)⟩,⟨Z1741,(R u62 Z2780 62),(R (R (R (R Z5035 u63 63) u78 78) u109 109) u127 127),(R (R Z6936 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u91 (R u76 Z529 76) 91),Z7634,(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,(R u57 Z2089 57),(R u126 Z3207 126),(R Z5653 u106 106)⟩,⟨⟨Z980,Z7828,Z980,Z980⟩,(R (R Z2448 u109 109) u127 127),Z3760,(R Z5755 u106 106)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z2664,(R (R Z4730 u63 63) u127 127),Z5869⟩,⟨Z1796,(R Z2847 u63 63),(R Z5135 u84 84),(R (R Z7192 u28 28) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14801 ok14801)
