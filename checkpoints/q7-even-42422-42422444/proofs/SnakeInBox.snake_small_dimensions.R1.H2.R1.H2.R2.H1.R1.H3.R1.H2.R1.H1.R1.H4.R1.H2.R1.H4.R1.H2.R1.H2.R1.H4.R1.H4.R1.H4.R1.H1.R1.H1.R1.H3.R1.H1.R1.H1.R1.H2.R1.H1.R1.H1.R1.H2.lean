import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s15400 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 101165807435788) (lf 286725) (lf 286725)) (lf 55531042054213) (lf 1121531563521802424) (lf 9150593965840568942644)) (node (node (lf 50031738724379) (lf 87965896540186) (lf 50031738724379) (lf 50031738724379)) (lf 6375989323) (lf 3342697) (lf 9150503904843137646664)) (node (node (lf 58827831894059) (lf 882809985133166634) (lf 58827831894059) (lf 58827831894059)) (lf 15101305045) (lf 116560715481146) (lf 131955623329876)) (node (node (lf 12416639157) (lf 1071965570347958342) (lf 12416639157) (lf 12416639157)) (lf 60480320979018) (lf 1884262) (lf 8191075019440519381000))) (node (node (node (lf 1188989884648439812) (lf 12348637196) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 15436677319) (lf 3227907) (lf 8265096208204882935862)) (node (node (lf 2214846491) (lf 891817184522125338) (lf 2214846491) (lf 2214846491)) (lf 48933972369477) (lf 119857237147676) (lf 9150611991234194735176)) (node (node (lf 103365905588388) (lf 104465953275966) (lf 103365905588388) (lf 103365905588388)) (lf 123710025179297) (lf 131954281152576) (lf 9150666047623862812768)) (node (lf 1531963) (lf 62129856913489) (lf 131951865233436) (lf 1071931485487185928))) (node (node (node (lf 1812111379) (lf 101165002080276) (lf 1812111379) (lf 1812111379)) (lf 44535120437257) (lf 3162395) (lf 136351656640566)) (node (node (lf 123158188531868) (lf 7231979450987862016036) (lf 123158188531868) (lf 123158188531868)) (lf 5973385289) (lf 131952938975276) (lf 8412724216084984234060)) (node (node (lf 1466419) (lf 7305793463174249873470) (lf 1466419) (lf 1466419)) (lf 57181383442468) (lf 128656551526476) (lf 136354877866086)) (node (lf 12685058221) (lf 679987) (lf 119858310889516) (lf 8781505937789120135176))) (node (node (node (lf 10134659209) (lf 101165136298006) (lf 10134659209) (lf 10134659209)) (lf 12175328513094859710530) (lf 3178801) (lf 136351925076026)) (node (node (lf 15503646887) (lf 8191210143922015158310) (lf 15503646887) (lf 15503646887)) (lf 16711950553) (lf 1474612) (lf 119860995244116)) (node (node (lf 9002857885867424759972) (lf 999903577860980798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1071983720075411622) (lf 131956025983066) (lf 675614713715015688)) (node (lf 35738289045536) (lf 8121147447) (lf 8043681235024925491252) (lf 792714901499052044)))) (node (node (node (node (lf 9518817198302440767492) (lf 90164919828492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125908377215173) (lf 2056379) (lf 128654940913716)) (node (node (lf 1286173) (lf 90164919828506) (lf 1286173) (lf 1286173)) (lf 62127843418185) (lf 3219847) (lf 8634031099575349706824)) (node (node (lf 10994736881380318609451) (lf 999903577189629994) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14832803997) (lf 126456320278586) (lf 9150639022727563657306)) (node (node (lf 1515703) (lf 8781650087062056714310) (lf 1515703) (lf 1515703)) (lf 137454927306978) (lf 136355548954736) (lf 7231871349203642138632))) (node (node (node (lf 42334217805837) (lf 130854232637452) (lf 42334217805837) (lf 42334217805837)) (lf 44535120453701) (lf 3227913) (lf 116560447045686)) (node (node (lf 6375596059) (lf 1071965570347876378) (lf 6375596059) (lf 6375596059)) (lf 48384216547348) (lf 131951865233436) (lf 126457259802696)) (node (node (lf 3154468903) (lf 972886383511928902) (lf 3154468903) (lf 3154468903)) (lf 1153045214430691488) (lf 116561655005256) (lf 8855473108646722584676)) (node (lf 32438948806682) (lf 62129789796400) (lf 7527172396562072010796) (lf 101164197167112))) (node (node (node (lf 46732801122323) (lf 1071938082556821524) (lf 46732801122323) (lf 46732801122323)) (lf 57730333810761) (lf 3178785) (lf 109963645616186)) (node (node (lf 55528894275619) (lf 891803990382428198) (lf 55528894275619) (lf 55528894275619)) (lf 8120901705) (lf 102266661453876) (lf 9150611993433217990732)) (node (node (lf 3557187603) (lf 8781532989073698357310) (lf 3557187603) (lf 3557187603)) (lf 134155788370084) (lf 119860995244116) (lf 136355548954736)) (node (lf 35738356244535) (lf 2023635) (lf 9150611975841031946284) (lf 882780300735184904))) (node (node (node (lf 10805747849) (lf 82468338483222) (lf 10805747849) (lf 10805747849)) (lf 44535388921869) (lf 3211591) (lf 119859653066816)) (node (node (lf 11208532105) (lf 91266445033510) (lf 11208532105) (lf 11208532105)) (lf 52232909840411) (lf 116560447045686) (lf 9150593983432754987092)) (node (node (lf 1499191) (lf 7969885260326791331908) (lf 1499191) (lf 1499191)) (lf 66527500755045) (lf 126458870415456) (lf 675614716265152520)) (node (lf 106115557105825) (lf 16712130791) (lf 109963242962996) (lf 81369229328396)))) (node (node (node (node (lf 4630683653) (lf 12348375052) (lf 4630683653) (lf 4630683653)) (lf 125358017413317) (lf 1153058959936684220) (lf 8265042165009354391606)) (node (node (lf 18143888187405) (lf 1071947978161569818) (lf 18143888187405) (lf 18143888187405)) (lf 1728595) (lf 94568469331996) (lf 119860189937736)) (node (node (lf 24741897609229) (lf 108856617779242) (lf 24741897609229) (lf 24741897609229)) (lf 15034212570) (lf 1523770) (lf 8634103170363527299168)) (node (node (lf 12953526453) (lf 999917871512141912) (lf 12953526453) (lf 12953526453)) (lf 62129856929895) (lf 8486403079600620503068) (lf 8191102041038283653128))) (node (node (node (lf 9961593105864873607174) (lf 1071961172301299724) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 48933703852103) (lf 3162383) (lf 123157516910646)) (node (node (lf 1318945) (lf 882793494874718240) (lf 1318945) (lf 1318945)) (lf 9003002018649834406036) (lf 100067101294636) (lf 9150666034429723279432)) (node (node (lf 1450033) (lf 12348883018) (lf 1450033) (lf 1450033)) (lf 7181492323) (lf 126457259802696) (lf 9150639028225121796196)) (node (lf 137451705688242) (lf 140753663541424) (lf 109962706092076) (lf 1071957875511640072))) (node (node (node (lf 10182836931262867980292) (lf 720657309206052884) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 110514207752328) (lf 3211559) (lf 116560715481146)) (node (node (lf 12148121765) (lf 8781442903887011250214) (lf 12148121765) (lf 12148121765)) (lf 66526963769417) (lf 116560312827956) (lf 9150621000632472748108)) (node (node (lf 12550856883) (lf 891817186803892286) (lf 12550856883) (lf 12550856883)) (lf 61029942616135) (lf 128657088397396) (lf 74769609359368)) (node (lf 105565935583414) (lf 1728691) (lf 9150638997438796218412) (lf 891787499989942280))) (node (node (node (lf 14563942537) (lf 101165136936982) (lf 14563942537) (lf 14563942537)) (lf 42336164282380) (lf 3162443) (lf 9150639008433912496192)) (node (node (lf 12416491657) (lf 101166881308714) (lf 12416491657) (lf 12416491657)) (lf 1126021967399051474) (lf 126456051843126) (lf 9150611997831264501844)) (node (node (lf 105015642841255) (lf 107759119499332) (lf 105015642841255) (lf 105015642841255)) (lf 66527500755017) (lf 1835104) (lf 747672307484540936)) (node (lf 9445602264933327044768) (lf 66528373178456) (lf 8265096207105371308084) (lf 91262015455244)))) (node (node (node (node (lf 581639) (lf 130849266024460) (lf 581639) (lf 581639)) (lf 6912811079) (lf 17248952545) (lf 8412634131997808754742)) (node (node (lf 120957017759892) (lf 101166881308698) (lf 120957017759892) (lf 120957017759892)) (lf 745555) (lf 105563585773596) (lf 123158724870216)) (node (node (lf 26391299260428) (lf 130849266335786) (lf 26391299260428) (lf 26391299260428)) (lf 53332689952801) (lf 119859653066816) (lf 8855473106447699329120)) (node (lf 1581241) (lf 16108085482) (lf 8634112140179386712092) (lf 882780298319052808))) (node (node (node (lf 5435957261) (lf 118753161986060) (lf 5435957261) (lf 5435957261)) (lf 48933166964745) (lf 3326223) (lf 9150639002936354357302)) (node (node (lf 12953329821) (lf 855774093314965540) (lf 12953329821) (lf 12953329821)) (lf 5973270551) (lf 119858310889516) (lf 8855392030659290234956)) (node (node (lf 16174686381) (lf 118759604682840) (lf 16174686381) (lf 16174686381)) (lf 1876069) (lf 1638472) (lf 136354743648356)) (node (lf 12685107357) (lf 974931) (lf 8412670155297269645356) (lf 855758701360300040))) (node (node (node (lf 117110136348821) (lf 792714903244111892) (lf 117110136348821) (lf 117110136348821)) (lf 58829979623499) (lf 3162411) (lf 125356808634426)) (node (node (lf 125356406571173) (lf 999900283486847014) (lf 125356406571173) (lf 125356406571173)) (lf 14564368585) (lf 126455917625396) (lf 131955086458956)) (node (node (lf 29140413874196) (lf 1071961172301447230) (lf 29140413874196) (lf 29140413874196)) (lf 4353927054535982596166) (lf 123159932829786) (lf 999873890375270408)) (node (lf 12819316918) (lf 2007253) (lf 7822239241346715402292) (lf 74773770665992))) (node (node (node (lf 972878685320429716) (lf 747685501624123418) (lf 972878685320429716) (lf 972878685320429716)) (lf 1802445) (lf 3293515) (lf 7822338331533634011208)) (node (node (lf 101166882275464) (lf 1071953475719790634) (lf 101166882275464) (lf 101166882275464)) (lf 15101305051) (lf 1490998) (lf 126458065109076)) (node (node (lf 9076653869361651925142) (lf 1071965570347909190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66528037642313) (lf 1867876) (lf 891787497707880456)) (node (lf 3615931174303144902723) (lf 136905775325369) (lf 8265123228703135580212) (lf 104457765601292))))) (node (node (node (node (node (lf 548869) (lf 855771894291628044) (lf 548869) (lf 548869)) (lf 55531042086981) (lf 1153058410180837560) (lf 123157382692916)) (node (node (lf 50031738740763) (lf 90162772344858) (lf 50031738740763) (lf 50031738740763)) (lf 7449731147) (lf 3285391) (lf 112163608428616)) (node (node (lf 58827831861283) (lf 891817184522125354) (lf 58827831861283) (lf 58827831861283)) (lf 15101305037) (lf 119859250413626) (lf 136353669906516)) (node (node (lf 12953526455) (lf 8191327255104513048646) (lf 12953526455) (lf 12953526455)) (lf 60480320978986) (lf 131957099724906) (lf 8191093033839028895752))) (node (node (node (lf 1646729) (lf 118759604551692) (lf 1646729) (lf 1646729)) (lf 15436677319) (lf 3318163) (lf 8412670160794827784246)) (node (node (lf 2214846487) (lf 104458571202586) (lf 2214846487) (lf 2214846487)) (lf 46734814781461) (lf 125354795368476) (lf 125357748158536)) (node (node (lf 3288719403) (lf 999903583229689918) (lf 3288719403) (lf 3288719403)) (lf 1153045214564942040) (lf 136352327729216) (lf 131956428636256)) (node (lf 34638576050203) (lf 62129856913457) (lf 136349911810076) (lf 828759097586614280))) (node (node (node (lf 1812127763) (lf 855765297221812244) (lf 1812127763) (lf 1812127763)) (lf 57730333745221) (lf 3195163) (lf 7527172404258653405242)) (node (node (lf 2885984291) (lf 7305766427282834440228) (lf 2885984291) (lf 2885984291)) (lf 8120901717) (lf 136350985551916) (lf 9150593979034708475980)) (node (node (lf 3691421747) (lf 882809985938522174) (lf 3691421747) (lf 3691421747)) (lf 55531914428452) (lf 131955086458956) (lf 9150666053121420951658)) (node (lf 12685058205) (lf 64877763379250) (lf 8634085127377715462188) (lf 7305793433487435923464))) (node (node (node (lf 14563860629) (lf 855766396733440022) (lf 14563860629) (lf 14563860629)) (lf 12175328519692063703115) (lf 3211569) (lf 7822338327135587500096)) (node (node (lf 15436529831) (lf 891803990651093030) (lf 15436529831) (lf 15436529831)) (lf 16711885001) (lf 105565330604086) (lf 8412724220483030745172)) (node (node (lf 9002857885867424759956) (lf 8781650082664010203198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108012517094375590) (lf 136354072559706) (lf 7010438362724686807048)) (node (lf 4362469408) (lf 974951) (lf 8265042163909842763828) (lf 101165002031116)))) (node (node (node (node (lf 872488965) (lf 891803990382395404) (lf 872488965) (lf 872488965)) (lf 125908377247941) (lf 2105565) (lf 136351522422836)) (node (node (lf 18143888236565) (lf 101166210138138) (lf 18143888236565) (lf 18143888236565)) (lf 62128917192781) (lf 10469212167) (lf 8855392028460266979400)) (node (node (lf 10994736881380318601250) (lf 104460584468522) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14832738461) (lf 128655343566906) (lf 128657491050586)) (node (node (lf 16711622839) (lf 130849266532426) (lf 16711622839) (lf 16711622839)) (lf 16779165931) (lf 1966192) (lf 7305658325498614562824))) (node (node (node (lf 9887797112474236461060) (lf 882809985133166604) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 48933166964805) (lf 3326217) (lf 119858981978166)) (node (node (lf 4228112407) (lf 972878685319921696) (lf 4228112407) (lf 4228112407)) (lf 46734747664404) (lf 136349911810076) (lf 8855491107652069310536)) (node (node (lf 4228243499) (lf 999907981276201030) (lf 4228243499) (lf 4228243499)) (lf 1859683) (lf 119860189937736) (lf 9150621013826612281444)) (node (lf 1126004373065261234) (lf 62129789599792) (lf 7822320301741961707564) (lf 101164197216264))) (node (node (node (lf 29139004465157) (lf 720657307058569236) (lf 29139004465157) (lf 29139004465157)) (lf 57729796874249) (lf 3211553) (lf 7822338323837052616762)) (node (node (lf 29140078338053) (lf 91264431505446) (lf 29140078338053) (lf 29140078338053)) (lf 53332287332425) (lf 105565196386356) (lf 125358016593996)) (node (node (lf 3959873587) (lf 891817185193279550) (lf 3959873587) (lf 3959873587)) (lf 1099004218327990436) (lf 123159530176596) (lf 675614712372756488)) (node (lf 35738356244527) (lf 2023603) (lf 125355869110316) (lf 891787497976676360))) (node (node (node (lf 12416458901) (lf 855785094336987158) (lf 12416458901) (lf 12416458901)) (lf 42336231399437) (lf 3227975) (lf 123158187999296)) (node (node (lf 11879637129) (lf 1071947978161864742) (lf 11879637129) (lf 11879637129)) (lf 50033349713947) (lf 119858981978166) (lf 123159530176596)) (node (node (lf 34638307581975) (lf 891820485338775620) (lf 34638307581975) (lf 34638307581975)) (lf 57731273498697) (lf 128657893703776) (lf 7969669054559328321544)) (node (lf 7121298999747529801888) (lf 16712130743) (lf 9150503893848021368884) (lf 1071938082556772364)))) (node (node (node (node (lf 73735) (lf 104457765732364) (lf 73735) (lf 73735)) (lf 125358554284229) (lf 17249018097) (lf 8486403093894271664182)) (node (node (lf 17594132365324) (lf 96760244813850) (lf 17594132365324) (lf 17594132365324)) (lf 696403) (lf 98966515908636) (lf 8634085142770878251080)) (node (node (lf 26941055082509) (lf 108857020432426) (lf 26941055082509) (lf 26941055082509)) (lf 1835231) (lf 109964048269376) (lf 9150612004428334268512)) (node (lf 1515701) (lf 132507192090855) (lf 109961632350236) (lf 8781397851398063046664))) (node (node (node (lf 1140957193) (lf 107759119400972) (lf 1140957193) (lf 1140957193)) (lf 57729796874311) (lf 3211535) (lf 9150611981338590085174)) (node (node (lf 53330676293661) (lf 828753601907441700) (lf 53330676293661) (lf 53330676293661)) (lf 9003002017000365523092) (lf 105564659515436) (lf 131954818023496)) (node (node (lf 62126769446957) (lf 118759604551760) (lf 62126769446957) (lf 62126769446957)) (lf 15504023779) (lf 128656283091016) (lf 128658162139236)) (node (lf 12953559227) (lf 16175186096) (lf 9150503889449974857772) (lf 7231979435594699227144))) (node (node (node (lf 12147990677) (lf 720657309608706068) (lf 12147990677) (lf 12147990677)) (lf 118760746303624) (lf 3227943) (lf 9150593969139103825978)) (node (node (lf 15369347237) (lf 855785095410728998) (lf 15369347237) (lf 15369347237)) (lf 136904298930389) (lf 119858847760436) (lf 126457528238156)) (node (node (lf 1482805) (lf 104460584566846) (lf 1482805) (lf 1482805)) (lf 61029942616103) (lf 131955623329876) (lf 792708304429219848)) (node (lf 105565935583414) (lf 9224480056518695862450) (lf 128654404042796) (lf 8781541966586139164680))) (node (node (node (lf 14564139145) (lf 1071957876451164182) (lf 14564139145) (lf 14564139145)) (lf 43985633050636) (lf 3195211) (lf 128655746220096)) (node (node (lf 12416589961) (lf 855780690384781354) (lf 12416589961) (lf 12416589961)) (lf 137453853442267) (lf 128655075131446) (lf 125358553464916)) (node (node (lf 105015642841239) (lf 972885278631592004) (lf 105015642841239) (lf 105015642841239)) (lf 66528037642341) (lf 126459138850916) (lf 74769609474056)) (node (lf 9445602263833815416992) (lf 8121139304) (lf 8634031088580233429044) (lf 2818785292)))) (node (node (node (node (lf 1122313) (lf 855780690384781324) (lf 1122313) (lf 1122313)) (lf 98531217785703672605851654) (lf 17248952513) (lf 8486421108292781178934)) (node (node (lf 990895282853224596) (lf 12348637210) (lf 990895282853224596) (lf 990895282853224596)) (lf 6107586627) (lf 109961632350236) (lf 8486529204579442917448)) (node (node (lf 11812577444) (lf 972878686393663536) (lf 11812577444) (lf 11812577444)) (lf 53332622901328) (lf 125357211287616) (lf 9150621011627589025888)) (node (lf 16711688377) (lf 16108085478) (lf 9150620974244193681436) (lf 891787497708011528))) (node (node (node (lf 2214731785) (lf 675621309711040532) (lf 2214731785) (lf 2214731785)) (lf 57729259986953) (lf 3195157) (lf 128655075131446)) (node (node (lf 15100813469) (lf 891802890870800420) (lf 15100813469) (lf 15100813469)) (lf 6375923735) (lf 123156845821996) (lf 9150539935839179931724)) (node (node (lf 132504104607917) (lf 122058139566174) (lf 132504104607917) (lf 132504104607917)) (lf 57731139264581) (lf 116561923440716) (lf 128658296356966)) (node (lf 12953559221) (lf 974899) (lf 8634031084182186917932) (lf 7969849198544423469064))) (node (node (node (lf 116560313417877) (lf 8781442893991406600212) (lf 116560313417877) (lf 116560313417877)) (lf 58829979639883) (lf 3195179) (lf 126456320278586)) (node (node (lf 1368103) (lf 101166210678822) (lf 1368103) (lf 1368103)) (lf 16711885013) (lf 128654940913716) (lf 136353133035596)) (node (node (lf 3557064724) (lf 8191327250706466537534) (lf 3557064724) (lf 3557064724)) (lf 131407143297191) (lf 125358956118106) (lf 5534689829625983565832)) (node (lf 1581121) (lf 2007221) (lf 8264961099116549947444) (lf 8191327221019652587528))) (node (node (node (lf 972878684649324680) (lf 87963749056538) (lf 972878684649324680) (lf 972878684649324680)) (lf 14765629636) (lf 3342667) (lf 8486421118188385828936)) (node (node (lf 101166882259080) (lf 104465953177642) (lf 101166882259080) (lf 101166882259080)) (lf 14832853205) (lf 105565599039546) (lf 9150639019429028773972)) (node (node (lf 9076626847213796245654) (lf 972886377069412422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13282196226605860028488) (lf 128658296356966) (lf 74771756957704)) (node (lf 1613893) (lf 1153058410315284696) (lf 9150566944242804670516) (lf 4966268940))))) (node (node (node (node (node (lf 548871) (lf 87965896540172) (lf 548871) (lf 548871)) (lf 117111747322053) (lf 2056427) (lf 125356405981236)) (node (node (lf 10404224882845128286226) (lf 792723697592205338) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 6375989319) (lf 3252619) (lf 8265096218100487585864)) (node (node (lf 10994520702001000833058) (lf 104458571202602) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15101304989) (lf 123157785346106) (lf 125358956118106)) (node (node (lf 12953526455) (lf 972886378143219782) (lf 12953526455) (lf 12953526455)) (lf 60480320782378) (lf 136355146301546) (lf 747672307753074696))) (node (node (node (lf 42334217707533) (lf 122058139484172) (lf 42334217707533) (lf 42334217707533)) (lf 1884359) (lf 3178761) (lf 8634031089679745056822)) (node (node (lf 2080595991) (lf 999903577189629978) (lf 2080595991) (lf 2080595991)) (lf 48933972254741) (lf 126454307012636) (lf 8855473093253559795784)) (node (node (lf 4228259887) (lf 1071961177267748926) (lf 4228259887) (lf 4228259887)) (lf 1013431976714764448) (lf 1572928) (lf 136354475212896)) (node (lf 34088820293674) (lf 62129454063665) (lf 8264961094718503436332) (lf 7010555456314998652936))) (node (node (node (lf 1220629) (lf 81368826724372) (lf 1220629) (lf 1220629)) (lf 48933166948361) (lf 3244315) (lf 8043681238323460374586)) (node (node (lf 2886000675) (lf 7969849213937586257956) (lf 2886000675) (lf 2886000675)) (lf 6510288969) (lf 1409068) (lf 8634103159368411021388)) (node (node (lf 3959857203) (lf 7969876249829001691198) (lf 3959857203) (lf 3959857203)) (lf 57181383196708) (lf 136353133035596) (lf 131957099724906)) (node (lf 12684992669) (lf 2056439) (lf 9150593961442522431532) (lf 882780299124572168))) (node (node (node (lf 14563942551) (lf 999881586956779542) (lf 14563942551) (lf 14563942551)) (lf 1679437) (lf 3350935) (lf 8412670166292385923136)) (node (node (lf 11879637157) (lf 891803991053746214) (lf 11879637157) (lf 11879637157)) (lf 1117015867454554312) (lf 109963377180726) (lf 8634085149367948017748)) (node (node (lf 9002839869819446395028) (lf 1071961172301643838) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108016365720617126) (lf 1785946) (lf 7231799291609604079624)) (node (lf 106115691421873) (lf 7986798647) (lf 8486403092794760036404) (lf 855765297221763084)))) (node (node (node (node (lf 1409359877) (lf 1071947978161569804) (lf 1409359877) (lf 1409359877)) (lf 1026937276964864197) (lf 2105533) (lf 105565330604086)) (node (node (lf 18143888236557) (lf 855775192826560538) (lf 18143888236557) (lf 18143888236557)) (lf 62128917192777) (lf 11543085063) (lf 9150539933640156676168)) (node (node (lf 26941055131685) (lf 1071961172301299754) (lf 26941055131685) (lf 26941055131685)) (lf 6510338139) (lf 131953878499386) (lf 131956025983066)) (node (node (lf 16711622839) (lf 118754235842640) (lf 16711622839) (lf 16711622839)) (lf 16779141346) (lf 2031736) (lf 747672309900558344))) (node (node (node (lf 9887797121270329483268) (lf 972881979022753804) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57729259987013) (lf 3178765) (lf 8634085132875273601078)) (node (node (lf 6375596055) (lf 999900283084193824) (lf 6375596055) (lf 6375596055)) (lf 48384216432660) (lf 1277980) (lf 9150639012831959007304)) (node (node (lf 7449468971) (lf 108864000032838) (lf 7449468971) (lf 7449468971)) (lf 6913040483) (lf 123158724870216) (lf 126459138850916)) (node (lf 137451705696443) (lf 62129386946608) (lf 8265042159511796252716) (lf 999900281473581064))) (node (node (node (lf 46732801187861) (lf 828750302298767380) (lf 46732801187861) (lf 46732801187861)) (lf 57730333745161) (lf 3244321) (lf 8412670162993851039802)) (node (node (lf 55528894341157) (lf 1071947978161602598) (lf 55528894341157) (lf 55528894341157)) (lf 66526963769429) (lf 109963242962996) (lf 8634112166567665778764)) (node (node (lf 12282405043) (lf 7969885257028256448574) (lf 12282405043) (lf 12282405043)) (lf 134155788124324) (lf 125358553464916) (lf 74768535617544)) (node (lf 35738356211759) (lf 1859795) (lf 9150620983040286703660) (lf 891787498379329544))) (node (node (node (lf 14563942549) (lf 101165136691222) (lf 14563942549) (lf 14563942549)) (lf 44535388872717) (lf 3293511) (lf 125357211287616)) (node (node (lf 12416589989) (lf 1071947978161913894) (lf 12416589989) (lf 12416589989)) (lf 51683154083914) (lf 123157516910646) (lf 8634103163766457532500)) (node (node (lf 531458844581576742) (lf 107759119450180) (lf 531458844581576742) (lf 531458844581576742)) (lf 66528037642343) (lf 131956428636256) (lf 8191029983444245594120)) (node (lf 9445602264933595545776) (lf 16577781943) (lf 112162266251316) (lf 82465117093900)))) (node (node (node (node (lf 188423) (lf 108856349114380) (lf 188423) (lf 188423)) (lf 125358554316997) (lf 17249018081) (lf 9150485880549023481910)) (node (node (lf 121506840682645) (lf 12348375066) (lf 121506840682645) (lf 121506840682645)) (lf 6107603027) (lf 100066027552796) (lf 8855446071655795523656)) (node (node (lf 26391299309604) (lf 1071965570347876394) (lf 26391299309604) (lf 26391299309604)) (lf 1827034) (lf 112163071557696) (lf 125359358771296)) (node (lf 16711622837) (lf 131957436268774) (lf 9150539909450900865052) (lf 101164196904968))) (node (node (node (lf 2214731789) (lf 1071965570347876364) (lf 2214731789) (lf 2214731789)) (lf 44535120453641) (lf 3244303) (lf 125356540198966)) (node (node (lf 10625612834976808796176) (lf 7010510435711887654948) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 9003002018649834291348) (lf 109962706092076) (lf 136352864600136)) (node (node (lf 11216124826914795126800) (lf 12348883024) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15772459235) (lf 131954818023496) (lf 9150666049822886068324)) (node (lf 12685107381) (lf 17181843632) (lf 112161729380396) (lf 7305766411889671651336))) (node (node (node (lf 14295474325) (lf 8781370836397368541204) (lf 14295474325) (lf 14295474325)) (lf 118760746287240) (lf 3309863) (lf 123157785346106)) (node (node (lf 15369412773) (lf 891813892429758502) (lf 15369412773) (lf 15369412773)) (lf 15101272277) (lf 123157382692916) (lf 9150639015030982262860)) (node (node (lf 3557179428) (lf 972881979022901310) (lf 3557179428) (lf 3557179428)) (lf 57731273252903) (lf 136353669906516) (lf 101164196659208)) (node (lf 12886466746) (lf 2040053) (lf 9150666019036560490540) (lf 999873890375778312))) (node (node (node (lf 828750302433935496) (lf 7305766419586253045782) (lf 828750302433935496) (lf 828750302433935496)) (lf 14765629636) (lf 3244363) (lf 9150666030031676768320)) (node (node (lf 101166882275492) (lf 891809487940616234) (lf 101166882275492) (lf 101166882275492)) (lf 137453719216338) (lf 131953610063926) (lf 8634112170965712289876)) (node (node (lf 105015642742935) (lf 1071964470836527172) (lf 105015642742935) (lf 105015642742935)) (lf 62129454227529) (lf 136354743648356) (lf 855758700152045576)) (node (lf 5570601027) (lf 8121139288) (lf 9150539922645040398388) (lf 96760244682764)))) (node (node (node (node (lf 1188959098322862084) (lf 96761989693452) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1638599) (lf 17248821441) (lf 9150503894947532996662)) (node (node (lf 120958896832669) (lf 118759604551706) (lf 120958896832669) (lf 120958896832669)) (lf 14698586323) (lf 112160655638556) (lf 8634103157169387765832)) (node (node (lf 12617908397) (lf 8781541988576371720240) (lf 12617908397) (lf 12617908397)) (lf 53332622901280) (lf 126456722931776) (lf 126458870415456)) (node (lf 16711688377) (lf 16040935654) (lf 126454307012636) (lf 74771757088776))) (node (node (node (lf 5436088337) (lf 747678904554307604) (lf 5436088337) (lf 5436088337)) (lf 48933703852101) (lf 3227927) (lf 9150666024534118629430)) (node (node (lf 123708011454621) (lf 7010555471708161441828) (lf 123708011454621) (lf 123708011454621)) (lf 1777753) (lf 126455380754476) (lf 116561923440716)) (node (node (lf 16174817457) (lf 1071978769453793374) (lf 16174817457) (lf 16174817457)) (lf 57731139018789) (lf 119860458373196) (lf 9150666050922397696102)) (node (lf 12953559213) (lf 811091) (lf 9150539918246993887276) (lf 8191210127429340741640))) (node (node (node (lf 10256632915856606773254) (lf 8191210134026410508308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 58829979607107) (lf 3244331) (lf 9150639005135377612858)) (node (node (lf 10847144907794593103878) (lf 1071957877524906022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 136904298930377) (lf 131953475846196) (lf 8265123246295321624660)) (node (node (lf 99517816152213) (lf 972881980096708670) (lf 99517816152213) (lf 99517816152213)) (lf 1108016365720846534) (lf 126458467762266) (lf 8191020976244990836744)) (node (lf 4362584112) (lf 8121147495) (lf 100067638165556) (lf 999873891047030792))) (node (node (node (lf 972878685320429704) (lf 101165807435802) (lf 972878685320429704) (lf 972878685320429704)) (lf 14765629636) (lf 3178833) (lf 8633995070778330677320)) (node (node (lf 58827831877675) (lf 118759604551722) (lf 58827831877675) (lf 58827831877675)) (lf 14832853197) (lf 109963645616186) (lf 128657088397396)) (node (node (lf 106115288719541) (lf 999907975236288582) (lf 106115288719541) (lf 106115288719541)) (lf 61030076604459) (lf 131956831289446) (lf 999873890375385096)) (node (lf 46734412161093) (lf 1153058410315284664) (lf 119858847760436) (lf 87963749056524))))) (node (node (node (node (node (lf 548899) (lf 855774093314916364) (lf 548899) (lf 548899)) (lf 125907840344261) (lf 2056411) (lf 9150639001836842729524)) (node (node (lf 10404368998033204142098) (lf 101166075904026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 53331750395977) (lf 3187075) (lf 8486457146985404858440)) (node (node (lf 10994736874783114616866) (lf 972881979022753834) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14832804045) (lf 125356808634426) (lf 126458467762266)) (node (node (lf 136902151184567) (lf 999907975907491910) (lf 136902151184567) (lf 136902151184567)) (lf 58830449360938) (lf 1917034) (lf 7010510420318724866056))) (node (node (node (lf 42333143932933) (lf 12348882956) (lf 42333143932933) (lf 42333143932933)) (lf 1646665) (lf 3211529) (lf 9150539923744552026166)) (node (node (lf 4228112411) (lf 107759119400986) (lf 4228112411) (lf 4228112411)) (lf 48384216547396) (lf 128653330300956) (lf 9150620998433449492552)) (node (node (lf 7449485359) (lf 108863999836230) (lf 7449485359) (lf 7449485359)) (lf 1153045214564909216) (lf 112163608428616) (lf 8634112179761805312100)) (node (lf 34088820293658) (lf 62129789796432) (lf 100067101294636) (lf 891813890416492552))) (node (node (node (lf 29139004465171) (lf 81369229377556) (lf 29139004465171) (lf 29139004465171)) (lf 57729259970569) (lf 3277083) (lf 9150485882748046737466)) (node (node (lf 1351717) (lf 8781505953182282924068) (lf 1351717) (lf 1351717)) (lf 8120967257) (lf 100067638165556) (lf 8855464088253328293964)) (node (node (lf 3557187619) (lf 882809987549134910) (lf 3557187619) (lf 3557187619)) (lf 134155788370116) (lf 1671244) (lf 136355146301546)) (node (lf 1564735) (lf 2023651) (lf 123156845821996) (lf 8191237149027105013768))) (node (node (node (lf 14563860617) (lf 792716001010860054) (lf 14563860617) (lf 14563860617)) (lf 44535388921925) (lf 3162439) (lf 116561118134336)) (node (node (lf 12416508069) (lf 8781541983078813581350) (lf 12416508069) (lf 12416508069)) (lf 1794139) (lf 112162400469046) (lf 8855446078252865290324)) (node (node (lf 9002857885867424645268) (lf 891820483728162884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 62129454243941) (lf 125359358771296) (lf 675614715862499336)) (node (lf 106115691323553) (lf 974903) (lf 9150485879449511854132) (lf 81368826675212)))) (node (node (node (node (lf 2483134469) (lf 96760244813836) (lf 2483134469) (lf 2483134469)) (lf 116561924391109) (lf 1810621) (lf 7822320307239519846454)) (node (node (lf 15944730714125) (lf 891803990382395418) (lf 15944730714125) (lf 15944730714125)) (lf 101553901283135817486237712) (lf 16643981319) (lf 116561655005256)) (node (node (lf 26941055131661) (lf 107759119401002) (lf 26941055131661) (lf 26941055131661)) (lf 15034212570) (lf 136351925076026) (lf 136354072559706)) (node (node (lf 12953526453) (lf 122052770775120) (lf 12953526453) (lf 12953526453)) (lf 1957999) (lf 8412535038512355262492) (lf 7969741112153366380552))) (node (node (node (lf 9887797121271134814221) (lf 999903577189629964) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 40136939708425) (lf 3195149) (lf 9150593966940080570422)) (node (node (lf 6375858207) (lf 1071957877122252832) (lf 6375858207) (lf 6375858207)) (lf 119311307415701) (lf 98967589650476) (lf 128656283091016)) (node (node (lf 7449600047) (lf 1071965575314260038) (lf 7449600047) (lf 7449600047)) (lf 7181475939) (lf 125357748158536) (lf 8855491123045232099428)) (node (lf 137451571470514) (lf 17181843694) (lf 9150485875051465343020) (lf 101164197412872))) (node (node (node (lf 46732801122309) (lf 7010483405318030360596) (lf 46732801122309) (lf 46732801122309)) (lf 119310502125765) (lf 3162407) (lf 9150539925943575281722)) (node (node (lf 55528894275589) (lf 7305703377987562766374) (lf 55528894275589) (lf 55528894275589)) (lf 66526426865737) (lf 112162266251316) (lf 8855473095452583051340)) (node (node (lf 12550840499) (lf 8191246185913173721150) (lf 12550840499) (lf 12550840499)) (lf 1892455) (lf 126458065109076) (lf 720650709317550088)) (node (lf 106115691405495) (lf 1859763) (lf 126455380754476) (lf 8191246156226359771144))) (node (node (node (lf 14563844233) (lf 999900282413105174) (lf 14563844233) (lf 14563844233)) (lf 43985633099844) (lf 3342663) (lf 126456722931776)) (node (node (lf 11879620745) (lf 8781650069469870669862) (lf 11879620745) (lf 11879620745)) (lf 51683154083866) (lf 125356540198966) (lf 8855464092651374805076)) (node (node (lf 105015777091735) (lf 972885277557784644) (lf 105015777091735) (lf 105015777091735)) (lf 62129454243913) (lf 136354475212896) (lf 720650709317664776)) (node (lf 9445602264933595545760) (lf 2039929) (lf 8043735278220454035508) (lf 90162369609740)))) (node (node (node (node (lf 319495) (lf 4966400012) (lf 319495) (lf 319495)) (lf 1630279) (lf 17249018049) (lf 7822338321638029361206)) (node (node (lf 103364831715476) (lf 130849266024474) (lf 103364831715476) (lf 103364831715476)) (lf 5704933395) (lf 102265050841116) (lf 9150593976835685220424)) (node (node (lf 26391299309580) (lf 130849266286634) (lf 26391299309580) (lf 26391299309580)) (lf 1843297) (lf 116561118134336) (lf 8634112177562782056544)) (node (lf 16711622837) (lf 131957436268774) (lf 9150593952646429409308) (lf 855758700152176648))) (node (node (node (lf 3288473613) (lf 5369315340) (lf 3288473613) (lf 3288473613)) (lf 57730333745223) (lf 3260687) (lf 126456051843126)) (node (node (lf 10625756967207516225552) (lf 101166075953188) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 6376071239) (lf 116559775957036) (lf 8634031101774372962380)) (node (node (lf 12953460909) (lf 130854232637520) (lf 12953460909) (lf 12953460909)) (lf 15772475619) (lf 136352864600136) (lf 131956697071716)) (node (lf 12685107373) (lf 974947) (lf 8265096202707324796972) (lf 855758700957646856))) (node (node (node (lf 14295670933) (lf 792714901499232276) (lf 14295670933) (lf 14295670933)) (lf 58829174317131) (lf 3326247) (lf 9150611983537613340730)) (node (node (lf 125906229502117) (lf 101166210433062) (lf 125906229502117) (lf 125906229502117)) (lf 136903762026697) (lf 125356405981236) (lf 9150666036628746534988)) (node (node (lf 3557179412) (lf 104460584615998) (lf 3557179412) (lf 3557179412)) (lf 61029808136231) (lf 1736788) (lf 855758700151930888)) (node (lf 12886466742) (lf 2007269) (lf 136350985551916) (lf 999873890375827464))) (node (node (node (lf 972865490509791368) (lf 8191210135125922136086) (lf 972865490509791368) (lf 972865490509791368)) (lf 1679556) (lf 3260747) (lf 136352327729216)) (node (node (lf 101166211170440) (lf 96761989693482) (lf 101166211170440) (lf 101166211170440)) (lf 137453853434066) (lf 136351656640566) (lf 9150621005030519259220)) (node (node (lf 9076653869361651925158) (lf 108858631077958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66527500738633) (lf 15301640199) (lf 882780298318921736)) (node (lf 5033746499) (lf 8121024600) (lf 116560312827956) (lf 12348243980)))) (node (node (node (node (lf 9740205138888510980100) (lf 104465953177612) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15436677319) (lf 3195139) (lf 112162400469046)) (node (node (lf 120958896808084) (lf 122058139484186) (lf 120958896808084) (lf 120958896808084)) (lf 14631469267) (lf 116558702215196) (lf 8855464086054305038408)) (node (node (lf 12617883812) (lf 891817192172601406) (lf 12617883812) (lf 12617883812)) (lf 53332220182560) (lf 128655746220096) (lf 9150639026026098540640)) (node (lf 2039993) (lf 1974385) (lf 9150638988642703196188) (lf 999873890375516168))) (node (node (node (lf 5436219409) (lf 81366679240724) (lf 5436219409) (lf 5436219409)) (lf 57729796874309) (lf 3277079) (lf 131953610063926)) (node (node (lf 15101075617) (lf 101166076215332) (lf 15101075617) (lf 15101075617)) (lf 6510288981) (lf 128654404042796) (lf 119860458373196)) (node (node (lf 131954281685164) (lf 130854232637544) (lf 131954281685164) (lf 131954281685164)) (lf 57181383442500) (lf 126457528238156) (lf 131956831289446)) (node (lf 12953559197) (lf 811059) (lf 8265123224305089069100) (lf 855758702970912776))) (node (node (node (lf 1491095) (lf 720658405899059222) (lf 1491095) (lf 1491095)) (lf 12175256455500821782594) (lf 3309867) (lf 9150666026733141884986)) (node (node (lf 88859811120685952352403462) (lf 7231979452087373643814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15101272265) (lf 136351522422836) (lf 9150566961834990714964)) (node (node (lf 103915996881045) (lf 8781623061066245931070) (lf 103915996881045) (lf 103915996881045)) (lf 1108016365720846502) (lf 128657491050586) (lf 675614712641273864)) (node (lf 4362584096) (lf 991351) (lf 7822320306140008218676) (lf 81366679191564))) (node (node (node (lf 972878685320413320) (lf 855771894291628058) (lf 972878685320413320) (lf 972878685320413320)) (lf 5302214727) (lf 3318163) (lf 8855355999663247949896)) (node (node (lf 32438747488291) (lf 122058139484202) (lf 32438747488291) (lf 32438747488291)) (lf 14832853149) (lf 112162668904506) (lf 9150666041026793046100)) (node (node (lf 12416639157) (lf 108858631127110) (lf 12416639157) (lf 12416639157)) (lf 58830516477995) (lf 136354877866086) (lf 720650709988802568)) (node (lf 55530505183301) (lf 9445854497302812229816) (lf 8634085131775761973300) (lf 792721498568917004))))))
set_option maxRecDepth 524288 in
private def p15400 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f8e4268841011a1f8a441c4b10332017c1f083f5057a0b1c25d80bf00fa0b2401184b48fdb1f7c3f281a30fd921fe1f083f290f3034c08d413b837a04ec08e48698286055a05ec1bf0179212e06689ce8fdb1fb43f2481b8222043440d4807900e043c45e483f865e0d023efc83f0fbe0234047884a8fbf20fc3ef808b0ff91fbe04080290fde1fd408687f2817b0c1405e809c90bf0b344fe485789aa134442b84d2907b0aa414a84ea853b0bec14e483b81fa0964482886902d6232a3f8c32f01fa09641c347ef8fde220c0878884853b0a7417a47ed8fe205ac41d885f01221fb23fcc1c10ff11fc643c883d01221fc243dc0fd035120fe3f9887b012220fa427c4f903921492401c1c909cd119e13f846687b7052c1ed47f981a2047a3f2c7f90fca213c04788028ff31fe443f4a3181de07ca1edc081034d0f661ed83d900b528be16682a8945b15241668558945702e40f748ab89d20b34276489d860a02ec04e485b859a265242cc06300ca025a42bc2cd052a0aa2421c89d1046023445547f9908602443fc47e5811602343f241a581fa0692352c37706e61a9234fc36d06e20da434f4431852a0bba09ac32f0685042e09981dc810b216442d837d10ad020e1ad80e2805702940218084800f003c09a400585060df4096803904d200ac216845908ca09841318005000e10c4041810a88c70bfc04f4427883e109a1e9c3ed07a504d61348113005a118c09a4a29829a070c0b14a27805209ca0e7c1cf02a206aa512c2e10805288e14982bf0551288619683c2943f0cb41a04a1d832a058a0cdc19b0809286e0cb8a1980a6058a50bc1fb055910462098410942b26bc1e3834894270bec14e82b09423053c4d34a0f81aa03ea506c4190821282e20c832894130f341078346940f05340b24a0585860aa2501c2ff05e1280620683ae93ff106c09e81f293fb0aa44fdc3b907e927e60db841093ef0f7c1fa49f5857a27ce02a82b093e304cc08b49ef85860fd24f6c0d502c127ae19a834893d305140d44877865e0e1a218c2830861219618581bf0139218e17e82f4815f093c10e40ad815a029443b40ad815e218c05688a4815f02ac05380af10c921de05480a710ed119e0fb823b08cd279e19b838888cf086c233801e864f0cdc1cc4325864e102c19249e5880a100c06049e38312017a4cec39b133a0e62102c20504e921b6436892093c30f1c1fe49df829a05824e6c1b9139305444d3444b8886112c05a49b7838a047a4d2c39b0732268619b838c803b002c046801c933f0cd41c6499d866e0d8a244c14b034d0a3e218828e88ff10a423f448782860552242c4131335120601a89c8801b0104006447187aa2672010c0130041007e009801e8437006410d40df802e037a004c485001110c6243843088cb121c238442188ca120220fc489083d00262108008883f107c004401d8076004c00e480581422012201c3d50805101e1ea899e880b0f544d0434987ae0d220b2c3db02c90ac61ec82b0871b10141c642f3880e0bca17ac40705e90bc620382f0869b0f5c1a6434b87ae0d2a15ac3d905690ace1ec82b2871710141c54389880a0e220b1c3db02c5059e1ed816682c30f6c0b043fd87aa0ff2200c3d508010ffe1ea83fe836310240d841ad881206b20d5c40903550bde20382f691af0fa44db485187b6269200ec9cd00392016020808b0109026620c83b4812f0264207809686430c84046808b0fcd0c86402808f10a107c6190831283d707c420681ea90db235c0b5886c88f7119423d4441890e11024e3c145078510de11989c685d70bac1e140dd802e0372018c4370061017600b805c93bb0b7c194446788ce109223fc013003911ce234848908e511f61f383c288df0e442ce445f83461442147c47d051d10e621c8030886310c4018443d86fa1c2a02ec043014a068c0b5808500ba10f42224455801200c422a841e887711fc22f443388ca11ba028c4330061003600680130076022c00f843b00a127364e680b480bb010c02e49db85320c3417749d9817e0ca2241c0310906007a4ebc14502ad27560c48176887710ec244842693a705140d349d1852a0f0a4e7c14502a91166243845888a7121422949cd889a10a62428428885f1224217446188c204d222dc48908b5272e05e81f29387005c4e149c981420234018802b0862121c2164435886a00c24e3c031043610d4235c48508d5270e06280dc88c710bc2448462887f10fc018443d890a10f221fc437087e0172241c9c30849111e2418446889f121c22744438912110a233c48708cd115624484328847108c22a49c5865e0e02230c03108c2270e243843087f704f41da42d787aa0b5c1fd49bb87b626ea4e0c13103b926fe16383f4937b0a4c15449bb829a058a4dcc3d508260ff24dbc3d508260fea4dac3d5031a10024d9c1b900a60f540a7819702c526c60118252935f0f541fd434787ae0d1a4d6c2c113570a4c15349a987b6063c0dd81608807105420141af881206dc0d749a7881206ba21fc483087d26960da814f02c1268e18182789343105c201499f87d210024cec2dd0805266e1ea840283d307a409f499987b603541a6499784b20bb21c2c259070926561f083f493270fd41dd8154929f052c0e481a491c3258c4a7835711c11b0e186829905d90a26144828d0d85) (q (ReplayFast.packedGroup 6 0x2aec24346eb957a269c1a486dd82822122303c3910e39176645e85d88c032b5c0ab45fb83fa26b22fac2ff134e17ae1e882f487770eec2f585fb15c62a1c2f745eb95c60eec36e85f510ca17ac30082950c0e0c344cb46dd87762b8c36e85f7059a18bc0a885dc8dbb2b8c54385f0877721941dd870f0e8e1c9436186da87771bac36e89cd059a27ec16682a703f60fd41dd83dd0e0e0ccc56d49cd95c61b8236ecae3150e1b72375c8650dd62bc416689cd132a2bcc361863a95e70b344ca861e95e327341618aef932a18c2575c19900fd1bae57586eb15c61b0c37e4aeb95c61af2375cae30dd5206e38786db15921ad2317c1b9134d173e2d883710b9d0f4e1eb833307a5179e31782cb0c29178e0a183e102d9177e2ef85e70c020b2c2fa45df8bc6206c16885de8bc7178c16785f095d31884167861090cb2bac05c886495cf2ba415f82c715cd2ba657782c315d12bbe37482c90d092bb610e836095d727340dc81d703592ba6160869695cf0b143464ae587c20f7431b4ae383722b861848055013d2b7e18685fc95bb039c1fe4ac187da0384199835e87bf0f7c5604adb90920d2a56cc21d06c52b5e02280b101352b561718406875704cc1d5472f818e1aae199834a8d3b1aac1b983790d391aae39783770d550fce1ef83f28c5b2ac43164159819a05624b3c9950c69090e1248243046e259a0acc15915aa0d0a52bca5707e91b4e1ee86d295ab07ec02282b295a70f2c1b14ad182a206c2567c32f08a21692566c203040219f2565caa70e0d2b260fe82cb14a92b1e0668992958b033441f4ac385c6266a0cdc2e303352b0616483f49383071c4e043fb88360fea55fc0b303c52af61e789a69577031c1a44aa586660fb45524ab988262ad21e0c15b02ae0f041dd82ab067a0fca55bc0b103c52ad61f5818b07f92ace0668154956303342434aaf854a04d2556c20310ee09c40888a6c9557031c1b24aa988260eba553c3dd07e92a960708362824304e40904855882629d2424c0c702a91fae4248855011a1faa426c04d13f90a4e149884c954725544a68229128927e620489f8936b0fac4da4aa186e60dd43564a9f85b60ac254ec419075d2a6e02689d68d2b0b3416786949533081c5234a9783f60d1a547c333151d2a56026829505552a4e09b81209523038c07b4a8f87d20d72049c04d01252a161498a848823104c1da43d587aa1042546c293140901f602f807c95170e4437c49bf87be26fa544c2011359217e026885e950f0b0c4fb4a85809a2812541c04d10d12a061de82a694ff031c0ad4a7d809a055a53dc201026929e606983488243034c0904a7786ea29321d6c28d0759274e0e489d294eb04e41da45dd932a177240dc2cb059a179a403c81b100d29160ff8a4494330f3c0d8441f802e107a3e2c23b0f891a961b486a4912b070c50c419d833a225250dc1c3143511c620a84709477070451d4a2980a628a2539c19f133529c61e483fe94df067c1fe40df87d2222a062c0c501bd29b6101813494d70c0415843e387c60f7c3a04a69943e0d0419786cc94cf0dd41b783790e55299611a82468d531aa41c886ae8d4f1bdc10186d08d3f0d9c1ba83730d4d1a6e350869f0d35298e0ec81d714c306cc4d34a598826065e0cb83fc88a3050c1e140dd88a2037223fc13303c5091e52c8241048e25fa226c47f0899107e062841e8f8b08cc3e24a5994b2259a52fc0fd129d29761bb83f694b703340ad49c38252270a52cc24b12d5295e1dd81568f8b08b43e2436586660d221b0c365078e0d82239c47304bd295614a82a68edf016c03a474f94aa1d3c047876e94ab0244045874c884f109c00f418787d6061c43047dd846a08cc3ee432786c60c9c1b24a5382860a4c23e4a5186660d8a020c041011e021a06fc12901bd073e0d981ce949f00a40494a4d8402292e197833e87730ee41544a29830228a2524c1ff06ee0cfa151c3bd05460d0a523c333068d29161b58a43865a0cfa520c193004601ea51fc3e910c128f60d381bd026e047208dc11b034d28ee06b811e823704dc068811a912b105c16d83fe907b02e404b430f804603ea0d3c511061e069c26280bd095a066420e883d01020b841ff8a35112a28e607e8586907b066441e4a35878e0e3241ec41d0aca0be441e4a2b87ca0cc41e1430f861e069e0d3858c861f28ac187401d81420072515c1bf0332105c0ec8a2a910f0fa41fe430f8332221c1878899113e159404084ac913315941868570911706644304887882e066442d83fc91070a2c18d4861882e0ff242dc3c910870c4c17b483d85ea0f24276c2e107fd069e27c8883107a017c0cc84ed095a052c421808103521fdc430810f0222069c44c888702d603944454843907a216c27684ad053a156405f829d0332017c16a8843059228d42954a37817e07ca42dc85b0aad28d6011807c93df02fc0f7485b87c227ba42bc203067d13b605e84ed1466215a426c203054d20f6426883d1466213425646c384b21b0a41ec83d10b60c5c42b48ab861609e242dc83d10b6127a42bc14b037e02e404e809705fe0114029815710ad20f618b8495037e28cc45584e90172027404b82ff008a20f2519c1bf061202e404e484d909a22f4274829d09d6232e04089da917b0b1c4ca4885805204c408b484d859a27da420c0d50691) (ReplayFast.packedGroup 6 0x14016842d08b21194084808104c50bc6009848283570f2c1e482f1081e06aa30fc2d914251856117897082db052c0e4816c8c23082452345bf837a2a4a276c1c30b7d0ea60dd83a8840b0c1c102414f836a053a21fc3eb082a06342764015802a10fa2e1c5c30079183e0ee810f103d183606983648c170b5453541e182660782304c3331081017602e8605838603540c985ce8c0326444c1823b0fb50176455805c8b83056c090c2ad09a1017602e81c5024110c619983ed01c22b620f8c2c10e050226107834c80bb0174304840d076901762e0860506ca0ccc072805d061210c456c405d8b8218043028a470b820abc1b280ed01ca0ccc2f4813d01122b641f681d3012e01940f8829d11320172304cae10b8118164cf85c115c217fe1ce8a008b9714741b885128b8317fc04c8ae7041e291c2ff8a09069a17040c485ca8b83031c04c85c08bff083c1a680ed01ca04f41a383c7079e17a42e3820f069a031c4cf8a47141217042eec4190c05170630285c10626280a2e0c5c1132617722e5c2e50bfe172c49c460787da0d8a302c5df090e169a2f4c3d70b86267c01e45a78bd2169a301c39d075d17b62f686768c03015405d80968b8710240dc85c28bff23f448d810f104517f640388f31026044c45c45f986260bca2e0c5c10e062954387414f829e058a2fbc0fd022917d607e89e88be71c0c40d87248b83170436d45e995d20b442f445f1879a0bd22edc5db0bad17b633081c90c8117a63078611059a18522f3c1c901fa18ea2f0c0fd0c91176e3a380fd0cc117664c387dd131d174e119824b0f4d173e1a483cf02c1172e2e785d68b5716b416685aa87eb2b941fa45af8b5e171416585bc80bb23fc46c886f113e01744914319926e0c6445745c783aa05da2e1c3051419170635a81fd0e0516fe02981668b770f440bb45a78bce189a2d2c0bb064901ee02f807a8aef1acc14386d889030274036809e88fb0a1c0fe82cb12dd1186069811e85930b0c164868888970f8431f4431879227ca1ddc36b0e790ea60c789fe854b0a941f840a18406028216ec2df14150a4e14986d4833b0b7c12a415987d2105416e89ae81430804340403d807a0eec2258714807b0564317814f007a17fc2e181510c5900f631783d1007a0c244fa83a8807b10c41d4803d02b218bc0a885e1014216dc2d285bf07c20a5456740a1833a0282218c03d065e05643178151029e05042ed85f107c217844e885f8875300f40ac862f02a22bba0acc62f07a2056418489f5075105660ac862f02a2053c01e83a9059a17cc3128ab10b750ea63178151007a05641d4437f83f609ba0acc46106fe0c2401e832f0c5e05440a083d102b210c2230c03d0c5e05440a782c70bb90dfe1bf803d0c5e05440a08ab308630b1c218437f807a18bc0a8814f058e0dfc2ec4451874a1182225c9bf007910c64ca85a686ff17744ca837f0b4d0ea64ca863a807b00f41dd83a90e710fde0cc89fe875300f42eb803d0bd218bc0a8860b156219021bfc0cd14b62abc4c942d7859a264c52a833d07ed0a961db8340853320fc1d4810d0dd506760668135054a056a065c203040219fa01ec0cb007a0eec38a40cb807a26cc0dc89c90b8e18c4558860281432ac4310409b8c0e1c8a01ec3bb0196073c04d89b306fe068404481db0e0a1ccc302863505320c340a18a2b0e5a276c1f4803d033a1bca04dc09b01960dfc050830905ad02860e781a103b60224050870b0dfa276c186803c8143076c044832f0902114423e8431007b0afc511831d06362014050803d089511f623e862889030cbc18684518c56294c370409b819606e44d986090bc217f456f8299132e17b418580b90bee026a1bfc0cb13da0f2444542d7833a0f242fa41df857e0a4a065c5e10776032c0ef87050d961b0c39941df8196077c4d982d706fe114436186090e8a03342098487156a18ea1bfc1b90bda0dfc2da42d79366077c06585e10e1a1c2c2e085fd0d7e104c066848714da04d431586e103fe0fac16b869087cf096455641df819626cc0ef83e70b6a114636185d287cf06e41f386c30c12033424389c90c750f9e2f6837f819a121c4e4861e83bf17844d981df0b810bbe145831e85db065420041df8bfa033424381de84b7067c20041df8e1618ac56283eb031a0dd420082e30d21032e0ef85e1077626cc20481b906160f54132866d0c0a1cdc39985cb0aee1c14186829905de0bb412d80cb139218d2065c13307ce1144243810b03c60dfc06581cd090227c20efc9b303720c2c2f089fb03be071c0d645f580aa2a7a0efc40903720c2c1ea89c90bea18340a1860103bd183631f85a702660784058809c8beb183433485f50ce527ee0dc809f0bef011402a8a230bed27b617f82f48dd70cbc1c145fb86d6287a2fac32f08fb050c14c847c8bdf080c52543bb877617860dc85f4877717841f783ba8bc317843a385fb0dd618222f0c5e10e1e1bac2fd85fc8bc3178439286eb0bf6180a2f0c5e10bde0c2c10382748bdf16343758ae3037227b42f785f693db1bac14a85fb0bda2b7c4cb45fb837217be0a7819513d90eee1dd85e9837228422f0c1b90bc228441dd45e19156178437589b30bd917863758ae31366180c2f085e9159217da2f0c5ef0bf617824e6c28b050e1a2a45ec3cb07f91bae0dc86ea90cb))) (q (q (ReplayFast.packedGroup 6 0x163455a8ab9081a118409f404182a206ba013c003154a00aa001c02b000605642c640038056000c02080270b7e29e406980f3079e0f1c08f81af081a0ff4062402781de03cc013813f06920f3c1e380ab137203160e880e309ee148c287857f0392116a055c1d70361009e32281e5034e05f44d340038006075c53183cb11161632001c02b133e02ac078816f091e13dc2c2852302e2031402f850f02d207243ba87970eae1edc3d28763020203f4081803704fe07dc0528043000600c422a8259088e009c04340c58c7e0314261836501ce1e543aa810f0f4505c6015852309ee15fc07181710a1e18bc0d884df079e21920b8c16903920d543c3416f805603c40208159933e2a3c1cc841302b105a63cd843d0ef1056619983e906c62b741b240f18b1a056407884f902d221e42624169933e297c2c340f18a2206c40d683cb079e10341fe80f10691056629280ab8c76069c0de811c80e723441aa891c805700ac05580730b1903160d88a1915a501ce0398413033e008c1fe899b00e20f2c1f48a3500ce01bc16d8a630362038c1ce82130c420ecc07780c50b020dac131812b89ca13f40e48512818b025c27784a30fda141a056c3c910b60be417a407380e60fa40564073815a222c0eb807307fa10340d6841508160c4c179825b04f20c9c07580e9023a120428885650a8e13143f784ac80e701cc12d40ab8b1a2ae41f580ab015b16042c583670af102ae070832680d709ac2a2402b80561604035857906ce163455c858a80d700ac020c28300d6038c3c2877100820e741c683cf14c61e1c0d8845e8083038c3c680410f260d441c5857a80d70d542c040418f0a0df43c9402b805601041e583ed14c501060158041064e02ac1ae83cf00d502ae4d28041805601041e78a6315721632020c0ab062a0104015828306c602b40b881d703b204ec31780df083e036415d8782815b0d8c035802a815700ac05680ab05ed02b6015831305f20bd4055c3c9079a0f441b1806b81c2298a020c34f05060104035874b0ece0c54173829d062602ac2168764815707dc13f822d04d611cc10d406b8056017c189831502ea0be42f88606808300ac02087730f3a1d843cf82e901550106020802b00d6017c0b787a880d700ac055806b04b2017c1f6816f02ea0d84303899d066e26e42c240ab80be0fb40b7817506c2181c4ce83cd05ee26e42b1406b850607dc13f802b069e01ac055825f08ea11ac229821b045a017c0b48175018a1e22055c1f704fe0d3c02f80ab08ae10cc10d822d0eee0ba43e3406b850607dc13f802b069e01ac0958227015a086a095c2e7005604ac10840ad88da108c056412b80be05bc4d188990f5902b602f80ab82d205d4062877105d21e42035c1f704fe097c23a846b08a6086c113823700be084c0b48175053a03143c782db0ac501061a782830ebe1d2c3b6876705d20a1405481f700d6097c23a847708d6111c10d8041056e089c116875b0ed61d94157821280d71d9c3a582690ed100ae1a782830b1a192402f843b00d602b4015874b0ec21db43b3812b050a07dc3b48019007210da035c64900be10ec18a829d00d6068c189879d0ea2056410980ab0f31068e18a829d03461d343bd831302b2084c3bb80ab84ee1f1433f406b862a0c4c14e815905f2084c17a83d10f8a06c427e402b8c9219cc02f843b01560d3c00c82bb0faa1d643be879f04fe068c09582b908d211ac2218435005600d4047878100d61d7215cc7d503ee09fc10d82b9044e08b430087c705b6084a21dc43b0ec60aec3de443b8f6e1d5c1f4831302b210ec10987c50f6609dc33fc26b0a4d19ce1f483fd10c2103420989a1134a06b41b0866901ca047433987970f821e941d1862c8ce71e5428885250bcf179c262466981f6047c09f464987d2062c32146218c761882322c63b1479190e0708363079e05da31fc1b7035918ee0d981ac8c5f06d4508462d8982160c07e850c850718b4141858c887b068c3da42838ef21e6c3e583e9033e0ff42058415082626844d283130fa60a0c179843c8c5b18b42c6819f0ef21e6c3e5862f07fa102c20a8413134a0c4c17987d307160a0c21e462f946a0fac1ce80e30fa60d4c3c5462d8afe067c3d3462b8732235c1ce4627881a29d2312c0d109d9011e0a4804702ad188609d81a68b7702fc17245a5817e0fda232c0b915d510b64d182148003239447388cf0002202a091c12d0252048c468408b88ca10b4045448386120aca23dc17f13bd11e61c989e688cb0244045445b923e0d54469444d879216ea0c1c0fd0c860964322401f8066007a07ac18301c203d221dc41505a626ba1abc43911d225dc1ab898a887310e4471835111d510e61aa835312f110be280804d0991022e400808b0fed10b6047887c883f15d426180cd09bd0a96005844c85071f3c17487ca82d723540b5891e84c7098c1aa88c3067a2502131c8b5067a237a06ec41f01b909860ca80d502fa058420681eb93c20d220bec3cf0691049e1b982a48213103c158402d837600b2083c1bb01aa00b2028c185017207aa01fc2df0b4900be0be89ba805b05f44ef400586ae0d4c496400383ee09fc00c80a50872014423d845b085e097c0828081005d00061be8127050609a4002810f000600041308107087611e2002c269021e0df4093803f0506) (ReplayFast.packedGroup 6 0x14a415e81890046017c03b4035950a0002018c001133e025c1b280c70062000414e84a70aa2217c4268171057a0be45054031812e0a740248159009a022c0c4848709d1008604b829d000200d414e800700021f7c01884e1009a012c2a6837706d214a42a7802300721d3c28b8021084a022c22c844f0312270c27483e1090e2ac42f181cd02da0324082403982760fdc09e80d901ea00e2018c00100620a7454684d08063001c14e8001151a1534434837706d213a4294854f0312038401180f9018a03da006c5790ae20b7c0ba400781e20a7404b899f000e13742c184a90aa61f7c09b804d06fa02d2003c99f053a025c000836d000e0e5c252857b0a9e13643ef813706fa01343f5400780020de44cf829d012e0ccc0188049000e142c299804f14f2021c0e384bf0216147a003c29d00020de404b8031009204dc3ef899f06fa0034003812f0206145a097c99f053a021c2948103809a02d61cc87ea810f06640118a9900ea01fc02f82df039e10bc28284ff051605a2003c4c9099629840e783d1000e210a006c001012e0de419980310092076c53c813f010e046c26684af099e008c09980290ffe1d4c3fa800d0fc1021e000829d010e029e54384b6810f00041b6829d0216071c027842f0205013e0d681b1081e17aa024c29d006b2a1c24f4031866600041bc899f053a025c11b84a70926122c24f849b028a29e40118a990922127407e81a513d2029c0ab804f0092021c2228447088210a422480210efe1e743a88257006a09a401880b5025e0eaa11bc3330fbe08dc0a287df133e0a7453c824701fa29f42a84247853a29f425b4237933e136c53c80fd095d086e10486aa832b130431681950a8506ce0d984790a3d082e000899f08f2135c1b484d883ef06ec0f9c02f00d5079624c851f0a32145427d81bd81fa06520d9c0010a360da428e41af88f205ba0d1c4ff01fa15020cac029102e1fcc12c80810a15062e25084b9002e1f7a0bec4d30926133c26d8259026d05d600083770a7105c6000856b133e11e42b383690ad104de1908137110202443fd416f800216041b4857882d3214c423808d0fd1056609b87df133e0df43f5815b018e0d941ce413786422112092c307041609ea091c0450372040e0ab814502b614245558102823b295c000411b800213741b9837906da135c2668a9909b10466000856106e6156a087c3cf0719040e000850706e61432080c10700d503fe000837706d214c2078c00101d7162c1b98578818b04e406c40ab840e09da015c2f700330f341c640018b1a000411280010032087200dc0a90fbd00661f482e304b5002e02687e6800f0be417a83d114c61912001c1390c4e0472000c02b0002163400c814d02fe0fac55a89b5000e05e4206806313750006015862f0a2200ac03580030002006c005852301561472035c62f0235002e00180e3005618bc000801b03b6074400580ab09ee052c0e480f1032613dc1f2802b0c5e076c0e8800301c6017c000801b01ee03e443680c701aa0344098857509860cb4175856307860a4408c834310c601aa055c62f03a2038c0ca80f701f2213c06880f1027e104c1fe8a35015a0c541ce8357018a238417480170971002e015862f03b6074400180e30002006c2bf84f1032a072407b80f90016034425e813f01fa104c2bd8a3507f9000e015862f0002006c1a7858d003206541f4800307fa03842068413134219a406885870a22075c427800b01fa1312005c813001600cc4828467120501ce198839101fa0e0a00fc00b06f6007c210842a80570004015858c807306f40d981a6806f066405e81bf017227fc04e840b03e604dc0d3803d134a0e2a015c19f0032149401b801900be006c01583e900e500ae00c803703ae00e4015801b01c603e407b80c7015603ac09c80d9133e0e7406280f10bce1442078c8a106aa2232075c037003200e400d80e301ee031c055802b07360e2c075850d139e1372055c0ab09b100de015801900360fac55a818b1572001c01b8643081a2694334838b0b161604075c36709c214442c38579028a034c43d84c48057006401585248157121c278407388020ff417082db0816103424080c10edd00ae00c819f005600e601b81d7036206b41e5840d07f900de0038ad08057067c00c81d500560fac55c89b50c86162c171858106de14e2015c5110026017c27c81c91242247c43588fb103e08ec13f81f7014a010c019800b084e03fc17840278476091a00cc187111619141e58a62800f0fac1fe81d5081a2722001c3e913720c9a000c0ab004e000c015858d030e0fac55a818b1572103420a8401062627242c0899f10f213140ea8001072e01cc075801906a204bc3cd891311ea205448880e9074200e400388ba803323e444b8819122a245c48c8125014e00dc00c827f04660e94134828e80e7267c316836f00e602a651c851080e70b8c25a40178a0603f42af4001872e160421c80c502460004039801700320d5413f8891101a23bc4768037021e02a4228401791ce22a441a89891302005c01b810f01520a042284001818a10e41a983510002223a062c0c506a60d4446440eb8f2e03a42fe40c5818a2452055c027000600ac4cf80ab030e073c09e81370b0a15fc28783970b12130c07e83910f42245407580c586aa2332055c02b0006)) (q (ReplayFast.packedGroup 6 0x253c063809d009e139a04ec34d06ca081c298404180020db41bc80410979025628a851d1532144a042c001001a0214543853a810b0004003804b03c602c41b68379001a0214185809702460272042c99f00b6010c1cb854f094a013404240438666010c54c83470a5207ec54a404b8236133a021c49b15321272020c5b5153212d201cc4bd094a136428480810be90056006899f000228ec02080d314f2047c1b2834d065607140db81fb040e005c00a854306da14fa00bc0010b060db42bd4015800e09641c0826f074213742a9850d153612a2006c04b0072003400b80150a25005e01c8199002a28cc4cf8533000e04942938259096a005c24d4039801a04944cf800700020de401c85210332010c51984a88087160c2a182590982005e0148820801b0034092899f000e000400b804500aa012c021837909ba150c2c184c1095209640148a57049220da025c0150081010e00b8055008a076c0068125133e001c09f804309ba150c2c184c109520964014881d102e04340ad40438002001c1b68043095e12d425e815b04121cba021c125133e04cc010815702b6275c0858141018e071c0d884fd04361422010c4db099e124c12c80291039005e00a8041002e008404b80b1008611fc29a404387be0002010c0150082000401084a906f2126a020c001007214d41b6860d0a6100e6000837106f218342be4021800e00540008125133e005c1ef85350266149c29981e304b202c409b4017800213041bc84b5002b008c018400d824a267c00382e70c5e28ec02b81f7012a04fc0e8805f002a005c0108035001a16d4258849104b2072404088a2806b0794259402183860c2404f40178c5e00042868379014900564cf80010b060de4021400d81fa00542a184f504b207244824007801a0a7402580070c5e003414e80570002010429e80350972064c010855b06ee0da4295855d05b2008c23c8a41002e017c51480e10942221407c4021801a001c06a8020806b1fe4003400d800e1fe4006402580a6027a006c4c5006a0004003800d004a04040788131020614940c98001018a048401c8029022d00e63178039093e125c25389950bee12540638118824318bc29d854109fe068c2fb894f018e139c08cca07008a2a3208bc62f018a02a408b41038002001c006862f004a040407881310a7a128401480c5002e045a080c1c300a628a444e846309d628b44ca40f1804a02640128035001a001c31780c1018a03c420585f90a7a12e425080170ab2146401480b30ff903c61da8024818b267c0d74035804a106c1da813d004b0034003862f000203c44cf8a3b006a04fc04a81d100be02d41bc8043014a031400a8025096903160128512802b03f40998015100623ca052c62f004a13f2021c99f0a6600960118193141d005607e88f71126219c40788f304ae029402180250396072400a40b58a42143427a858314be130204aca3b027e267c31781811452013c2a184a90c5a13040148810809f0604000836d009e025405a8133018a03f447840c58c5e182428440b59476182425e4095933e18242bd404f8c12147201ac10101e1003606280b5008a00d4006404b8096001a01ac0070c5e000401a80950ab60da4027855d012e000c23c818a818b000401a89a3145902d601a8549142e09da04ac035000e0004055852b06e218242ae400d800e003417e804b818a035408c400d800200d408c856106f209f4103852a800f001c022804b012a016c05a82ff013a0bd40dc83cd001a0004081811d13ae0b0c280411d85861342081c001023a1374090837303f60d1c26b40a7814e0002006c05b05fe0bd41e68001006a02740818347081a17e418b800d0651040e02d82ff05ea0f3402281fb042a0d2406385c1057a282c04340ff800203fc29783710ae502d6003804509a629fc2698007008a056c05a80c5800204642b0836506da157205ac09509a6001c02d8045136e12e4066855b07ae267c2e180b4812b001c0228001053a134c04a855b06ee0da4295855d0046055c0a1815b09d6031c0c480e101ed025614e8007008a134c53f8021853a00041b2834d0aba0824010404b800e0004025809500b60a7408c856106f20db429586110ab902560038045000202ec04a8055018a0bd41488001137e28142a5404b800e0114000804b0176025402a85f9018b28b44fe85488097001c022805b07b20a7402084d3009604ec0608419060227e405ac9d70a05012e250853d0162293c25c40078096001a049c9f7010f0b0c163854a8097000414e8a870aad00d617e89a30bf1001e00384d3009600d4027c9a307f609e418580c08083000409282050ab60ddc2954035806a001c05880410ab2013c2ac88990639013e16380008083001c269804b08320b541808315064500d629e800709a602c42a4804f0942010401a84b880831284026886913ae13ac0208502809f001c2698001017628b402789b7018e264a027c001145a12e456389930ab6031c1b28aca809702c400081190ac20de41b6852b0aba008c54c83330a7a29e425c80310a9200d425080bb0ab228b417740358052024a018c2d904120952003c0070ac900861b8852a800f001c01084e1012e00040188035094a00e45534049827221e201cc29d0586127a01ac001133e0a7401a85510a9e05641b88aa70116) (ReplayFast.packedGroup 6 0x196200bc6290ca207243334011882629ca006c2f90629002e11a82290f91002611f897a800f0b8418840038fae08ec4be40018006002400080d506ca0082000c003001600041f7800900ba0034003801704ca04944d1801b148e07ec00885df00860b3c168854a8037001c000800300160fbc02e81251346267c1ce801b006204c41d8840b04f607ec573801080630004018837109362afc2964031894a2afc2b440178012005c010c0010b020dc429c401780420004006800300160fbc004805d0092291c0fd8017009612bc26384cd0926133c4ca8249144d005e1b280c7002e1382010c009000610c4000800d0006002c1f7800900ba0124003899f073a0ecc098801b03ba071c568853906e200e42bd401b8b960002004c00b0006267c00382e7004600240188021003610244e48151081a0a7c1e986028043000c00580090312267c06a85cf06ca17fa00dc00d03aa001c1738003004600240188189015600044cf801b002207ec1a3834d079e0f1c063817904aa21640318065132605f200dc0090046000c005800100620af4011899f010e10641298603075e0d6c1b283ed023a1b744ea4009800e002c0118003000200c400480990036021c1fa401b948e07ec043801194aa155a004c00d0046001c173800b000600240108131027200c40088001014e0c5401f8131133e021c1fa8365018e02a408a4011800e0b9c001899f015600d4000805f00b6004415e82df132a029c060801b0929008606a8193002b0d94548401180b62adc03b400983ae008c4cf862f0c7e00f40d881ad07960f3c20683470692082402d83b501da03943018a51049e01ea001c00b000215e41bb83690006002400884b3096a12f40cc813d004603e407d80e100d60362008c0030022054c06c8579019a0024000837706d2005428e8513004600840c48ab109c5008607b80e1090e138a00ac0030022054c06c8579019a00041bb800b033204f407d802301fe03d424384e480230024000857906ee002c00880ff0a2613340fb806b03220ea409e80e100d203e2008c0090006002c011801101b2132c0cc813d01f50046004800b000215e41b4862f0326003428e81b3006e13ec271814b109e0692006c3fb00150026000800b0af2000c0038021001a002400884b7095e005416b849109760c1405d82dc80230034004802300420004003800b0af2004410584db09a20f9c267827703f604744d54011958e03340aa83bf068607ec0ce8086801b000c01080d90002001c005857906ee0da407f84b5099a11e455880cd0a6613940aa815b026a062407081470292004445988b7117e04a412e80dc8013000c01080d90002001c005857906d2008c16c82050082003425e84af092216d423c8047097e096443b89c5025a013c004808113a6226c0c484b0809f056c404808f111100260038003001600042bc8369097a11e425f8259065e123419e80c9019e041422e82530012085c14d81f8801b001c005857900060084020820501b2003410584cf09b6124c014825904e20cf4404400d85b2008c0ed80cd02aa056c1df8045068607ec0ce800c808300042bc80030612015404f8097037202ec4df84d50976212c28240218c5e00842884037829a00da010c1930c5e00040ed80030af2002c00380c500420744020832f009e12c41f0814b039212241758920809f1fc407e86eb129e0e3c27383af009b102c13c4041897e13cc0e4860f129d00de07083ed0b8d00860a680210046064c0b780e107da05dc4e080f8804318bc00080030af20ddc00580ff096a13f423c853301fa1bac4a7838f09ca038457640038006002a00bc9cf0a21002e000800b01d50056000804d07810036060807f13c601da005c0070002267c0068015006e099400b85530b06130414a82590016065431684a9102e010426e8021022623dc09f883d017a0114517856c8083014c514883d0169008600a8017133e003401b80070b06096400589cf0a19002e26085530c5e00f426e805b095200a40054017806e267c00a800d00020db400b8041027e008456881c7098a042c2924021800e267c132862f007a0084000836d0096153c2788a830949008625784cb0266008201ec1b90079012e0eb81b1028221241b240418c5e29840e7863b07960f3c0e3839909f213842c085e301b60d7a00bc0070002005401b801704b20db4006804b00a2069c0c2804f0262010407e85f7070a0e1c06383a106560dfc1a54041808212f2027c00106da0de402780fd096a12f4011808581c203e2028c001001a005401b8017009604fc02780fd014d013e0038259070a0e8c47b404b950e1402020c99f034e0e64560403d913a00f200bc99f002e001c00685510002291c0fd82c314a900de4cf8001006e160c2a0801706f22a642994037806e150c0258535040e010413e83470a1a103c55e404b801a154c003800106e20b3c2be8a5506662a5a020c0370002150c003800d0aa60a5454c82070afa26641ee8331138e012a01bc015001a001c000837906da0104027854700a2021431781cf14c2012c01b83cf068e081c0218530810b13f454c850880a300041bc836d013a031c00381a101fa069c2fb813107460e0c19583bf068e06940d48207038e0204028849a809f00041bc801500820db409f80950266021405280fd0bee)))) (q (q (q (ReplayFast.packedGroup 6 0xe4439640df857a27da024c6d70e6a1cf402486fe817302e406d83670229036e186870681731c741b38714816b1c94186870e8163044c37740798dc607f436040698dda07f436240618b920dd42ea4053827618e2025c20d00d100be017804b045e09044a5402f92861ecc11a8940801b018405a818f00c2003401780db01de13b2017c00d01be014c0c7800d005e02e402f8078805b00b442881d880c30034058841700c102c6058800d01be107403040df81920b92058c00d00a61192042c6b10d020a2c34b40618172014c058404b8f6a08a43dc400d81920034016806a801b003406a80e901de063c0dd80b501ea053c1728ae700c201fc10680b5009600dc4c68973028a1a0a025c18f009501860dd80ef031e03d405a8ae705ca053c06a8061006e01fc106898d12e608a4111898480ff0354109827680c3063c074804b80c201aa018c03106a60d54497403191aa0d4446e400d801a26a41e7838d006100361fd818f0376003407a804b05ca2b9c035818f0096035404281228097061c06f807e801b063c0dd80e502ae056c00680bf03ce2b9c025815d00d6035407e8123806e0492006c15b0262048c00683248263056c0ab813082b7055c01882e50b761074058815d00c601ac072818f02b328d40bd4157830e01aa0aac39b071104ce0998618816f0e6c1c54069801614e2018c0310376064405b8069029f064420d81bb01de05540f689bb029e076200ec8b1114e20cc00e87c8816f00c405b8191037616941d4806d13ca04c65738001024902de0c8841b0376058c1e58a59016202fc172804a816306440dd80b703dd01a60b3806913fd012e4dd807a8063012c01881bb032202d4058813101ea03bc0b3806f000224e2058c191037602c42e781910062012c0ab80b505ca05a2058c031009602d406a80b10e621bec54486ac82a71bec0fe86d4816b06440dd840510c201bc1e58a1c8097063c01881bb016a012c06e80bf016e01140a981318592056205ac18f006206ec0ab8131016a059c02281538252056a05ac03102ae04c417280d5016a0492098c18f006228fc0c3826100fe04c435781530e8905a605a89388277167c32e83db0e1104960c789388163064400083ef037603bc07a80b0806304a40184117843a002a018c1db00610186017814d07da01840bd40fd87da275205ec691061a1a6205bc163027601d2013c6a90d65002e013800a81470dbc1ba872c8137045c3d78935046a24b201dc64d01fa16e2018c03b00961ad402581f10096064405f87030b4600c402289bc811b03f42de404b8376064407a841d087e0b8402580ef024900ee0c8803b0d6a1c943a482e515ce0a34499403b832210140c88a3f072a00ec1ca808d032216842378937051a164a046c0df072a023401dc09b032206ec43083cb02c601b40378063115e1ec4439803b014620a415280b6811b05a41898395032206ec11188610796058c036806f00c602f404681170d520c620b4c313032206ec0b483cb02c601bc0318223017a045c3594169882e06441fe415b937a1bea0acc6ad05821bea0abc1570d120afc349415785820b14372415382a60dd41b7872682ab01a45184153875a1b94544871082a30804540833e82930fa40cb414787720fc20a2c26704da20e206bc0d50326008c07d80d7027d050e37a86b7148a1a2209dc17300bd004e0098426813b16bc2d5809d05a216da09cc1ff0d6d04de4a887bf045e251a099c2010c2d04be10081ff0c9502ae1f780aa825b05fc1f680e1029a02940bb412980020fca07fc0ff0e6d04960c980bf00f9048e20e89d88103107405f808082430da4010411f842a095206bc1c101ad047632686230dda16e452f866482370b6403d411980ae187a013c0270f8a1f0c11f87cc822f174c3d5823b124d04561868704822707f4363410d86662b62085c22504a1041606a847a81570b44055410385be040611289b081ff0da439f40e781ce19e207ac41d146d03c616a80c081d704d405a40e7939a1a12050c68d01421a8206bc0d70b9d03760c881bb083a27ba06dc41d037e272a06cc3d114d5034e1e882b281a303544f540cf80a6053a02cc0590386120c1e88162819b05ac43a400b80161f6430a897e8197013c4b240c98376015c0f9400b94ca002c3e840c592ca254c1be890a817b24ec49682bb10e102ee32f83750c8d02d634e873115421d0a058c2e515ce24e2055c7210d2a1b9a004c22d001102a64b9898504522632053c5750a8a080c2aa408d915a2094046889e814b18bc0ea409f92ea243c1be896c813b0b3c16685ac800b24fc00288da81331d043a483670e7101de1bb8076812f1f94255409183fa0a1c16582ad063e02441394095881e17c41a5400b8466002a02ac30100a901060c680408117064c31240818606277203fc0e301f101de1f883b7149101961f4836501ce294202ec22504a5016e171801080ab0b4c158405187d20ccc1b28add15b1013e3a0874907221d1a025c16107960ffa024c32d10ad011e10082ac8087032c34581ff0d7100de01b8a6700860ddc1b887288087299c39a833914ce0eea020c2e307d6100201fc1c101a211ea01ec5d50b8a0a2c2d94039881609d2017c1bb005d00de34d86a50d3e1ac201ac335069500c604587e2804319bc32d81c90c6d006e31a866d0392) (ReplayFast.packedGroup 6 0xae00389a3001a074c015826101aa05841e7838d025217b41b280328057001c5128007001e00ac29c804b80460b7c08f402b8056001c00786f30582259c39c402b800e003c02580610056100c0384073907e0d14566814280e304a43a38703013217bc36d402b80c2001c007802b08e201cc063809900230d141a08a1f076e0efc35383f100e20042039c02b0046018454840718542080c0388a210d4e21fc30d40718da61a9c1f2861c8057012c0038403000e003c03080370a7204c4063802a80cf17b4167801680c3012c003800f001a26842038067025217b40e98539041a048c4158061018e03ac1a2406182ce05844608045028202fc48082ab02220ef4030833e8097001c007800d057a0b7c170807113420e341e7822102c601bc02540718a7204a4091807d14960dd405d80610cea297c31e400f85aa003a033c023023d00f609f830e80570d1401e834510fe048a008c87f0c51003e02b8072800f003407f800f04c200ac02e801100ce12144dc82bd078a0f2c1f483d5143a058417e8045018e001c03889bd023901c60e980b1025602f435789090bc216c2033c00f00ba098403386a301fe003c130802b00ce1cdc006801b00e2101c1ca81d30e2a047416580cd12bd019e015800f00ba0044038809100ce031c357813503f600e44cd409181fe003c0158071080e019c06380aa80e3003c02e826100e21a8c0078261005601c439b805d0022024415e80490e2a0a3418d80b9074e0336072873280e300ac07f800f001a01740088091072a074c03880c700920c44055812b017a009c4b140ab8bf61be439d8a770e7d029e0378a90812301340a4405d80462b54171805c8023003c130802b01fe00340e9820d014e031c0558011080e0e5403f806d0e6e1c5408e86cb08fa0a2c013895880db0e54106806d004e1abc4188949138a20fc135804306ce19ea036c06d0bf60cbc2cc87170286024436640ab801e098406686a3001a003c13080cd015626e41e58a1d00de0fa407f801b041a074c06140cd801e02ac15e80a7018e00ac07f80cd0d5e1a0c536868e819b26e41f483cb143a011406380b08187088c01740b18bf603d437c8201068502ae007826101561a8c00681d301fe003c130802b014e031c15e80b101561cdc10680798002251c03c89568157003c00680ff04c200ac05380c7057a02c410681d3015600044a38957107e2b3407340b18256006c055c06d077a0cbc055837506760a9c38040ab868a054409c40a7801e05841e580710801024e0958093003501fe053812a80e3059c037800f02c20f2c4dc800d027e03ea015c0ff00e200ac03f813080e3003c56a82e3080200441e381548057003c0158011080e02da033c16107961002015c0b1001e098407f820d001a01c451a8313043a00ac4d089b900cd01c6130820d015614e2033c0c703a6030c351802f00de01c403380e90fca0374066858e8187074c15e80c3005e17ec03780710fca1672061c6b30d3202f444186828127024c01040b1801a003c130801b025603fc4278501025e26b2055c16700de045a03ec2930df5014e32b86330e62052c083400f8b1a003c011800d01be030403e400f801e0354063800d01fe14e409485ed015602c402480530e7229ec38140b1801e02ac094800d0bda03fc06a853903a608340898ae70077251401d8906815704a400780d5018e0e341958001068215d201dc1530246049401d4077841a02ac4a2895500ee02c403cc28d00f1021e093844b07e1003e08a8121001a03fc0e98129026217b40b08141017e008c1138167008a021c0074033809e0e54009c5db1219003e462882d0f76241c15682a9001e00cc06181f5052e004a098c10f02c1048608a8161079e05040b38045001a03fc0e983490a7204a42f6838d017e04840248053020e2b9c0234121841a0494460882b128a0484480412583fa0804364412383fe080435d412182220272055c5a701560de443f411582c2059c02280ff057a0f3c0a089f7001a17b41c689bd017d044e07f82e4820f195c0d285c8817f02fc2de407786ee01dc0a886bc81ff00340e9805702c60f441e5812901fe025e2f68096811f02d418888a510ba20bc04785a281ff0b6c158840b07fd025e060809681fb03542e7409981fa026207ac3bd065a0aa437c40e1803604842f640dd819224d406cc229128d0326119822d128502fe37d81a50c9d029e00d8021005a024e196833f148a080409786170392198a040c395025217b4027892480e703640b1406d86820dd4021834280d704ac00d8021005a287a01ec1ff026500b6010836b003500763dd822f129900360c7803d001a0b7c06e8023017e020401680d5033603240ed8001042a049400e80a70586155a01ec62f000201ac01f81bb08f6063c4dd80e1009203d4049818700e60324063810700da013c01e404985fa17e201ec03d0091024e000809280db01b44ff40e187f60004035818700e602d418880f5031e024c1ca804f1279024e0c3814d0376063c4dd80c907da03840bd808700c624e2039c0c9012501b60368087127100f61d380ff007a195c39580730e6103fe41f834514d2287c10186f481fb03fc1b683730e5903d61fd806b030e032407a8001024a021e0438555057e15ba07ac1bb031e01ac4dd814d00c6056407080b681cb)) (q (ReplayFast.packedGroup 6 0x6c00680350a7201c410681d308f204a404680528027001c01a800d002206d40e981c1008a057c044820d0a72004c0378025002e00de10f8092804b14e410681d308f204a42f6800f0076009404e4013806e001c0228035001a06d40e9820d0a72005c027821f0025013e01a82e4806f001c0228035001a00440da81d3038211e430481290d6a08342f6800f0f66251c480824d055a01a201ac011006a010c4d1803680870b6c242403d80be030403a4037800e015c00681b503a6070c0948096806b004402b801b000e103c0e1840d0422015c006806b056a017c0788075005703bc1da401b81aa0d241e781648023003400381b50382006c008805d016e009a00ec0570235006e0088023001a001c0e0801b05be00f40af807a80370034003840d0292004406b801b03f607040e181b5003a031c4d081290e9217b402c871f0ce2167c2e880b303c1006e008805d001a001c0da81d3003600d40404017802e17b401582cd00c100d600d80b68057005c07081470bd9006e0068007038206d400d80278252175c09487470cc219dc52f864080370cdc003801b00220704011802701f20e241ad8250804f07a403b401d800e006c00881c1004601cc03b401b801a001c0e0801102be00f2008c5390056001c00880d5008600340da840d043e084c00d80271335004e00980670039009e0068007036a0044021821f01aa00ac109802705c2006e06381d30036020a015c01101aa001c0af8043004e06d4206800d006a00ac1698a7100a900ae1ca812903a600aa01ac027000e00440af80190c1500460138011000e1034170899a802725043d9823912890046021800d000e06d40e98011010227ac1098043011e015c0b240118086003400381b503a607040088129072a013c2f68012802301b40218007036a003401a8037011e059410f81d3008a00444a38951026e08ac037895c8087009c021807982521632036c007081e015c035c0d302c9019e122822b0f69006e00d85ed00ce0ddc0434027800e103c13c802680b304d40294027800e009c06a815f018e00340da81d30386016403f806b01320834036873700f21a8a04cc007004e03540af840f081a084409482b307920ff42c6407f836a003409481d3038610340a4809680b3001c01380d502be00340da81d3081e2684108808500fe087c02c408580320aca013c007081e09e4013407383d203ea038c5ed0036019c52e402b8bda00aa013c007081a01c40428007081a01c40a48073072a0704130800d036a074c02b820d005a028c35986af0b621a8c01380990531028e0068007036a1034038814904c2015c016820d03a6030c037899a80e7001c038840d00e6021645e816480e7001c038840d008a015c042868f00e6266a049caa30126250c1188940812708ac11e894a810b01c41308057041a001c00681b5081a052404281d30123088c0414085810a0594047c3cf02a9021602b802c80e3003400381b503a6070c207807102ca0f4409485ed05ea023a03bc05f00e901c60068007036a074c03b81290bda02141b28070810b04a41ca804f12b20214144874880ef27ac038c045001a001c0da81d30a72015c57382e50022083403b800f1289016629c820d0105009648088c1022220aa003c025113a001a021c4150291009600380cf000e003402c802508160e2c0948043158600040e985850bda0312021c007001a0164012838b02521fe418582ff08162b84000820f0be60984038814907fa024c1e48042811b2b9c1728945120e0804034407d865a0d62034c6fb011a193a021c1d3008627b4048404380d2010c051873680870dd41b586cf00861c64143894280d3251c4b280c500d22b3403e409183a6009c04889591292243434786a3159a099c0c185a88133252419e88c6812304ac0e980270d1e1a8c4e28949040619f2041c0830192250411f894a8107254406c895680b3001c02c830b004901660038059001a074c02f8083004a102c17f87f9012204a41ce81490b0a158c2a284c30a1e20ec27b4091934a11e4112403581aa00d202cc00711560162045c2ad05460a9a02cc00700b20244038c9b90796286a030c6550cd607243184059801a074c0038605025217b403089b100b101860068007112a0f3c045838d025217b430281d309da031c15e807100460b64029825103f60182038c1290c0a016629c821100b2003c03840918732001c0878894800f18bc003407d8e022a2c37e400b81b61c72001c00304961f743e7400980160024121807d12e208c44b5400b80de002a004c0a9001225bc119896880fb08f4115897e80e70af44de40478f7e255c11a895080670b8c176402d8036005c0958021005a0804521402b806e032a014c2e515ce0c4405a895a8023006c00b8067008d003e09181250de1001e3fc8007144a03f400389a3001a001c007802b020614e410681d3002204a402985ed024600a44158033018e01ca019c12302c223040a080bf1202044452685d08023001c0158011001e14e439c86f3059e0fd2008c00d0a72001c007820d0056074c03f8131018e0044014c37706d6048c41586d10b9a00a42cd402b800e003c025800d000e003c015803300a6083403e853880a704a42f6805280fb003409485ed000e003c0e9812300e300044a34061826a01f2019c3931539) (ReplayFast.packedGroup 5 0x88404d401587d2104c1fe88d7148e01941278050801f005c00a8419076a00044d180ed025215140078934802f267c55482e10c5500561b2899f0bb900160188004801b011c006894b04761ee2009c413110d004600088da801f24c41348826801b092c11987b48017002c10c80bc8007000c2ec4009825608640104007800e00340968010800f001c130800900220fac00a805700662ad41098038800f18bc003801b0252002400a80451346005c0078019009226f40094015801200440bf80148037006c00440198b2a288c2cb40138dbe232c374400f8c9e288c32940098012001e0c98a29000d00263178193001e002400383eb006500260048193000e04a400980450032103c17d82f9020a11ec0638023004a000450f40198012003c08185f88027064c004800f0232001c50380d5042a004c074810a8027064c00480071376103c006801c801f064c003800f07d6002421f83fd081617e2007c1290012064c0038013003208340078027000216141ce809e804f04a40c980070012004c00c838b071e000429b857f0aea0f8c10c807c803b0bd4052844c80330354082820f0129004e14e80098326001c00483eb0802064c0038009002600340a683eb00c602940bc40138326001c4dd840d156a0022007c00f014100260948193000e00fc00e8193000e002402080788013064c0038009157202da004c0d10026083400c8129043e002435a40198252064c00389bb0b1a103455a401380ae009c0c9800700320b64009402780ae064c00380d11376103c1088084804b1bdc36881df0e35008e3788a230e2500762c284ab0a1e130c2a281bd0ac5006e1838278802f0af40808ae6802b26ec2078278802704244dd40118326001e0098023000e035400a40078026008c00e80071346012a003c0070026008c008800d0386005c0af803c802f008c5484011800e06d400681c10022004c02e8479004d004e01a8013002e03544d18088802f003400381b50026289429c840f006a09e4106801703a6024400381b5001a004401a8013144a070400b8479134604a429c81d3001e08342ed89008027001c0098261005200d400889b90796006c0b280c7090a0af4207802504fa07ec351808b0d1d00a60038011002626e41e5801b02ca10340158007036a004c006840d0292098401a802d03a6103c014821304f500a6106821d005d009634c868f0d46077c341401b800e10340098149002212140af80a6802f01c429c4013801a001c0da8035002e004c0e98129009200a200bc1290bd9004e0098007002e06d400d800d006a14e4038820d03a6013c01b4017800e06d40e080110026))) (q (q (ReplayFast.packedGroup 4 0x740098027003e0002013c029009a009a00ec02b00230044000401b8e3a003439f4011804200bc110801d0022006c496401d805e0884494801d1271007e00f85708007000c03c4013802601e2017c40700f100b6171807880570b8403c402987d201e2013c3fd00f1009616d80788047067c03c402180ba01e2000c0011269007e0068576802f01e400982231259005600a87a7002a005c496401980f20fa40864017802e249a00ac019002a00743d5401980321eba003c0071355006600c8934803b08cc29c401b846214e200cc2350a71005e1258538802b08ec29c4011849214e2007c23f0a71003614685388017086429c400986d614e2003c2010a71000e001800f0625000e02d84110826000c00380ed015a0ff2003c411000e2ae400a80e3033e03da003c41301de03cc0f540038826005411180030822067c53783c7069203bc495800f082202f42098007002e29ba003ca1501da266a001c411027a2ae40eb819f001e104410b841307fa0f1c1a480ef00b60f241f78339073e000c17b800d017a0072001c41108260ff41e38855001e001c09e8ab9042e0d24077804300b6005407180090bd206ac001801b017a00640084003842e002c001401d905e1ef400f89608037184c2c885e515061a1a00cc93b06aa24aa00bc3e907f2) (ReplayFast.packedGroup 2 0x94003834d03f6008400182bd000215c400689ab0e01001e0088025003a0084003800b001e1bcc00480170ae2007c380400f803a00842b8800f0026007e00680008027007c39b400f8042001c005801700220af44d5800f0001001e008802d0026004415e872d004a001c37c401f80220af400340138042)) (q (ReplayFast.packedGroup 1 0x1c0008333068e000c05780108007001c0008009003203a400a4001844200040038009001603a4001801d0736001400d400b84460052004c01d0022) (ReplayFast.packedGroup 0 0x230042)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15400 : (runProg 6 (evenMask 217) (s15400,get4 s15400 0) p15400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h104 h107 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u43 := (R (R (R u69 (R Z4620 u63 63) 69) u107 107) u127 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s15400 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6936 u28 28) u70 70),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1726,(R Z3121 u116 116),Z5401⟩,⟨⟨Z609,(R (R Z7301 u77 77) u101 101),Z609,Z609⟩,(R u7 Z1992 7),Z3800,Z5661⟩,⟨⟨Z1038,(R Z7652 u85 85),Z1038,Z1038⟩,(R u126 Z2386 126),(R u69 Z4384 69),(R (R Z5787 u63 63) u127 127)⟩,⟨⟨(R u76 Z1423 76),(R Z7826 u104 104),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R u69 (R Z4708 u63 63) 69) u127 127),Z6790⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z6995 u28 28) u70 70) u101 101),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R (R (R Z1815 u67 67) u97 97) u107 107),Z3321,Z5466⟩,⟨⟨(R u7 Z707 7),(R Z7363 u77 77),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2138,(R u69 Z4092 69),Z5696⟩,⟨⟨(R (R Z1128 u70 70) u118 118),(R (R Z7735 u28 28) u101 101),(R (R Z1128 u70 70) u118 118),(R (R Z1128 u70 70) u118 118)⟩,Z2487,(R u69 Z4460 69),Z5850⟩,⟨Z1447,Z2884,(R (R Z5055 u63 63) u127 127),(R Z6828 u85 85)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z7058 u28 28) u77 77),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1831,Z3441,(R (R Z5508 u63 63) u127 127)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z7531,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,(R u43 Z2244 43),(R u69 Z4244 69),Z5732⟩,⟨⟨Z1235,Z7769,Z1235,Z1235⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R u69 Z4540 69),(R (R Z5868 u63 63) u127 127)⟩,⟨(R u126 Z1544 126),(R u57 Z2947 57),(R (R Z5291 u63 63) u127 127),Z6855⟩⟩,⟨⟨⟨(R u76 Z574 76),(R (R Z7178 u28 28) u77 77),(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1894 u5 5),Z3545,(R (R Z5586 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),Z7602,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u76 Z2287 76),(R (R u69 (R Z4312 u63 63) 69) u127 127),(R (R Z5767 u63 63) u127 127)⟩,⟨⟨Z1336,(R Z7794 u116 116),Z1336,Z1336⟩,(R Z2662 u116 116),(R u69 Z4640 69),(R Z6752 u85 85)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z3022 57),Z5355,(R Z6890 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z6953 u70 70) u101 101),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1752,(R u126 (R u121 Z3157 121) 126),(R (R Z5414 u63 63) u127 127)⟩,⟨⟨Z652,(R (R Z7314 u77 77) u101 101),Z652,Z652⟩,Z2042,Z3868,Z5668⟩,⟨⟨(R Z1047 u5 5),(R Z7657 u85 85),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u126 Z2393 126),(R u69 Z4404 69),Z5833⟩,⟨⟨(R u84 (R u76 Z1428 76) 84),Z7831,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R (R Z2766 u101 101) u118 118),(R u69 Z4724 69),Z6810⟩⟩,⟨⟨⟨Z267,(R (R Z7000 u28 28) u70 70),Z267,Z267⟩,Z1819,Z3353,(R (R Z5472 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z7382 u77 77),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R u69 Z4112 69),(R (R Z5701 u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R Z7750 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2506 u104 104),(R u69 Z4476 69),Z5854⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z2900 u54 54) u64 64) u184 184),Z5247,(R (R Z6842 u28 28) u101 101)⟩⟩,⟨⟨⟨Z450,(R Z7067 u77 77),Z450,Z450⟩,Z1835,Z3469,(R (R Z5531 u63 63) u127 127)⟩,⟨⟨Z873,(R Z7571 u85 85),Z873,Z873⟩,(R u43 Z2250 43),(R u69 Z4260 69),Z5741⟩,⟨⟨(R u57 Z1245 57),Z7775,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2608 u116 116) u118 118),(R u69 Z4560 69),(R (R Z5872 u63 63) u127 127)⟩,⟨Z1554,(R u121 Z2956 121),Z5301,(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u76 Z583 76),(R (R Z7232 u85 85) u101 101),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1928,Z3644,(R (R Z5631 u63 63) u127 127)⟩,⟨⟨(R u84 Z999 84),(R (R Z7621 u101 101) u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2310,(R u69 Z4332 69),Z5772⟩,⟨⟨Z1341,Z7799,Z1341,Z1341⟩,Z2668,(R u69 Z4656 69),(R Z6759 u104 104)⟩,⟨Z1646,(R u121 Z3046 121),(R (R Z5362 u63 63) u127 127),(R (R Z6896 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z6972 u28 28) u70 70) u85 85),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1761 u66 66) u97 97),(R u126 (R Z3210 u118 118) 126),Z5447⟩,⟨⟨Z663,(R Z7331 u77 77),Z663,Z663⟩,Z2083,(R u69 Z4056 69),(R (R Z5686 u63 63) u127 127)⟩,⟨⟨Z1082,(R (R Z7667 u85 85) u101 101),Z1082,Z1082⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R u69 (R Z4420 u63 63) 69) u127 127),Z5839⟩,⟨⟨(R u76 Z1432 76),(R Z7849 u116 116),(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2826,Z4997,Z6815⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z7008 u70 70),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1823,Z3382,(R (R Z5493 u63 63) u127 127)⟩,⟨⟨Z758,(R Z7466 u116 116),Z758,Z758⟩,Z2185,(R u69 Z4196 69),Z5705⟩,⟨⟨Z1182,(R (R (R Z7757 u28 28) u101 101) u116 116),Z1182,Z1182⟩,(R u57 Z2518 57),(R u69 Z4496 69),Z5858⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z2926 u116 116) u118 118),(R (R Z5257 u63 63) u127 127),(R Z6847 u28 28)⟩⟩,⟨⟨⟨(R Z461 u12 12),(R Z7076 u101 101),(R Z461 u12 12),(R Z461 u12 12)⟩,(R (R Z1867 u104 104) u116 116),Z3500,(R (R Z5550 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),Z7587,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2259,(R u69 Z4276 69),Z5745⟩,⟨⟨(R u121 Z1274 121),(R Z7780 u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2619,(R u69 Z4576 69),(R (R Z6719 u70 70) u85 85)⟩,⟨(R (R Z1600 u79 79) u87 87),(R u121 Z2963 121),Z5308,(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u76 Z590 76),(R (R Z7255 u28 28) u116 116),(R u76 Z590 76),(R u76 Z590 76)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3661,Z5648⟩,⟨⟨(R u84 Z1010 84),(R (R Z7633 u28 28) u85 85),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z2342 u101 101),(R u69 Z4352 69),Z5777⟩,⟨⟨Z1378,(R (R Z7810 u104 104) u116 116),Z1378,Z1378⟩,Z2674,(R (R u69 (R Z4672 u63 63) 69) u127 127),(R Z6766 u77 77)⟩,⟨Z1657,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5375,(R (R Z6919 u70 70) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6981 u70 70) u85 85),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u43 Z1773 43),(R u126 Z3304 126),Z5458⟩,⟨⟨(R (R Z700 u70 70) u77 77),(R (R Z7343 u28 28) u77 77),(R (R Z700 u70 70) u77 77),(R (R Z700 u70 70) u77 77)⟩,(R u57 (R u43 Z2095 43) 57),(R u69 Z4072 69),(R (R Z5692 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z7681 u85 85) u104 104),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2463,(R u69 Z4440 69),Z5844⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z2875 u87 87) u103 103) u127 127),Z5047,(R Z6821 u85 85)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z7023 u70 70) u101 101),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1827,Z3390,Z5504⟩,⟨⟨(R u76 Z796 76),(R Z7503 u85 85),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u43 Z2198 43),(R u69 Z4224 69),Z5714⟩,⟨⟨(R u84 Z1221 84),(R (R Z7764 u28 28) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2560,(R (R u69 (R Z4512 u63 63) 69) u127 127),(R (R Z5862 u63 63) u127 127)⟩,⟨(R u126 Z1536 126),(R u57 Z2940 57),Z5271,(R Z6851 u104 104)⟩⟩,⟨⟨⟨Z485,(R Z7122 u101 101),Z485,Z485⟩,Z1879,Z3517,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z7594 u28 28),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,(R u76 Z2283 76),(R u69 Z4296 69),(R (R Z5751 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7790 u104 104),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2634 u179 179),(R u69 Z4624 69),(R Z6728 u70 70)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R u126 (R u121 Z2997 121) 126),Z5317,(R (R Z6876 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u76 Z595 76),(R Z7294 u77 77),(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R (R (R Z1974 u70 70) u101 101) u104 104) u118 118),Z3668,Z5653⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z7642 u85 85),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u126 Z2377 126),(R (R u69 (R Z4368 u63 63) 69) u127 127),(R (R Z5782 u63 63) u127 127)⟩,⟨⟨Z1390,(R Z7822 u101 101),Z1390,Z1390⟩,Z2683,(R (R u69 (R Z4692 u63 63) 69) u127 127),(R Z6772 u77 77)⟩,⟨(R Z1680 u161 161),Z3107,Z5390,(R (R Z6923 u70 70) u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6937 u70 70),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1729,(R Z3123 u116 116),(R (R Z5402 u63 63) u127 127)⟩,⟨⟨Z615,(R (R Z7308 u77 77) u85 85),Z615,Z615⟩,(R u7 Z1993 7),Z3823,(R (R Z5662 u63 63) u127 127)⟩,⟨⟨Z1041,(R Z7653 u85 85),Z1041,Z1041⟩,(R u126 Z2388 126),(R u69 Z4392 69),(R (R Z5788 u63 63) u127 127)⟩,⟨⟨(R u84 Z1425 84),Z7827,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R u69 Z4712 69),Z6803⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z6997 u28 28) u70 70),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R (R (R Z1816 u67 67) u103 103) u107 107),Z3326,Z5467⟩,⟨⟨(R u7 Z710 7),(R (R Z7364 u77 77) u101 101),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2145,(R u69 Z4100 69),(R (R Z5697 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z7738 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2501 u104 104),(R u69 Z4464 69),(R (R Z5851 u63 63) u127 127)⟩,⟨Z1461,Z2885,(R (R Z5056 u63 63) u127 127),(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7059 u77 77),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1832,Z3443,Z5521⟩,⟨⟨(R u1 Z817 1),Z7532,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u43 Z2245 43),(R u69 Z4248 69),Z5736⟩,⟨⟨(R u57 Z1239 57),(R Z7771 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R u69 Z4544 69),Z5869⟩,⟨(R u126 Z1545 126),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5294,Z6856⟩⟩,⟨⟨⟨(R u76 Z576 76),(R Z7179 u77 77),(R u76 Z576 76),(R u76 Z576 76)⟩,(R Z1895 u5 5),Z3546,Z5598⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z7612 u101 101),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,(R u76 Z2288 76),(R u69 Z4320 69),Z5768⟩,⟨⟨Z1337,Z7795,Z1337,Z1337⟩,(R Z2663 u116 116),(R u69 Z4644 69),Z6755⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 (R u43 Z3032 43) 57),Z5356,(R (R Z6891 u28 28) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6964 u70 70),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1755,(R u126 Z3202 126),(R (R Z5417 u63 63) u127 127)⟩,⟨⟨Z653,(R (R Z7322 u28 28) u77 77),Z653,Z653⟩,Z2044,(R u69 Z3898 69),Z5669⟩,⟨⟨(R Z1049 u5 5),(R (R Z7658 u85 85) u116 116),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u126 Z2394 126),(R u69 Z4408 69),(R (R Z5834 u63 63) u127 127)⟩,⟨⟨(R u84 Z1429 84),(R (R Z7842 u101 101) u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2769 u85 85) u101 101) u118 118),(R (R u69 (R Z4728 u63 63) 69) u127 127),Z6811⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7001 u70 70),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1820,Z3359,(R (R Z5487 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z7449 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R u69 Z4116 69),Z5702⟩,⟨⟨(R u7 Z1143 7),(R Z7751 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2507,(R u69 Z4484 69),Z5855⟩,⟨(R Z1495 u85 85),(R (R (R Z2902 u54 54) u64 64) u184 184),Z5248,(R (R Z6843 u28 28) u104 104)⟩⟩,⟨⟨⟨Z457,(R Z7070 u85 85),Z457,Z457⟩,Z1837,Z3470,Z5532⟩,⟨⟨Z881,(R (R Z7572 u85 85) u101 101),Z881,Z881⟩,Z2253,(R u69 Z4264 69),(R (R Z5742 u63 63) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z7777 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2611 u118 118),(R u69 Z4564 69),(R Z6714 u70 70)⟩,⟨Z1555,(R u121 Z2957 121),(R (R Z5302 u63 63) u127 127),(R Z6863 u101 101)⟩⟩,⟨⟨⟨(R u76 Z584 76),(R Z7248 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1931,Z3645,(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R u84 Z1002 84),(R Z7622 u101 101),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2313,(R u69 Z4340 69),(R (R Z5773 u63 63) u127 127)⟩,⟨⟨Z1358,(R Z7801 u116 116),Z1358,Z1358⟩,Z2669,(R u69 Z4660 69),Z6760⟩,⟨Z1653,(R u121 Z3048 121),Z5371,(R Z6900 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6973 u70 70) u85 85),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1762 u66 66) u97 97),(R u126 Z3301 126),Z5449⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z7332 u77 77) u85 85),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u57 (R u43 Z2086 43) 57),(R u69 Z4060 69),Z5689⟩,⟨⟨Z1088,(R (R Z7668 u85 85) u104 104),Z1088,Z1088⟩,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R u69 Z4424 69),Z5841⟩,⟨(R u84 (R u76 Z1434 76) 84),Z2852,(R (R Z5001 u63 63) u127 127),Z6817⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7014 u70 70) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1824,Z3384,Z5497⟩,⟨⟨Z774,(R Z7491 u28 28),Z774,Z774⟩,Z2187,(R u69 Z4204 69),(R (R Z5706 u63 63) u127 127)⟩,⟨⟨Z1197,(R (R Z7759 u28 28) u104 104),Z1197,Z1197⟩,(R u121 Z2535 121),(R u69 Z4500 69),(R (R Z5859 u63 63) u127 127)⟩,⟨(R u126 Z1530 126),(R (R (R Z2927 u104 104) u116 116) u118 118),Z5266,Z6848⟩⟩,⟨⟨⟨(R u76 Z478 76),(R Z7077 u104 104),(R u76 Z478 76),(R u76 Z478 76)⟩,(R (R Z1869 u104 104) u116 116),Z3501,Z5570⟩,⟨⟨(R u84 Z903 84),(R Z7588 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2280,(R u69 Z4284 69),(R (R Z5746 u63 63) u127 127)⟩,⟨⟨Z1288,(R (R Z7785 u101 101) u116 116),Z1288,Z1288⟩,Z2620,(R u69 Z4580 69),(R Z6720 u70 70)⟩,⟨(R (R Z1602 u79 79) u127 127),(R u121 Z2964 121),(R (R Z5309 u63 63) u127 127),Z6868⟩⟩,⟨⟨⟨(R u76 Z592 76),(R Z7256 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3663,(R (R Z5649 u63 63) u127 127)⟩,⟨⟨(R u84 Z1013 84),(R Z7634 u85 85),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z2345 u77 77) u101 101),(R u69 Z4356 69),(R (R Z5778 u63 63) u127 127)⟩,⟨⟨Z1379,(R Z7813 u116 116),Z1379,Z1379⟩,Z2677,(R u69 Z4676 69),(R (R Z6767 u77 77) u85 85)⟩,⟨Z1658,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5378,(R (R (R Z6920 u70 70) u77 77) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6983 u70 70),Z141,Z141⟩,Z1788,(R u126 Z3305 126),Z5459⟩,⟨⟨(R Z701 u77 77),(R (R (R Z7356 u28 28) u77 77) u101 101),(R Z701 u77 77),(R Z701 u77 77)⟩,(R u57 Z2100 57),(R u69 Z4076 69),Z5693⟩,⟨⟨(R (R (R Z1125 u70 70) u85 85) u118 118),(R Z7693 u28 28),(R (R (R Z1125 u70 70) u85 85) u118 118),(R (R (R Z1125 u70 70) u85 85) u118 118)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R u69 Z4448 69),Z5845⟩,⟨(R u84 Z1438 84),(R (R (R Z2876 u87 87) u103 103) u127 127),Z5049,(R Z6822 u85 85)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7037 u77 77),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1828,Z3413,(R (R Z5505 u63 63) u127 127)⟩,⟨⟨(R u76 Z797 76),(R Z7505 u85 85),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u43 Z2207 43),(R u69 Z4228 69),Z5715⟩,⟨⟨Z1223,(R (R Z7766 u28 28) u116 116),Z1223,Z1223⟩,Z2563,(R u69 Z4516 69),(R (R Z5865 u63 63) u127 127)⟩,⟨(R u126 Z1539 126),(R u57 Z2941 57),Z5273,Z6852⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z7127,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1885,Z3519,(R (R Z5580 u63 63) u127 127)⟩,⟨⟨Z917,(R (R Z7595 u28 28) u116 116),Z917,Z917⟩,(R u76 Z2284 76),(R u69 Z4300 69),(R (R Z5752 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7791,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2658,(R u69 Z4628 69),Z6731⟩,⟨Z1606,(R u126 (R u121 Z2998 121) 126),Z5320,Z6878⟩⟩,⟨⟨⟨(R u76 Z596 76),(R (R Z7295 u77 77) u85 85),(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R (R Z1975 u70 70) u101 101) u118 118),Z3670,Z5658⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z7643 u28 28) u85 85),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u126 Z2380 126),(R u69 Z4372 69),Z5784⟩,⟨⟨Z1391,(R Z7823 u104 104),Z1391,Z1391⟩,(R Z2692 u20 20),(R u69 Z4696 69),(R (R Z6773 u77 77) u101 101)⟩,⟨Z1712,(R Z3118 u116 116),Z5395,(R (R (R Z6926 u70 70) u77 77) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6940 u70 70) u101 101),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1749,(R u126 (R u121 Z3155 121) 126),(R (R Z5407 u63 63) u127 127)⟩,⟨⟨(R Z620 u5 5),(R Z7309 u77 77),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u7 Z1995 7),Z3854,Z5665⟩,⟨⟨(R Z1044 u5 5),(R (R Z7654 u85 85) u101 101),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u126 Z2390 126),(R u69 Z4396 69),(R (R Z5827 u63 63) u127 127)⟩,⟨⟨(R u76 Z1426 76),(R Z7828 u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R u69 Z4716 69),(R Z6806 u85 85)⟩⟩,⟨⟨⟨Z263,(R (R Z6998 u28 28) u70 70),Z263,Z263⟩,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3351,Z5469⟩,⟨⟨(R u7 Z716 7),(R Z7367 u77 77),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2151,(R u69 Z4104 69),Z5699⟩,⟨⟨(R u7 Z1137 7),(R Z7740 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2502 u104 104),(R (R u69 (R Z4468 u63 63) 69) u127 127),(R (R Z5852 u63 63) u127 127)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z2897,Z5215,Z6830⟩⟩,⟨⟨⟨Z440,(R (R Z7062 u77 77) u101 101),Z440,Z440⟩,Z1833,Z3445,Z5524⟩,⟨⟨(R u1 Z823 1),Z7535,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u43 Z2247 43),(R (R u69 (R Z4252 u63 63) 69) u127 127),Z5739⟩,⟨⟨(R u57 Z1242 57),Z7772,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R u69 Z4548 69),(R (R Z5870 u63 63) u127 127)⟩,⟨(R u126 Z1546 126),(R u121 Z2954 121),Z5296,(R Z6858 u104 104)⟩⟩,⟨⟨⟨(R u76 Z579 76),(R Z7185 u77 77),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1924,Z3613,Z5611⟩,⟨⟨(R u84 Z997 84),(R Z7613 u104 104),(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z2289 u107 107),(R u69 Z4324 69),Z5770⟩,⟨⟨Z1338,(R Z7796 u116 116),Z1338,Z1338⟩,(R Z2664 u116 116),(R (R u69 (R Z4648 u63 63) 69) u127 127),Z6756⟩,⟨Z1634,(R u57 Z3033 57),Z5358,(R Z6892 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6970 u70 70),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1759 u97 97),(R u126 Z3203 126),(R (R Z5442 u63 63) u127 127)⟩,⟨⟨Z654,(R Z7323 u77 77),Z654,Z654⟩,Z2047,(R u69 Z3906 69),Z5670⟩,⟨⟨Z1077,(R Z7659 u85 85),Z1077,Z1077⟩,(R u43 Z2402 43),(R u69 Z4412 69),(R (R Z5836 u63 63) u127 127)⟩,⟨⟨(R u76 Z1430 76),(R (R Z7844 u104 104) u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R (R Z2770 u85 85) u101 101) u118 118),(R (R u69 (R Z4732 u63 63) 69) u127 127),(R Z6812 u101 101)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7005 u70 70),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1821,Z3372,Z5490⟩,⟨⟨(R u7 Z723 7),(R Z7450 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R u69 (R Z4120 u63 63) 69) u127 127),Z5703⟩,⟨⟨(R u7 Z1145 7),(R (R Z7752 u28 28) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2509 57),(R u69 Z4488 69),(R (R Z5856 u63 63) u127 127)⟩,⟨(R (R Z1497 u77 77) u85 85),(R (R (R Z2904 u54 54) u64 64) u184 184),Z5251,(R Z6845 u28 28)⟩⟩,⟨⟨⟨Z459,(R Z7072 u28 28),Z459,Z459⟩,Z1838,Z3471,Z5545⟩,⟨⟨Z882,(R Z7577 u85 85),Z882,Z882⟩,Z2254,(R u69 Z4268 69),Z5743⟩,⟨⟨(R u121 Z1265 121),Z7778,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2612 u116 116) u118 118),(R u69 Z4568 69),(R (R Z6715 u70 70) u77 77)⟩,⟨Z1558,(R u121 Z2961 121),Z5305,(R Z6864 u104 104)⟩⟩,⟨⟨⟨(R u76 Z585 76),(R (R Z7251 u28 28) u101 101),(R u76 Z585 76),(R u76 Z585 76)⟩,Z1937,Z3649,(R (R Z5642 u63 63) u127 127)⟩,⟨⟨(R u84 Z1007 84),(R Z7626 u104 104),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R u69 Z4344 69),Z5775⟩,⟨⟨(R (R Z1363 u28 28) u155 155),(R (R Z7806 u101 101) u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2671,(R u69 Z4664 69),Z6761⟩,⟨Z1654,(R u121 Z3059 121),(R (R Z5372 u63 63) u127 127),(R (R Z6901 u70 70) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6975 u70 70) u85 85),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1763 u66 66) u97 97),(R u126 Z3302 126),Z5452⟩,⟨⟨Z691,(R (R (R Z7333 u28 28) u77 77) u85 85),Z691,Z691⟩,(R u57 Z2089 57),(R u69 Z4064 69),Z5690⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7672 u85 85),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R u69 Z4428 69),(R (R Z5842 u63 63) u127 127)⟩,⟨(R u84 Z1435 84),(R (R Z2872 u103 103) u127 127),Z5019,(R (R Z6819 u28 28) u85 85)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7021 u70 70),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1825,Z3385,(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R Z779 u12 12),Z7492,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2188,(R u69 Z4208 69),(R (R Z5707 u63 63) u127 127)⟩,⟨⟨(R Z1205 u20 20),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2538 121),(R u69 Z4504 69),Z5860⟩,⟨(R u126 Z1533 126),(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R Z5267 u63 63) u127 127),Z6849⟩⟩,⟨⟨⟨(R u76 Z479 76),Z7081,(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R Z1870 u104 104) u116 116),Z3505,(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z7590 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u76 Z2281 76),(R u69 Z4288 69),Z5748⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7787 u104 104),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2623,(R u69 Z4584 69),(R (R Z6721 u28 28) u70 70)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R u126 (R u121 Z2992 121) 126),Z5310,(R Z6871 u101 101)⟩⟩,⟨⟨⟨(R u76 Z593 76),Z7258,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R (R Z1971 u101 101) u104 104) u118 118),Z3665,Z5650⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z7636 u85 85),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R Z2346 u77 77) u101 101),(R u69 Z4360 69),Z5779⟩,⟨⟨Z1384,(R Z7817 u116 116),Z1384,Z1384⟩,Z2678,(R u69 Z4688 69),(R Z6770 u77 77)⟩,⟨(R u1 Z1668 1),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5380,(R (R Z6921 u70 70) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z6986 u70 70) u101 101),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u126 Z3306 126),Z5462⟩,⟨⟨(R (R Z702 u70 70) u77 77),(R (R Z7358 u28 28) u77 77),(R (R Z702 u70 70) u77 77),(R (R Z702 u70 70) u77 77)⟩,(R u121 Z2115 121),(R u69 Z4080 69),Z5694⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u118 118),Z7717,(R (R (R Z1126 u70 70) u85 85) u118 118),(R (R (R Z1126 u70 70) u85 85) u118 118)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R u69 Z4452 69),(R (R Z5846 u63 63) u127 127)⟩,⟨(R u76 Z1439 76),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z5050 u63 63) u127 127),(R (R Z6823 u85 85) u101 101)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7055 u77 77),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1829,Z3425,Z5506⟩,⟨⟨Z800,Z7513,Z800,Z800⟩,Z2242,(R u69 Z4236 69),(R (R Z5716 u63 63) u127 127)⟩,⟨⟨(R u84 Z1226 84),(R Z7767 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2576,(R u69 Z4524 69),Z5866⟩,⟨(R u126 Z1541 126),(R u57 Z2945 57),Z5275,Z6853⟩⟩,⟨⟨⟨(R Z514 u12 12),Z7142,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1888,Z3521,Z5582⟩,⟨⟨(R Z940 u20 20),(R Z7596 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2285,(R u69 Z4304 69),Z5761⟩,⟨⟨Z1322,(R Z7792 u116 116),Z1322,Z1322⟩,(R Z2660 u116 116),(R u69 Z4632 69),Z6745⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z3020 57),(R (R Z5326 u63 63) u127 127),(R Z6881 u116 116)⟩⟩,⟨⟨⟨(R u76 Z597 76),(R (R Z7297 u28 28) u77 77),(R u76 Z597 76),(R u76 Z597 76)⟩,(R (R (R Z1976 u70 70) u104 104) u118 118),Z3689,Z5659⟩,⟨⟨Z1032,(R (R Z7648 u28 28) u85 85),Z1032,Z1032⟩,(R u126 Z2382 126),(R u69 Z4376 69),(R (R Z5785 u63 63) u127 127)⟩,⟨⟨Z1421,(R Z7824 u104 104),Z1421,Z1421⟩,Z2735,(R u69 Z4700 69),(R Z6776 u77 77)⟩,⟨Z1723,(R Z3119 u116 116),(R (R Z5396 u63 63) u127 127),(R (R Z6934 u70 70) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z6950 u70 70),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1750,(R u126 (R u121 Z3156 121) 126),Z5413⟩,⟨⟨(R Z621 u5 5),(R (R Z7310 u28 28) u77 77),(R Z621 u5 5),(R Z621 u5 5)⟩,Z2041,Z3866,Z5667⟩,⟨⟨(R Z1046 u5 5),(R Z7656 u85 85),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u126 Z2391 126),(R u69 Z4400 69),(R (R Z5831 u63 63) u127 127)⟩,⟨⟨Z1427,(R Z7830 u116 116),Z1427,Z1427⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R u69 (R Z4720 u63 63) 69) u127 127),Z6809⟩⟩,⟨⟨⟨Z265,(R (R (R Z6999 u28 28) u70 70) u116 116),Z265,Z265⟩,Z1818,Z3352,Z5471⟩,⟨⟨(R u7 Z719 7),(R (R Z7375 u77 77) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R u69 Z4108 69),Z5700⟩,⟨⟨(R u7 Z1139 7),(R (R Z7749 u28 28) u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2505 u104 104),(R u69 Z4472 69),Z5853⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z5221 u63 63) u127 127),(R Z6841 u28 28)⟩⟩,⟨⟨⟨Z446,(R (R Z7063 u77 77) u104 104),Z446,Z446⟩,Z1834,Z3446,Z5530⟩,⟨⟨Z864,Z7538,Z864,Z864⟩,(R u43 Z2248 43),(R u69 Z4256 69),Z5740⟩,⟨⟨(R u57 Z1244 57),(R Z7774 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2607 u116 116) u118 118),(R (R u69 (R Z4552 u63 63) 69) u127 127),(R (R Z5871 u63 63) u127 127)⟩,⟨Z1553,(R u121 Z2955 121),(R (R Z5297 u63 63) u127 127),Z6860⟩⟩,⟨⟨⟨(R u76 Z581 76),(R Z7227 u85 85),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1925,Z3642,(R (R Z5616 u63 63) u127 127)⟩,⟨⟨(R u84 Z998 84),Z7617,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2295,(R u69 Z4328 69),Z5771⟩,⟨⟨Z1340,(R Z7798 u104 104),Z1340,Z1340⟩,Z2667,(R u69 Z4652 69),(R Z6758 u101 101)⟩,⟨Z1640,(R u57 (R u43 Z3034 43) 57),Z5361,(R (R Z6895 u70 70) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6971 u70 70) u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1760 u66 66) u97 97),(R u126 Z3209 126),Z5444⟩,⟨⟨Z657,(R Z7325 u77 77),Z657,Z657⟩,Z2053,(R u69 Z3966 69),(R (R Z5671 u63 63) u127 127)⟩,⟨⟨Z1079,(R (R Z7665 u85 85) u116 116),Z1079,Z1079⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),(R u69 Z4416 69),(R (R Z5837 u63 63) u127 127)⟩,⟨⟨(R u84 Z1431 84),(R (R Z7846 u104 104) u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2825,Z4960,Z6814⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z7006 u70 70),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1822,Z3373,Z5492⟩,⟨⟨(R u7 Z725 7),(R Z7452 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2177,(R u69 Z4192 69),(R (R Z5704 u63 63) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R Z7753 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2512 57),(R u69 Z4492 69),Z5857⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R (R Z2925 u104 104) u116 116) u118 118),Z5256,(R (R Z6846 u28 28) u116 116)⟩⟩,⟨⟨⟨Z460,Z7073,Z460,Z460⟩,Z1846,Z3498,Z5549⟩,⟨⟨Z884,Z7581,Z884,Z884⟩,Z2256,(R u69 Z4272 69),Z5744⟩,⟨⟨(R u121 Z1268 121),Z7779,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2613,(R u69 Z4572 69),(R Z6716 u70 70)⟩,⟨Z1580,(R u121 Z2962 121),(R (R Z5306 u63 63) u127 127),Z6866⟩⟩,⟨⟨⟨(R u76 Z587 76),(R Z7254 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3651,(R (R Z5646 u63 63) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z7631,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R u69 Z4348 69),Z5776⟩,⟨⟨Z1373,(R Z7808 u104 104),Z1373,Z1373⟩,Z2672,(R u69 Z4668 69),(R Z6764 u77 77)⟩,⟨Z1655,Z3071,Z5374,(R (R Z6918 u70 70) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1765,(R u126 Z3303 126),Z5454⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R (R Z7342 u77 77) u85 85),(R (R Z699 u70 70) u77 77),(R (R Z699 u70 70) u77 77)⟩,(R u57 Z2093 57),(R u69 Z4068 69),Z5691⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z7677 u85 85) u101 101),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2454,(R u69 Z4432 69),Z5843⟩,⟨(R u76 Z1436 76),(R (R Z2874 u87 87) u103 103),Z5040,(R Z6820 u85 85)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z7022 u70 70) u101 101) u104 104),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1826,Z3386,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R Z783 u12 12),(R (R Z7502 u28 28) u85 85),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u43 Z2194 43),(R u69 Z4216 69),Z5713⟩,⟨⟨(R u84 Z1219 84),(R (R Z7762 u28 28) u104 104),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2544 121),(R u69 Z4508 69),(R (R Z5861 u63 63) u127 127)⟩,⟨(R u126 Z1535 126),(R u57 Z2939 57),Z5270,(R Z6850 u101 101)⟩⟩,⟨⟨⟨(R u76 Z482 76),(R Z7107 u85 85),(R u76 Z482 76),(R u76 Z482 76)⟩,Z1874,Z3506,Z5575⟩,⟨⟨Z908,(R (R Z7591 u28 28) u101 101),Z908,Z908⟩,Z2282,(R u69 Z4292 69),Z5750⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z7789 u104 104) u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2632,(R (R u69 (R Z4588 u63 63) 69) u127 127),(R Z6722 u70 70)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R u126 (R u121 Z2996 121) 126),(R (R Z5312 u63 63) u127 127),(R Z6875 u104 104)⟩⟩,⟨⟨⟨(R u76 Z594 76),Z7262,(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R (R (R Z1973 u70 70) u101 101) u104 104) u118 118),Z3666,(R (R Z5652 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z7637 u85 85) u101 101),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R Z2347 u77 77) u101 101),(R u69 Z4364 69),Z5781⟩,⟨⟨Z1389,(R (R Z7821 u101 101) u116 116),Z1389,Z1389⟩,Z2680,(R (R Z4689 u63 63) u127 127),(R Z6771 u77 77)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5381 u63 63) u127 127),(R (R (R Z6922 u28 28) u70 70) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u12 12),(R (R Z6992 u28 28) u70 70),(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3319,(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R (R Z7359 u28 28) u77 77),(R (R Z703 u70 70) u77 77),(R (R Z703 u70 70) u77 77)⟩,(R (R (R Z2131 u73 73) u97 97) u107 107),(R u69 Z4084 69),Z5695⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u118 118),(R Z7734 u28 28),(R (R (R Z1127 u70 70) u85 85) u118 118),(R (R (R Z1127 u70 70) u85 85) u118 118)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R u69 Z4456 69),Z5848⟩,⟨(R u84 (R u76 Z1440 76) 84),Z2878,Z5052,(R Z6826 u85 85)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z7056 u77 77) u85 85),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1830,Z3427,(R (R Z5507 u63 63) u127 127)⟩,⟨⟨(R u76 Z803 76),(R (R Z7525 u28 28) u101 101),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u43 Z2243 43),(R u69 Z4240 69),(R (R Z5731 u63 63) u127 127)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R (R Z7768 u28 28) u116 116),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R u69 Z4536 69),(R (R Z5867 u63 63) u127 127)⟩,⟨(R u126 Z1542 126),(R u57 Z2946 57),Z5285,(R Z6854 u116 116)⟩⟩,⟨⟨⟨(R (R (R (R Z545 u67 67) u73 73) u79 79) u107 107),(R Z7173 u77 77),(R (R (R (R Z545 u67 67) u73 73) u79 79) u107 107),(R (R (R (R Z545 u67 67) u73 73) u79 79) u107 107)⟩,(R Z1893 u5 5),Z3524,Z5584⟩,⟨⟨Z943,Z7597,Z943,Z943⟩,(R u76 Z2286 76),(R u69 Z4308 69),Z5766⟩,⟨⟨Z1331,Z7793,Z1331,Z1331⟩,(R Z2661 u116 116),(R u69 Z4636 69),(R Z6748 u77 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 (R u43 Z3021 43) 57),Z5353,(R (R Z6889 u70 70) u85 85)⟩⟩,⟨⟨⟨(R u76 Z598 76),(R Z7298 u77 77),(R u76 Z598 76),(R u76 Z598 76)⟩,(R u7 Z1990 7),Z3756,Z5660⟩,⟨⟨Z1034,(R (R Z7649 u28 28) u85 85),Z1034,Z1034⟩,(R u126 Z2384 126),(R u69 Z4380 69),Z5786⟩,⟨⟨(R u84 Z1422 84),(R (R Z7825 u104 104) u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2738,(R u69 Z4704 69),(R Z6781 u85 85)⟩,⟨Z1724,Z3120,Z5399,(R Z6935 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15400 ok15400)
