import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 936831191234428950) (lf 57349)) (node (lf 2885984291) (lf 1008906378532012060) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 981901273039798330) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942032) (lf 1103503966308384816) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 106507) (lf 3416479) (lf 7010555471708161441828) (lf 106507)) (node (lf 15637815433) (lf 125352782102556) (lf 15637815433) (lf 15637815433)) (node (lf 5436448843) (lf 9150539933640156676168) (lf 5436448843) (lf 5436448843)) (node (lf 136904835915977) (lf 7674521149379438624776) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1543675923) (lf 98964502642699) (lf 999906875724726340) (lf 1543675923)) (node (lf 3691421747) (lf 981883680853540916) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 9150593984532266614870) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 1044909887320539144) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 1117009264881107028) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956063) (lf 105565330604086) (lf 69823350956063) (lf 69823350956063)) (node (lf 52232909905947) (lf 1103469879568367636) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 8559964871516177481748) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597573) (lf 3539285) (lf 720660607472500762) (lf 1597573)) (node (lf 55528894275619) (lf 900825483422728220) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 123153758814266) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859747) (lf 16442392646) (lf 1859747) (lf 1859747))) (node (node (lf 112711552835717) (lf 9328607260) (lf 882796792335859750) (lf 112711552835717)) (node (lf 3288703013) (lf 9150404810258172526636) (lf 3288703013) (lf 3288703013)) (node (lf 990906280989769868) (lf 136352864600136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 130857051963562) (lf 7231844327605877866504) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 29139004465171) (lf 1116992772475125814) (lf 1044946171204403274) (lf 29139004465171)) (node (lf 169328347742228) (lf 109963242962996) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531272257522401300) (lf 136354072559706) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007229) (lf 6124985642184786214924) (lf 2007229) (lf 2007229))) (node (node (lf 1279039888305635348) (lf 14630469643) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 8265096208204882935862) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853205) (lf 1103496267982045206) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 747678907909849108) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 936833390794637338) (lf 2483134469)) (node (lf 125905692565637) (lf 954875276826345500) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 8265060184905422045248) (lf 48933166948361) (lf 48933166948361)) (node (lf 1099004218327990436) (lf 5460866824533992112136) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433739) (lf 136348502523932) (lf 882802288686039088) (lf 1433739)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 9150611993433217990732) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 747672309632122888) (lf 679987) (lf 679987))) (node (node (lf 5838659603) (lf 136348770959418) (lf 5838659603) (lf 5838659603)) (node (lf 12819292327) (lf 119858847760436) (lf 12819292327) (lf 12819292327)) (node (lf 103367511432038939215151174) (lf 1117019159881777254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 6272586616372495335436) (lf 3293443) (lf 3293443))) (node (node (lf 10805829783) (lf 15435874315) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 125356540198966) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451407) (lf 1103475378200330276) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391797) (lf 1044916484390305812) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8191237162221244547104) (lf 1105927)) (node (lf 11879637157) (lf 14362001436) (lf 11879637157) (lf 11879637157)) (node (lf 127556839309448) (lf 981890280339488832) (lf 127556839309448) (lf 127556839309448)) (node (lf 135805726941351) (lf 666607516339306504) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 819754097556504628) (lf 1044939574134489150) (lf 5435957257)) (node (lf 16040452267) (lf 136350985551916) (lf 16040452267) (lf 16040452267)) (node (lf 114912724066449) (lf 8412724220483030745172) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007221) (lf 792708307113869320) (lf 2007221) (lf 2007221))) (node (node (lf 2214780937) (lf 981894678989979720) (lf 2214780937) (lf 2214780937)) (node (lf 34638576050203) (lf 954863182198292534) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 1103503963624030216) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 8560145011103226118156) (lf 3162383) (lf 3162383))) (node (node (lf 4362346525) (lf 98959939239964) (lf 4362346525) (lf 4362346525)) (node (lf 117111478853827) (lf 1116998268757737530) (lf 117111478853827) (lf 117111478853827)) (node (lf 1004422578034032798) (lf 1103492970520854566) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277119) (lf 8191075027137100775446) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 1071939182068809750) (lf 548869)) (node (lf 6644097059) (lf 100064014286876) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167501956) (lf 1117009263874179130) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214564843680) (lf 134702925660222) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1155211) (lf 3441023) (lf 8560145024297365651492) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 1032220) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 8265123239698251857992) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016101) (lf 8781325793804024987656) (lf 16712016101) (lf 16712016101))) (node (node (lf 10134659219) (lf 900819990092513334) (lf 999910174259494982) (lf 10134659219)) (node (lf 3959873587) (lf 98964502691892) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1026938371241181270) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264484952) (lf 936823495189987336) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85232590957989897410068490) (lf 981902375839809622) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 8265042165009354391606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224209946) (lf 1103478675661520916) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 7010456383720266088468) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3359067) (lf 6272640667264605274138) (lf 1204363)) (node (lf 10773348923200854310916) (lf 981890277923356700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 15435874362) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778806341) (lf 134703731114058) (lf 6778806341) (lf 6778806341))) (node (node (lf 139271) (lf 112159246352412) (lf 909818390100131878) (lf 139271)) (node (lf 97318390292621) (lf 11543199788) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 116561923440716) (lf 5436465227) (lf 5436465227)) (node (lf 200117827764268) (lf 720650713075810312) (lf 200117827764268) (lf 200117827764268))) (node (node (lf 5704687637) (lf 112155286781963) (lf 1044957166320730200) (lf 5704687637)) (node (lf 12685058197) (lf 918833288486420532) (lf 12685058197) (lf 12685058197)) (node (lf 1098999269653364932) (lf 9150612004428334268512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884563640414) (lf 7231790286609372577804) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 8412679167994082541622) (lf 17248559295) (lf 17248559295)) (node (lf 14832804045) (lf 1103503964831989786) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 7010555462912068419604) (lf 3195179) (lf 3195179)))) (node (node (node (lf 78582687194285503361908741) (lf 3457383) (lf 7010510433512864399392) (lf 78582687194285503361908741)) (node (lf 10846928735012479320070) (lf 1117004865827602460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 9150503900445091135552) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616135) (lf 7010393326728413020168) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695879) (lf 819749699509993516) (lf 999895880608301104) (lf 1695879)) (node (lf 3154468903) (lf 8265105209906579554348) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 136353133035596) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 8560036922513145774088) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546408279781031942) (lf 9329164346) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16577388695) (lf 123157382692916) (lf 16577388695) (lf 16577388695)) (node (lf 135804653068439) (lf 1103464381204840456) (lf 135804653068439) (lf 135804653068439)) (node (lf 3457285) (lf 6272613637970259607564) (lf 3457285) (lf 3457285))) (node (node (lf 12819095707) (lf 126453166358630) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 136351656640566) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195735) (lf 134701180829732) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522869) (lf 999880487445659668) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3506547) (lf 87966836375584) (lf 581639)) (node (lf 1450151) (lf 1026940568519524380) (lf 1450151) (lf 1450151)) (node (lf 50033081278531) (lf 1008911878103760960) (lf 50033081278531) (lf 50033081278531)) (node (lf 1108013067185963174) (lf 8191020976244990836744) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 9731940489) (lf 954862086109429812) (lf 8191291221909447508030) (lf 9731940489)) (node (lf 1450033) (lf 7527091336166825705524) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 125358553464916) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 7674701293364533772296) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959253) (lf 1117002667811340360) (lf 5972959253) (lf 5972959253)) (node (lf 1414164371814563866) (lf 1026920777309962294) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120901719) (lf 1103469879031496716) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 936825694213242892) (lf 3293455) (lf 3293455))) (node (node (lf 6510092321) (lf 954862082686615580) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182403) (lf 1026930672914726970) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332689952801) (lf 1103509463195516966) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 747680006213517334) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 1044917583902081046) (lf 548875)) (node (lf 15235063971) (lf 116553870163996) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 1117010363385823290) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 1103503967247908926) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 105562176487435) (lf 999889283538681892) (lf 1155085)) (node (lf 11611234467) (lf 98967589650476) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 981894678385999944) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040878283) (lf 7010456377123196321800) (lf 16040878283) (lf 16040878283))) (node (node (lf 10403111059) (lf 1026920779659116598) (lf 999913472794427462) (lf 10403111059)) (node (lf 12282388643) (lf 7896071253637961613364) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 14362329174) (lf 14698569923) (lf 14698569923)) (node (lf 17249018103) (lf 1044909887320686600) (lf 17249018103) (lf 17249018103))) (node (node (lf 119857371897994) (lf 1026938372113596502) (lf 119857371897994) (lf 119857371897994)) (node (lf 105565935550622) (lf 900819989488533558) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245066907) (lf 1103496267847827476) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 7674566191972782178324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3539291) (lf 765696604954247194) (lf 1597587)) (node (lf 99517413499043) (lf 1116998268757737500) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 136347898544186) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139018789) (lf 1103503968455868496) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647215) (lf 117656804573212) (lf 8560289140584953397286) (lf 647215)) (node (lf 103915728511117) (lf 105564659515436) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 117661435084876) (lf 5302214727) (lf 5302214727)) (node (lf 1648378493358686254) (lf 7010501413119470108680) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 98966046916740) (lf 123154631229498) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653250196) (lf 136354475212896) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249018081) (lf 666609716570521612) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375612447) (lf 1035953267949748324) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 963870384271835190) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690034767) (lf 1103489671583268896) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 855765298966937620) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 792721501253402656) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1026937269984591900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485861384) (lf 9150539929242110165056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 56631493189671) (lf 5534689829625983565832) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7600842271574581133446) (lf 981879286095626284) (lf 1044931877553242160) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 119858310889516) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 8412679184486756958292) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 7453250292487068925960) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 12886007872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499317) (lf 9150611980239078457396) (lf 1499317) (lf 1499317)) (node (lf 135254360342678) (lf 1103475376321282056) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178761) (lf 7010501415318493364236) (lf 3178761) (lf 3178761))) (node (node (lf 14966841503) (lf 16644137080) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715075) (lf 918839882200645690) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025162911) (lf 1103503965503078436) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473719) (lf 7010456384819777716246) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3408249) (lf 936836689329520672) (lf 1122313)) (node (lf 1908903) (lf 119855223881756) (lf 1908903) (lf 1908903)) (node (lf 120410416455883) (lf 1035933475868033088) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 6051207670890045292552) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715081) (lf 1026919680147488820) (lf 8560289153779092930622) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 8412535051706494795828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229187940496) (lf 136353669906516) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 882780298453483528) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261056275651919880) (lf 13691314252) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12685058221) (lf 100064014319670) (lf 12685058221) (lf 12685058221)) (node (lf 66526426865737) (lf 1103478675124649996) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 5903633724897170210836) (lf 3227927) (lf 3227927))) (node (node (lf 105563922088080) (lf 12080021532) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 954875276826345530) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457250336) (lf 1103503965905731626) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 792716002487304214) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 6051252716781923729434) (lf 1106053)) (node (lf 12013887651) (lf 125351036928028) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1117012562409111610) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1103509465208782916) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 98965106622492) (lf 855775194571587622) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 8486529204579442917448) (lf 121510062301381) (lf 121510062301381)) (node (lf 15973761226) (lf 8191047997842755108872) (lf 15973761226) (lf 15973761226))) (node (node (lf 14161240211) (lf 12214919222) (lf 130849266401350) (lf 14161240211)) (node (lf 29140480991253) (lf 105565196386356) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522516036) (lf 9150593986731289870426) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2105589) (lf 5534689831825006821388) (lf 2105589) (lf 2105589))) (node (node (lf 18143888236557) (lf 1117010364661170262) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 999920078253801626) (lf 1103473178237517846) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227941) (lf 7674584206371291693076) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3375457) (lf 8191237158922709663770) (lf 872488965)) (node (lf 15369347237) (lf 1026930672914726940) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 900825487046672448) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909316706469) (lf 134706147213400) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302673) (lf 125353386082332) (lf 93464394514474) (lf 1302673)) (node (lf 846773498580123788) (lf 112161729380396) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 123158993305676) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 738665111585325064) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 954862087049461892) (lf 1138746) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512780695877238806) (lf 117659824472116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 136354743648356) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 5682272791614206427148) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 15301959780) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 8412724203990356328502) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825498701911) (lf 134700912541728) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260721) (lf 882786896731209748) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 8191210140623480274976) (lf 11074183301)) (node (lf 15503581351) (lf 116556688949276) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 963875881829974080) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608643239) (lf 6124985639985762959368) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473613) (lf 11543085067) (lf 8560172060188781084734) (lf 3288473613)) (node (lf 12819243183) (lf 125355869110316) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 8265123246295321624660) (lf 114912858317001) (lf 114912858317001)) (node (lf 1108019663920054450) (lf 7010555456314998652936) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7896026205551422750854) (lf 105562176995392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581237) (lf 12080627764) (lf 1581237) (lf 1581237)) (node (lf 48934106603593) (lf 134699301781512) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 7010555458514021908492) (lf 3326217) (lf 3326217))) (node (node (lf 4362346527) (lf 136348771008632) (lf 4362346527) (lf 4362346527)) (node (lf 97926681115943860034904130) (lf 1008911876090232890) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8265145767599913156766) (lf 1103478676869480486) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3440955) (lf 6493974572352735019030) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490004101) (lf 3506553) (lf 1071944679627096096) (lf 13490004101)) (node (lf 1908901) (lf 1117015860944044060) (lf 1908901) (lf 1908901)) (node (lf 14698520779) (lf 112163608428616) (lf 14698520779) (lf 14698520779)) (node (lf 1621353597059760200) (lf 7010438362724686807048) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14027071633) (lf 12080734260) (lf 999906875724578884) (lf 14027071633)) (node (lf 12953460909) (lf 864790088797077556) (lf 12953460909) (lf 12953460909)) (node (lf 5704933443) (lf 119861129461846) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 8560172030501967134728) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437673631771) (lf 1008922873824018516) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356244511) (lf 7896071254737473241142) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288969) (lf 134699570364428) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 675621312663830548) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453079184) (lf 864791188308672540) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289221) (lf 13690830906) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025113761) (lf 134701986136112) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211591) (lf 8191210135125922136086) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 82469278236694) (lf 90117)) (node (lf 6644080675) (lf 1026920777309929500) (lf 6644080675) (lf 6644080675)) (node (lf 8412634141899923931268) (lf 1008922871206674490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 1103509463866605616) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 221195) (lf 3359103) (lf 8560081973902582349860) (lf 221195)) (node (lf 1908873) (lf 15435874332) (lf 1908873) (lf 1908873)) (node (lf 44535388921869) (lf 8265105225299742343240) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016103) (lf 675614716802023432) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812111379) (lf 98965375664180) (lf 1044942872669519940) (lf 1812111379)) (node (lf 3959857203) (lf 1008905279020417076) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 1008923972731666518) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 1071931485487415304) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 1117009265149542484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 9150449851752004452406) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 6051225691885624573972) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3359063) (lf 720660608680460314) (lf 1204359)) (node (lf 55528894341157) (lf 918839882200645660) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 15301640250) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 134705073340486) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 105562176487452) (lf 936839987327451174) (lf 774698310208405636)) (node (lf 3288702989) (lf 819749698637578284) (lf 3288702989) (lf 3288702989)) (node (lf 990904631520952460) (lf 13422805064) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 827469) (lf 720650711867850760) (lf 827469) (lf 827469))) (node (node (lf 3557007381) (lf 100064618856502) (lf 999913472794493008) (lf 3557007381)) (node (lf 12685058227) (lf 8265060178308352278580) (lf 12685058227) (lf 12685058227)) (node (lf 121510330785989) (lf 14630764634) (lf 121510330785989) (lf 121510330785989)) (node (lf 1810621) (lf 6272559594774731063308) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635340) (lf 1117012563684425818) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575613) (lf 116560447045686) (lf 12953575613) (lf 12953575613)) (node (lf 14832853197) (lf 134700241453078) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 6494019607249497178132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 1044919782925336602) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 981896874993221660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 8412634137495366893632) (lf 57729259970569) (lf 57729259970569)) (node (lf 1099005867796758692) (lf 5534653800828964536328) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1695883) (lf 136348770959388) (lf 882802289893998640) (lf 1695883)) (node (lf 3288719399) (lf 116559775957036) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1026932873683042380) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 7674593206973476683784) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3691241495) (lf 8456192007) (lf 3691241495) (lf 3691241495)) (node (lf 12819292311) (lf 9150566944242804670516) (lf 12819292311) (lf 12819292311)) (node (lf 103367511432038939215151126) (lf 16644030584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 15436177510) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1026920779055136822) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418639) (lf 1103478676735262756) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424565) (lf 909808494495481876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3359091) (lf 8560172043696106668064) (lf 73735)) (node (lf 1368229) (lf 1117010363385823260) (lf 1368229) (lf 1368229)) (node (lf 127557309112456) (lf 8412724209487914467392) (lf 127557309112456) (lf 127557309112456)) (node (lf 1108016365787996386) (lf 7453151213295266594824) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 3288604689) (lf 98965375107124) (lf 1071961172301365310) (lf 3288604689)) (node (lf 12819226791) (lf 11543756844) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 123159530176596) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 7231979435594699227144) (lf 2023543) (lf 2023543))) (node (node (lf 5972959255) (lf 1008916276754251848) (lf 5972959255) (lf 5972959255)) (node (lf 32439015923739) (lf 963870381587251254) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288983) (lf 1103509461182251016) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 76971720097804) (lf 3211535) (lf 3211535))) (node (node (lf 6509830173) (lf 864790088797028380) (lf 6509830173) (lf 6509830173)) (node (lf 125907571876035) (lf 105561572507706) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 1103496269055787046) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 8560009908611962896406) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286727) (lf 3260747) (lf 909809594007109654) (lf 286727)) (node (lf 11208532131) (lf 105557411708956) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 116556688949306) (lf 47833655337027) (lf 47833655337027)) (node (lf 1153045214430625952) (lf 1103492972131467326) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1269899) (lf 3506559) (lf 936838887815823396) (lf 1269899)) (node (lf 10994466657705893576714) (lf 136347898544156) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436448781) (lf 8412697192288196706376) (lf 5436448781) (lf 5436448781)) (node (lf 15638241481) (lf 5903651732698609958920) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403094675) (lf 918834388602028086) (lf 1044946171204288582) (lf 10403094675)) (node (lf 12282405043) (lf 7379562419573154644020) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 126458199326806) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161192) (lf 8191291192222633558024) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120407194820755) (lf 1008923973335646294) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251522628260181950494) (lf 8412616117599299239990) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558295504352788506) (lf 1103486372243030036) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 693635712381304852) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3391835) (lf 747682206444732442) (lf 1335435)) (node (lf 11611185315) (lf 1008911876090232860) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 126452293746746) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778806309) (lf 1103503968053215306) (lf 6778806309) (lf 6778806309))) (node (node (lf 253969) (lf 116553869918215) (lf 936839987864404006) (lf 253969)) (node (lf 103915460059301) (lf 1116987273641410604) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 9150539935839179931724) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 8191075019440519381000) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 116557561364538) (lf 1071984262045827160) (lf 46732801187861)) (node (lf 12148056213) (lf 8043735278220454035508) (lf 12148056213) (lf 12148056213)) (node (lf 1098999269653364884) (lf 1026943868799320160) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884563640382) (lf 666609715362562060) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846491) (lf 1117015862219309152) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 8486466144289054965814) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008927827197329612) (lf 1103472079396962336) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244331) (lf 7674638249566820237332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 747685504979615776) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 112158642372636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 7896161332227578953792) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029942616103) (lf 7453115184498247565320) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433759) (lf 954857688062918700) (lf 909823887658270768) (lf 1433759)) (node (lf 4228243499) (lf 8412679162496524402732) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 13691240524) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 8781397851398063046664) (lf 2007219) (lf 2007219))) (node (node (lf 100615985488019) (lf 963875882433953856) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 9150593965840568942644) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830145746) (lf 1103469878763061256) (lf 135254830145746) (lf 135254830145746)) (node (lf 3514795) (lf 7010483400919983849484) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 16643981319) (lf 14966579355) (lf 14966579355)) (node (lf 1017928978064244931) (lf 12214845494) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025195727) (lf 1103492970386636836) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 1044916484390453268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3539315) (lf 999887084515278880) (lf 1122439)) (node (lf 11879637129) (lf 1035947767908483100) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 125357211287616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365787996326) (lf 8559955857719852957704) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10805715085) (lf 954862086377865268) (lf 999903577189843006) (lf 10805715085)) (node (lf 35737416605713) (lf 7822239241346715402292) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 9150611997831264501844) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 855758701897170952) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972860937) (lf 963882479503720524) (lf 5972860937) (lf 5972860937)) (node (lf 1414162721943142426) (lf 1035927976698921014) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287332425) (lf 1103472078054785036) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 999876089399148556) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293649) (lf 981883680853491740) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747322053) (lf 13422362682) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332287299617) (lf 1103512761730449446) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440961) (lf 747680007421476886) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 1071939182068957206) (lf 286739)) (node (lf 11476983971) (lf 117653516009500) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 117656200593466) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 1103509464806129726) (lf 1876195) (lf 1876195))) (node (node (lf 24740957921293) (lf 117656804573195) (lf 1044925280483475492) (lf 24740957921293)) (node (lf 783720904639398026) (lf 9150395803058917769260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301387) (lf 8412724213885960978504) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040878251) (lf 693629114103578632) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 1044949469739221062) (lf 12013723795)) (node (lf 12282388627) (lf 8043645206227906461748) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1117010363788755030) (lf 14698569875) (lf 14698569875)) (node (lf 16712130793) (lf 1071931485487562760) (lf 16712130793) (lf 16712130793))) (node (node (lf 119857170497674) (lf 1035945571099918422) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935485086) (lf 7822338321638029361206) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245001371) (lf 134700107235348) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 720657310145576980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3211615) (lf 792718202718519322) (lf 1597603)) (node (lf 125905692565667) (lf 105561572507676) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 7822320312737077985344) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1103509466014089296) (lf 6778560549) (lf 6778560549))) (node (node (lf 81605370723245044590002182) (lf 119852807454727) (lf 8781650069469870669862) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 864785694911365164) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 9150548943038434689100) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538181550126) (lf 738665110377365512) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 116558232961156) (lf 475143) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437260579116744491030) (lf 954862085505450036) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 15033417824) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 8191020978444014092300) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080595991) (lf 15301640199) (lf 2080595991) (lf 2080595991)) (node (lf 12953460897) (lf 119858981978166) (lf 12953460897) (lf 12953460897)) (node (lf 69825498701915) (lf 134700912394272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 8191210134026410508308) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 855771894828744736) (lf 10000375941)) (node (lf 11745419427) (lf 1035944469373550620) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035269) (lf 954868682575216704) (lf 128107132035269) (lf 128107132035269)) (node (lf 61029808136231) (lf 5682263782215928414216) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187857) (lf 1008900883859898412) (lf 1071953475720118320) (lf 1187857)) (node (lf 7449600047) (lf 8412724198492798189612) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 117661971955796) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 765686709349597192) (lf 1859795) (lf 1859795))) (node (node (lf 963857191810515078) (lf 12885426187) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581239) (lf 1026919679543509044) (lf 1581239) (lf 1581239)) (node (lf 135254830145686) (lf 1103478674856214536) (lf 135254830145686) (lf 135254830145686)) (node (lf 3211529) (lf 8560027917512914272268) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104918) (lf 1106046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 954868679756480570) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245099727) (lf 1103509463061299236) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522871) (lf 693636810684973078) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899020805) (lf 3424633) (lf 8560226086891635212320) (lf 4899020805)) (node (lf 15637733513) (lf 1026943867054456860) (lf 15637733513) (lf 15637733513)) (node (lf 13893214411) (lf 136352327729216) (lf 13893214411) (lf 13893214411)) (node (lf 57731273498697) (lf 6124994647185017716744) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456905) (lf 1035926879402246196) (lf 8781695118660283990078) (lf 11879456905)) (node (lf 1369129474381430800) (lf 100067638165556) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728595) (lf 14228111444) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7453367386077380771848) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261056276323024904) (lf 13690830859) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105565801316524) (lf 7379562420672666271798) (lf 105565801316524) (lf 105565801316524)) (node (lf 5973385289) (lf 1103486371706159116) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 6051207677487115059220) (lf 3277079) (lf 3277079))) (node (node (lf 123156108132496) (lf 1116991671687872540) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111478853765) (lf 963882476215304250) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401054597152) (lf 1103509463463952426) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195205) (lf 792716003695263766) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 6272613645666841002010) (lf 1138821)) (node (lf 15235113123) (lf 475164) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 119855223881786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 1103512763743715396) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 98965375057948) (lf 8560145025396877279270) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 125357748158536) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973761194) (lf 8559982879317617229832) (lf 15973761194) (lf 15973761194))) (node (node (lf 7748434236364146507923) (lf 12214255627) (lf 1044957166320730182) (lf 7748434236364146507923)) (node (lf 169328347856932) (lf 9150449850652492824628) (lf 169328347856932) (lf 169328347856932)) (node (lf 1531272257522515988) (lf 125358956118106) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2105565) (lf 5682263784414951669772) (lf 2105565) (lf 2105565))) (node (node (lf 15944730714125) (lf 117656804900950) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 9150503894947532996662) (lf 35738356162593) (lf 35738356162593)) (node (lf 990912328639266970) (lf 1103478675795738646) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162407) (lf 738671708655091732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 84668301492250) (lf 1409359877)) (node (lf 12148056197) (lf 13422362652) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 7822338327135587500096) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474179749) (lf 1103509466953613406) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433745) (lf 125353654517788) (lf 855780690921766960) (lf 1433745)) (node (lf 846771849111306380) (lf 9150503889449974857772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 9150593979034708475980) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 8191093033839028895752) (lf 974931) (lf 974931))) (node (node (lf 116560313360516) (lf 136347495383047) (lf 116560313360516) (lf 116560313360516)) (node (lf 11437512784544503480342) (lf 963869284760207412) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641470487) (lf 15301853284) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 5903633720499123699724) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 1117018060974129252) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 123157516910646) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69825498701903) (lf 1103503965234642976) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309873) (lf 936830091722801172) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8560145022098342395936) (lf 13221666949)) (node (lf 15503646887) (lf 981902372551442460) (lf 15503646887) (lf 15503646887)) (node (lf 127557309112516) (lf 8412697187890150195264) (lf 127557309112516) (lf 127557309112516)) (node (lf 135805726957799) (lf 6493920521460625080328) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 1116987274648551468) (lf 936853181466984510) (lf 5435957261)) (node (lf 16040468655) (lf 9150611975841031946284) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 119860995244116) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040053) (lf 7231916385199915925512) (lf 2040053) (lf 2040053))) (node (node (lf 2214780949) (lf 105562445430848) (lf 2214780949) (lf 2214780949)) (node (lf 2039989) (lf 1116991672091082804) (lf 2039989) (lf 2039989)) (node (lf 66526426882133) (lf 1103492968507588616) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 8560081960708442816524) (lf 3178765) (lf 3178765))) (node (node (lf 6509830175) (lf 11543085084) (lf 6509830175) (lf 6509830175)) (node (lf 97926090784102505085681668) (lf 1026926274868150330) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1008928926708973726) (lf 1103486373450989606) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3506491) (lf 7010483406417541988374) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490069641) (lf 3539321) (lf 8781695102167609573408) (lf 13490069641)) (node (lf 15637717129) (lf 123153758814236) (lf 15637717129) (lf 15637717129)) (node (lf 14698504387) (lf 7896161336625625464904) (lf 14698504387) (lf 14698504387)) (node (lf 1621361843598311496) (lf 7231799291609604079624) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14027202705) (lf 1116991672695062580) (lf 1044942872669372484) (lf 14027202705)) (node (lf 11879686289) (lf 918833285130829876) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 9150566962934502342742) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 936823494653034504) (lf 16712130775) (lf 16712130775))) (node (node (lf 50029859676187) (lf 14227767303) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956091) (lf 8265006136212335362102) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120967257) (lf 1103509461450686476) (lf 8120967257) (lf 8120967257)) (node (lf 3424537) (lf 7453160227091591118868) (lf 3424537) (lf 3424537))) (node (node (lf 123158188531856) (lf 918834384642424860) (lf 123158188531856) (lf 123158188531856)) (node (lf 125907840311429) (lf 1117004865827602490) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345490593) (lf 1103492971191943216) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227975) (lf 8560145016600784257046) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 999881586957139990) (lf 155653)) (node (lf 2886000675) (lf 12214255644) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 1026937269984591930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564941984) (lf 1103512762401538096) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 352267) (lf 3383707) (lf 855774093852000292) (lf 352267)) (node (lf 1044931881714614408) (lf 126452293746716) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5167996997) (lf 117661166649416) (lf 5167996997) (lf 5167996997)) (node (lf 15638257865) (lf 8191029983444245594120) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812127763) (lf 100064618299446) (lf 1071964470836396100) (lf 1812127763)) (node (lf 3557187619) (lf 12080070708) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 125358687682646) (lf 14698586323) (lf 14698586323)) (node (lf 1117028512710705334) (lf 8191264170624869285896) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85232590831888008332066826) (lf 116557293273172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672815) (lf 7822320307239519846454) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558297154224275530) (lf 1103473178103300116) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 6272586620770541846548) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3424599) (lf 6272631660065350516762) (lf 1335431)) (node (lf 55528894275589) (lf 954868679756480540) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 1117018059967332410) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258211) (lf 134705744511046) (lf 7047258211) (lf 7047258211))) (node (node (lf 918813498284261508) (lf 105562444922908) (lf 91265371258918) (lf 918813498284261508)) (node (lf 3020201997) (lf 864785690750566444) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989720716) (lf 7896161338824648720460) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 827437) (lf 7453205256490795139080) (lf 827437) (lf 827437))) (node (node (lf 5704491029) (lf 105562444922938) (lf 1044949469739286608) (lf 5704491029)) (node (lf 12148170901) (lf 112162266251316) (lf 12148170901) (lf 12148170901)) (node (lf 117112149942421) (lf 1117012562812010586) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753864720572) (lf 6493920523659648335884) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1279038238836817932) (lf 119855828156506) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575601) (lf 9150539923744552026166) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 1103503964563554326) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 7010528441314304147476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 1071941381092212762) (lf 4630683653)) (node (lf 56628540137507) (lf 1026932871938015260) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333810761) (lf 8486421113790339317824) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 5682227753418909384712) (lf 1892455) (lf 1892455))) (node (node (lf 1302663) (lf 9329164316) (lf 936845484885590064) (lf 1302663)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 126457528238156) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 747672310840082440) (lf 2023669) (lf 2023669))) (node (node (lf 5838921751) (lf 9060728890) (lf 5838921751) (lf 5838921751)) (node (lf 12282290327) (lf 981883683269722164) (lf 12282290327) (lf 12282290327)) (node (lf 103367511405016791359471638) (lf 1103458883646619656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 1117019160485757030) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 126456051843126) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 1103486373316771876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473717) (lf 936830092259754004) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3391859) (lf 909815090625691680) (lf 188423)) (node (lf 11208532105) (lf 117656200593436) (lf 11208532105) (lf 11208532105)) (node (lf 1044949476249731208) (lf 123158187999296) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9076870068535266394278) (lf 7674512142180183867400) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 900818890580885556) (lf 909831584239665214) (lf 5436088337)) (node (lf 16040452263) (lf 819754092120686644) (lf 16040452263) (lf 16040452263)) (node (lf 123709085524113) (lf 9150593983432754987092) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 855758700689211400) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972877321) (lf 1035937874518523976) (lf 5972877321) (lf 5972877321)) (node (lf 1414164371814629418) (lf 981884780365168694) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882121) (lf 1103512759717183496) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 1044912086343794700) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 900818886352863260) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 981894675969933370) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018385) (lf 134701315194918) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 8781370837496880168982) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 936831191771381782) (lf 155659)) (node (lf 11476967587) (lf 109955995090972) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 1026938369496236090) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859683) (lf 1103496270666399806) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 3539327) (lf 90165859631140) (lf 1400971)) (node (lf 10994520702000933650442) (lf 7527082324569524437036) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5167947789) (lf 8486484168583169130568) (lf 5167947789) (lf 5167947789)) (node (lf 16712016073) (lf 6272586614173472079880) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013707411) (lf 963870384875814966) (lf 1071967769371164742) (lf 12013707411)) (node (lf 12148170915) (lf 7527136372163099492404) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1035945570495938646) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 8560226073697495678984) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86871821664394) (lf 1008923973604081750) (lf 86871821664394) (lf 86871821664394)) (node (lf 864796144030826654) (lf 109963377180726) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610379350171) (lf 1103489670777962516) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391773) (lf 6272613642368306118676) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3440987) (lf 6494019610548032061466) (lf 1597579)) (node (lf 12148056227) (lf 1026926274868150300) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852103) (lf 16643981370) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 1103509465611436106) (lf 7047258181) (lf 7047258181))) (node (node (lf 385055) (lf 116557292929052) (lf 999890383050309670) (lf 385055)) (node (lf 95119232770189) (lf 94566456180780) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 954875279644983372) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291535) (lf 8560009900915381501960) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117110136283283) (lf 117657073008698) (lf 8781695136252470034526) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 8265096207105371308084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 126458870415456) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563509310) (lf 7453151215494289850380) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846487) (lf 123154363039840) (lf 2214846487) (lf 2214846487)) (node (lf 12953559217) (lf 117659958689846) (lf 12953559217) (lf 12953559217)) (node (lf 1826911) (lf 1103473178908606496) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 792714904183635988) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 8191102054232423186464) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 981901273039798300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485877828) (lf 8043735284817523802176) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273252903) (lf 630578720528236552) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695903) (lf 954857688331354156) (lf 936845485422542896) (lf 1695903)) (node (lf 7449468971) (lf 117659287601196) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1117004866230616140) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 7010528434717234380808) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 1035933476740448320) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 1008905281033994292) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060220809366) (lf 1103472077786349576) (lf 122060220809366) (lf 122060220809366)) (node (lf 3547567) (lf 720652912099065868) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 16644104312) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 1116992771602710582) (lf 1613893) (lf 1613893)) (node (lf 123710025195679) (lf 1103496268921569316) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 1071938082557329428) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1044923081460072480) (lf 1237127)) (node (lf 15637815463) (lf 14630469660) (lf 15637815463) (lf 15637815463)) (node (lf 12175202411205714526218) (lf 1026926276613275712) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720846502) (lf 5682272789415183171592) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 1044939574134636606) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 7896026217641687826484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322190992) (lf 1026937271729553492) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 8191210127429340741640) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959241) (lf 1026932874287022156) (lf 5972959241) (lf 5972959241)) (node (lf 12953559221) (lf 12214288438) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769429) (lf 1103473177566429196) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 1044912086343942156) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919820304) (lf 1008905279020367900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840344261) (lf 1117002666804314170) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 134701583482922) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 8191102048734865047574) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 8560289131788860375062) (lf 548899)) (node (lf 12013854883) (lf 119852807700508) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 1008926169741606970) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789635) (lf 134703328313412) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 1105931) (lf 765703202024013862) (lf 42334217805837)) (node (lf 1417261) (lf 819749694074175532) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 123158724870216) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040681643) (lf 7453178234893030866952) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161207443) (lf 1035927979182309430) (lf 122052099637318) (lf 14161207443)) (node (lf 819754100241744018) (lf 8265006135112823734324) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1744981) (lf 8412724223781565628506) (lf 1744981) (lf 1744981)) (node (lf 17249018089) (lf 8560289124092278980616) (lf 17249018089) (lf 17249018089))) (node (node (lf 981871590588432522) (lf 14362402902) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144030826654) (lf 8265060179407863906358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999920078253867210) (lf 1103509461987557396) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 8560009907512451268628) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 855768597501820954) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 954873077803057180) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 8043681241621995257920) (lf 48933166964745) (lf 48933166964745)) (node (lf 13134550210374361710628) (lf 134705073340504) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187979) (lf 119852807454731) (lf 8560081977201117233194) (lf 1187979)) (node (lf 846773498580123812) (lf 7822320301741961707564) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731147) (lf 119860458373196) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 7453223270889304653832) (lf 16040911055) (lf 16040911055))) (node (node (lf 116560313360530) (lf 1105978) (lf 116560313360530) (lf 116560313360530)) (node (lf 11437512784544503578662) (lf 8043744285419708792884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 1117015861346893920) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303889002688) (lf 8559955859918876213260) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 4228112411) (lf 15301927012) (lf 4228112411) (lf 4228112411)) (node (lf 17248559281) (lf 9150566945342316298294) (lf 17248559281) (lf 17248559281)) (node (lf 53332690034719) (lf 1103492970118201376) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211569) (lf 8560145015501272629268) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 7674701306558673305632) (lf 11074117765)) (node (lf 12282290339) (lf 14227767324) (lf 12282290339) (lf 12282290339)) (node (lf 114912455598217) (lf 117660629778496) (lf 114912455598217) (lf 114912455598217)) (node (lf 108203214755541699262988326) (lf 5903624711100845686792) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1140957193) (lf 11543085063) (lf 882809985267433534) (lf 1140957193)) (node (lf 11879702699) (lf 123156845821996) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 9150548947436481200212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 8191120055436793167880) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 1116998269764829248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711688375) (lf 126455917625396) (lf 16711688375) (lf 16711688375)) (node (lf 1108007568553951382) (lf 1103486371437723656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 6494019602851450667020) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 1032203) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 963875879145439290) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099679) (lf 1103512761596231716) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359035) (lf 693636811892932630) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899086345) (lf 3449251) (lf 999887084515426336) (lf 4899086345)) (node (lf 1450149) (lf 1035951066443415580) (lf 1450149) (lf 1450149)) (node (lf 120410282221763) (lf 12885934144) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755017) (lf 6272568599774962565128) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940553) (lf 12080701492) (lf 936856480001867844) (lf 14026940553)) (node (lf 1369129474381414416) (lf 9150404814656219037748) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5839167571) (lf 1117009264277127252) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7674728314962298044424) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261056276323008520) (lf 1117004866834595916) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 134699570216972) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 6272568606372032331796) (lf 3293463) (lf 3293463))) (node (node (lf 123158188531870) (lf 98964502642716) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907571875973) (lf 981896874993221690) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025212113) (lf 1103486374122078256) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227973) (lf 855766397270605846) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 6493974574551758274586) (lf 1204357)) (node (lf 8338730055520019054755) (lf 136347495383068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 15033172026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007331) (lf 134703730999366) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136398098442) (lf 100064886702108) (lf 8781505954281794551846) (lf 81000834017453136398098442)) (node (lf 3020251173) (lf 8412535047308448284716) (lf 3020251173) (lf 3020251173)) (node (lf 121509793800333) (lf 9150611991234194735176) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973564586) (lf 6493974564656153624584) (lf 15973564586) (lf 15973564586))) (node (node (lf 1220629) (lf 12214951990) (lf 1071978764487606342) (lf 1220629)) (node (lf 169328347856916) (lf 864790092957876276) (lf 169328347856916) (lf 169328347856916)) (node (lf 12544182333624451366932) (lf 1026940570264436826) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105533) (lf 5903624713299868942348) (lf 2105533) (lf 2105533))) (node (node (lf 18143888187405) (lf 117657073336406) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 7896161326730020814902) (lf 175926223028272) (lf 175926223028272)) (node (lf 999919527894007962) (lf 1103489670912180246) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 6272640663966070390804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 1044919782925189146) (lf 2483101701)) (node (lf 15369412773) (lf 1117002666804314140) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 7896125303430559924288) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099005867797004484) (lf 1103512765488545886) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1695889) (lf 1105948) (lf 855780692129726512) (lf 1695889)) (node (lf 846773498580074636) (lf 918828890439909420) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448523) (lf 1008918475173527628) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 7010510420318724866056) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 136348502523962) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 8265123228703135580212) (lf 12282388647) (lf 12282388647)) (node (lf 47834326425623) (lf 136354877866086) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 675616915825278988) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 125352782102539) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 1103509462792863776) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326257) (lf 81369766608916) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 882793492593016864) (lf 13221798021)) (node (lf 127005875298467) (lf 1008923970718318620) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362699776136) (lf 119859653066816) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407277777063) (lf 7010429355525432049672) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731785) (lf 1116987274916986924) (lf 104459510792254) (lf 2214731785)) (node (lf 11745452199) (lf 1026915281496997932) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573321) (lf 9150566961834990714964) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007269) (lf 792708305905909768) (lf 2007269) (lf 2007269))) (node (node (lf 1543675913) (lf 954873081225707592) (lf 1543675913) (lf 1543675913)) (node (lf 2040001) (lf 864791188308705334) (lf 2040001) (lf 2040001)) (node (lf 5973401685) (lf 1103496267042521096) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 855760899712466956) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293663) (lf 1116987273641295900) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681079912863791333380) (lf 1035933474257109050) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008928926708908190) (lf 1103489671985922086) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522875) (lf 720658408449245206) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 7010528450110397169700) (lf 900799099506311300)) (node (lf 1450121) (lf 15301640220) (lf 1450121) (lf 1450121)) (node (lf 8043708269824413548682) (lf 8265096218100487585864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 675614715594063880) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7674638256168252833928) (lf 1116991672963498036) (lf 936856480538820676) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 954862082686664756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151171) (lf 8412724221582542372950) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 74772696842248) (lf 16712130743) (lf 16712130743))) (node (node (lf 32437539397651) (lf 14228185172) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956087) (lf 8412580088802280210486) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120901705) (lf 1103512759985618956) (lf 8120901705) (lf 8120901705)) (node (lf 3490073) (lf 675621313871790100) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 954863182198259740) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 112158642372666) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890896033) (lf 1103496269726875696) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260743) (lf 882787995034877974) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 1044917583901933590) (lf 286725)) (node (lf 3422871587) (lf 1116992771199516700) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 14227767354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005126304) (lf 1103489673596534846) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 614411) (lf 3408255) (lf 855774095059959844) (lf 614411)) (node (lf 1400875) (lf 16643981340) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 9150548940839411433544) (lf 5167996941) (lf 5167996941)) (node (lf 136904835899593) (lf 8559964864919107715080) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570224147) (lf 100064886734902) (lf 111056580591686) (lf 5570224147)) (node (lf 3557187603) (lf 1116991671687921716) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 9150611998930776129622) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 8560199052099731406856) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 981902375571374166) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216672799) (lf 8043681236124437119030) (lf 69823216672799) (lf 69823216672799)) (node (lf 1558297154224275482) (lf 1103475377126588436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 6493947549655459119124) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3490135) (lf 738675007189975066) (lf 1597575)) (node (lf 10773132750418740527108) (lf 963875879145439260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 125352782102586) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139264549) (lf 134706147213382) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 7527046280383705464964) (lf 109960223064092) (lf 999890383050162214) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 918828887084318764) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 8265096220299510841420) (lf 1695823) (lf 1695823)) (node (lf 630829) (lf 7674566185375712411656) (lf 630829) (lf 630829))) (node (node (lf 3556941829) (lf 112155286781959) (lf 1071971067906162768) (lf 3556941829)) (node (lf 99517816152213) (lf 9150503893848021368884) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 125359358771296) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438225983) (lf 7010429357724455305228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279039888305586188) (lf 15033491552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953575585) (lf 954863185017077814) (lf 12953575585) (lf 12953575585)) (node (lf 15101305037) (lf 1103509462121775126) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 765693306419363860) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 738678305724858400) (lf 4630814725)) (node (lf 56628540203047) (lf 13690830876) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 112163071557696) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616163) (lf 5903588682303826657288) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1433735) (lf 810742500255236140) (lf 96762929397808) (lf 1433735)) (node (lf 7449485359) (lf 954857687458938924) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1035940072937799756) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 8191102041038283653128) (lf 2007267) (lf 2007267))) (node (node (lf 47832447049751) (lf 8456192011) (lf 47832447049751) (lf 47832447049751)) (node (lf 16577388711) (lf 8412724202890844700724) (lf 16577388711) (lf 16577388711)) (node (lf 122609976631447) (lf 1103463281693196296) (lf 122609976631447) (lf 122609976631447)) (node (lf 3449251) (lf 693631314334793740) (lf 3449251) (lf 3449251))) (node (node (lf 10671579287) (lf 1117019160754192486) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1035927978309894198) (lf 15235326147) (lf 15235326147)) (node (lf 105785658223678075989245982) (lf 1103489671851704356) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506485) (lf 8560226080294565445652) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3424627) (lf 936836688792567840) (lf 319495)) (node (lf 15637733541) (lf 1008926169741606940) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 1071984270166999206) (lf 666607517547266056) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5436219409) (lf 918833289090400308) (lf 936853182003937342) (lf 5436219409)) (node (lf 16040583343) (lf 7084369478396991160372) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322191048) (lf 1008922873220038740) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 7453340364479616499720) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214764553) (lf 13422878792) (lf 2214764553) (lf 2214764553)) (node (lf 1414164371814629402) (lf 1008906378532044854) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973401673) (lf 1103463281961631756) (lf 5973401673) (lf 5973401673)) (node (lf 3260687) (lf 909804096448970764) (lf 3260687) (lf 3260687))) (node (node (lf 4362346513) (lf 918833285130780700) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311491) (lf 1008916274136809530) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 1103503965637296166) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375425) (lf 738672808166719510) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 999881586957287446) (lf 286731)) (node (lf 12013838499) (lf 112155286781980) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 14362001466) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913040483) (lf 134702925807678) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 9059926027) (lf 936838888352776228) (lf 1663115)) (node (lf 11745468587) (lf 8412526040109193527340) (lf 11745468587) (lf 11745468587)) (node (lf 12248998395249496195084) (lf 119860189937736) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1117020816129425608) (lf 6493947543058389352456) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161191059) (lf 981884783653765174) (lf 114355115524166) (lf 14161191059)) (node (lf 12148170899) (lf 7822284277342989189172) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 136353804124246) (lf 14430134419) (lf 14430134419)) (node (lf 206716307046488) (lf 999873890375893000) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 981871590588432522) (lf 1026938371845161046) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550638) (lf 9150485880549023481910) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245066955) (lf 134700107087892) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440925) (lf 7010483405318030360596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3490139) (lf 7010528444612839030810) (lf 1335443)) (node (lf 15369281699) (lf 12885426204) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 1032250) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 134704133767248) (lf 7047258149) (lf 7047258149))) (node (node (lf 647199) (lf 116557561364508) (lf 1044926379995103270) (lf 647199)) (node (lf 103915460059277) (lf 7527136367765052981292) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 8265105227498765598796) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 8781370829800298774536) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283269) (lf 119856096297018) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 8412670159695316156468) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 9150621011627589025888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884026638398) (lf 7674512144379207122956) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 4228128799) (lf 1035953267681312868) (lf 4228128799) (lf 4228128799)) (node (lf 12953559201) (lf 9150548930943806783542) (lf 12953559201) (lf 12953559201)) (node (lf 53332690034775) (lf 1103478676466827296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 855765297758978068) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 8560036935707285307424) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 1008922871206674460) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99135754527527676485877768) (lf 116561118134336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 61029808365607) (lf 8190984947447971807240) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695919) (lf 963864887586111532) (lf 999895880608448560) (lf 1695919)) (node (lf 4228243495) (lf 9150548925446248644652) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 8265105231896812109908) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023635) (lf 765686708141637640) (lf 2023635) (lf 2023635))) (node (node (lf 118209782210711) (lf 12885426183) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 125356405981236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1103473177297993736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 8191075021639542636556) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 16643981323) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692867) (lf 900825483422728250) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025162959) (lf 134701180977188) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424567) (lf 6272586621870053474326) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3375481) (lf 909815091565248544) (lf 1368199)) (node (lf 1368201) (lf 1117012562409111580) (lf 1368201) (lf 1368201)) (node (lf 12175256455500754599946) (lf 126456722931776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1908841) (lf 5903633718300100444168) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 981883684142137396) (lf 1071961172301512766) (lf 14026940557)) (node (lf 1369121227842879504) (lf 8043600170231632674868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1008921229322158224) (lf 126458065109076) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800663) (lf 8560145008904202862600) (lf 8523800663) (lf 8523800663))) (node (node (lf 1261056276323024916) (lf 1035940073541779532) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12953559213) (lf 1116992771199549494) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 1103475376589717516) (lf 6510288981) (lf 6510288981)) (node (lf 3211543) (lf 5682272796012252938260) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454623) (lf 1026919677798285340) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342661) (lf 109959619084346) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315872) (lf 134701583630378) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522881) (lf 8560036930209727168534) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 8781695096670051434518) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 123151745237020) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 14630469690) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369789603) (lf 134703328460868) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 94567328481308) (lf 855775193363628070) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 7084369473998944649260) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 9150593976835685220424) (lf 112713566560397) (lf 112713566560397)) (node (lf 15235375275) (lf 693629115311538184) (lf 15235375275) (lf 15235375275))) (node (node (lf 12013756563) (lf 12214255623) (lf 127550328864838) (lf 12013756563)) (node (lf 1482805) (lf 8412580087702768582708) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 123159932829786) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284712) (lf 8781695088973470040072) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888236565) (lf 1117010364392734806) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015575691422) (lf 8412634131997808754742) (lf 105015575691422) (lf 105015575691422)) (node (lf 999920078253867162) (lf 1103512760522489876) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 6272631656766815633428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3318163) (lf 8191210137324945391642) (lf 1089541)) (node (lf 11611185285) (lf 1008916274136809500) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 109964048269376) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474425541) (lf 134705744511064) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1187975) (lf 123151744991239) (lf 855777393594843178) (lf 1187975)) (node (lf 792728653582860428) (lf 109962706092076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 981896877409255500) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 7674584199774221926408) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087049461892) (lf 475147) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 8412679166894570913844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 126459138850916) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 8781316788803793485836) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 15301640203) (lf 6375596059) (lf 6375596059)) (node (lf 17248559265) (lf 981884782781349942) (lf 17248559265) (lf 17248559265)) (node (lf 53332690001999) (lf 1103496268653133856) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244337) (lf 882786895523250196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 855771896036704288) (lf 13221601413)) (node (lf 15503515811) (lf 1117009263874179100) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 9150548936441364922432) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407277777123) (lf 6051198663690790535176) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 2214731789) (lf 11543830572) (lf 882809986475393086) (lf 2214731789)) (node (lf 11879702695) (lf 9150593961442522431532) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632368042000) (lf 963886876946251860) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1728691) (lf 8560054936911655288840) (lf 1728691) (lf 1728691))) (node (node (lf 963870386419851398) (lf 1116998270033264704) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2039991) (lf 136351522422836) (lf 2039991) (lf 2039991)) (node (lf 53332287348821) (lf 1103489669972656136) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 8560054939110678544396) (lf 3293449) (lf 3293449))) (node (node (lf 2214846493) (lf 136348502573176) (lf 2214846493) (lf 2214846493)) (node (lf 55531042086981) (lf 981890277923356730) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926708973774) (lf 1103475378334548006) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391803) (lf 8191048005539336503318) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205138888510980100) (lf 3473785) (lf 1044923081460219936) (lf 9740205138888510980100)) (node (lf 1351817) (lf 15033171996) (lf 1351817) (lf 1351817)) (node (lf 13758980291) (lf 1116998269160849472) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 6493929528659879837704) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 12080021515) (lf 107758045675588) (lf 11879587985)) (node (lf 11879702701) (lf 819754096684089396) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 8412697199984778100822) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 882780299661443080) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 963886877550231636) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 7822284278442500816950) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769417) (lf 1103492968776024076) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 7010438369321756573716) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453079184) (lf 100059450884124) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377247941) (lf 1008918473160097850) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490641) (lf 1103489672657010736) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162439) (lf 855766398478565398) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 7010483408616565243930) (lf 1335429)) (node (lf 1351717) (lf 8456192028) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1117015860944044090) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859779) (lf 134704133701702) (lf 1859779) (lf 1859779))) (node (node (lf 112711552868493) (lf 3892543495) (lf 882796791127900198) (lf 112711552868493)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769924) (lf 126457259802696) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15168258218) (lf 7010483398720960593928) (lf 15168258218) (lf 15168258218))) (node (node (lf 1946329107) (lf 1116992772206690358) (lf 999910174259609674) (lf 1946329107)) (node (lf 1387137825643986964) (lf 7896107282434980642868) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 126458467762266) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 6051198665889813790732) (lf 2007261) (lf 2007261))) (node (node (lf 10477894764999764770828) (lf 14630838362) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926223028256) (lf 8043735279319965663286) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305051) (lf 134700241305622) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 7010510426915794632724) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 909811793030365210) (lf 4630585349)) (node (lf 15369281669) (lf 109959619084316) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745221) (lf 8043699256020504772672) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099005867797004452) (lf 1103512766159634536) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1302667) (lf 229387) (lf 8560145030894435418160) (lf 1302667)) (node (lf 1433647) (lf 7896161321232462676012) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 125358016593996) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 3691175955) (lf 136347495383051) (lf 3691175955) (lf 3691175955)) (node (lf 12282388631) (lf 8412697181293080428596) (lf 12282388631) (lf 12282388631)) (node (lf 52232641372183) (lf 15436071014) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 5903651734897633214476) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 15436144742) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1008906380545622070) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451415) (lf 1103473179177041956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375413) (lf 999880487445512212) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 882793493800976416) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 1026938369496236060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249731208) (lf 9150566950839874437184) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407143526567) (lf 7231790284410349322248) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 819754097288069172) (lf 999903577189695550) (lf 3288473609)) (node (lf 12819226795) (lf 126455380754476) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556937) (lf 981901275455766612) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 7453277314084833198088) (lf 2007253) (lf 2007253))) (node (node (lf 5972877333) (lf 963880280480464968) (lf 5972877333) (lf 5972877333)) (node (lf 136352328237236) (lf 900819985864540214) (lf 136352328237236) (lf 136352328237236)) (node (lf 53332287348809) (lf 134699301928968) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 855760900920426508) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 819754091852234780) (lf 2214830097) (lf 2214830097)) (node (lf 112713432342723) (lf 12885426234) (lf 112713432342723) (lf 112713432342723)) (node (lf 1008928926440472734) (lf 134701315047462) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244351) (lf 720658409657204758) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138699) (lf 3219847) (lf 8560054952304818077732) (lf 1138699)) (node (lf 1908913) (lf 1117018059967332380) (lf 1908913) (lf 1908913)) (node (lf 1679437) (lf 116561655005256) (lf 1679437) (lf 1679437)) (node (lf 15638257893) (lf 7453160220494521352200) (lf 15638257893) (lf 15638257893))) (node (node (lf 1204243) (lf 98965107228724) (lf 8560226106682844512324) (lf 1204243)) (node (lf 1466419) (lf 963869282075623476) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 123159664394326) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 999873890375745544) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 14227767307) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956079) (lf 8486367065097252634678) (lf 69823350956079) (lf 69823350956079)) (node (lf 1794139) (lf 1103464382010146836) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 8191029990041315360788) (lf 3522841) (lf 3522841))) (node (node (lf 2617548835) (lf 981884780365135900) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 963886874261880890) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345375905) (lf 134701986283568) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293511) (lf 882787996242837526) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0600b87410f454a660188406a52f022c0e59290a52b070406852938066101a8a9c05122a5496e14b920e8ecf496c614424b80ce092a059c76701654a4607d928f897e034290ed21d01354a364fb837d14154a2e0429206a5131fdc3a852878f061fe2942c1f10c094a0e1e0846ea40b4814059527f859247b2403c7f90ff721fc40347658e4e171a3b0c0b30ec21d9443e886d0ea21fec93f8418a50301bc16b80d0a4fb06d4041927ca4ff002403b527d820a49ee1989206a4f31d543d5527781be12c493652738952018c1e09272a4eb018c939c4310835204e40984d0a3eb47d4059476b8ed602ca938c0b30ec221f43a88076a4df17a48ad526d886e1cfe031873ea4d71d840595269a3e2092a3f0c7e10165219644088650d850e261b08388a4cf1d543db526587360bca931c5e909a94816902824e8fc31d9c42d87e0a4c31dc43c24763802e02cc3b1873a8f5f20dc3d7525f836a020c92f47f590da1fd2919c109246520063f28800a4bf0e240c187e3106e1e2290ed21d016547e605991f90305456e05984d522b61d8292ed24d0741496e5e283831a7d49663aa875e85130d84144525789f616bc2c352558b5e34aa929c085051149461bd839ca49f221c3ebc8810fad1eb642d87aca49b21cc3f547458e8a205a3a0c8370e81479627b857523c91d2e3a5881ea49713c42f752498dca1c2a8dec8871057220441547d5a37a1f52439c87510e51da63b480b2904f209c420888a9037220440d524782b60c72922c3030639490e07581f0a483038c8bd51c9873a47243ea523fa3a60c6a91ec6ef0b721cb291dc303063548e6184838306cd48de07592009107221444191d6a46b1304068520381d2480a8f4c0b9017e47a2919c06d039a0d0c0a8522d860648b2918c28b01661d8c3d447a790fa1e9a917c86d0f3d1d564368754a40f0194059920702911ce605987610e721ecc179522d8636085c1b3522b910a1f52914d1d30e15489e3d4920b05dd45c60269170a44b4754385522381c6483a3aec87f0eb9488643f87a8a40b48143cf521380ce484a90fc08901de028a04cc1ab033202cc04c921d8ec221f43ad521b81b20a7c17752038112012c051479b90021d1605987450ed51d0e3cd87a30e721d0c3a887ff240548663b280b28e7f02cc3b087650e721cfc3a887fb2407480c03b521790da1fea90ac7a3106e1ffa909c205049548461e0853f0841483e05987610e721ecc1774097812e0bb4906c75d241721fc3da5209811e12f4068477190da1dc2903c771240b21b43b247bb8e861eea901c0090835480604491e88edb21f43b651ff90b61e1a8fec87d0f3547ee1d283928f0721fc3c147f790fa1fda8fcc7830ec721fc3b151f785b20eac1c951f5a3ea1da23d0c10902a11dce3b9885b0f4147d612491f38e861e8a8f8c7a301661d0c3b451ef874e0e3a0c8c08b032147b61028248a3d70bb405987b310fa1d828f4c0530145479e05c80bb072d46c6372872b228f450c3844195811606521c8c6e5228d0e3e1c880cb071d1f4e36f83eb0b5214a23a6c74d0fa5085e8d887d4842b085410b86d88d031b6c3408716a3cb146c8f1c81f0e1a1d2e3a58878a3a347048ddd1d1110520a60f185ee8e9f46ec3a787d5105247861b386c10b0d17c624585f0a3bf0f3425251dd8dce19d438451db82fe06828ecc81f06061d2c3e3831ca3af1b9439651a7a34e1f528eac31d23a721c43e0c8810f811d1e43987470fd60e728e8c74f10de1c328e7c6f3082615028e6c6c10639472e372870ca3931d3c3f351c7903a146a8e2c83f0e961fb41cf51c389ee161a8e0c6f10e5946fe0f4839ea37b1d3c8ddc7e7073d46e61cf8337236f1f9c3e5c8850f9546d60f2839e8f871f0c1cf87470fd546ce44191b1910a1efa8d7c301063946b60a2833690cf219c36151ab8f1e207643a881c8efb1d2c3be51a9910a20a28d3c88510dd46963a387cf066d468e2a091a19032208e4428822a33f1e3c8cec8750f85466e0a28542a3330b7c14951978d9a1b1c3988716a32b168c23c849ea3271c248c8c5ed09e321cc43a883c89cf139c05e84f08c7b1b7431e518f8de20df419a518d8ab2462e27a8518a31300740188400a30f08341558292864f0c9c0868130a30b04240985183997e46066648671198945fe8bf8f09085e3bf28bfd1731e1a10cc77d517d800e0004161824b22f70bbc8bcc79b10fa1eca8bbc36f0e4945d605e80cd03e545ce222842d1e0145c603580f100f945be3fe916d90b61dca108c0c3019200d2107c20f04221b628b5c0f1038207c28b4c4c701a1459e2d384a09f7f1b34369854e9eff3f247bf85391f7d45962d985f0a2c7169c25241fb816e03140fb41f583f602e40fa51618bf2457e25f84eea2bb03dc17e515b90fa204a8acc2db0d71154e2a986cf0a99455e2ff85fd0e4945462fb85f50e49176e04783c322a1175e2ed80cd0bad45560e285f9097e17728a9c06b01ea115403e5151892212f423e514f8dd615ec386514d84260a4a422c8811089452e36485a70e49452626e84e501a1451e38591458e56450e4379141910a220a89fc6e90ad21c320c7c119031d44f689e8ce30ab633fa89ec5610ada334a89dc6eb0e1944e62838509006944de184837706c944d610982dd04bd44ce2d7913189f61612897c4130899) (ReplayFast.packedGroup 6 0xe0c8e8537389ea155c28d53718b4a14a29b7c50b0b2d04ee085818c826b04ec00e8134a6db14a49b5c6d30c794da628287d2a6cf1414294518785c2461a9b2c0ef09d91026344871687ff0ffc0108408814f03bc053536380ae125c9b0c3c308014d7e38b86cd0c7d4d762d985eea6b71684282852aa6b311e497b535790e2472a9aac4f5103614629a9c5050a5d0da61bd8368a68b168c372861308f216549a28698a6a31aac394534f87ee14ba2aac7030aa94d36281852ca6970fc429853498aea1c329a3c7330c014d1635585ad0e514d0e180837d066d4d06281852a86db0db4392533f87ee190299ec7d92677467492253398b5a165a99bc81d0fb14cd63098698a667168c23c8594a6630fc431e532f8c2e00d2996c5b30b11471e8e3882ca6570b7c1c95329863a1af438653278a0a1652992c6dd0e494c8e0ea8604a64349341cf531fa4561e2a98ec6130c7d4c6e181836aa633020c04081a383ca068a98bd257105a4c56439870ca62713dc2c5531180ce1ffc90b91f32432003c125530d811203ac06850378b46166a7ebc05701493f467e881b326193f467eb8fd1037640da7ebc1b9036a06f47eb530f81f249e2986c1b7036a3fe2985c3c1086e4c2620d9307a51201da947c1c501f24a3a982c0650a7e21848b781488edb1db43ad5303807e037c2218076a187186434c50c1a186431c22090c0a18710ac21a90c2a603012c05252ff82224a7297ec5d30a1616522c8c1c7022206320c7c591031d4bee32486b08c13182438d8602a5f3045c0c652f78a16167c2e48594a5eb042c979c1bf031904660c6819102321652978c297244d4bbe8ab81f4a3eb020c03382cf036a47d2976c1c1075607e2975c03d00ed4a7e310929ea5d308141648361051a1eac917833124fd4b9e06581f08773200420c43b187720ec439252e58a0614a2971c4f70b094b860769200a5bf01b40e680d0875b0eb439252dd80b204241958130a5b3070496c52db839e054296cc3b303e10e9616d82fc871b0e941c652d78c2618f294ac06d25294b562d48724a5a70b640e89290a2d307448b4517f84020a2c8bf8228a5a31ae4967c6190d3d4b3628187d2a5970ef420c52c982120562963d21d08094b16125801508354b0e263927ca5830cbc127516985ce45a295fc6130d3d4af630c8668a5770c0c1b252b98b5214aa95bc31b0f821fa41ce52b5817602e41c943a987521c92959c03308054ac629f81489027210440952af805e090a956c69f0c26188412152ab840a47f4124832f07194aa61078242a5071b8436d835ea4fb0b9c35c52798bf207da93bc10f0fa549d631d8404a4d703bc24d80a6a4d312dc29a8418a4cb49e403b522785820804913828aa4c71fbc1cf521d878e0f1436c521185ce0e52905c1c303e148163e587bea2ff1e643d55173907e17b204bc0d900820a7c04b488581b20b0c0ff829f049247f43d982ed073245aa440c24f10ff485420d45bd837a16f204bc081012d21f6040921c90eb019c93440d780ce481204cc0d7013121b604392768e8701a43a14289810a0a22435c4ad24c521a6162926490cf021c941476589761d92431c2cf24f92186259921090bf19bc8bf485d895649d242dc44722e501de03180768307020c0c1424980ce092204dc08101350a2e042828a830b020c0c241898106062220ec0690839106e034841a88db021c236441980d21062210c0690841107e034841e830f020c0c3424d80ce0932128c06704a1093e033824e829301940a4446b810e11aa04ec08101390a36042828c88df021c23748578db6482a42ac87510cd209643a88248f9f21d43e7477b90ea1dea408c88110211e36440878c802f21b400b484f90da213a3ccc86d0f31210643e926a8e6f21f439b480590fa215a3f8c87d10091fbe3f887ee8fbb1fc43ee47c98fe21f223c9c7f10f251dfe3f8877e907f210441f482f908220ba40fc841103d1e46420879080932184024484990c22122401c8611005211e43088468e7b221439e47e58fca217a429c7e510a5205e3f28816906f20dc42e4851906e214241ac85b10691e5642d87948e7721fc39d47f390fe1fca3cbc87f0f2d1b0e43586c28e9321a4361473d90c61b0a354c8550d5101263a48048802f1cf400b473b8e76005a39bc737002d49fe033927ea54f0cac952c05902614a860d592a08d031be43405199811a4662193c059064d461e0469186a2c303e48b0447d811e11f2053c089014d18fe36e863e865b1b84196425f80de097a149c08d05254536046914c8e2f1b6c38b452b8dbe14aa0a8c06d02a1055e036815682b301b40ac407d80d601f2052c0890149028e04480a282ab01b40aa415380da054a321c6dd0c85190636e86408a631b7c298452d8dbe14b2294c6df0a5114be36f852e831f022c0c7418d811606320c9c08b032544d60379134a54707043d0c06d0f414a860418103032e060a94fc61f00694a7603681c102a14a6e1db8724a4171bec38b42f1858a038c17847a9a4161ea23f0c0d900ce07fc14f917b04910bc61cd82f08b7b16f490381490b821dd43cf838a8b7b16fc2de87e1071547b60e285e0901f0a7c11347e38bba177c3d6c50b0b351e1e3d687868fbf03e4275479f906e1f8a1c4c2cf00ce06d41c491ed0f3e21b43ef47a38fca203a3c0c87d0f01)) (q (ReplayFast.packedGroup 6 0xdf48e0839d27d31fbc44653e78f820c729f2c64d1fb94f8e03786110cd14f7e06480b709dd4f660949372a7af0b0c43a47438e86092a8dcc1b3036a46e29eac3bd084e10629e8c1ff279f0b4412553c5883602c4125404b809603a403e53bf8042009c0168033227214b29b0c7f510114bf635a86190cc54b3e24b929b878611f294cc46d0d6220dc40651878b0606228a7c1b3020a0522840c06503761da283ec0eb014540be05b80b50786016c01a502d85920942814c05b08c6100a812c5a308e24bf280ec3fd00b2190280dd3210e1d406640e87ea998b33143538ade9f9f03e43024f979f2e1f6a7d4cfa9024604a45284fa993de04945974fa59f4a226409488ac9f4b049409188e89f3b01b40a9802901a13e5e41785869f0f140c7c2c7030db13e0e39991769ef723ac18e4f758d761af49ef4f6f8a0a17e42cb92f526b53d560e193849e971b943844f498c264afc8c386989e8311e4251467d8c2219f279fc63f0c7a01749b04f398e06152a6c3c30f025a0cb24cec5b30b090fd61f183f50069263600e929893130df41cf4931811e0234967492f9046150a496c08f011a1b3434f492b824a237233ec67d0c79243e4c4898d0b662672469c3c10ec5234606180b5011e02249e248cd89be182a3a4c749103e1462464c6ab0e55231e3428460918721c43e09244913707540d04897a7860d74461889b12724f3c4648359118e0c243758897119a233e2ba88a18252241a44bc99911a20d6446383090116225c450812302fe0c747b787c9028a21ec467914f11c2234a483c31d11df1f2443d870c91d7211c3e248e38602048c18e48a18052006c1ac813091370d7446193c31136228448348bb8dfe1542450c6eb011e00a400d808d06b2238c18081311142048c18e87bf0f8e1f24411881f10f6453c49888bb1256266449788e1125a15a40a284fb0a863dd47bd85831f0523862d293409177023c2ba851b11ba13dc49692f7125d226e1ac93c3017e02d4014801b02623ce41d983a7075e07cc44d88bb11c23e0c45786df0b4a4a6a470c029003604c4044817f06c223bc79382991f5122ee05f80b503e60ebc1d383b30052006c098808d011622ec47081231b0e3e140bf890f0b3e4a6a45dc029003604c4044808d011622ec0bf8f5511de3c8c14f88ea91df22bc4cc812311dd23ae4758fa51f2e0cc41318f9c91773d047e7902d205e0cc414f902904c6409244dc89d011e02344628383257e226c14a80890036023401582431176088c7a8907c9e73023c04693d10052006c1ac8131278602240458f491e963e0c7c38f3902b63cfa7a5c3590052006c0988f49018202fc0448361072e3d2a7c3c2990536067480e827520313e0e044808b1e360a6414d8f8704ea3e0a7d1c38307213d56044808d1eaa066c7d14f5985360a5c7ac4f8d90e21f0491d4f519ea20a648404f49811a406c7a4819903363e327a4d01b0112023479181971e9146b62b791a189ee146a4ccc08f011616849eb48eb9332268c1d38f76915f22bc092812311d522be44d8129115d268e7b78f1903323dc24cccf7506c23dba4c1c6f72359237627a855d0a35230e4a0892111ba230c0bf89a32342167c2d089ab13064f64184808f011604ac18e87bf0f8e450440f93731332142c4ec859d07064f528d0c94111ba230c0bf89a31242023c04593bf0b32166c4cc85ad09e614144c186f7028a157409285432342146a9f0c4f70ade04a49efc51b27bb0c749edc7c91041237646e88c2a7af14142cd48fd8112023415d48dd91ba4f5c0448029003602340458359026223f40918f1b1f060a6c7c253d7811200a400d808d011609d41ac813111fa048c78d8f8705323e1246ec8dd011202349eb88dd06de4f4e044808d27a54f661ac88fca7af0be415b46578cae1b629e6c37127994f562d691c0a79f0dbc044808d279d406e044808d01163d0480d819d1f094f4e13a82b8a61712c498553d1a57e1a9445d53cf85f20ae29e6c23505753d0e7a58f42a7971bac9e551a59f62066c7af4f4ba7723e3c0cd8f4aa03f46944444f439e86407a9e4d3c9066d4f2e19b870d27931d3443d436d8dc20db29e3c81f10f244ea9e2c4ef09414f0e01480bf02a14f062d98586a77f023c04587aca77b1bac184831d240a0cda9ddc6eb06120ddc8dc485590aa22227a1cf89033a3d0a9dcc19703323c9a9dbc19b1e994ed628185508437086410d86d8a76716bc415883b0bdd4ec604282c10ed14ebe2ef80b909d94eb625883c10842201e403846ea75703ec276473780ce07fc39b53a9896a0f043298420a74f194c20f53a5810e12cc42053a3859e06f490c53a181b2038c723539f8bce17ac785539d83fe089a0e4c1c903194e6e376872aa73303dc9cbc1c501a14e56106829286c70d8c432404f809e01f264fc677193d4e4e57193918d4a34ea9c7c6750ce2326a9c6cd390d4a2b82441c88310dd42be89590af0ca6445a9c5c06d0aa54e26990913aa37b3cc40b28f18a01346f42c347e581f203ac797433ba00e40243258fe886670ccc35e833a8f631f943d8538780b204da0c1c1b3020a060a9c2c08d05be03429c1c73b0ea54e0602e8034a6ff080414d9252a6fb1c0436c47a985820bb43d49252a6f70b04100829705154de625c864908354dde0e3811102b14dd68ce87eaa3a3) (ReplayFast.packedGroup 6 0x1ac13f85fb10b622448628efa912310cc21a8f0c8bf717dc0ed90c48bef01ac42f8f1083b710c421b91248133108c04c81db112217ec218842b086a47c42fb5213804600641b88130a3e3511c88085f521f9448e1028874a22341dc87cc161202117de04c81db112217eca198423085610d47fe85f70e493ff6a148e168bf702640ed88910bee108c2fd90f90882111c87a8e1f1ff943e6211910f1c4210f487b8ffda88e51222fdc09903b622442fd806d0bf23ff49fe50c98592484a803d06d00da05848034ffd912211040ed80990bf617e4864905d00da05847fe50c98846076c04c88910bf617d42fb94290e4a50cc04c4895850e44da2fdc5f7084644547118441088e43e4888940b289117de2fd8895218a17dc88a90c9089609fc88d50c59cb209fc8628447218d22562188437086a22542fb941f22492256894827f219d17ee21180c9016e01bc036806101be2254218842b086e10d48f885fb2202448c807912904f217fc275909120ea11fc24d803d035a50f47b545fb80da17ec2fb9425a0e2058480651f1a15a17dc8554895a3e2058444a51f180da400c80284470bee400244ac165222a17ec834489183b60264211806d00d65094a1a88911dfa3bec73e84391de222542fd943a912b01aca238d5928912246035885f284a108ca258d5f1e123c4421284ab1dee511c13c8eb9289201bc0358ec503fe3c440368e83018e031403087330bf609fc7548ee1035a039416188911dd60e541978249245e225490c4891858606b403083310736092444891f0a89701aca12842300da10b42138e811dea512c2fd81631d4d51364419248a897511c0358d5d289350cc3925447804e006429394458b4e1002a21c7970f69510614f920ea87f01aca1ccf01084e3be276ec4271db950d60ed8099284a008c00c9435287245441948130a87b0b0c0ff829f10fa026c208875f245e092aa1dc1631d4550e60358d5f286f35642138d56a86b02640ed9425084650a48a89433865250c60118019026150be375942da45246baa15c023003204e2a14c02700321b7c36e8404a84b4e2c77f8994a817009c00c84990a4e100293ac02300321b8436f813691df23bc92241db83b6269a731c8711cb71f048d74e599cb2111c22491169cb3443c225911293533eec2238fbc813301ac04c8e6100da3de40b28fbc8133026421189a927be395e21a84311f8926a604c843508623f247e2806d0bf23df40b08f92813301ac7348e5b13523b1c37d87311cce1c5c21684271cb2399404c8e5e9353076c0358e691cb601aca14842d0866109c7328e6b1cbe396404c857d13510266035842300c2009c00c85c911c250942ed9275080239547318e5708fe126ca0580870962390404c8e52a85301ac7334e5b80d639a42118e5b2162399a72dc06b00da3944a128e5502c6399a72cc06b00de3964161827f1cb5082610482070e7950962fc941d9cce10b473241db8bc615e40ed941d2849509e2148ef4a84b108c06480b700d613bc784409980820262a11c6d30d9a1542a10c8c103ca255209fc2c300c21da48f9813f0491507e13f90cca83b507421a81db0846032405b84ef00da403406280b702c207cc838541d9d8e50742bb89cca83b076c21180c9016e13bc887466b8f820c82333c66b0d9a199aa0dc5a92681506621193dea4eb009c00c9274a82f0044210518d8e1e1d2c8c654158d821af42a041db83b6111c85993fea8270574801541182c23df29a7c5030b524d3aa07c6e50e511e6e23c869883b715e40ed806b1df9076e26584cf1d8e10b42178431084a2734387887110de21e440d9141107e076c4be918d0a4214642f786bb09f2056c44a806f00da01ac0308e7313a61cb439481af059e194c3cd842083b7503c76389cd085e10b438788790efa13344b88895084a10c426584cf0846031405b806f00d6076c7628ef707ee1a3c13f82790c8a3b8475c82c303fe21d40dc81ad1dd63aa4738c3a703f1076e037806d00d639cc73d817307ee076c347827f04f2191473b8e7103fe4f5aa07c42f085a10c40358f10a81b0dec8eb446b878211aaa05c0c500460652a04c8db11f6088c4dd54078f820c6a461c8c30e1d50163468966a8071f0c9225309802a001c984413f828604fc3b15401828a403a9ffc06d08624ff680193fb82c241a29fcc68d08c54ade18092b692c7258c2ab856b12bd258e4b1855913154fce0358f130ca63bf2933d26705dd3b1e9f98ec6a7ef0324062806d0bbe4fc42ee53f586ea0d3a858d0b1131615e44af50b18ac6159c4b14fed80da4ed2763c35d1fda01b48078ec71dfe031405b81f902c241d27f6cec71fda0d7477f806d018a02dc0fc816d1fc13fb676381651dff01b40358f0f1d0a14e477f4ec780da154c035898b1d8e3fb478790b11296031405b806b03d207e475550b180da01ac7428355121a058c85883a71d553fb61ae806d0aa6262c4a58fed018a02dc03681e903f23f827f6c06d0aa6252c4c580c5016e07e40f4816520e93b1e036806f00d642b476381651fd94fce06480c500da177c2ee86fb27e3142c2a853ef80460064099512d84a21dcc0a450b3818a02dc0f950b180da01ac74283311dd9429e89690b1214e1924859512da25a446c325911ca25b1934329912ca7db01bc37c92bca2e71cb48b9888aa7d7))) (q (q (ReplayFast.packedGroup 6 0x3e1a9cec03d27394e9e25c93a6993f19c464f428985960a22435c0e510d521a60718868a8c312c44334765837a1d92430c06910c14ec60e593b0a18b2384862545f8382054a9d0c0df274151761be91c0a8b703bc052530f838a4c3a96cc0f725b1063e0e5818ea29b0b748a654598ca61d0aa2bc083010a4c6aa2ac4c705c20342a29c12911b951463778728a613042400e8031080a506c201424da6120932a27c6d50cd1512e18d86c10a31512606f8742a88f0ef420e540b852e0bc23a1d3090e8540b6102902ca34b469481a53b7a8164edc81154458b4a14aa6a0c6f30dd21bbc6a04e598862420242fc1db10bd216e0ed8f0d10b63c420edc1db1cb1326664e938f193150fe0ff82cf04914c060749300a83301340848132a7bf14142cb53cf839604ea8adc61d0069451e37291470e5142ce07a845900f942c630f84770d31400616280e722b53ffe3cb879c9ef3015c0514f3d8aba158c2b48ce49d03014422b807c931707cc7c181f092f3262c4bc856112ed262e2b6855b13153986276845c9caf194c9e7409980da108c04c8f3d2166395c21a8431201a4f7c03690b31e7a026472b843508624034730900f0bf239ea730c06d1cae10d47308e7b82ce3f7a730c4231cae10d4036842b1ffe39846d185ad1352400272bc06d00d6047421180c5016e3524741842d084e3a0473d90b11cfe5064730943f2716395c74285351ef2265c39892849ef301b40358e83018a008c2b88f79130e160c0ca8e6ca87f01b40358e830bf250ee0b48e6ea86b1d7c3cc8228a86716a4297542989ee14629f7d3ef10f146ee8dd8728a84f1e7412454258afe1762803c27f200d4ec62c98194a4a7494c3d793b0a83f1b747c150b381320574859540b833a065c7a350c580da154c06480c521894fbe41f85f2a18b4d6c2ee50b38132057c0358f3d0132031405b815b1d524fbc77b84251e1207c408e90b30bfa14c486253ef80d602640ad8ea9018a02dc9f781f2a7ff1b3c36b834ea7df108c04c806b02b63aa46af8e6127de0edc9fdc3af0e494fbe035809902b64004754527586622432888c2a1045142c601380190922176c9ad84009e7b3cf48588098a18b0d647d250b180da05aca095081a10210f42219112a10343d422490faa00f09d431f5001818a02dc0f84ffd888638527dbd38b132d3de6036935b12ee154c2d685c91d8e25e42bb89809e7b0264035806d1cfa057c77e4e71818a008c0c64e61804e00642d294449cbf1b4c2974d9f8c9a0b0c07193110842004400a93d692c716a4281852e91271bfc3344891885e509a3a2c29f01350ed619780d6875b0ed41d644d38e8a134a301c1ff049117fe3a5870e8bef20843e48320827f23842774099827e108c0138023003202642d385a5080217dc09985fe8bf71ba438645f780460064099806b0bee39842208fb68bef10d42138e5e813317dc09f80990b5a4e2c21180c9016e13a424c85fb216217fe0358e671f7a10ac7dc45fb827e108c2fb80c9016e13a42d493ee8bef04fc04c85ad271617fc2fb90b30bf6224430193ff221d180e211806d12c6110422390f52002149c29b89768bf716b42fb90b32716108c03585fb12c610d42168535084e25dc2938ef48bf701b48628431284917de01180190b4a04ca09fc0990b5a4e2c037806d00d617ec6cf813f1e7a12dc2fb86031dc23c247418ec501ce0b0c29f889304f2420475c91f303fe092419783311dd639c4a0586009ce3031405b8e712189180e79e85f70b5a4e2c211853521624e2c3014f3d80d6217c2d6938b00da3bec77e8e7d1e02179429b898b0c0749d4300413f80da04fc301844702ca4002301c5ad00da400c30190b327f5180e06280b70c02180c39981f0827f16b49c5806f00da12dc0ed8435086242ac80690cd04f206ec29f80df211e224c03981ff27ae103409f4d9f8bf6026421180c9016e01b403090072832367c2158437086a3ff47bc91111efa3fcc7ff90112866037c13c91571fce13ac7ef803d08fe126c0d8943d1e79444604c8d9f0a7e16b48884f798b5a4e2c037806d286a3faa6cfd007283201b4a0f8d9f20063de4a19915702da3f72a0fd007283205940b08fbd1c4241a4a199156a817031c06287330729401ea0c80990b5a01b403590071dfa3a0c29f9111a7162652803c0990b5a401ca19938b08464444a1d94292816455ca0f540b80da01aca05543b80d650fca0ec433087e3bc2888c5ad28664e2c036806b2222356473e85370e4a49d638a857d132d44462d6938b0a6a2652803c0990b5a4e2c036806b1cc250d47284e57819202dc27789a98e661c941d786048bf701ac2fd89a91cc2399c219827f1cd526a62fd89a9086e10d413f8fca93533ef4225827f1f8117fe2ff8e57135117fe035941d1cc117eea1985ff0bf517de03581db10be17dc2168f0c8bff026493a8423019202dc036827f09de17fc803943b086e10d4888543b813216b49c5806d00d6507c74194358a7e2652a0fc06d00d610cc75681631d0d401e2d6938b00da01ac8038efd281739f429b8994a00f01b4803844b27f94e7e9cf90f7089643ea9cfc4410886445a93ad2750e4947c62158437086a440a0edc43503b543162d6938b00da01ac7548f091d0617a429f898a912316b49c5806d00d63a8c77e939f1cfa14dc4c545fb85d2) (ReplayFast.packedGroup 6 0x5746573838315f1573e59284cd16415216a42940eab97572c6284c4b8aea312a2b2cb390aca2c82625c5691895320664085730aba321aae6ccf10aba343aae5c55d18ad2ad62ba857d15692afe2ba8569157d572618c851e990333542b38c80959f2b142ae8aceab8f154496d854aab8b1b94ae1c6e91a21570637286eb179556fe3388b54ab7b1b3c29455bb817602e41ca55b98ce634f29fac6ef27e9466e2df919aab6f555c38455b58e660db2ad9c5ad28b956c61be839ca33713ec8cd55af95c2088c5ab55ad8dde1bc45d755aba7d21caa931c37d24c65302ad4c0bd0bc1569e27184db01a156962b08cd0ab47075492555698dfe1b648adc61b22b5187630e9568ab43156c68153f59046450427d85bf0a861cb409e93f4ab3f0f94297559d8dde0514a2e8827904e150aa48c6e529214c5e2b0856d157d24be497886e8477158498b422d845a08ec01a559b8d0a19a2accd1a92385494e1609252ab2f039c163920eab2b4f6c28f5593816620d42e250098dde13ec2df90090e595646180812906394abe02c92aeab1f16cc2dc8cf8ab1b348c92b8d10ab1751748d99512ab1346fc9bad3750639561e3e0877889c3136427055858d1a215aac1c30127c1560609493dcaaff02f42ef5145a28a1c32abec57919014c5e374931689d30334274557b8826445aabcc68710ad55de08a8154aaeb03e40fc9573819a13b2ab8c09912cd23268a088c8aadf143436c55178252545aab6c129064155ae26485ad0bd946b609491acaad3095c33455278aea549aab3c7010cd155962b883d323c650a28c8d1910e19558e00f803308014df636e861126f94f0627b93c0aac30fb4aa8555f8ade15cc64b555d8af6339aaadcbbd0ad62e3aaacd2a30a992e865d085711711528e25f8471093d51b626185de9907320ca3694a32ab1320eaae8c832ab555766678ce50aca31f2641c55b0ae2320aaadcc970ab23402aacccd50abe3202aabc6e50dd61b9c5e34b1f8af2158c58f55558ad215f464150e9817a176282ad05521d217ac82c50558bce179482a45e9a0ae439c2f490eaaaa7033c2ec55518d1618f28e6d1cd0b0d553e26685770bd955363678716a8a316fca28554b8b7e503aa55c611295555261f8867ca9cb13eca7253678b424d9aa53c503294d539ea738320aa8f21ec89d554583ca17baaa1c1e3034133de2d98cf6aa83048c0f094acaa7f16fc2d98d00aa7b07a4a9b553b899a17b2a4cc1e529311116222843f086643d2a9cc5bf19f954de925870caa6b1684282852926b654ce1e1953180b6100aa97c617045e18fa663c6e50dce331aa96c6ff0db154ae0f289888e8f1d1c38552b786fa4adaa61d4c30a9554a6094851aaa4f04a4a5b552583ca52b2a91c6c50d8e198aa90c871024619aa9eed3dd0a41214642887feaa3f16e4394551d86021bd439e532f8c8618fc1fd932eaa37544c150839caa33142c79c55038e02540a91fd23f2275226e3c8889aaa2f4f74a29551590421dfc0b754f98dce53e2a89c301063554462ad856d19f9543e695950d8ada542e09594b6aa130ba415a55078ada52daa82c4bd0c01540e12d8668a96f3dd4a5b54ad86fa52b2a80c6a3161953fe3748c58a3a7474c38454fd82563dd4a7454fb82ee4dbaa7cc6710e1553de8e6851e9a0f34a42ab8d06a9eb1bfc33154f388b601442315263a4c62232a78c239056953be3c687e8a47f0c0491f54ed897a13baa75d245063a0c045b4548d86de523251cc17f147153a6a50870ca9cf474c38754e58b7e1612a71c6771641538633b8a3aa9bf078c51654dd8af615f464954db819a0e52a6cc6bb0e5933de2dc8cf6a62b1f643729314a9af042c09854d5a5ea1812a1ec0d928794e261bb9388a9a702644b454d186fa4e22a67c9d3134e16e44ca54cd994634fc3398d3aa99705fc98d54c98062008409b54c786020c7a270c4e101a1479637291e4a98b07541cf54c38da6198a92ed25d0e19479609491e4a9831bc41be872aa97f04aca5e5299a5324aea10bc2172575469e1bd9249234e4aeaa5ed2452977474c9245485a90a2222a5cc56d0ae23252a5bc70d296b21c4a32c7c110365192a59c6c10a3552c607c84eea95f48fc38754ad8f8646baa55c67f0c7952a6344947aa8ef0be4a3b54a78df6152aa52c27d0579528e2b0857718f55286335887090bf143c36c485b90be216aa4fc5b3289952769ba83a0a937039c4095499874249343854839a35220e2a4bc12523c952562b6852089e313c43875493a636085c91d549191061c32a47c37b181d523617c82bca91719fc31f4e639cc644eaa44c3fb290f0904320548590e64922a41ca87025633c2a40c1bf01a1451e3269146a8ff08e4320547d81322392a3dc2390c8551e611c863ea8ef08e415e45f7825617daa3ac099114d17de2fb852092bb02644ae547383ca0682a38c12b03ca3e4aa37c1e518e551b62b5856d0aae321aa35c2fb057951a61c192392533493c3954dbba53217942f58dbaa8cf07541ba83baa8cb473428d54638dca1bac57b52999b7217a471a51d1896a4a627acc6f123a13d467ac8f50a75f039c17953a380ce4e8a9cfc4bf275d4c160dd9304a5f712e497d4e5989923962976c0f725d91d160208744912310dc44851f1a3e24e7a8c3c1b7230d3d062d18f409edf16947b74f878dbe)) (q (ReplayFast.packedGroup 6 0xe8443c883f0be6039c030839f058a06f425686cf0b5a21c43c6888f0b2e05dc04c8813117a122c0d148f386f62412447d319111d228e29e88ff0b5a269c03685b90aa623b229ec9a702721b8c06480c5016e01bc03581f90a7a026445189110e06252c2ef88f2922304e4383835e921b252c1be890c914714f40628139016e07e437189a70e1a21e441f88290132032406285330bbe01bc03588a311e752448dd82d303d241348358eab24ba12e44b7944891cf12e40ff887e8a7b04e44d386e32a7a256209cc6e3134e239c488853d11e604e44b589611336269427d913f10e221bc43c87c1104620fc2a185ef02b649144a2496192d604e406488e7018a177c479853d134e24444dd83990dc601bc89f9491237621bc35582d310463ebc3338961233639c24b0c0990d0a25827d7d49123760b4c38383990dc61c14197899f1ce344fc43c883f105221bc41188710f8213ec11d85ef0a8605040ad924524bd39862338698937701bc856911512de264c380890d137652424b5c8e712d624424ddc06f00da42b4198900e92f31f5c4c741399ce2239c48888f3019203142ef86cf0b2e16844bc8023003204e47d28fc8935f05fc92b496b934e15844b54987825646ba4b5c09912be1b3c06480b700d625e43e9896b1cc202644af83f1130d263e1818366930f1a8c4c748df91be22c2497c57b2c7923ce47394ce91bf04ac08e935b12ed14f64d388e711da0324062806d0bbe23fc2dc853d200a05141a988de8a7b269c47388ed11fe16e406480c50bbe24442b0806f215a1b8c037896f11e61c0446f892f0a7a261c3378667135b1aac8dd498780da4054342947c92df194c8a3492fa9220cc449785fa92db1b8c39687290662194c48f87011389259621590fe927b269c4d685b90b66261a488c35d11ce0d4c4cb89a70ac602644b486e300de275c48587050d0a199c3558729111620fc41488c09217275c2dc899691d324342dc892291cf23a447385dd8df6032406294d3259a4e2c4ba85dd26ce0fc435189ba91cf23a437f80c9018a02644738965259a4e2c4b785dd26ce0fc435189ae91e316a429448e791d2239c04c89670e06032406292cd271643142ee811d26ce0fc44788301121625b48ea94f892171a8c4da48f192161a8c48848e7819203149c585dd26ce51f496683f111ce1a8c47848e98df61b8c4d3806d00d6008c00c938b0b5a24f447d88e90ada04dcafe81d50ada54da49ec9a7127a4e2c2d686e300da01ac01180190af604dc38695a32bf924f637d898128561bec38186ff138a2304095893c9f3f04ac290493d923e275c06380c500de24f41cb924507061efc7cf8faf2282194c9cd566180da1542b2fc15d02b63ab2b2ec3030e79596e2d08724a7074e0c03b565986120ddc19a5657a6aa21c23a0c1ff0e8250faa3bc36f28ed4ebe16393ae8e8b03643a2561f8b3e587aa2fc10928bd50f6034943c8b7b01942de51b9835646e2955c2c9255521fe329887f1cad5276a4e9244acab16943055653890e0692b28c1e12355593e0919244ac9b013403e564b8d061c5ab24c12b2489591e1b887248803016c200564581f248d2b21d1db2c83467c9225321a6421c2ab1fc3032c7b048c48351ab89ee049428d91ab23b558ee16d9398a6eb4dd4afb488391063d2ab1cc5b3238158de044808f094558d6045808f0b352e3e8f88ef7171e3c42b19c14d0aa158c6131834eabe757bcaf9562f8d9e1b4408d562d87ee18f230bc6112a05185630a83e90c79095630b822f04aa0c4410e562b84d20d3ab14c2550439589e33086d8ac4b16b4302555b8032009c2004b85970a556ab11c5050a120652afcc617046618faabec05b026d54fea9f957d1a3155beafc8c769a831c0cab74d0d9a823432b10c57b194d587e2e4936eac3b16b4396561b899244bab0cc2970739585e2e48604ac2b0fa4283852eac271af4396485f8dfe217aaffc08f2bfd58468488f6b053e433a54ac37d06f62a52b07c37b06cd5836af78f84ac1712fc2ef5105a2021c9c882560986ee2bdab03c6cf0cd13e162858f84ac0b0b5416d869a89d302e42745603838e054ab00c1c702220542affc3c3006957f673d94119f2650447334e7b974239ec7414ba182b6057475443c9879211f25c2cba10aee2e123e1c7c3063556a605c95a8abf71f5c432858106cd51b6a36859aa1f341dc87c8f10a6871bc49a155f998620ddc5e655f786f60e7a185c30b1f09481623d9334971f10a477e4b89aa2648149a14b85970a2e242b68b8ea7931b949e491caabc7578c7d855df8e0257bc36c4b83abbe2e0a5afc37b16bd55562bd9554abeb045436c55f38e06217aaf8c30d061e00d2af7c3112bdd49ae02b926aabdf0c4c01a4c7d8aea15ec63e51458dca45128ddc6e5237557b635d851897072f841c18b82abd713342f9557d8b7233eaaafd55f2afa33924d6c9ad134a16bc4cd55cb930a155c4cd4c4b9896572aaf4c7030a1e0c4c36c51cf89f616fc8e755e78b5a52125b1c37b06fa2d8aaadd55b17495776a6095dd0e55578eaf18ff6abcb0dec1b255e382ba3baaaf0c7050db12dde5e9838316ed577e1be95dd86f62dba2aac14f0aa9319e62f85b318cd576e3e78888abb3043408786d8ab5b1b94ad655d783860e4aaead23b06f6085aae9c30306022d9a686c6e71a19) (q (ReplayFast.packedGroup 6 0x56acafb4121860e048418e48ed86f623b4afb56b19ac65ac471956b58db61b7c3709483a9062d5ab59c66d0d1d5ac62188e24ad5f56fc5a75407908a501c35f8634ad5b038406f8dfc840f07fc103831aad571bac914951286671954199874d109522167018dd31af622146f456a98dbe5aa4b55812314a95aae36f86e116615aa636d86e10aea04a409289f2a42b485421056a79c32109c71256a583fe5a8e161824aad4309e46b1569f9a4e5a763518cb89c63338c6dd8db70bce17ac718569b892e101a074c46108c603a4b4cc49b1fad5a5e307951c94ff1b7436d86e114fd4c863759320ad2b19dc67456938db61b7c67856918aea5a3e36e86df16a333a43388cee94ff2d440958a7eacc31b14364966081d303bc07484628e73039c39c568d8e020d3ab45c6190d3554261bb9137073a0a1ca84508ba06e4f3c2ca4eb79d6e10d484552b3803e4acab44c11d26815a1e2d483f70a5157ceaf98034ac77131cb1d568380c65a0ab42c30506395a0e03280691cf939be0d981ab1cdd5a0616080b2acff0e6c1628096acb71b7cb2d540f8b66503a8c9c6e90b5e464a413c6ef104e1cb29b0c3bf08da4d841ee567d8a064d04294805b230959ee47085a52cf3016c29451a3a31613d48d1567787060c241b25675853e03648bd4c718f6e0bba053c053014d2f76085810f0b2d220632682cf11012dfe6388bdd07062dfaa2cc4b928b159ce06a8076a91f06bc072876aa39344dc1bb91c8a86b16a429848258f9e209419b86c10a894fa69f489889f9f3f3c3004ed798aa523c6884ed3a57a1ae243fcf311f1606647c947b9897207fc1de842710fd1e56020829f286a1d120f6c1ed0f2a1ee273bce7702da05847f94e779cee058c7704ecf9da63b3c2198ed6ace300bc0984ff19fe639dc21a8ff0acdf5764098436d86da04c2b36c21b052559ae261929aacd31694302566791c216940e7852b0a12054ab2bc57f03293a5eb2b8e9702c23f52b32d665086a10cc74d56659d2e10dc8214fd39cda3f5421a8fd2acc70f04258841aacaf05b40b18e6cac0702e406684eaab9704540ac5505803a5412ad1c30906cd54f60e5818caa6f073c0ab4739858e1ce23d4c201052e1ea2a82c03108054ba67938f191e363c849748f22a99f12fc275548b892213aa82ac7310c1517a682a85e8a8930444b015431809a4612a15c04d026d50860ab81550172007403e53df8c964f443d288530cf14f66988841b27ab00449d8c01510e94dce0f481e3144d4d969b28c6903c628ca9b2c1e903c229ea958c4bb095e17b2359c4bb0d6549d60328067067149c623c9036a4bf04240aa51f982524f9a8eac5cb2a0a16528d9c0df24ce01da3a5d18b0e9617ea8d8c62f247d451e02e9293048543be2bd94e8a09b0174121501f8e62215a80ac11d2889401623386ab050e1a7242ac8550e593f86261847c9f6f1b5c368854e959f2b142b78ad6957f15ec2ba8ac090672afc56745c58b8a06143c188329f5f1aac8d84f7f8c26522a77fc47b0b293b1e28785509ce30174aff4e5b892a4d925c4c7310e2d27162ad9657239526ee0418001000a47e24d2c6f11711264e1619448930b1bc480f91c09303039c268497980c649c24b7c0e705de13444b6c8170f7925ae25b93d492c3023416e80d092b312c41e0841892ab04449d8494b83764ac249ec0ef097a1254052802108f9248e345931c92231a2c485c61328f12416309869a91db25e43f448e98b424f7a46fd24527b64dca45cc0df00ed22c62d685ee915b1ba447748a98c5645fa451c6ef203e48f229ed431019203142ef89a700da14f445688a3115222b4a1880c9018a177c47688b1127a4d6c4bb88df296d22c6036806b201e3c3c0ae8fc8915b22a42bd89a69153269c29e88a90b723b1c4e648a99152269ca1889971d8e24f49ad856f12ed22a629e9431019203142ef806d00d622a447689971d8e24f49ad897702523df4afe80c5016e01bc0fc8129074e0d547d892751f4122a64d3806d114716e477f900f02ba3dfa29ed43111fe266c4d380c5016e01b403585632bfa07540fc835d13ae17ec4388879103620fc9ec898526b624f42f741fb9cb6221a09cd19f0341018629e80c7018a04e437e83950df63b1c49e8061134e179c0fd943126b6572c7d28563121a3e3a29ec9a700c215ec09c89a7284214f22eed1b3248914f647d81390a7a018446081fb0bba265c4d380c9018a01b448585df1fc214e483545dd8e06247c4eb94ad0bba04ac4c0488fa7d257da030c8a30272018444780c90a6603142ef8ec713ae269c29e806f00da4454856900f12da222c41f95451181228e09c80610a7a223c76380c9018e031403789970e061bfc48f89c513ae0e541be90dd2132194c35c90ee911f04e4030853d134e031c062806f0b5a223c7db86fd0df21bec1ca88e91326266c1be90dd21321c4c32690ec911f01844d38533121604e4030853d0dfa269c2dc8923018a02dc03681f903d205147ef453d934e255476386fb111d018609c80610a7a16b44d3938b111f252c2dc895880c314f403089110e0624f2030c8a30a7a269c03085a10b461b8c38688711036223ca86897c911f02642d686cd00da22b445388a90aa622c48c583cd07ae554445c41a386ee263a030c06103d2269a030c53d0dc6269c386887b0fde) (ReplayFast.packedGroup 6 0x3dc479b865304e63c827b8c5331ee2400478c81c11ee5400629c8f309ee703c40a9944902ae3e7400e8f1b065e0b6c17382e105ca42cc7928f271e463c8479780e7040a47d27b8c4c71de63cca782c0e100ed179601680f11df201ac25580691ee2004400a83c11e5a3dcc78284c52102193479082e501a206a40e281c31e663c9c2f290011ea142060788ef900d612ac20f85330a7214d478c8f33038251247ce963b22d23c6c1728f251e4e06d479080e727ad3dc67b88f739e6e1ecc7a84f7181e23be42558f050836106432685330a7214d47908f191e660b940e084c71f393c1601680f11df201ac25587ff242e47cc40a8f7104fa3c947828f0a9ee3485c40a8ef90956131c79985e51e163d4613e8f249e17039c26a4f058bca3ccc0e280d1057e0b841728f231e420814781c64d04953be62168f309def0a5c17748518c923ca40cd842926f2214433c4ef38a6a3cc23d8c2cd05161ec43584eed80ce1dac43a87a3002a11ba773c0852245213e42c884e92ab194c25c9217245e106c00a8e5690b3039c168843128b1213e13b8e40900b4b0c79381b503723c6c4aa8f188f670b1c32484ab0f66216435847b3858e039c3d982ef0c9210bc42786a50cf11ece16388050f653b7e79282c701ce10c4a2c8f2104c63c9476f8f3508620b1c0738f1f007a01dc3a88805900a4bea76fc2c701ce10c4a2c82711e413b560e68151003a3cc4216843508663cbc72090b31e693b467208ecd886a3cc275dcebb1e3a4a740888f1b036a47bc7934ebb8356580478d4eb59cae3caa74cc653077a12e42104e95a67a263a0f6c39b035e07b20c1d14f24c2060a32bc65b0cad3a467488ef7086243f2748c42508563c22747d55f18fb15f463e4e8d80f21192615ca8119da309c8d58d1c978f15d42bd8ce095672a5c55986a51d092dfe5bf8c2b06ee2f1a742cbc318da0ddc6134ab38d4a2ab65528b7d07062f6a552c37d06f62da2551cb7f06fa0dec5b54a97952a2a5c552838315652a5654a8aa306ee2ab273fcb832add2f6689d8bc296f72dec1c18bd89cf705940b5816d1ee139d66a9839b1aa92b3e6288a3102562c6a55dc6a315752afe55f8ace9cd3038c9784e4f80ba101a725c0570dba1b7c1e1969a9c8b1b7436f801f2525204eb548d4685970b2c409458d839616340c84e43825204944fa4c5989ee471c2c24b6786f60df45b34c1381ea59325afc37d16bd27665d38c0b06ee314a4e4cc1317620ddc62c49c78862109477c49c38876443a4dcc1e523b5268e2b894fc9333140ca96402dad7600b24a0c23d1efd24b627a855b0a35234e27b81250a3500b649889b911a600b2490c089011a4f3243fd3b710fd24762d483f72c6d24561f892e4921f16949a548d38ce2270a462d3e928b92296047808909412276044808d0e3a0aea016c02d06b627421aac6d10daa198a016c02d06aa2742430d2d10d3920361819374901719bc21b908086ab0d5405f80b503e2202a1aac355112d202e01480bf10162034038816b1cf5202e00d80290262030405f835d10c22314452835702a222741ca837d1015218605f80890052022c43f8165134620361ab815090173e3c0b08f768ff312c446947af82f205f43b140938c9a3c0a016d6bb012600b23c1c6d1289d171e0a28f728513214c3d2419b9e3e18c479441878bbe167c2cd4093925a030433780c3011e02341378ed30d3900b601680c101861ae4047808d0d3901fe047808d0d3d00b606080bf005a01fc380839680ff00b406080bf0cde4af412d8396805b2454034808f011201fc046808b12420d5c9e189c9138e3f440168e6d1c8639d47428e7f0b0612dc1e0846f0596160c1b0880d10161e8c3d791ff0ed6461c0c3809300260a22016c66f0df20d5c9e189c90c8a0224014808d011600b47278e991daa0d8416585c70ff248843c1937f03063aec0cd92a71cd1171e0478f05078212c406180b50cde106c211842f1e162e24277402d83721be4322808f005a006c046808b096e14fc2e38e951da20d8416588610842107c1de84231de610144cc8b89294e243a430c08f011a3b440448e4b096e01a403f87f9242e488490c937f01b23ad413a8ede8b8f1914044808b10c21fe43c185c7128239141b08105230d171e43087fd106a45b429f84b7037202340458e8d020a160c8a7891d0706171a4a0c64510c2485c25b81b900d201fc04582cb1282486406c8e8f04d24af24e4c645011e022c7738e91138e39e44a08eec938f1be43378b89011e030c05f808b0cde1f8c2ef894d8e36215a4a0c53f0b064eb2490c645122a030c06080bf016a023c046866f13b22484380894104b62534ab389570daa0dec1a78ee71d9a3af47ce84b1078243242999214924327643228915124225344ab837d06be023c77383c10962023476680891c92248418b93c31cf2051421087f90ffe1e5c8f990c91d7a098c1348eb11ea201041008226929b0d4c44b491d811a022c7468e751daa21849439186922b24c448a89d1018202fc014802b06ba0d5c0a8825f123a39f476083310c963b949088f02922b271c4e480c1017e0d741ab894d072a24541be8ee49cbf16a41fb8e5f267d172e0188511206e54f42ca447188e2172c2ca56bb811a023c95f548787fa521ab5cc2bb01db03b405256b786e208d415a55ab86f6))))) (q (q (q (ReplayFast.packedGroup 6 0x167478e81ab0699167606980130fca0ed677c94591c810a060ef86b91ace003c0898115030e3c9c1408f2d0c8a0ed479542818d220a0436c43b58052008c00781df01a2034c0c38f2704a23c840888f1b015a12c41a681ab1e3a004c3f28ef90e8639021a6c08301ae4f641978ed485030d341cb41df876a061c79382511e42044478d8115009e107c7978f37097e12f47958f330b3a3cb4329858303be390406f80dd1e4a3c74798843525fe323426e92ec83bf3c6c0278f2f097a3cb425f8f330b063cdc0098f1d01c63c940ef82810ccd077e0098f1d1e423cac32981df14d50ed60c38f27076a0d0c75d43b582223c6c04180ad094e094479080670ed61e8c1da8f37094e020c05680670ed220dc79586530d610ed625384c7098a3cac79986b31e59061e1288f2100ce044478d8083015a06d41da841f030e129c26384c50ed63cac7998f2d0f461ace2c18866830f0ed420f81111e3606d41288f210106045408980ad001e359c35986451e561d9479181870d2a3ccc79684b70b063bb23b2c0ad040a0d84864873f8f3a1526910828c830f1a4c34a86d90dfe061c2a485e08d671ae41da441f804600a400780d3009e03442608f2e876b044478d82511e42008c014800f1e6e0ed4069804f01a23cbc25f84bd1e563ccc79685831de64ea43fe8764876b3cdc0888f1b036a09447908067010602b49e19219242e0ed42998f2b0ca64ec421043b582223c6c04180ad036a0944790806727861da441b83b51e66107c3298f2a883f1c9c05686b2876b4f0c795953704a23c8432981111e36020c05681b5076909461a28f2b1ace0454089802f04be197c79b864502223c6c056825104de390420f84b9009e037c7978f25097a12fc1368f2d1e663cd41e08583086e201c20d441f84de107c72042519ace0454089802f04be197c79b80230052003c068873f1c82094407a8f2e8e7f00a4011800f01a2034c08a8113005e097c0888f1b015a107a32cc2671e3d107e6b3865f1e6e12e43228083001e055c37f86d90cb23cd421b8ebb0e7d02b60178d67057e47ec8968f37106a097c0568f190226045432f40ad80520afc011800f225a3cdc01791fb106a097c35a80d10cba3cd43228f2b016202b407f944f2a5a09bc7208437028a058420f8f1d1002098c3ac90811e3d54b68008148a89f00a415f8023001e44b479b802f23f620d412f86b501a2197479a86451e5602c43bb8801288610bc800841ea8873cbc3f280f527d33c740b08e40906b47ec1348f25058a20d2896d1fb058e44b28b7c14922de256232fc65f2c4d47ee79082c31e4a0b3c79382bf001e47ea9e6c1bd1d760d0c79351c78362471a9e1c4b91e554ede326938185063cd29bac2db24694bfe355827f0ccd496e042925aa5d347cc81652938026071e78e81631e61013e07080e525d1003e795800f1e320734793804f1e5e12ac0e3400f9e62013c79784ab25fe3c8429c81631e3a003c0df81c31c823c6c79380e110c5013e0278f252526093e13e8e40809f4dd479a92931c82004c78e92ff1e4206a416180e3009e108c22a8f311e563ca432683bd27b2093c25b87a51e6620040e7841d0a723c620cdc331287d013e06680b909de580c2d392ff1e420b0c9ba8f35252639048a9807d009e066c32180371e3e07fc9bf824b0f3a1e5c11482971e46128c34a86671a6d4dfe3268f2aa6eb4a4c9a5c2831c81093e05892ff1e42193425b824f1e66073c0e88f1906623c9a99ed1bd1c814bfe949917889d3124427452fb81c6037c974cf1d00263902953c2c705e520d61a08f26838f3cc49498e410352004c78e81631e32071c137827d04ee3c6c7908f251e3e020c03382cf0736038c15091ea8ffb20d43fe52939e6246f40b681c11e3945e61378e40a25b09a4792488184e23cd20acc1cd02b1093621b864d0499214607b929487133ca41de885084a309ac1398f250f663cd2009c26f001f3cc40078f2105063cd401680f100d60944794843f00263cbc2608f2b077a0e247918f5505c23c9c94792951e663c6425b833111010e2679082831e6a3cac326800f00263cbc1288f29087e00b4078806b225a032c1738f2722f2432478c87a51002511c299853502ae5124799832f1e3649e41cc8388a2f30cc493f87a5100214e4a23512d850e1304b2292952259004e14180131e6944b60e181bf25d11796a218228801f003c128cf3105063cd48a98f2f00271794795400f85063cd47908f371e523cc421f82771e3e066c9ef400d83720194198800d2432481c917801304a10036006800f22593bde07382bf05c60b7c7908f23109e3c7c86491791ded4a1e15f82d705b23c847938205066209443b9914ea4df3c641a58f26a4c30b0477b5215822657d2908c16102a23c627b9c5330a7e3dca8f7c1bb036e06c478c8f1b25fe3c7276fcedf1c81471e256926ea30f09dc78f40f380d603cc068516da43a4e02891c3451e3142ce0e781529ee307fc16184ab00d2039c26384c51e663cb40438f711e3a06c490c92171df242ca7b8c087095601a477c8f710ffe485c8f99219049206ec0db832f1e324bfc78d4f7187823dc420d864d1e693b7e77c8f2501ce00f403b87510fee3b7c79b84c7098a3ccc79690b39de62562840c0f10fca390477c803d1e093dce0ac8f189ee30f0425889590836) (ReplayFast.packedGroup 6 0x6b40b080f3276e390216fc00d01563cdc21080111e66093c13281df1e423cac0888f1900ca02b40118029002658ec77c8e411e4a1d8416f87ff100247cc3ac81430a910b7e79581df1e423be4014802301563cdc0088f332c763c940098e41132619140888f19015a0194132800d049e10843b08959100a3cb2055c00d00223ccc01180d71e3602ac79292971e5e3cac0ef8f210ca6093c13281111e3202b407981ad1e3a004c1da40ab9e56077c790865300223ccc006824f04ca044478c80ad004600a407981ad1e3a004c9478e4110b23cba006c26503be3c8479581111e3202b41c680ab0b3a3cdc329800d1e4e0b6416f8f251e463bdc8648f2f0f4a20049d48e991e5a176c79440ab819e09940ef8f2100223ccc79581111e3203fc055804f25f63cbc792869105b60b540a48f371e461dd432992e88b3b09940ef8f2102223c6405680ff05ce0b847938f2303720cc4945438d84ca077c79080111e66035c78d81111e3202b407f85931e5a021c1c6859d1e6e0b9c79381b924f5167606b8f1b00223ccc2c98f2d0afe09940ef8f211e56194c9d6438d819e09940088f3302223c6407f80ab009e4bec7978f250d2205243b787fb0719107e9a58f34872f09ec72041df82223c640ef8f1d02c245e21c6c0d71e363cac2bf859328c23cb20efc01303be3902132cf2b0222400478c424f804600a400780d3009e034425f8f2e80230e3479580ff02223c644a587771002093c79081bb0a7e02b413482651e4a106497d8011240d0e361278f2102223c640dd8f2b0a7e02b419782691e4a4bec137826304ca390478f803d00ee1d642ce897910021914a0b426584e209bc79a84371c81093e1cb8f251e56093c79b865304ca044478c800f083e1cfc197838c84cb3cac0888f1901fe0b5416c8f231e4e0cc4132894a883f3cac1278f370ca6044478c81bb0a7e02b4079424f872e3c940888f1903763cac29f80ad01fe003c16d841f0842481c12783311e3a47dc7934421810a021c79186951e59093e1cb8f2502223c640b0824e872f044478c81bb1e5614fc0ef8e4100263c746cf938086ab194c07941df822246f2079d31127aa108206bc1df01ae3cdc0888f19004600a400782db083e0d5406880f301ee4fa21aac0d71e6e044478c81b301063cac03280ad094e131426384c10ed63cb47998f2f10020f0429f8ef90831077e0888f1906aa3c8435983311e4e0cbc79281df001e0e5a359c6b31e491d969618f328d67077c97d87731e56044478c80230052003c3b241dfa5f6035c79b83551e4204440bb962f1e3206cc79580ad01fe003c06782e705c23c9c791833106c2077c3b98189096e15fc7998ec70bc1035e1aa8f2102223c640d98f2b015a194c25c87fd100e3c9497d80d706621acc79348078ffa3cac1aa8f210ca6044478c82d51e46400494347fd9e560d54790865302223c6400787fd100e4bec39f8f25071b0cc41c68f26900f3cac25c83551e42194c0888f190366020c03280ad0ed21dac8f9880101ae395c00a81450841035e79584b902223c640d980ad01060d54790865301ad1ff679584b906aa3c8432981111e3206cc04180ad065e035c39fcf2b02223c6407f80230052003c069804f01a23cbc25f84bd1e664c1479643559e56044478c80ff004600a4017800f06aa1cfc069804f25f63cbc79282d725024dd4948825f097a3cdc799832f04da3cb479a864926091cfe0bb83550ffa044478c81b301063cac056873f1e6e09c41378f351c821924936473f8106044478c81b3015a05dc1aa87fd1e5603fc01782e504be0cbc39f47fd9e5604440118029005e003c25384b9096e3cdc79982e504be0344189811b0a26143cad4435586aa22023b9cf2b02223c6404181b301fe02b439fd001240d0d560bb8f2b02223c640118029001e19bc1aa82e50e7e1d9625384ab2886034239fc11102ee19bc1aa82e5083e19140888f190366020c79580ad04de49b47204355ac5e0d5433186d302351ace16c82df1e4a3c8c97d8ee68d6309bc790469182223c640118029001e4b4c07d8f2725020cc4790459d815a44d4791808512f10a061408f18869b0d3403b454991720d36003824885034a4c99e42658ee640b2128c2691e41077e3c2922f040a061e198824882233cac0c381df1e6e0b94790825105c23c8c10280ad05b63c94125864d1e6a0b9c793927f065e044478d836125f609e478f82b7052e2a543d44251830e077c79b82e51e42044478d82e71e4e0b847918361040a02b439f41df84ca1e740c381df1e4a0b5c79082d504a109960888f1b030e077c79282d91e4e0b54791836105ae3c8410280ad0a91077e79582811e420994720806302223c6c0c382e31e4e4bec0ef80bb010602b400784b90ed21eec1a68399073607c478e434da5f64a9a132c1111e36061c1408f2105c63c9c16e8f2306c23c9c0098f1d07364bec3d482651e3d0a069e1806725f6077c0c381111e36020c05687690f7647cc1408f27069a390400988691e390d360ef806702223c6c04180ad24323cac766895485030b7c128cf23040a3ad20efc1870176044478d80ad004600a405581b7035606d47998f1d1e4e45a400982e31e6e39047908f2b1d9a51620c3cf2b05023cdc0148023001e077c06880d3030e3c9c1288f2102223c6c05686530972)) (q (ReplayFast.packedGroup 6 0x3b9a130c3012c7909462819686849f04ac8ec8520849b1b84b23424987d650d2107c6cd2661082e65786a319f9077e23d8698838f0cdc29b91c0837759dc91c828b033b1e1c0c2415187060c240a28569279104fe0e885de822311e434f40fd814603bc8ca40f38e36127c90f84a281af08e47bf40af81c60d32027c19d2cfd0056080801386621d02008c011216a0a6c8414011853e0a6483f400f9932327c650400d8d72131434f400588e6430a001c281000a004c720800301ee071c78e40039e563c9406b8f21058602bc29980030ea21fdc8fe800f001a04fc125801508390036057853300061d443fb800f1e4a035c79082c3002600148fe800d1e5e03f42558419002a0924197929c801f004c7684003801a003c0a880131c823c9406b8f21015e14cc00280d3016e02d40068d67065e1c0c0018f330a8e3cc421a82df00ee3c7c01f8011041e45b479440038586004c7208005096e000c0d88f1d0fca3be4027854900120ee43d24003800a034c0098e4100c603cc09f8f2f0862000a06bc00d001e0d140a840038ec2000c02740af801a003c0a94005800a3caa008c00d001e0cfc0a84005801a003c00280af050204442998152800b001479080d71e5e04fc00882c30026390497d8ecd0e8504fe329813e82230a0403681bb0962044479641bb81ae3cbc00880051e420b0c97d80f306aa04fe326813f1e6d044606b8f2f0026390400792091d9a035c7978011000a3c8416180131c824beca2c8f37027e0b843268f2321921e948fe88010ea2107400488b881af00440028f210586004c72092fb001e2164133843109563cdc3a1864501ae3c8c04682e101a201b478c811103be018c90c89790ec248bc0038145049104460dc81bb1e4d035e0028f210026390400882c309564bec21887430c8a216479b8267040a035c79382e7022206ec78c92df0116023c78d8f2d07820b543d58809051a060423741bb83761d92088c0051e42081404284ab00263904218801105864bec031800d001e48643b0922f0a6609240a2811081af00147908205010a12ac0098e410862004416192fb00c6003400780d724321d84917853304920cc4088c1531e31035e25580131c8210c400880051e420b0c006800f03723c6406b82490f4a47f43a888b90012054c29983b881af06e478c832f1d7502b63dd9260800b001416e8f2300224bec13192f11e3d0016037800f000a3cbc9048f2d1e560014797806f001e02b479984bf01a200b409f8f371e6a12fc00880131c823b341278658815b004c7208ecd0962021c0028f2f00de004497d80131c8202b479a813f1e6e0b1c1da8979007a1962056c01100263904007802d01a2130479b8649058e02b4436400580de00440098e41001e09c479a802d0892034406b8f2b0f663cdc10584c7098a097c7998f2d065e0e34891853f22de256400288010eb2013a06bcf351e5600443d986b51e6d02b69e681bb1e3100460088f24809f10c47824011822209449bf80110026390403691bc802309440088f37005a004c720800f05a2013c06880d71e5612e4056404f85a2004c72080cf094e013c79580ad886e1d0a027c0131c82003400791bd015a1ffc8f992c102a1004601680131c82003c00882db1e5e034402784a7098a131c7958f2d1e6649cc04387ff242e47cc985803d1e3e098479080131c82003400793a3049a3c9c1979211072a0eac78e434d858e4862009cf51069a3cbc07a82831e6a00b40098f1d00d6003c795841f07123cdc26080d105ca0b841738f211e463c9c864922f0f6e502c8c343899e560d3479782831e6a09dc8a98388883f03d41418f35005a01ac007864d0c923c8479b82e524690d3635882831e6a0d347958397858612ac217864d1e16205490b922f25890d360098f1d0bd63cc2133cf2b1e42099c78f84211e6e21643d9841e84cf0b0c034804f094e0034007884f1e6e13142638f2d1e66021c1e08ef904ce4f643b48841243219348f98751242e3cd420c8f73065e0d341cb4267801a003c0d881bb1e3a3c640098ef31c8225643ff880123e61d64133834c88430ba47b88ede84173cdc2638f3300d2013c253820b04263c7c79182c124b60ed68f7838d837606f493742df807a034c03b42d5858600340078755245e15248de8267865e0542132c6130c81093e01e82c725f6516403b8f210ea201bc3d3800f058e4deca2c8f2312c23c820efc695010e3cb209fcf3502223c9409f8f1d050639040e3c16d1e6104fe79880f925f613040ef813f1e461d443d3824f038e3c8209fc0131c8203e4260800d001e359c1328077237a00dc01f803d253a054c7948f1f06920cfc229863b027e4b1a132c4351e55093e006800f23fa49fc197929d1e320cc479382e7074e4aaa0efc0131c8203e4260808d05c24a548de41c7801e01bc4b082671e464dec78f411184fe3cd206bce4125f63c94006800f05b60b5c16a8f371e423c8c32590c90f4a20047958437274e14cc0a991bc815b003c069804f1e5e00b497d8f2526ea3cdc0688f2b097a02ac1e08f2c815710dc9bc401181f64dd2006c1111e323cac06b8f1b001a12dc25884ab1e663cb4797859322aa071a006c1111e32008c014800f00223ccc00680ab1e6e131c0689443001a0044799824f04ca077c7908f2b02223c6405682df1e3a) (q (ReplayFast.packedGroup 6 0x1d1a79fc6fb189359f42a84747a6b6142c381855102123cc22f8cb2714922fec6248cbb23363332204d63f1445061e16181ff2cea061a0cec5f112160674204935a8a9b34c4a378a86881317c40ce850b0e4614a41f4863707fa1c748968371081258d41b787212cfa15348bc960d06bd102628586fb25ca4d041fe91850aa106762f8819d0e3a1bec204419d8be2067479f8747180e30b42b8891117d53cfe1b88b57166215b45a48b03ac3e17248b94747833a17c423f836f0e461c743a38a8719e231cc0958d43101a07540f296171a611d1e1b787470ada45bc2d685c918ca29dc699812b0bbb1774a0647479222142c391871d18fe15dc67185c921023b320cec5f108fe15fc1b78b0323ee1d1c6788c4f180e3cfc181866f0e1e33cca57887110de21eca5e87d722821fbc0ce474796061d1c616950b14351d1e8fb8b030e8e32848db8a868e8f47dc58185f10d4611fc1b78723052a08e47bf86131e7e19bc181850b0c824624ab1955b21ea57fc01b950b295e28bc5418a890dce0dec8d38747058245fa0cec3032c1e06748fdc1972bed0676181837b2c1e4944a0681b7033947de48885f0a3e70f341274b0386e22d5c2f8837112222c0c59851ef86f652428f0d23915e52c0e2f883710c2611fc1b787231e7e19bc387887110de21e43eb881b228220fc11c8641079a14643608b19160a2d6458194fb2c1d2c0e2d685c9160654ec2f78b0b03ca2792581cb03162a50345a651d5ac3e172497986069e7f184c31f8f3f1e9146f653e8b4f19d2542c69c51b787a6093a8cdc1e510193a16676950f15012ab65568e848be30dbc1b886a30be245bc2e48a7d184631ac5a78d3b19d2349c8c3c37b060604acac4517980c24fda8b9c5910aa517c638e872326b644b48b785ad0be145be391915f8a164dbc2c8854ca25b587c2e494d498db0dec4c745f18d460dc41b7935b023a17c46938a7d26b604741b8836f18d62d3c0f28c27901a308a2f8c6a318da309c5408d2b16a6079492287c70f2220fc2f881a6a247538453e50f58fca166a877c4fb0b7e150285ac38323812ec637586e5176142c6ad686f71799213ea9f8d24859f07a44274187859e061a4e3c6ef2a3d266621789c68b971b7c4cc447588ea172a841c1c524f142062cf91d4930312bc4c0507f8da6581a235c4b108d50e9607d83a4a05b16a4acf44718b3e11c280dc6132aa14006b4796929f1b00e4b394e5b897a396a4b5c53512d534363838d0c9ee716849934f718a0659ea7adc0ef2d313d5e2d285309ea712bcacb4f518dde466a79bc0df26152e860af8ba086171b841854d0d8dca3432640cc7b190123362d388cc9e6b168ca514f3381d63f5a798c131026a016c9b34f2f80ae0f0c24b84029deb12f4a454e9181b25102146c28d1d2210d421684271de90a361468f2f088210e477d4f2fa1ea111c778428d851a43da796c5a50e621802795c5a709be0fb424f44f18af613c4414484fabee49344274f298b7245ca793d24b0bf53c968af84bf0172177a791c1e511893c860f4856f0bdd04560a98109022a511278fd5cb259214aa78ec6ff29853c6e1f68f198d1651ea785c68b0ff93c1699f86d32d0d3be60f095f69def1bfc281854a9de71a0c42b4eed8b4a1802773c1e1227e3b7e92695f69dab05fc1bd87fa83db038c0f6428d851a443a768c36f05f253c2766cfcf09d6180275dc12b03413ad61ff840500ae459a74ccd2302fe2a22720cd2502fe2a2a6cfc4c109dd359e0d881af110533f62ba8cd699ab1a7c34c8ccf85c21ae263dc57d0ad215d463d4c9f810a48c264cc35102693236aac86049873154408495c696f3051419c4b2b86060c7a54ac2e304bd29ae0bf81e106ee476c98f95a2932716b4474496182fe568a4aac5b31051252e8db833491d70c2443248818a164cca18cc81b2b9221920cec3192c1e040c95d960f033a4dea436c11110cf1b4c93848598dca43ba0b9c06500c605ca427c57b239520e64c28887111a1f043f7924502b657da41bd2cd17a120d67c691ca902b15dc8e5480986f648f210ac25b0cc2197c10a831483db07b44344807824604a45124805a4760c84400c12302522842361c60f0de61b0a07ec613022209947a08055055a03f23ffc7330e620d7a3fec3ed0c851fee8eb87f9910e1f5c41591e08fcb06340c981cb0b291ece02d94c908091ea605d92e68f4f00bc0199563265e10123d2c05b258d1e1e19593868eef57b4386477586ee0e0c61c477381c60e6c1b087a88ed710ac3b4d30712b11d9604387f88e87078caf5473f80a6516a359c0eb00a60292358c12302de561c8d746918dc257c436c465996c62de22f5c5ef107216122cec69f057613149674593aa7e34d2007c00f0b2619dc33a8d368b2756e469c454980660a4c17090b08a8f0ddc0f0932089870fe4a19446f8e361292210c1e10246527220fc1e120351076475863488331b9469143b98062008409843b5824a04a44f643ab8756049409489f0875729540918b30871b0e34526812316550e36092812913d50b7e79e82df0aea15ec6674389811e130c9cb401180223d6c7a982971ead0d56543812316ad0b7e79e82df1a010d3626f916285bf3cf42b78cd485b732d43518d1a85ab16bc688429b9a2e563c691428d9d2210f477e42818c32184c34742678592) (ReplayFast.packedGroup 6 0x201c0bd889911c23f1473391a500063eb46058039058a316444fc48b095221f244cc181033a1c84391836f06e2060c2e8898b01d6201409181350a063dc48c2889f0f9221ec44c913b1e7e30c244fd1af11330de45b8480783421e3c3c5919d23524732402c5d10f520e4c2fc81d503222014630817f024659040d0480583aa201409a81231f8a000cb218cdf049e122c1e69163196d20160ea85031ee2238408e9185100a40d40bf916f1e7e3492402c8e1023a0ddcb218bb706f31c0c9da418383020674299837106de1c8c39081830b5a17442e78191163a2d144818b09120223fc0f091ab02fe2ccc8118f7111c21ea42fc898b026204748c293990726410406980ff14d6476c7ea9033206a1e2c16283792352481c2548588830706040ce837106de1c8c38e8cbd0c0a20040ea81c103863edc7df8b1d168a2c248d5817f166640d47c38bf0830306741b8836f030227d438e89e113c61c8c40289f3030604d416bc5031e7d060e4f089e306f627ac44c88e113d2060c300860b0ba2173c0ea87a9261a0e4cafb8f5f21ce1fa4245881b13ce477ca14418385ae060a402c7230e3a48d216bc13d11c227ac80f835705ad20067e7928485af27844f1837b071e277c7d883090de20cdc4c2868904f21f34afd8fa90c56421a0c1c9e113c60dec0c1838f1f623fdc0ae926106bd060e4f181830bf2154a0c1c6050b5a47bc1ab89f2830306741b8836f249e49e42d6818106ea0e3c0c1949106ae28720c1d27906e2067492785ad030647bc1b78181071e0d5c54341838e461c7493c85d106de06740c092b503e2182c1c982e7265649b428193710bb61a720c0c19d24f217440c8871d0e460dbc1b8924f052a060430588010a064dc47b888e122a604749098131005204240868183248a1f243e0887b0fd2472c16b8f3f14610b5e1bd88052bed060e2998a0b05ae415c81181831fbd0b5e16b88059dd605847fb42d787360df473b89f725221c0c16b834e900317440c885ad0a6604d44038805142a282c44f8a11100207640f384f70a363ec47c58c5910420dfc7de87c909620c74b4289bb060e1d92402c13524da0dec4028fb122fe059c930d01f05063baa403d0571f2649841bd88068303067493c85d1032216b4390872306de0dc49278533052a07542fc898b01e203dc93d813524c249b4afb837b11da20343f390e71dd642f4041838d2282018c0c08f530e5d498650a8a111002498427b851b027a545293dc7230a063dc447091851e7e4ed4381835ea4f31c7439087231f9e18144c5926f8382154a936ca29144a201c7ca5261941620047be8fb11f16060e1be8182a49f29c450f8303249e29647b888e1023a04c418e81090f9221ec9da86e30df61c34545524f9c863e5291acedf23de47960ea9624a2ff29bca418a571f2a2872402c6e50e1a21c43e0880523ca45fc50851e58dca1c3443d87ef10e21f5c3e0830306f649149188edf23de49441b2914502520e340c081e70b820b1c10088ab193d476661896511a4945be1cf87e90fd61f0443993289f2b47648d04cc79452289451891e513c532f639187210e3a3f3c30281bf131504e692281e1027132b61be837b15c92fc6b048b0895cf2be491c8ae69653048c0d14a49a33a2922567d40d249e31b2525d6132c1d2926567924516351db63b6809a94830ddcad14a2ba9c62d5a441c37b06ee28223a3ca210ad628aa1fac1e52bed0c4e7ca965f1fc5068e0f0880c833b068c1ab916f0b9216b43a3819d06e20dbc9308313195a48d4337888314920fd461d8bf11482079465e4a4998822ca45fb43f58cde220ca868a4886274984525916f0b9216b40d187030e8e067428587232c6a0dc41b7926d2bf20c4c1fa8cada46a17c62ba962087eb29242f88cc70e1a21c443c87c1107e32b45e8964f16190c4e33e937d27c60c4c1fa4cad965255145fb4b29965247bc656526da4c2292c8b785d30b92068c3a3850b0e461c8493684ed275603bc07a926f0b221eb4230847b080e017415b8697067e3e12937c7030aa149b63a38a4b24c21c8c93685910f5a53cc22d847b080d49b60d1870327e1492e698856f19e1488619f855094970dc40d1916f0b921d1c0ce926106ae4882524ca0f1446279c5258a490606492a910ce8f244149860d187030a1615442c89270a4b70f54127524b8dca47bc4838bf10256283a594cafb23de2ca291aca490be332ac593812b0be132f676f8cad997a292ca868cac91072c3457d8b29164e0dec4415231a62a31b2910cb25075632a4a5b8cc89dbf3b7c8e55211ac823aea904c61323ef1a24a3c51e1943e302ca868c30a33707a40f08a16a2ff2004a5b5179980e286c0958b0490730ddc184883928b9068e3a3819d06e20dbc39181a2a2bf30144c38a188347457c63a8ccb1796142c9ac927119e634cc5448c2f16b205dc0f2812b03464c7c0d0515f8a16457c5ef8c4717020e0c938933302ee16b491c924f2381457e8bc85ad22bd45e68bc88870f821f5c8bf8479233546de9a19247073d466e5cc8ca9148e261c592517f8a16166c97b817722fe2c146038b6d143630740959524a2ff31b48f05179a8ba2e645b6837b0e5a1cbc23c86ed0d56430c5e247478a161c8c1b88f3f0e8d45ce6358c23059e34ea3a3c74706e244b61b7835ea1030284098474786e2)))) (q (q (ReplayFast.packedGroup 6 0x20bc44694d90b0d1cbe16c836f071e0f1c0ce83710e461c747d985d103223e245198b6515ca27dc5b084f70e5e1efc3f3881906420e7c28f863303aa4ee45b4860b127a0abc95f472fa28246a4397872d0b0a1aac376846721862daa519c3c705b206741b88a3313fe277c92287bf0f8e1f048a091a9103e1fa4397872d24a21bb44fe82c709ee161428f83bf090a4742519c2d906de0e3c0ce8fb30ba206447c483c706e205fc0d18aee90ff238443f49f99cba05947bb49bb82c639424adc089056d21fe43f8b3292af05fc66e812b168525261cf924d2491249666f812b1689227e1bd880d073e1fa43f3878d2282475c210cb4323b627ca16cc89f078e004c0ce837106de1c8c38e835711fe24944a484210b5a0b6452c857515150b660f082d90aea349444c8b5a85b32ccc16c8cde92930dc44a1ce4314b2048c599492586e2004c1e3889f06ae23fc4929483128616b41bd91d7111a1fbc0b495f692870dbc391871d084310844004925913e0f1c1bd837106de0674009835711fe04d438187230e3a24942d686051002053c0e18fb71eee0d3c13781651cb924964a489250aea250c4f44925968627cc0f0892492931774406894583c22a1a4a1c37b03c224945a1888f23ad24961bd817f23b61e2c8a0922b149523fe7b888e1026204241bc48af805204c243fccdf14b205fc43f489f86ae1c8c3818371106e004c6038575185920de2818c488f5f2fe43518c228843053c2a943c786de1ebc44f83c7106e1c74390872306e2067416b88e1023a3dc4210831d0f7e1f24915887b115e23fc4928a3091ff0c743e4887b0f8e1e443df91a9249228cc63091db02fe075430285ad0b0e1aec91248af97c649245f0483785fe0c041818f8716b910861b7872306e21ebc16b842117c222bc5ed86770d4620dc5e7442186de06743d788e1023a1c84391837105ae227c1e38f71248a1efc915842111fe249662f8c7702fe263c5c18903abd204c247fc7af06de004c45788ff259a31ac480c6a3188d23fe2be8c36915f19bc1e39478884319bc1b78a31084251e451644218cee1a8c51092cd14450f1e44f872306de0dc43d782d711c20f1c08e802d124a255ca5e895a878f18843d786cd1fda10841e388e11ee222bc01a48cd88324892457c1092845227e1b8836f16311ebe3d79278913305fc095921091071adc86147af802606741b8836f0e3a16b42e881910f5e31342ba857318be201eac28c348f5f04d438e87af17a62c3c512817f0606048c43f8c510afa201c18e8c3303aa1efc3e388cd23521e4461d96530b1121fe091901f100e05b41418e528f5f1c743d78a330ae6331cac28a208f5f1c743d785750ae62f84402d585179d1ebe27b8b1902fe1eba3fdc17f09ee12223d7c58702564cec41644899f2e568a1c9c17f0ff50b660bf8806857f02841f7834c856304ac60441d786e245e20c1cae513ee04ac5b0418195ee28240958ba682f3034c946411f845608dc01a40d39106034c5194105840207fc84a40d3870627e2009c36f06e249ec0bc8181033a0dc4391871d052a04d493c85d10b9e0644009806d020a3e2c7de808300d2034c305887f1f2624f415782b305623d6c0d58fc31f4e3e6c7d68fb909620f041608201008e038c3d7925281a701a40c88f8b00da0dbc3918721052a1ea42fc898b22d64c341c98fc501a603dc73391a5000612ac7d68039036a0b1444f887d09123f0a082c19106e204d41b78183071a05fc81d810503aa1ea4986880507264692082c06906e2060c1c6817f115e064409a87230e3a182c43f893d055e0acc15880ef01a20afc811903f206640c481380e3008608040eb811f0ec9004e0ce92790ba206441b88135030214cc1b787230e3a004c1c792b507260b6419781f1057e0b9c305887f127a04140c188990ee705fc1c641059f263e2c7be8fad1f9a3f0c04181ab020a038c25a92068027067493c85d10322173c1b8813502f206041b787230e421c7414a80130c1607544c580d301e203ac07b91a50ee620160c1837b02462c4c8d58b0e8ee73e2c7be8fad1f8a399c00181b500ca0b1401c889f1f86122443e84ab1f79122623f848925363ee2009c19d03220dc409a915510fe022449e82af05660ac47ad80ef100a034400982e50d39004e3b980131133408c0ad8fd48027020c0cb81031fbe415c837904720be412c03283bf0086004a3b9cf931f163ec47cd8fa70ee63eb2402c13500d63e94a0841838246049457e417986de1c8c38e817902fb1814937880082f3060c0c0819d06e20dbc391871d0ba20644402860b11fe05f40bc44218a064dc20bec1e1024631840bf8f8b026a140c9b88f7122a604c40848e9682f323fc391871d100a182c0ce85d10322060c0c0853306e20dbc811808302fe05f40bc8c6102463e4c92281350f8e140c9b8967d0efa176c7ad8fdf02ea41bc7a680d5113210844809207065e0ddc48148ff8e461c74402860b033a17440c8818303020dc41b7829517c6306c0f0812320463e4c0bd81350a064dc42ed91531eb641bc7548f4d01aa00e444c848711fd240e1c7905692030afc162839320ad23fe4a4894512862ff443e82bf2b4d22662589068900b06742e881910b5a060c0c0837106de1c8c390829503aa1ea42fc898b0726034c07880eb01ee20144a18c1b0246) (ReplayFast.packedGroup 6 0x75c2dd950714a9121e92287c910f60e4c89d42cbaa0e49143e087e9149a0fd466f41ab8b76075c081836f0356541c61b8c4f03ae040c1b292450f9221ec0ce836f06e21c8c39092e507e64d0496684870b82162451682cb18b5162635194f9188a18644814487a48a1f1c3c887bf23520c0c1b786eb120e24045168c5b188605fc8ed81a50bce121c2c445c196fa1a8c5ba41ab833a0dbc2dd81d706ca040c39181ab122a30da0d5d507248a1efc91591a906063134512817f035516ee009836f18ca075c0818365248a1efc9158013033a29dc2da817f1a2d16d66368d32895b069c16283c78e8a483490d43658026307425683c70206075c1b2856d180d0d96a5b8a1103ca0d92256c3c703ae040c1b7950717a512260f1817502de06840d385f301c200f48a7848b0ed90f1e1b78bdf033a004c0eb81030e460f1c2448577141a4b3448a8a0f0d462862244ca152336122448386e5143d122635e870d10f220fc9ae8a1e878f075c08181e50af60d961b283a124ba1fa435e93e686cb0d941e394e90dca30ba1e3c1e522de0b1431783c70e1a1af418e87c70f2220fc0d081a7263255142f981b5095a122c748800b0f290f1e43888790f1a1f0441f81a72d0a17cc245879486cb07948b782c5052a1c3ca73887110f21e3441f81a1034e55142f981b500820364256848b126621f2167cb5f17dd08063518bf883af08040eb8013033a0dc41b78103059e2c5459e81e123b61e443f695f716990b3e0eb819d06e20dbc08182cb16260b3c5a242cb83c615ec0bf91db0f1e1e2c3c988730ef646a491588430e1a1c3c0b98175105217cc35d86bd089203842da85b10b160d9c1b5808709020b2a0f5c56d2341075e00983710e4627b40eb85770ada27944f492cd122a07aa0ebc1d706e227841b789e31dbe27d20ebc371002627b41b781e913c5040e0dd819d06e2040c1e3838c82070dc4009810303760d940eb836f161e0b3c59943c782060dc400981bb06ca15bc0eb836f024a278c1e389f486cb0ed45964203abde00d43108f8683d727bc35189e683570dac0ee81ab0b1107762338287257d06ae2d98c52820704a40dd836f189e048c081418586f62522081c1030af6004c08e8723268204a4527410383ae0c0c009819d052a040c0c288b714f60dec3728edf23de472c2e08835246206ac438887b0fae57ec3f783650406494416080e3193d06160eb819d0026040c1e38a8882070c0c45988b514ce29c41bd8edf23de472c2dd923103ba07ac438887b020606143eb87ef23fe0d94b4092508843035c89143c78b6647ba1b1c6770cea29cc06b8a7483af0474391934103ad08061b88b0483f704745058af902564d045e941bb8e465a220c0ca2f02462c620bec5db0d31004e0ce853306e20dbc14a85e300260f1c0be818103f60c241bb8421023a23843ed86eb06c6122439787c10fae544c89b95a30402040c8dc87730bba20e42e280b1037517761bb872f0fae1f04a89913704021bac1848169118a57ec37583772b564c8446284bb0c8e1ec2244c71d0e46047447087db06ee17745388a5909ee3a6441884888bbb0474470812306c70ddc391871d0bba0d8c4fa8b45166605fc3fd95a30b5a1f5c30287e929890d8e33786eb06ee1cbc3eb91372b460a1c3b989e913d615c427b89e506c6183431289ef0c7a4afc48283e307da1316262847c8fb704744709482884306041e381fb06ee0c2438e8723002605f40ce83710fce108418e87bf0f9648acad18e41101a058c9a1442196b62d0c4f9817f24721f6c3ee8791111a10848f2945c8fcf06041e381fb033a1c74391801302fa0dc41c98b590fce075444f93bb0b5a04f42a947e786ee0c2430285ad1466227a397c7230e3a1fa4443839f23ca50322eec6eb06ee4c8438581d510e221bc30287d7228216b4ad1940d13ea05fc5a2439386ee0c249de831d0f821fa41b4c163073d0b66a5691af03aa1efc30291412b6507ee16c83c7030249e42d68371185e2c140fd945c85b30dc408e88e122f10ac658382b1143906061e3837105b20674009817d16da06041bd83690b5a0e4c39785dd140e2ed40bf87e718d91cbe1bd8393023a2384397439395de277c1c98af48e5f20dc095872f174a065c5674837940e15d44fe43698e3a1c8c30281d506d204744708af3140a1cbe0958b9f02fe23b21b4c37b101a2bbc4ef8af502fe476c372878b228246a4915872b06ce0da435586c1050e162c233869c83032edc5048af7030206460bf813882fb0b640ce837106de1c8c38e872f02fa2dc45db8a0915ee05fc0c0924503221f1c44d8604830304744708180832316b457b830314122edc0bf92450f7e46a4915858706ce13cc27b8f3f13b105f639783c7002606741b8836f0e461c7441b817d0b5a17440c8887f15120ddc49287e903c20e7a43fc9f5168a29ac092811d10fd249618487c10fae0c74ad1811d02fe23844924837985e1cbe1b787230e3a1cbc418c5ad02f91cbe37d83710e4620dc16c836f071e0f1c009837110621cba519c163130920c6462837d203e0a0c09a816902da3972397d01f05b20f1c009872f06f62d84346857316bd1cbe16c83c7033a0dc441881350e5d20c60c18a3315de277c575817f09ee161c418882f0fba222c5254a33860604a44fe8b9f02fe583c3f3c7db0fba)) (q (ReplayFast.packedGroup 6 0x3c0a2d8c2c301be45f48d9458d81be499c98141798172033427740d382f2034c50f4589aa7234aa28fd1952ad64cca244c6df25a9121689d9143298111a603280671fdd0d2e1a58a948843142c2a7438d871a15742ba8bae871b2e742b48ba485af12bca4d42b18a6655542b18c9683f7555464385791a01075e0c793cf0b1a14aa0ddc5350a6e3fd20d5c4a11ef2127a0cec19d19821a9c56d419d8d4a2aea0c8c6a50d462ae20bdc2910c4258a209cc2910439049e2848130820714248404013824e040c54380130206067409381fb037604e460f872302f6064408e858882f734640bf812b2c921efc3e3922b0f220ac209cc19d024e040c6908127020604e40bf8c2c827306ec09c812b0a2a07ec0f28103033a049c75d878f0f16467440e91a902f64f048f08485165505eeb248c18827307ec0f28103033a049c09c8cdd181205fc081812703f630242da81ba827304e40fd8103033a049c0dd81e50246075c2e24139833a049c0818c1903f606ec2998723052a06ac3608301060a0c1c0bd857902722fb20bdc12303ca0e34190817b08421fb20bdc12303ca0e34190893b127e46fc1d082c505ae20ec41e878d0ef606840d3816f02f60364020914f240e16f43b785eb08d21cea16bc1e505ad10863be8791107e12221c6c7c7107e0b5e9ae8c308357048c49d81e5063a56243e387c10efa1e4441f87e90342069c1d0817b01b20b1409c8bed0af21d0caa281750b6201cc43e4139922a4b3461286a317f5049e0fd81bb00260dc41b7872305ae04e41c681ab024d091e4a5839e83570d5c0d581d716c2550460541d7824616ea0d5c13503ea15bca384127871a04e438e872306e206ac16b81fb03760a54ac28421060207a49f08a3514a628442bc86f506ee075c8df95890f861f5c3f587ed024e44dc3e7883f2cb217bc12388a92bf5108652a93e106060d5c4fb41d783d21fa40eb438d83f604e40ce872306e20b5c0dd838d142a0c0c52681292b120ddc1ab89fe871b1c8c1b882d703f606ec009819d0a3e30041ab838d0841147e0dd812b027207ec38e819d2b0a147c5f283032b120ddc1ab8b868a3f0dc439182d7026a06ec095813903f607941b7801303ea15ac7c94139833a004c38e872306e20b5c0fd81bb0272299c66c8c152b0a32242b9925b0a3e345209cc71d0e460b5c09c8a17180604acac2835717ce574c2b9863d063904e637d871d0272293c09487171f2a15cc3468a36827305fc091813883f7004c1b78c65033a0dbc0dd810306e21c8c38e81fb18be28a45eb82d7189a19f462d88070ad6496a33ec1fb033a0dbc38e872306e2040c62f82d7189a2f5c51481bb2af230d42b5851fa3e652a20fdc10306de31cc391836f06e207ec16b8c4e83f7004c1b781bb0e3a07ec2b5851f0df61c5c402867d0d1a1d1a33ec17f113259242f395990f7d147e28a8103002606741b8836f17c228c40bf851f2386292441641fb852a0dbc1b881bb0e4607ec0948f9483f714cc0fd91a11042206c3bf883b2b0646b441087930f9204a492283210912282a31ed3db234106ee009819d06e20dbc39181bb05ae18f45878b1313c62c5457c864783c6191a31ec72306e206ec16b8013033a18f45828b4916822cc40f286478ade46aa31ec37113e1170658989e302fe2be2165d0211d1610d481141bb86e2040c5ab41ab8206004c0ce8371059606ec5a58b43035616cc5ad41ab86e2040c16581bb160e06ac0ce8b4302fe0dbc58d8013169607943a78b0716360dec5ad451f98ce31da0ddc36f02060b2c639819d0596040c2e08c190356004c60f81e50a3e06ec618863d0f8e1e4441f81a726ba45942bc848b17da4b345fd463d863a0bfc2eec6190b9517060dd80130206067416581ab032207942e085c5901a34922e0c1ab033a004c08182cb037606442ddd641137106460c88d188a3f06ec0098103033a0b2c2dd81aa890b13dc8d091c32626147c2b585b1090a18cc02393608b7716ec60f8c19181207942b785c110764d748ec45c189ee1f0440d83212342147c2b583cd0c662fb433e8c248b7749143df87c70f8248ac3c887e9056205fc68c83f51a490ac663694731a6906ee0098103033a0b2c0d583710e460474095858903ca06ec15889570b6b23b467a4589a6823392243c3770faa2902210c30319b22e7c1b2c3772b1106ae081819d0e3a06ac7798a6e8357040c0d58a8685670abc159864126c61a7a0d5c3570355075e50895f714b106ae1b889f10e3a0dbc009810303ae1c8c0d582cb143a281c18183772b065624b448a5685971c7477941d78dfe592c53c41ab9de628c2081c2cb0356075c1b281030b7615dc46186750cee10841b78c6e88430dbc06b8c6a86c7474c92242cb835615f40d5819d0206075c1b282cb06c649143df922b002623bc20c817f0b690d8e92287c910f61f1c3c888151d3251ca165c1d702060d940d5801305960d8ca5e8a7a8597075c0818365248a1f2443d81ab084615dc40a870f23ba108454241ab83ae0d94081819d0e4616ec0d592450f8e20fc24382cb0b12170448a92cd0a0617142bd81e911623ce22e2c9fb0d46280a2e0d2450f821fa48df837b147d162692287c10fd21f1c3c883f5137232443918915259a0b6a165c1d702060d940d592450f8e1e442dd819d0b1226e416545898206) (q (ReplayFast.packedGroup 6 0x28da4b2cc9d0af6324a4afcbdd1e61046e08d84c300690bee17b82fb01a125760e0815692af02f406681f0923f39dc82849198af632521b2c30306c9242636f82570a7a08523c9c6d32a05006600c87928b7700642dd473980321ce23b6c0190ed91dce00c877284070064101411f8032047a1c4c01907111e9e00c87a6920700648ad48fb803255a2348c0190d2123d600c916c91cf006473848e58032577a46dc0192bfd234e00c960c91970064af848c18032569a45ec0192bdd138600c84e0845b006411648b380323d52453c01927311ff600c93848bfb006494745f5803245a2068c01901a1171e00c9148806b006401a453d803244e21b6c1e10246500a08cc1190b310d9e0bf88d3266e568a158c2870d3507ee02b907c826f21c43eb8a3906cd032675a9194818b00643b68eff006902de00c929e81330ac40fd406fa38a17ca036c1bf03e1009e1f288f0804b1acc09892770269008e90a8152803300641ae80c4803303141ac80190d4a1a9c4da89710c265584ab840198032008c098806d004a031417c88db004e15d486288ca80db01b40128019004622f409889950ad2009a036c019004622f409880b7004a031417c80a300da236c460899711f6048c001809512ea01bc13f835329a61ff448f94090b8d01be13a802480d70ef41ed4061877a239a013c0c500da01ac1d995fc804b27344538099117a0db401380b70a7a5984035846100de0a1406484ed004a0fb424c8060804f01ac230806d004e008c00c84df11ca04dc20386dd11ea17d42fe938b116657f247acfa50032008c09b80c50e6601b40358725075e240ca0848e580d611840378285004a1b7c1f885a500c301848264099914e22f4062806f00d6008c00c8285043e0d4c04c94d328fa2424472923f12ca04c486248a7939a19bc45e80c512ae3e944728353114e23d406283530e1621c43e091af1231255e45e836d0046006409890c50a7a16944ab84530a61244e2d395b486db0db445ec3590189229e37586e70d0a244a1b6c8f506da03141a9891886db2734453836c80c303147c18060914f1bac45388710f82238c45e48a780d61c2c337846286db2574453836d29a6255e47085a512ce2594062809928fa257c4ab83531211255e374895692cf56d4062436d92ba229c2d280c50e66008c00c836c92cb15f42b4895e914f269ca698099018a0d4c48486eb0af60d64a3e8261114d2576a6988e5818a02644ae835306b2242447285750dd6255e130947492a304a4477494b8ac2464a3a7c74f065924fe8a090b49277050c0de93ca926b23cc196492582464892481c57512f923ce36b944491af16849a948b59d3a3f640b2905091632e243679444908b47f43a888b888fb15fc23e474f8dae14ba0fcc3010de20df4a6088871112498c3e087cf248e0cda063c1e91e4d031604c81f9018a259c34289be818b1d3c03786670132254406480c7018a02dc036806b1da64fb438086ff072a21144b489d7123e265c231837d028a3fdc73c81bb02da3fe48418fda908b031c037866701923b4c38086ff13a626542b48844913f08f4491484580de199c3558951090a23cc8a2474f937e07e64228357120622c442280c70c8a032435c81f906b6235a0fcc0c5016e01bc036874f113e07e480f8925116a3fbc3299016916b031c062839500d6059429c88b51ddd2496037806d00d63c040b2833a91af031c06283950c8a032435c895113a623d448c86ed06020df4123864b11ad240e45880c70c8a032435c806f00da01ac4818925067605b4743864d1ce5240e0b181611205211642289cc9163211445889cc924b01bc0368feb2006193480849158602545a483d0f3213a235e32690e2908b1b9c4228099019202dc0358967136a1a2c2308463079a0fc41f6897d09da15d43868871103650a48c5899f132a17249c54845813201aca7c887110f61f5c3f78907108a0d444b3891908c209e446b490d86ee586489b48d792a21a9446b49078d4653e4438881b0f82241c1e6957111ea24344b883eb12f9243609494f6920f02644b3806b08ba25c426f8060908b19c430794f910e221141e686350d4a087c43d87ef10e21f5c4a883511232235e46b83712a1224d2481c06f00d64fcc762476f8ede3fe2476c5611e4d0186030806d0a7a4fdc2a948b787da406a3a5c55b0e9522d6486899a916715d42b4897691630264a0248a99db63b74770489f80de42ba44dc3f1203522663cd86d3266521fe29f901290e71dbc7fb484395b21a9c65f483da2b21a6a41bc8371e1a259488948398d321a7c170966c906f39644cc8f0090632fac2668bf89043079c92e80df02e9205634383f10e2e1c6c9b64807a62e2b242ad8ac0900b299c52e85bf14f51fb600982b48e73022ca4044af895e1ce23f3c429138510968819117084a44923edc081010e3d123eac17f20111ec63748bb08f2744e4297477b87062f7a3b9cd412be51dbe3b7853f0a6e43723b7d0df0a7243aa3b6c5130a2200d23a7d07b20da194c82747478c16071430047438c26220c66a472f8afa2faa0d1c355185a31cc5ab81a31a851aeeb248ce885932d64a868cf285170dbc1b88a87145e2a2450d91a713e1081610282c9051519f67378e8b035a39b22f5c62105221a6a2e2c16520f116f689a869a8b770234a2a45b583fe) (ReplayFast.packedGroup 6 0x2bae02c85308b1333dc2c44a0d941a15b4ad04aa395462dfa4e6d51113992b3e3738ace95cb15d467645c18b822b9a56fcc3926812b6e36b830f2b8d07360e881cd0aa528960f78a24949f15d45274ad98d4e2e4a567c6e90dd62eaa4ccc5c913312b261808575158304ac9ee4a2b99de28ac6964abb8e0e04da55cc5d526b52a1674c8c2e91231844b16480b90162244778843b1df529ee0778f5b11e2029253ac6a7172929be09a800294cf50a45a04a5d8eda062c81b4a53978254246114a4b8cee34ea242d13b10f61fbc24284bb29a256c40d89222919f1bac18088ce949333a4a868a7c947f04248594a3d8196554a514d5d90265128604f84a086830d0414249bf8a1e282a30acb0516b226fc58c437f8a7a14a2063c0c70cde184ca3c92d706fe0fdc1f886150cea2adc3538c788c2b031c337861328f200b496b837f0c2a54bc51483f71989185e284814a86ff031c33792d7263a08f4309947906fe2a4430b8b550cea2c841f68a398d4e2c9251bc1290aea53a24bdc6a719950f1656686a719610dfea938617078a33bc679897b12fe334c33a8353189e0dfc52a4a358eda165230bc0c70cde185a1e2c3c5018d28ce2ba857b19c528aea868a82878b1c0c36e802d0cde184c98e92d7143e51e4a97814b11ce0f1441c414b847e08bc01a40238692052c01143a98176033c27643a387460ea2514c61107fa2792512c5cd0c0d287e36e86132bd1285e2b6855b195d28568f18518941b339c2b08cd694171c0cb1949ad87ee4dacb4348218b5a26b22a0cf350bbd07de05e80cd03ed10562b4857519a10dfe0f0913f10f61fbc1cf838106fe21e43be886f104621c43e085690dce048cb1e812102ea2084a7496850d8200f49c18979082a170c2a04a098b3e1c922c4c5891a29175628285a121ea042c2cd45558a1617542aa49ff817255fa4fed56704ba27924fdc6df0db127de36f85050db127d61f9805e93d325c401a49e58dbe14f4472446587e61194026853093bf4d5444349cdab4a33824e1c12f139926d62ef81cb0b35186e2d286d30c3625c4201937092e359e429548598dca16cc8c8451d8ad233f20c0c1d101a1031e38389b5018e277c00786710e0e0604a9389e4830333bc96689e8818f0d4c4da80c713ca26d4063867118de342c89f887b0fde21e43be85692b8a19dc28e8a82818f060442c83530302031c1a88b0516323b9c5ac418186a60602313c10b0325060606383170e0226d43138c55024607840c0857519a6270c67c9643181d189e2b4862691df16fca064627936a031c0c0d5c50301147609181e129d249741cf8175044a088c16291b2818f298406389b5227e21c443787c10a3a0d444f8451d8ad21ba428e8a55143623bc4b8862693db13cca22451d89ea04a437485fb10e2206c28e94e88c4f48ec313965c93d31a8c8c049e586a256fa2dbc6a515bd060609189e4818f26d44f080c7030233fc1a986e90cee319489f81e110f221ec92e877d0fde0e7c16283511692048ca748175044a088c8d94181936a031c0c085b710b30d4459c45b7824618bc42c8d1083030d4c06389b513c206041a881e31e4e16e45ac41818dd219dc18b85b70302279631794e88b6f1ba40f285fb24ba3c9c43c887b0b6e20fc3f785f3236a0b1435286a312dd031e1a98a8913c229dc5308a2f0b72031a28ec6310a3927862bd856919fd274e35289da93731a9457149b5936a274c4ef8d3b13c216949a08f71137229f408e81e113ca04b46138b4e93cb0d4409849e19a6e1b9c53e8ce9292e275c68d49df8cde1864a8149d78b9254621efc3df093d274e1a98c6b14fa341469d8ee718452736096803493871b7c9ad8f310c3257624dfc37b228926e61a98c6a936b349c1a88c231a7629f45a786e5134f0c0c49748ed8b7223b2286c50d11f5267e08581328ff30e0cb1c85b302fe1fe24cdc4f72b2a49124ccc5030b4a323447049518aea254209bc1371941265e0a283090706265c4c144218b7e13ec21049618706450491589612381228e0a288a2932f1f344c287d712c316b44b095a292fb231424385ad12c305dc47448a1870605fc317922c8b2316947c1442190aa189cac54137826e2fac5c68591001e328c51d8151190a140c37f8421123230e44704421870644ec2108f588b232e345f5813712c2328c51d9249289a108643885ad0fae568c0bb817f11d2323a09bcca118fe2fac09b8ca319362e342c88a2b0aea10822c8cbeb026e328c5c683090dca28ec590812b2449108618486e5114104de650813712fa003c63f89972972156c64286ff2c3e17242c88420932f25f45f58ca3171a4e3c1338359186d25f663f813712fa156ca5c8b03190925f65f58ca319363d2c43887d70d462e3491c967702ee0a1c4368c7884cf0e0c18486e5090a44ec9c4887110de21ec7ac81b10fae1f2c3f784bb2cee0cd492880e304cd04de1ac813692c30e0c651413792c22e345f58ca31942265c3728309059e3d643868871026e323c31295fa92c33284167897d10e21f5c5c68beb191e258451d4137859e2fa45c58c8b061204da4cbcca1132b15d463f497d8e1649243758b908eeb1ad435b80d0859f0b3c5b982cf0eea2f3a167c2cf06ee2d7c5c849779fee25d6775816120ad1ac60f086b092e313cc80a49698a7a14aa4b3ca3d0af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c65e497589ce216a16ac35906b625d472681370e6a0b52726c97506b60d64696ce8f026e0e3c0fa8e931a5a3bac82b8c4d16e3059c7d849758c8a0d6c1ac827f04f209c44ba8b711d1e0c5c09b838f03ea3a4c84c90bd20ae421c77582c303fe00f4125879d173a1e5c7af822702ce0a547d8816123d21e847fb4b7183ea16a45b88cbd865232469a0852b013214240aa95fc96e316a439a86e10e4925d61ac835b09ce25d474783ff026e0e3c692843c92eb39c4421827904e209fc1ad835903ea0a546c38645062e0e3c6928c91013205544ba8b7099231bfc6488adb065932462818cbc901f314464e8c4303fe32443ce8797183601044074c1b983639325bacb751d7e3b8c21b90d49d7f110c2148ee4989b00846264ebb80a201f275acd271d3b1a9456a4e9983823c7a74bc74703e2182a5b4c12f16d10846310821085fb581417e437f825e0dfa662ce991d2e3312748d2c71d220ffa74cd0d51dc610d486b4253801a094c10e4e53871e047472990d921c2109c8764cf7990233da74bc441084e3b92749c0d313b204947294e91880a1b342a441f783ee52c2739d4ed0945084610880b69ce30dc44214c199832328266cc76d0b2d2d462ba8b50871b0e3473f4c69819e536a610d58d1a652f563258649212d2d8e11e826493934374873842f21d915262a48cd88fcf30846348377177d196605d80bd0d7111164e4865907062d8c5ea44398c1e18d2212c425088a10e487f842d21f5109621287e721fa10bc87b44398872109c8894c258d1e003c87947fb984a1fea737c6a3199139b6b5c82b49ca72ab473f89d91ca619dc1ea8521103e21e4ae087089cbb421c86b863121d939665a88cf09ca739fc2b889d884230234060821098b31a7c62c86989ca3346c674949714f90e5e87690bd2132439c1cb90dc871b312c1c6837d0a392d765ae8d429c8728cc9254afda4be189c2eb8afc96d314f45b44e418c4e074c37089c30c3e3184af04c018bae34042c98c011ff135060a28d0e9a5b435c775844321d934965568d198d4634565cc8ccb07062fe267ec6a3173133de8738eeb08624372673c00f0d1e3bbc870843521d910f621e8eea99cb032c05c82fc998b3bac21590dc8c8f33144ed8aa915862b543238ad099c3495468e47fb99e22f245438d210ff630b266fc6d50da2566a66ec07f0ee5084630f8c5304221ae266cc4770d3d335e966884299a351b42cb4c878c32220c6434cc799921a8c69c48438322210a427c6a51a71164ea9f8593109e16bc68942938526316a662c6a514fa349c6118ce90c8e346a660d5570e1532fe95185509837306c7b4443da1ce10f486b4cbd8dfe30e265bc5831e0d0c4e189816702c23e02618cb8f23e25074618450d8c32217c2868034995f59947494ca7a536335255acab50ae62b12652c0310809327677090cd0862431a649d65f1d0d32469e8824b0586434a646cc231a762f040a88d0499171b5c28389c30659322629e852c990f4e5434f4c1b888e10c47b140998132555460d4c778b52128a633cec1084e3afa630c7750ccd024e0498ec10c923b2a62fc4eb0982199a62dc00d0d353166170829298a71a6c34e808f016d314675c908f08624232626c05b080931267d0815d1fd5024e3258092988b3114761842d1d81311621a8447214530ce6198ec498873b148528431215500860188021026530d68c58acc9867428421590a4906f02ec06581f29017202c41b4c31a3e250e2613c4bf0c0930966878d210b7e350a60dc5790ace340260cc5791a6130561fb84e6980707fc5ce96a285ab216c24484e685370b5414d4c01828a2ef25fec4cd19910a6e67f8d330b7e0a6a16ad58f05aa0a6a5f7d5a90c112fb63a3924297d329f40bf8d1a97cf31b48fd924497cb48dc05184e30c152f8e653856119492f861f684df069a480c22e4b5f89f65472118cf5716be08c449a4925860224925eec6eb0e1621bc3e5830906ee0cdc0b1932097b70a1cb3b4bd78c22172a5e9c1e114ed2ede09488c2976b40440ab925f284207045d8cfcb1e22059c83b4a77945e07a453b4a2d945a0784a6f8c62944b167c5124bab8d0a540a5d4c6e921611e9e37790ee8d0f00ac3d3420f8d0e083a23ac5a308e91f6e04187da973f141c81641c78dde071a3b0c0690ec12e7616196748b3b167434d401580ce00523a0c0670e811d96034876485af0b1c16b48258dee20925cac04128791dae01f876a84c31bac13047a7803e1e9a5c8c5a321152e2e1689458970f19fc4484a2d945a07a45394a038246280a5c1c5e110012dfe04f946a96fb009c4e14b7783c226225bad0e11dde10ac86c4b719fee3f9c7f98feb1d060b140ff8b7127392dce02d840696e33ffc1254b6b8dfe140cae344018db24874292840096d32d7c9b848fb8dc2140c4708f71025a23ea5b2c6d7205a0c344e184c311952d8630582de96bf0fcc1f089c30a7a51125aecd3b0ce234fa5adcc6b0ce231ba5a6c15524be1424a224b459a0a19c46854b438aea2e8a59ec5690aea334a596cbbb0ada2e8a595ca830ce229f258dc0c7178219c45e2492d825624b2515ca2b2b7d2c5669385611a092c4e5a4856d16612c3e37486eb1751276660389d906f62dda584c02d0cde1b3c30e853c960f031c5d14b03858646ca57ec38f03ea074a57ac63127bd) (ReplayFast.packedGroup 6 0x31841c7822715fa178c096839682031b8430c8011004201e451486cf133e49c437f86e306561a141ad8359020204b61c68b3d0ff5040608e812d1cfe0402096c38f0e1a3234438881b05523972010c32506561864008868506b21b840ca8021025a04bc46383e10a4a1b641918931027304e44e1408989be1cd496a4021832a0ca4008835b06b21b84010808900b6101c26f84990e6a1c92154c9d911ba1112113c9d9088a1d2c73f419580221a1423140f3967a5732044c8c7002101160b08ffa80230d6c079800f0d1e0d6418b80110112012c13e827704de0e3c10e804500a22acc03e90e121123d8485f909b0cb207fc5ce8e57184901161c78ab321123ed47b090bf21364364022829f03fe089c3cc875f091a1d12044c35906b603cc0088137011208d41b8832d12420e3c6738e93155a2d9468c408986b20d6c0798137071e2acc673401186b603cc007868f06b20cac1948011009609f40269171182601f405c95bb0f4204dc15e8ab320b63fec0b189c880230ca4195835b01e61a3c1ac808904d244d400880532d6e04dc051921f0cb2202c797869c802344d4007868f0572004409b8c31189a016c6c3885b032a0b5454b8ce6832b1244108869e81130cac1ad80f3001e1a3c1ac8285032a022497082a905ee316c09b861f0c42270c6268e52832b0d6c079868f06560a141948359032a0aec09b829105fa313402d8d870422236c34c8cd50982216a17ec13703f71a3c61841958d1e04dc6188c4d00b6361c10882fd01f6216a079c0f304de09dc13e8283032a0d6c1ac804b03f608761b882bc83f707ec3c1804b0dc20cb4391821d00a2172c748421d8c32087418796070a5d0c3e09b838f1d26320487690bd1ebe421c1d28259853e2b8210ec619112507ee370804d22e20c94609807d016a02e409d81fb1d22149447d86092b521754938953483f7109409b41398c32095c09c40f383f603cc0ca821d06fe3d6c12c823506e224c415d82bd052209a407d893508d2317a12cc21d06fe06540fd80f3061e23cc10e837f032a07ec0798259061f18641ac86e106560c94097812d0a4a0c8c36c41fb83f60d641c7835b06ce328474980f3032a1b8430c837f087a0ffc24c8f5b09221a7c1438451046a0dc415e832d22ae0ba436b830f0fca3d0c50e8a07239228c2228c61918b2321c343443d86b20e3c1ad836719423a4c0798b7486ff0d6c1b38ca101e6216a1b3c19506ce0dfc479835b032a0d9c1bf813701e6169421e885b04b3169430c944526b6172c36785db04c6096433192fd065a0dc48a692d0887b186446b852f0d9e19a412b826304b21d3c1b8893125fa4534644869b25a2017c405849507910dfe1ad8359026e03cc1c78e930afa0dfc87683a58cee32321bfc35906b603cc09b838f1d2615f410e83ff032a4d6487686772b8239421b3c3590c320d6c09b80f3032a1b841958325065207ec2d2812f025a17740aa821d0a4a1b6442d8f5b071e0c8c49882bb057a45448ab829104d203ec0628e4086470c8c186c30d05090c8e30c8257229a198446d86a0861b0e94333421d86b604dc0798c3083f703cc626835b186204da080cc2d150e2f2467883671a4103ce138827904fe06541ac835b01e604dc186893506460dc442194450a12141c36986cf126a0dc44708b4d0b4a14c49ad83f903260e3c33786450cda24c435a803503fa087434a81fb1cfe240c08041fb879a0e3c3d8857d0e1621dc4018101152e1114afe81fb23da1f6c8b38fd12c2213242268451081e14fc03a8c4927ae3fc2080ceeb213242f48438fb11fee439481a90dd01be00f4161810103661d92186c137071e3a4c18683ff19890c361bf83230daa1b4436b81371d260e3c32286e1061a0af466286d11eb62b6c67b430d861a20e21bfc6e1065a0dc41c781371d26191430c830d2186316432d801f258e3312186c1371d260e3c186857d27190c3684c90bd210e0b0c0ff824b173a3d7c24a8f2f087903ce1ac835b032a09e41388325065209fc18680f30c3601fc1bf821d0522210a1bfc5a50dc2322c4e1837f0cae0f0c34c40f3826e04bc08e86450dc20c5c30c85dd25aa24c4234821d052203cc29286570f36430c24b8491101e15f42b38baf18ae30445318a6b19f503ce47880f30d9e1a54336497583c22312481c5671a1d11a66458b7c861b31341c781371d26331216ad5bb18d213aa0cac35b06b2065416a827d04ee09bc3478c930096003c370846912060cb46c386d70da21b54186852d00a2236c15e883892070e3c39183712682026455990ec88d30e3c347804b001e0134609807d017219643d08469120639fc60c90ec920704dc007868f0afa07d4849912b1eda434483b912501020a7c9b28d671ea50b561ad819506b20b54481813703ea1a3c64885a912e9240e194868f0dc21cd409b92d512e90b561ac835b032a1a3c696419586b20d6c16a828304de324c0ca87230652172e83f852a832b0d641ad82d5050609dc13781950f060cb20cacc931b0e07d409b838f0e6a01341928c1300fa02d405c819512061e842e5809913fe23a47268cbd1cfe17a46004cbd871e32f469290ec9c9b1b8496a4c9383ea04dc1c78e8f1d26415c8768cbd0a99065608580b9032a596c4cf43138626324c7354cbd8cee45cc69342d586b20d6c72681f505aa)) (q (ReplayFast.packedGroup 6 0x168c66a84c7019a0462052c057014a196405b47db888a0b3c2098aa28f6309fc15e47838e460af232bc65719611e06a1486608ecb21bc21e837112c21d3e665874b8d4e2b8a10ccca705aa033c10c8c5a8d431a843538c790aee32e2350cad50aee2ada343c6a71972291ca868b248cdb2a447cf89da8cc332d43538ad08cb71b6427985190899195e22686a71869191e0ff8b9d1cad152623385488c372a444ed88e3153d1756383835f80220d7a2dbd31b06d60c2457945498d564cd22a3c57d132914be7d78904895f1ccc50444998ae250a224bc66f263910f621e8aa8891b344c5318c110ff22eba05cc0b92ae5074e9c68eb503a615b4674448789c2118a242c5a90492234429e4469817243a2228c6190cd9113665486a7158510f63538bf8872f15ec527438d983a13c450d437f88ce4afa1b8ca9f0d4e2e621b3c5c70c150ca61948cba86b7341c67543518b4a5852194c55719650c8e33792d6846b08d4570430f9182459a186c3fb0c810bf605a807c845b16941168eec85ab0a4c0678ca685a319cc69742a9958a32ac04a8a5684eb0a447364253973a50fa11ec1e1012a3cec72381651e9908d63538cc883bf077cad494cf1d2d077e76680cd100102de629808d016e077c01a423188ae14a2116d5a91d2d089e282847917224d6a10ec4c719a9079e4e986a502fe2b420ecc7810311074e74e86a50ada2b0a0cacc230d4a2aa209cca41027244da0c9ca2d032604b2008c3510021064e4e981e51d3905463f38b6716f5050e30c94f482730a1c0bb886c826754d455c412f8afa259206dc6a30d4a2aba037c1e900dd0046008835906b6250406d8d3d18e62f246a18c2d0dda2514080d5f72b561fa435587d7112a241206dc359071e004411e931d050619bc44f89412aae1c2c438887b0fae1fbc06d8ca3185e31d45e5857d06ee4c8489b8309073a079c9e592f102c23ac206dc35900222504aab823d263a19bc38588710fae0e3c44f8b6304fe0f3406d819307221aac4828287032625240999137171a28142be841e81b71c2c43787cb228221dc4018c3718de2e045ef894f12a63e8c1c191c1061215f449d83350ca6113425790ba8043409423c8cd480230084008835906b61b8406d8101271a0dc4097873525aa331a097c92106e208d46c3812e8203036c010801106b60d64080823506e204e2097c231064a04bc5b480b70bd60a44129413982722d746178c751796151c5444139852a04e40a1819302a219c4a7c8391289a2524438887b0d5a1abc09981b10fae1fbc1ce950901c6245c48d920e82a3308c5e08a7d03c225f45f4848682872e045ef8c6b02a21a8c62a92cd188d04e65418c29178a31bc0f0897d090e05fc68f413383c2286a080c02101b600441ac9393020204b40c981330ce20e44a2686a50d5e2aa446a8a9f11b22f74242413399ae3232096cab10d4a31aa080c5b71a6d036e010835906b6036c0808d3d1a8639fc37682951a72272c4e78c73179233c4616860f061239bc09687cd0fd2221cb2c8337073e0e74aee82d10286038c356920e825b1f5c47596772b4613dc143817710da3482080c0db06e208d41ad802106b2555c0808b5d0e1621c443d87d70fde30bc63a950917950406010955701b60dc411a835b06b2040409681390ce2396409993488273064c385887110f61f5c3f7813883270dec1be8b6c82730dc411a829507221ab435781392a124944afb89171236079c0ec920e82730e44357944d052a301c5b68937126615d4242413390f61fbc43887d714a504b65ad8b8117be313c635870b1f460e0c184860f10de1aaca26873d120216b427b889918b904066778c29178a040463740db86b600841ac80da820315d413340dba71a036c9c981011656396458d8b5b03c215d4a68410190862acca2683910b5a1aac44c40dba726555c06d870d16a21c2a06dd55710f61fbc72889d30d4a2ac45bb8a9e8113016c029834c80bf017c0b681631cf1017e74f81651fb5008602f823500221a14010826904de03a410e402180be08d40108371065a337c008405f8022008402f88430d0a0d641f585a9259a3d5c46b852f126207d42eb86cf0a1205541c7819303a6022435b877509c201ec22f40898c321a6c8a6866480bf210c09686b706b20e3c01086190c8a0044211835b0a9224c402f80db011209dc13a9395156603cc84c8fb1217a3bac85b803b108a432206dc6190d0a095c1378c5908c2124423140898022008409686b706b21a1404484df061a480c22a8f410c8d022630c85491262017c1ac838f0d0a0d6c04488cb065a1c74391810100f609f49018e97094a0b7c1e6822701b50406142915d16c2040202fc6850dc21bfc56d885f0c3a19a4116803504de0fbc074805e825b186400886850d3645343334101850a3394b02915d02ae57f2044c3ef1d190086008802102020d6c195832506520224980827d0259036e32290dd21ce3d7c8769087217a4264255808101b600b40ff93d703523182044c3590dc20fac2d48089093e129449884770272480a080c02104fa0cac0809301025b087442141018022008403c813300521b8430c8a290dfe1b3c4cf826f00f61a141ac92710202137c57e8c6082031b8430c8011004201e451486cf133e49c409980290dfe09bc13e807b0d0a0d641ad8101079a) (q (ReplayFast.packedGroup 6 0x50c35b8669005a19bc399826f04d2118c2e381ef0ba207343fd860491971c1c8c18b2b163639641eb8ac8913f122c44f88ad8b22210a30dc7c10d4a186a44fd5c100220eac245870b10e21f0440d8219115a227c2ba8b30915b29f45a788e31781227e29783ab0b1d15562aa8764912b122c421486d8a5625c4294950502611d0e00e874290bf1ccc51248158a662ea2013c507004d083e107881490730044484411b973e046a10ac01104290ace00892a88087184c159401580860052418c0e5238d1d0e05f8a5c804b014c01240c581160312067c0cf0e8520463778f28901f16844af935a8bb306a42ec47818ae2196a3b2c6a319951aee924886f228221c441587d70f821aea3a5c6e50f5e58fc53e46bb9a4e1ebc922811d26b60b6c5f4940f2636401499645f18d4617c432bca470cb632a22e9ca491a4d173e92488710f821ebc35d8a7c8b231b7c2c845ab8dca305c60394971435155667e96770f5d14be3518b248117022c04785988a4315c48c6448b9efe0292204c74b15790b5646d8a348527517c859860482fb342c61488ad16a90386613860a81971aac73040a58196038430980a52d7609941f483fd117a3e1c1f885688197038430980a52d7609941f483fd117a3e1c686801101962a245ac963f185d032e0708613014a5aec13283e907fa22f47c38d0d092e1e04385887b0fde21c43eb87c107e20f3400880cb02fa2c845f58be7147505f65858bcf2c7e2882065c70b10f61fbc43887d70f82032c0be818d97f22c945f38a4682fb2f442048b18819705f4385887b0fde21dc40188710fae1f043c6818d019630a45aa8be71505032e897829301960c0c16a40cb8196286a149cb051dce27c20c6cb19145e58fc5ef417d981e2984b1f8b3881970784091848b034d029606580a51a1a125c3c0870b10f61fbc43887d70f8200446798c4f14aa2cc45f38c068197032c05284970022156c686870b10e21f0459c8c0f2c922982065c0a51a1a125c385887110361f5c149818d0f02004424b8265079a14648c586c1019605f416a8d0314ca543459d42938f0200440528d0d092e1c2c438881b0fae09941e68cf3189e1d9452a8b311dbe31b40cb94bc831b029468684970f021c2c438881b002209941e6918b1a1a1c2c43880cb1a22206c3eb818d052614640be859f02ee13cc99c91ee85ab57941bd82870a5d0a4e28c918b0d82583c0be418da852462c59a865b14b505f6509865b15fd032e588865b144d02960528a3301c21e04132861313ae329c4ab85cf0c1213040be40a581961e040708707014a03844eb84970e1e21c440d8497002209941e686870756230c34540a5943e184c13296bb00261b7439a93250b56142c7c28311014a3ce415e85550ba60bea065c011019609941e6849712461c1c747870f10e2206c290844c8197248c3098265092e4624ab183cd05260b54065818d2c3e2cf4686870910e2206c32b480b950a30823fdc72307751f9e281934112e2282c0984521875614823c0c35301c11d96603918b181d1cbe22986008d43348ca148cf28d17305ca148c068d0f299c598466d94722a4232dc12b1eea52d438445e5991e0f3427b812b2b2a261a266cac3130e276a200c3cd2c350866912942d06062db2070c5d507320044311870704320a54a468ed101ae0be49809135050a1a2c2008135099a139c74783ab1cce3f147d08fad1f36038401e81ff0586179417944cd8802175410c948d26020be406b8ed1226a0a14345836f0022125c36e84af0756151cae0870910e21f0440d84cd0b1f46bc18e94b31745133659891a11681123e2be89188803175410c948d26020be406b8ed1226a0a142c7868b050e024400884970e0e184c1328fd7017a123c397857d075e10041818967192a1bac497448f8cb60f34387887110de1f5c40895c1194e3354233866d091e332c5cc967717f1123e2478831099a0c0cb1e8a3a8cdb2eec60e89611a65196e4f88b2516922c8438784cd03c64fba303c11d26b5163e36e859088032eec2bb8b8c875f2d242bb8b208433248c10c83af18fa08640088265075e4c7433f83cd092e56dc438881b089a1a1c33643af84324c7433f8923075e1a8424b87652b6d0ebe49182190d420994309931d0cfe329c0678c5b0022125cadb88710fae0a1c1b8843d2cee2a142db421984324c7433f892304ca175439983af231210042cf961f23aa580c0c644018baa248c10c8265263a19fc1d795630c260b521d7c73313321f9a10cc61304ca248c98e867f0022125c36e87070e0a0ebc10c8401190656dc438881b2312558c1e683150cb5100630986dd0a0a16844fb8401019659b462d4401a5f2334210cc3af263a0994491867f0c261b743508707194e033c62d80cd0e0a0864b3684012b9602f48ba8e812bf90ebe98e867f0e0e1c1449182650c26175400883af0b1e320436e83fd2cde4d6a2c7c67f0fce32021d7c5d50e664c7433f87070e0a248c132861300221b743fd956323121e04257859f05260c5405d80cf0db213ac3a1858f075e181a3c0c265079a1fec98e867f159e125c384887110361e0422647fba63a19fc56785d504ca1f9c24b87650e111f9e2d283e90c26329c3f393350bb63f849a347e78982131c9a345698afa15a46424657889a462c32b47e582fe2d0205bc4790f36) (ReplayFast.packedGroup 6 0x79e3388a2a82fb0dbc14a839908fe178c2d387330b22137c39281350756364417c8d8901ce0bd44b684d6823304640f58623025e19dc0be8abb05ae4b342eb829b07d6188c12486270c5a06540f3903882fb05f454482c91a6505f6519861b26ad046609781eb0cee19bc31185a70e66046455d84df07d63d5c1a6846517c904664dc812f03d619dc3118abb09be169c33881190b56186c438888723962d0c9a383832c3904662d3935908f20eac59e817d0232208486141eb802207ac1f7836f099a04bc2d4859116b257045e58c2f04321c2cb55811d10e2087c31587d7105623ac9a082f909e6202c15a9271050e05dc2db44cd899a07ac67995c1151204ac10c44cd83d62d621f7c1eb13710e363528a908233217c08c438181420fbc7a040cba81e032c4ce41eb802207aa16bc4790a0a4b341f58f7324e2072c2a041eb870204bc0f585a9071a0b5c92488710fae1f0437284cd06de13c4b558301235e087c315811d10ca0be415a82872cee305c27d9341181d13c64f88b4116921fe458244cda49221c4352812f0b521f043728a9115a25aac18091af0c560474432934109f62b321c0c38d05ae2ecc5028bbb0b6613c20f5c38d05ae492443c883f10e220ac40d87d70f820e040f5836f032e5aac8d7821f05f20ad45ed9178832f27c45a08b31032e2d221c6c2d7025e492443887d708f213342828f7324e216b40bb94850d561a7414385b70719133616b8381025e4924438881b0f821334369850b056244f458291790b1d133692488710fae49c40bb9239183a286c582950d180d0e065028af317462cb432d41eba49221c43e086a5099a2a420cbc56d03d64f040cb935c85af04bc16b83810b4e3e0c363873306de452c1b5859112264924438881b0dca188c09a83ab1b2a1a1455d82190b8d0e0609785a705ae3e0c2c889130e0e0e022e3cb4103222cc21c0c2950c460be409a83ab1b2a3624138828304f21a3c6c28d471b06108c01e8b0286d71e6c99986ab2bcd0ac692488710fae3e8cb3b86ab05610b5e09789130d4a492443887c110de1b9454f8a91099a232c554412f8c4604ba0f7c5b914b504be008812e83230f5424c412f825e07343518cb9173217c4523412f839a1a8c0978b99148e311caa08cca825f07343518b99032216444678ca881b7004424580db03de173c09780c70b8e29f416b86e90e1621c43e0882b0702308c922811d1a4e26bc9ad82da85af036c2458d04825f122c06d85cf025e308c0f780c701b6122c3038a7d16a6342418186e9244a1c2c08e887126b651143eb882b1a3a13cc369817f0b160dac23382870d3d04be37285cf018e1c2c0f7812f01b6122c16b86bb0f5e15540e647af8916036c61146bb90de450443887d713de297c50c8c6d11de50340bb899314d1181e06d848b0701173e00882d7025e07bc24580db1a76122c06d8aa5178207343d78d050b9e2fa48048d1a8b9f4d6c4b0811d0f7e53aa2aac87110f61f043eb87ef17cd0e063838415237907be00881ee86e72234a6041ef825e0b5c2e3848b01b60dcc0f78d3b018e036c24586ba83df036c24581ef1782308c1b6c37706d90dce16b88e1023a122c06d812f039a0dcc0638d3b297a308a1b9c8e1023a036c2458bc11cc60e4c3d742d785ae031c24580db0b8e173c69d42d7825e036c245870703de07346748bc1237a04ac1c98c2283df036c2458a7c825f04bc24580db18d50636009837281b700443b286a5031a07bc3518555018e04bc924889510e221bc43c887b0f821f5c8a0883f0fde036c45686070b420b5c5f38c4685af1b945e8892712522fdc5fa81e5293246d4a07935d22ca0e042bb82d68c0f031c924887b0fde21c441587d70f82181c46d8be7297a310461f811d135e4d0461e4607818e236c30394bc91b7031c92488710f1a1b945e88bf703ca526417488db11da2fca46dc013057a024409181a6915b22b4586418d831a1d92465c8cb2489063635181ef0aaa031c924887b0fde21c43eb87c1025e063492488710f8221bc3728b0d17a252f4465d23b023a18ac4f6965c83df00440f748ad96460fd457d41ef8d4607bc665489f82560c8431994f683df1554063924910f61fbc43887d70f821a94351812f112a063461d8b0d297e2f4206dc6a501b607bc5464895a49221ec3f788710f82288c50789e724a257dc8d3923b01c6489a3fdc61911c91d2e30c8baa8d6f1f343e0862f2a25155600886a3164a04bc6238b99148e55043b241ef97ce2a9a0a1c6b7168d04be0088143091615540f780c7025e34ac5a98a81178617c63758301125d04be0f7866f0aaa050c24587070be22254a46930101d204ba35bca7311c62ee22f8c48b0aaa00443a581cc83df15540f7848b1a7507be2aa81ef0022050c24586bb039915562aa857b02865a722aac555018e1a8c2f891b1173117c60088b248aab1d947a588710fae122c421836f05f20ad414383530aa9174e00881cc83df050c00886b70ba628cc1d581ee8ba71adc0a1848b0be2174a35bc0110b8f122c0e6c52f169d050e1a98011091622b40a1848b113e2cf40e68fa903de2cdc5978af113de4f1c49541cd913e050c59e83ab039a07be73194b7160d073659c8b31164a0f5c4e28b588287050c2458b4f19d2233c5e041438916227c33b8abb0cde14bc46586190dfe)))) (q (q (ReplayFast.packedGroup 6 0x190413f849d008609fc344802300221b7411c8641225a1272011c23904fe1b74320849d00264cfc3448f1b190208e4320829b07ce4cfca44801108fe1b74311828304e2326401183ab000623747cd402383fa00d401188e503fe3ae47f3815d1f3523966248ec491bb1e547d6449d8e4a127415e41ddac921efc8d4922b2626077498d48db8b5200622c5c1170629128609188e303c612821bfc28706fe162a239c56308e5233e24885db1dea4acc1ff9505205e4d6a465cfa90232520a456ce7f02322ab23bac9310ee92286172913518b521ce37a86ed179906ee0dd8872830312fc0c04895865e051444a90030506257492f8efd20d2059c7de48958846400c4ae925f284241b47e081671e01223e00f96709107031c08c48299052220c753842d1d51220e218843520e120a68338ea3088e41a2410cc4518851ba65e481191781196e2bf85d688e311c454945e583a21ff22e7ca3b104220a465085cf01b631e435186a7193608e455b45cf905232842e78c7f0bca151c32d45e5905232842e780c7171a57042f245cf9106326c1fb83231106326c1fb85a910523284132821f04a214c4642811d0dd2173a10bc2172489179663f812b1106326c4148ca1285a398c3378c7d18f64b5c9ac85e4910720a46508119018e328c92486a510e22adc4088c7f110632542c88c370aaa2faa441c8291942328c37289a717d520a6414888306ae2e32441ca3b194655044104867828a260c4c287cf0b5a1faca62860490bf1bc419a95db2381211e180837d2b1120a61ae8c369013223c404482180222c82408c81b0f82227a405c12303c6590a3f2c5350a7e40423f0cc511d6e111c2168eb28fa71a0c3678b8903e91ebe3418b8885fb006c17e476facd6176c30042418fde1f243ee8be68467090411980348dab1b3436a962a86530ca46554743a14a14dc7f446bb87062042350c069010e12c490c46038586180a345c723294918b653b81e317a631922cec5930232162634585891a1110e60b181651d590b46316842908863a8a121c20d0022090a067d2bf019e4e52101c2030b52140c4b880110262506a101c0111696140c47883cd2836094469485a912e24b3436f802f021a080c53c8bbd11c61f1442382d1043e088c2ce8ad685a326ac2868d2f05a210e22ced41b0a064b340098203177a00445a58a7911c61efc915810b04a223c4984942324e2307c2ce8bdb1a69080e4df85030b5225c401389ab0405032e438886f10564504065468b8b123382249c4930e4919c6afe8e7b0ce22e84a1d46719cf626ec72a405f80be25da0ddc1bb0edd18b682e84371d4118ae82f906908563aa2313c5670889057eaf189f902d6057c73c461b803a329230bc2c30fc1181e2d488428be3130435c40a59cbe02922e7d2290641171e06d8cc68b8300bc00e82428723031c1c841ef8b6607ba2dbc3b9277d047e08f82b68b571db49a243e3898233520d5c4df0b4e3bb43a381ab0bc109ee13d86408297406c4918a1f07c6052a2c7d351266915064148a868a3f096c308867f2acd13c60138f050c2e5a1a270c6130f3513361f383fb117912868cf81a688e74ecc92b4471958a04ac4ee44659ce6139a210c17f131d0fbe1dc8b9e86232b5c0f189dc82f70c440bd41ab817a11cc26d81aa824f092404481268563186415843cba572100c296439393be271a02ac055243d0e0627a86f30e910dde66683d719e90dce6988bfd194105ee115817a83974ccc3cd811124e227fc0e585ba85a30b4464b436d942e2f8a1a6c479232a3d0462c801f243d0b5e37294fe85935a2c34f86b507910ac61f28477079503462d3963508e2034214dc08d12b5049e3e981270491040e00883eb0fa60924081834c84cf18643ba94f48477090c10692ac819311e4064421d843a1a6210cd2591f1907ae2ba955c83cf142c28f4139ac02153a08cc011023104be8708653213504660f582670dd6079c08c812f047604e430c821906da5504617421997be31d4450838318ba1e6c08886ab050e4a6209cc119047607ac13381e70ce204bc3118b5b1852086409c84790fb22ae48ce898719dd099e14d8af2847707ac0f3829b06021bac33b86231576046409780d316562a2450d8a2f0c3208ec536826708422982133c67104ce4b341d58392847704e411d879a853704645028b8117962ca45b641eb825e04640f3866f15e61bac4f8829b2b7e2c6458281eb16b22d041bb87dd1daa05fc804888d0b5a2ce439586ab1e390a6e23c95bf163207ac5ac90c304771f74355837283d72c6458281390fca29020f3c1e703d608ec375892484770464375870b10f61fbc43887d72d56034c517839f073a038c50d92f1226d07ae0f381eb140a2db45e58555249107ae08c8b8083cf046409794630e1621c43eb8af303ce07ac5828a410fca27c20f3cb1d15f22b9c0f382b102ee219a0f5c1391609079e2e08b1c82fb16b444c41198022570409781eb0cee04643118abb02fa079c16b92cd0bae0a6c1648d23150a34cc11d8d10859319dc3118abb259a0fac4f091bb292218b43559104843319c4adf8d3f178a347c61488a11505079e09781eb0cee0464311802d157605f40f3821914661c34438862d0c5e206c3508687106a1a2a10cc6190b460e0423c84751106430c0888291006a1d0c3ba84e10941) (ReplayFast.packedGroup 6 0x7d4391824d0026191414d8cd50d720a04309869d001e0aac15785cf034615a438580db10ee31dc8b38803079a13248978ed721d9008e38e836f0e4609340758023034503ae1b7835f04da0b2419e8479026e03ac047836f0f52255c10a8347023508561b795d710a21b5410a433da2e203c4261807c82370b24047811b0dbe0a1419e86d90d2e0adc797826a868f1c741b787a912ae046c0098723049a0fbcaeb81f5046e22f4b1881c11705046e1b787a912ae004c3668705042a05ec08d82ab18b50b2638e8723049a21b208dc6d1068e0d24142917101e21ce408d426d826e03ac047836f12ae14141e486d306de1ea40fa8c5b052214f41fc8f5722e209ae61885ce842b0a9c41e413781d6023c1b787a912ae07d430c95d704da1a5428380f7114e1ce447482150d9e14243c982c90cd220e41358137115a0fe45ba4215842a1142283c0eb04da1a541b78619011e07d42288257042a141428385090a7a0b24050811e88a3559c1af42158dbe197c10a810d288909b630c836f0cc61c041af40eb81d609c41b7869506be1a3c380845081d709b413c836f04fe0adc38e80eb0e463a5c0fa426d84f2023c38e836f0f52255c0fa87230bf203e47b7893d0bb6200494a82b726e2070c13693ff06bd249e42d85ce924b22f4b4683570d1d189e31382ce8ce719cc2e7410387d6040a088c0110d69040e7ab81030221248e9228c1c924300445a4491d8b5e29c248cc27925ad243e58d8145168923e6008890302462cac54348d78a0630e22e2ceaf0b8a3f92454d23b1839228e54e81191541215686088a8908b01643d347afa20e14fc80547ad818e1c2a3d3c10f0a61077e398813303bd1b9e2228cc5190912d602d83b9026254c431b95d885a30b4425a463d8c7a46ba0a5d6bb02950a6e373829a89e3247427846b580422d5a002c6b50009121624292b88527042414941018de2040216ac08b05a9084630c82108e97108c55a47098246550a343c8a30d825672314c855110e18a49aa4615929a4d022fdc03d108a180a052c21f023a3dfc05240238472008c24545f7818e49222c5c78119c511be76f8c1c85631b7c28182b10ff504461f592cd09be4dc4088846f0a0a480491b8bee8acb350c1bd8c728ac3304462b880d1a25068e0d18a868a93358c712842b1c3114864818129018e33c2270c6750b9d12d6836906308563ab2259d33f09150fee23f80da87cf043c369901c875f1be43d7436b9e82141446b891724e10d361f885a5121e0164087431f83060c82170c2e1096612ec88642e1a21212d488e42a587a617da14dc6ed0de6344a0eec17f03b9097601389e884371bfc7638b6a83cf004457941ab854a0c7a0cbd48314dd04469b481aa81132bb457b85bf15dd00865ac86e501122cc40108b41292e27c207ecf0b091500860cb802104ba122a010c08905362d2423c81e7032e138435586130222168c36e8b3111f22d6407e83cd07f60f9c1c98b390a16234c01087ad0dfe1b6410d858a85370a6c23c81e7032e138435586148537065c23c8f2b16424d6459c84e10c26044417085a30dba02245988f83069a4e541e684970a41079e0cb8089166215c45898f2b0b9d065e0cb8b3901122cc42ad85fb10e2206c49589f0832f2d3c0cb8b4903ce0dac2e7829b16aa53e40448b310aea2d3c0cb8b4903ce0dac2e78089166221c43518b250b4e2d6426f887b0fde20ac40d935916821a1c27b83cd093e119c2c285ad0c124d1c0ea8b192bee2c121b5c089166215c41ea870f10e2206c351868726b22c9214dcb4f0e9604620f3c883169d065e14d8b4f0d462c945aa94f910f220fc438882b10362d640448b31032e0f341d59494832f0224598856d0bc6079c0cb429b81122cc42b68b4f0232031c351870f164a0a6c1e68879107e0224598856d0c322d641b581e716810dae27b80ca85370224598856d169e0464063870f10e2206c3518b250d0e142c30c836b16b1097611c866c81130224336825d169e022414d425d8a5e022604483af004e09721d7c549169e04641d78b4911fe0fac2b2856081130ebc5a48549169e046447f95c51672089c5a080c707f202242b2870910e220ac3d380a107191e9e63b8467226216fc5ac40898112092212ec549169e04641138b41075e2d2447f8b392b8a031c12e8b5512322c842b284130e1221bc41187a716b124662d4892084bb23e42a48b4f023222f41d78b4911fe57141138b410b5218644f2825d12322486087824892331c0459c80c70aca1c245ac93f510dd15862a48b4f0232031c1d78b4911f223fcae2870910de45041138b4116720fac1f283f90ac218644f2870104ba11445ac86ab2a95158659080c716721c1c5aa868f2af50ebe2a48b4f0232089c5a080c713e20ebc3878879107e25545ac454987ee0c8c5ac82512b8a2ce41fb870b10de4504438882b01fa2d042df84fb2a9615242c243af8bc615841d792cd1671245e02994d6921304d46c84903ad5e2d5a480c0df26f600f493248fb8b5a153a022ceef008a416a479c37b072123be2d380da90e71b9c43945d7936a175a476c57f0bb5239622085ce80d71d4c3f9806a821f04d4098810f0a51237633c88830cf512766ca8724819f4c7423c80ce853708e424541fd818e5132021c7bf235d008e11c931d0c263c6c11c86dd267e)) (q (ReplayFast.packedGroup 6 0x1a4c0a680c724921024063924912f51a5e2bb8ce28d27031c3878575018e492467945c78b8e509a057c6c70dba5aca040c081015d005604080148cc702043b0465f8102564a31cc081106118a6040948e8c4f02043a0462181021d8a30fc08112f118460408f5289a7020426945f781021cda2edc0812745171e040873a816702040594573810221022b4c0812431005e04080168a7f020443a450f8102483a263c08123d504fe263813e8a1b39dc45a437fa45646a40bf837f2635141e3bd8c7489c31f74b3b44c587060c2437884f50b7248f42ab862889871a8c52144518256233221cc23901f9105e094946488231c6439083bb25050cae3c3832b255d0f266a086e8875f00441d54361a906031c46543478d82209a193cec91e02194c78b42cba47e0dc2155c6f128d108f62b985ce812b2c9c4f980951525016602c92d6821f17140b1816d1d11033e41b85fc80b30cac09a827704f201641f883f709ce249a02cc32b026a033c08783f70c720d1c02c410f865604d42d2884480b309e4087832b026a169436f805913520d7c06381a280b3016419581310c7204d436f834d04ee09e41fb95d9019e043c96e82cb10b63d6c8a885f9097e13ac3828659018e1a6c155835315c23324543823d18e50b2e1958135069a173a067c279021e0cac09a834d04ee169402c81310216223c13a86df25ba0c9c1dc821f023a224430895d913ca2f5c371835f283e098c96b83a3019e26a4643966b0cce1a542e7841105961ad42b494e885970ebc1e4805f06c23f4c1658161195d1046767844b086e42e21e4c6a715550ebe6598bfb1736265c666410f865604d413b85a5111e09d402c853d0dbe4b74193810f26fa033c14d410f80b20cac0988135069a1b7c2d2810f0c7257644d6827725ba0d1c1d7829b0792255c4078ca6879317e449343af86a61c121a3c059065604d42d2810f0262042c36f88ff2c3e0d7c3ff89a90ede0872067c35f0ffe4fea043c4890269021620884171909020e10f80da8103020421c8083136e114408c4083810210e404289a1010649244ea4083802223dc0408083010e031c24b83231236087c11c88d92a261a9c3df897323520fdc1e4408580220d1c04084c3023210e40408083010a033c4e095570e1613844db8937075e03f2067c081098a492433789b70106021406b8f7f019e087ca49843c898b020c04289bd128e0ebc7bf44c388720204228c5f713a910e649b801110e21f5ca2b834780420202167c1350dbe59ba040c34712a60b3c45f89cf010602040f08123033e1e3c8ce88e306ae246a1e4d31312fd0ebe10f9492874b04a442343498e5e22c21a3c35d139d0b3e00888f684eb006c457423392462d2210dc08d011e0304061886082275aec1198275006900a60a686df059e0fcc1a38b6b043600bc01481130a190d1e1a3814d069204641d74349874a164416783f100220d1c966814d1a72036c10f969f039a15ec1a4923f02c90ebe16783f1259a331a1d2c34706f305341af4349a3062e5ca17812314890d1e0a685030df6561438d8ade859f0b3c13b833d84f21182167d2e50e36561496680db1e32331a164c69b098a1a7a0a6c14d0e06140c910421181be0b0c8bd8602829b0d4c10888e11f0e187c31085dd0e06004c28186df269a4ae41bc814d059e23f406d803507e607d430984e706ae1534140800f05910b3e9e988f485930dcc83942119f0e26fc30982110a06016c02c88f106ae171a14dd0f9042b10e410a426d8a6201444b44253ab5a2054689424d8a6620142dc891c845b14c402687a6831f063c4b894d70a55089e7ee816d1cf90856743816d1fc5077e04a84a0826f140cae381370aa105963518bc0826f044c2878031003a04dc9a640a38fda028a09bc9fb0c6e0f2a099c011167103ae88791270ca642aa044cc3318ce110421a909e80470dbc38e81f50e46004c4ab802302362ae4075917125ea517c3d491ed026602241fb8ecc81131c74391824d002604cc02d8131005e0dbc55c822d1eb62e0c0d483b90dbe100c23f886105560a9c09b86992186465c1ab866f04be0224222816521323af421a909682cb077c10a8165210a10d475842159eba10d47244165842a3b940b28ff4842b2e5421a8ed883bf421c85e8f5f172a4372044c1bb155a2a8c3138413112a42347b18efd2076445417090a50112088406a91f4826f17c434986f92bb104ce1b7871d00261c8c12693710f4e0854369948703bd046e07591710e3a1c8c126801328be0dbc0fa80230236070c0e28747101e24f42ed93710f4e1b3c02c871704fe19bc1d7835704e21b9c0dd82cf1546189c2098c33112a42347b18253218d046e1b7871d03ea1c8c00980230dbe262c07c822d044e482409940eb80460dbc38e81f5288a1b4c7ab935b0f52004c11685db0d321f4c2f8402386de255c3d4802310c207d408d80eb05560abc8b380db1a7a035c0fa91670b8d046e075836f0e3a1ea4aeb802312ae07d4391824d002617e47b787df17060fbc05f81c1026e08541fc826d06be0a6c08d8d3c853718644fe426d8d1e0d7c12d8924842b1e9c0508c76826f3d24782411b86de004c2b485cf0e3a1c8c12683ef026e046c347835f04b624949ff8970826f031c1d2411ba1da445c89490110a7e3b5a075c36f0e3a1ea4aeb802312ae) (q (ReplayFast.packedGroup 6 0x1814023819b014e074c6e88e011c460b141ad81b9036a3694a248da886b703dc70080df00ee1d5430f86a1097238ac71e8695120237c20e9c0f7037a074c6fb8e151c2e037c16284b70a6a198a053c0f71bea029c06f930683a703dc0de81d31bfe388406f82c505e312dc30f41d3837a018c07b82f100ee1d443fb896b1bf2372416281d3274a389c70e8695120237b2178c0f701be035435996a91b11066e07b8d531aae35546af8d591ac20b1403484b712d606f4b5492170ad2351c06c86b31a89033e362807f067a1b7436d86df0d92033c27383a9084617c417884530a96066c6ab8d551abe35846b2835b0e4e28341bb419b867a139c2298047075217c421183671cb6035403b87510fee029c0cd82d304e20eca067c33d01ee1c8406782bd1cb60d9a178c0f71ac6380c6e98e131c7638fc06f803d058a074e0de84bb0c3d033e06786dd0d8e1b6c66a849103a6173c347854883a71b1c0678cd51cb611fc19e80f70846074c6b18e031ba635ec10cc2190e89074e21186c70d8a01fc0678cd51cb61244364847f067a03dc36d86df0a960bc41e181d305be37fa0e9c6c90d8a152c36d86df03a60b7c6e741d383a635144808d6e878703dc6678e051baa074c6be42f1808e1b1c355869b229a0bc41df82c707650efe6ab8d591a9a01846a743b381aa01dc3a887550fee029c1d98e231bbe12ec2ed43b380c612e45c58573037a379a178c0f71bee37e46e180611bb1035607b80df01aa35c2176c0f70509066e7138e391c3638f41de9268819f11fc03f833d01ee1b7436d84a709b2173c34783b31ac6380c6e98e131c7600e406c829f00c60b140de887c814f381c7048e0f12d6384203fc6c700fe12fc19e80f70786011c0538e191ac6380c6e980df019e03e48b085f909da108c23f80770ea61d743f987451af6396c71683bf07b61c7c39087190dc238dc28b80250939033e07b80a71c06358c19e8dd301be0f0c0238dbd03361d5c3dd80cf0509066e03b816d100d033e07b8e031c26502c1788df3052a4532053c33d0786011c36e86db0d1e108c067875f102a029c26f819b01be01dc3a887530eae1d543f8875d0f76209c06f847f097e1d1417682c502da36c46d98d69092a36d43b5846b0d4214cc2bf85d885db12fc38f86c91c0e38246b984951c161dac29985d683371b6c07b86dd0d1e137c23f8423067a011c6ab8d4b1aaa35646a680e31cea0b140d781d300d20ef46a284951ab612c435084c70fea1a941ee40a7867a011c36e86db0d1e108c3af881501ee20143e983e31aae352c6aa8d591a9a39d403483bd04e2353c0ff80a70f6e48bc00b943f033603fc19792db1a91029e16282f105da0a540538d4487c71b6c36e868f0846037c03b87570f760f8c413cdc510d236aa1f1c6dd0db61a3c21180f70e421c641dd816d04e236b41f185fa902b373c6af8e0f1c4236e406f82c5035e01dc30f8757097212c43dd8e391c52502c34a8dee900b5aa46af81671b711d7e07b8d531bfe05b46d743e3865e4a0a023c8051aae011c6a640cf8bf2033a0e9c6df0db61b74347842301ee1c840488745057a1d7c3aa8f8d03a6357a1e1c6dd0db60f0c229868e87870cf407b8d631c06374c7098e2501be00f402791610bfa17e421183a900ee11fc24d87531af61d743a2404f9ac600f407b8e03058a1c7c36e87210e321b7c6de81af07c612c47168e4b078612446bd8b73009e12721f1cd6301ee380c06f88150c3d0cf619e82630d8a09e4363805d0cd2101c1b3c6c707c61a6209fc71f0e320b9c0e88367027d203e3268d3c8887363c3268d84887f1b6c36f80f2867b0cf413c85cf0a92203c2e78443087d203e13c85cf1aae203c70b44078dba1b7c1e18491080d205621a8e36887f10fc6af480f8896110470c48079c2e110c71b4805807e00f46e343b3876649ac2a4842988523ff46ac4429885210dc6ab43b39af635d421b8d4486b727341ad40f784fe1b7436d86df0dc203dc13e83b3026a0d843e9cd811a8e05b46c943b38e3e1c8438c86df0dc236f46b181670fa503de13486db07660d7c07b86c50d964b64905834e8fff088c53f47ed844634e23eec6df0dc204d23e9c13509391eb6b5885ce8f2754aca7794728f1f0784495901913111e1e1be88668ef7573c5a440a5ad560294a1742ed81b20a7c176476f8232349a2c5cb490b1629ca010c40910e21f04010923b03291d8e0088021075652da31fc277050618fa194c8070d4e0ca2186c23f0619060e8af81828597087c00882cb0cd91d8656186a519d11a5e2b88696887b087c21e4741a5c644c4669473ba5c644c45ff433990461f2c1808b5f028a0ce4328854486db0044010432986da0ca239cd1212252160c821427b84f64b5a100c1cd2476080239bc0db043e1f040e6923b18451c3e34288928e17046438380210dd2098453e470581b6087c381c1cd247e05960b28b96887b10f43364327a9d219b2049c093064d1b9e29a887e849b06ec685812f825e241a0f7c24d100a07bc532408b8116336236cc40919811b564548b4888e7078c0bf8472825f2f5409745e7a1e2179c82d46d3921a544a186c30d09151b4612d94492d19195e3538656887b48ec21e469381ae19b2204c0c724921024ae187ac88131a4c0a680c724922b8c20480c724924e42204c69304a2) (ReplayFast.packedGroup 6 0x13e36d804715c1003607b86c71c06374c0538e3f05ca0032020c263001209c46b180470db61b7407b8d530056357469c89cb0dc2240c07387211a9a0184ad78223057a0ad472591351ab60d041a284a91aaa352416281b90a1d0026004807f04e203dc01580950082002432287211c663894b58808f04c6013a053c03d058e0a848d940958056025412b80410012191436e86e104e23894a9196b1011e41346e9803d11721d443fb96631c5a1a540da4095801201fa047d6b108be173a027c2bd1ba6392c01e88b91c5a4a249394041801200ac07b8e031bfa354c6fc84310d0a173a004c0410c8a00ac12d804f0846098c04780f72d5a191442688530fee1d6403b92eb0012023442e8dc8811f19ec08c8678811b098c6e6404f8b9e10dc2248e1e808300ac6ae80410b9e10bc6ac40418cde118c015c02b0cde02340208460808f1b1c06388a10b79010619e8047009e0104714404f81ee37fc6e787211c96124415e8d7901b6029a020c08d0846011c6af80f71bfe0cf46e7803d11721d443fb8e21008200ac1e08f37015619140278e38808f011c015866f01d20232023c0ad1c8a0254047833d0056023406a804701be37246b58039019d037e06a80f70e420af436e86df131a1b6c370803d019e35d414f957d01b611c46c740cf88463cdc3b486450aba4002023c33d00560104023808d084603dc6fc8dc3007a1da498585390c8a366c1a2825e815b0254047833d005602340208047084600b433780f70db61b7c23f84df0936121c06a81a9015a37e46e1803d1e7a1da2056c0d5015a37246b584b10072187c79b8769058e0b1432285351baa37149618dd0815b00f445c87510ea61fc43ae87451aea12c41e0846c812b023c0468423067a03dc04a847f0922126c6e58dfb043235da04ac02b011a19bc07486dd0dbe263419e80f70e421b6c37082bd2afa036c0568dc31ae2362415480950ffe11c2056c33d01b603dc39082bd0db61b7c3708197067a036c36d86df0dc2029ca418d82814f1b6c12c408f867a023c6ad8e4b0922029a023c2e5008d023e015808d0cde03a4047833d014f353407b8d531a8a0a7c39082bd0dba1b7c4c686db0dc255f406d84711a8d023e6ac83c109620cf46a680f71aa611fc24d8d450e8a1d6c3f8846c811b0cf407b802b0cde1b6c36e8285001e096c2e786df0dc210a43d988cb1b1e10dc6a340619a9a18c46ab404f85ca17c2023c6c705ba1a6a020c02b0cde0cf4176402b8336033c053842300820cf40158e371b9e114c70b837705e200f407b8dff11721d443fb8e21077a1d5406f80630d8a1b2416185fb00c217dc1978e3901fe4b0c71a854b096e05642b492cb028e368a015c0cf014e108c020833d00560234229804703a2013c0e181bd01ee1fdc8fe80ef011e037c45c96a50eae02b46eb40ef9b7e43246e0404f884603dc0b687510fee47f40278dc31b9236fc07780df17160b9c6ea404f884603dc027808f9bf237646fb83bd06cd013e21196a5009e37741de9663288e25ac20d8de10a66379c25c808f027e37aa0e8c33d014e0104067802b04e202320b6c0f702da22e46d741c381f222ca0dec751084622e41d940ef884637246e383bd2cc6511c4b5841b1b9614cc6e884b9011e17f409f8dd4811b108c07b8e031ba6037c01e80770ea247f4b528de9036a0b8c07b87210426023407782bd2331023604692df11660a6a015c0cf014e108c19e80f70e3e1c8438c81bd1c06374c2308e2501be00f401585332d521da424e8e2d00b6101a015c0a7037a0cf4322804108c203dc1a08285152a0b8c015802f1c8a121c0ac81c3042906f636d86df03a20b7c19e8041014e114c32281bd0d8e1b1436485512d52074c1a582130d35074e9198d8f1b0636346c287b91b2d074602080a7037a13940e981d10ffa1b1c34d41d3814e1394020871f0d8e1c6430288b30d3506f6322927c819f033c0cdc6c7097a130434c40cf814e358c229833d0082108c342927d1aca09c41df40a7867a173c0538d5f286e35346af80f71aa6173c36e87210db61b7c1ff849b057a033c6a240a78dba1b6c19e819b0d1e19140cd85cf01ee1b7436f80a703a60d6a0cdcd631ba6074c71b407f84e2358a027c0f71bf25a946ef404180fe0cf4020804f0d0a374a027c04100fe013c3428d62809f010403f804f0d0a3892027c03d00fe01041bb84230c8a03dc36386c5037a114c7018e130cd2548c06f82c5009e0b9403b819b01f21d4471d87f70712598c71641bd80fe231c020419b837a066a1d9c42301ee1b8403b816d01aa36bc0b580251b110dde211864501ee38dc6af8dff1c42114c01e80df1c2e01dc1de87510fee47f420d84b91c7219746f2836783fe4f12020c07f0c8a0cf407b86dd0dbe173c05380411c6e357c1adcdff1c4210ac70b83ff093635e460182f184e23792020c5cf067a03dc36e86df03a6354c6aa8d59058a01a42138d5707fe124424d847f1ab63514258804101b20a7c43e81af037a352c8b08d6083a7173c07b86dd0e421b6c36f8441086a38546fc83ff09360af46ba80cf853e1d2a053cd4d1b9210d46e7407f80fe0cf406780a71c76384c0de8d631ba600f407b8e03058a037c71b819b1c4906d64808df2833710d417840a78e321b1419e80f70e3e1b7436d86c90d1e108c26f872f0a96))))) (q (q (q (ReplayFast.packedGroup 6 0x147200ac03d0072005401e86ab228a001c00682770dba1b6c36f86e1018e220c9418037007600941b08d92807703dc39082bd073203dc36e86db0dc237fc6bc82c5053e025c4518261151d00de00382771b9d0056355803d228a0dd4003800d04ee03c42e7917100fa012c00e803700a20a0c1378041253a046402386750076373c07b804f1bee366c6c48dd9079e0052027c2c5009e37746b683d3078d013e0ff96a30f3a1e5c888404781ee35ec7018dd31bd2061c6d34041800e03dc36286cb065e031c442834e807b002436286db0dbe1b242a580f280571b7436286df0d92220c2a584148013001c00680f10d5616b40e2802b23760024a42402b81ee1c84003800d04ee03c40e285bb056a1b7c36e802b15ca220c01e8283008100f62ba8ac6805703dc3908007001a09dc07881c50b760ad436e8dff1b9e37bc14b828315ba220c71b400d8dbe1aac370800d0b5a00ac01e9485128500f601e800d000e03dc01680c700f617d4208403d805600342d686ab0dba173cb54803d2376292a01ec02b2d5200e600382831c6d00ae015803880771b7436f96948073001c07b804b04ee0fec3ee8d890006360c1378d8505860f1a015c00d0b5a1b7c35580070e3e1c8438c87dd1b2600ac01c849d290a116430581ea8073073c003866f005a031cb48807b04ce54da015c7dd1b261b7436f86c900565a4444188bb082900ae3ee8d93001a16b436f86ab000e1c7c36287210e321b2424e948508b2182c2a88a0c801b00ac00386c50d9200343ee803908b2152c01d803d2d5238da01ec6df0dba1b6c370836080771b6c36f82df1b2500e6006802b0dbe1b8401c803b007a38bc6dd83b519c500f636f85171c6100ee3ee803b1b2500e601c803b8dbe1b1436d86c90a960b7a01cc0070dba38bc70b8dbb08ae38dc063876e801b00ac36f80070e3e1b7436286e10d92173c34b800d1c6a38bc01c8dbb1c2e338c5a480510c361014abe80330a96364c16a812b03dd00e636f86970dba1b847178dbb0876338c1ea858a801b0034003402b8e3e1c64302400d81ea367a004c7752d21001e01c86db0dc21ad407b802b009e5ab4023800d00121b7439087190dbe00f4161806107320d4c1dd82f30dd20dd43db83010eaa48bc9758077000e00ecb5194c70dea1efc3e5833702c204d46c04061801a00ac0048047009e00e401e82c30db61b8435a86df25060cbc2fd806100fe018c6398c4f081204a4a50407f8dba1c8438c86df0dc236ac13c8dbd018e5ad46c094c906560a54043858d1c9e36c2031c6db0dc21ad416180630dbe18e41cd807f03fa549c679407f8db61c7c38c81e90c1634c2030c6db1b6e37340b082791b4238cc1a180c71c1a0e6c639403d81ee5ab46f18dad00c200f403b87570f7621a46ed9283068605846cc40619b5a173c07b86c70e421c641cc83530776225c01e80770eae1d643dd881705e64ebc43580b11bd6379c26a85f52586178c38789fe807303dc015804f2d5a011c00680090dba1b6c01c839906a60e9c3748061052a01fc6ed82c505e61edc3aa8077007b00ec01e407f8dba1b8416182f30f6e1d54975807700761f746c18d8b0b820cc494e8d7e80c303dcb56871f0e421c6417a87b70eaa4bac03b803b007a16c43ee8d8304f2110c24e403d8dbe1b8403f403983aa03dc015804f2d5a011c2e7800d00120234142866f0d0a018401c8077160646cc3ac8de301620b1c160881709a237ac6eb86950902378201cc6e1007600e401e8d83004a35aa030c08f00c21b6c37086b50dba1b7c36c86a510e221ec6748c6b1a761f043f789890bf655b2047c2a11b7d023613c802b008e118c2e7407f826a3612030c6db0dba213a027c04f008e173c015845c809f0034027805d00c2351403f80091a9e0b0c0158d5d01ce011c36e86df05de1ed43de875d102e0234115808f08fe120c4c688e71ab5023e39080f700c2011c0158d5d001a039c0278d4500ba01fc0048d4f05860bbc3da875d0f7a205c04682b912de26042548d650d2a356a046c6db0dc21ad436e86df228e2b0c570847f013a543426b407f8dba0a5414c82431aa1018602796a100c200ac6ae8e4b1ab600340048d4f0586039c02382ef0f6e485c6ac864d2cc50186725804f00ba1b7437082950475013e015800d0012353c16180671aba039c02386db0dbe357c6ac84ab009e018429980f280c3392c6ad8d5f0b9e1b7c37096a912b2351c90b957d122e00942b481090cf9013e6af80f7001235346a7800d00561c7c36287210e321b6c36f86c9057a351414f8b9d157e20cc301860b065e32fc40940478056011c6ae8d59085a357a023c02b008e387c21a8e2e808f10c42238e20801b03dc6a980f70fba36240b58dfe8013002401586dd0db61b8400682711c66240c023808d0fda03dc01580090dba1b6c00682711c66098c39086df0dc2013c15a91350a422422006c00904c6003414a914d052a09c436e86db0082011c9c6404181ee380c6e982971be50036138826301ee010400486dd0db61b7c370800d226a0d041a28061008e148403f8c991b0501fe36e86db0c5e34e2030c0f700565ab40318e031ba6384c6d3803d058a06e43088e3f0d2a1eb471684230952187a006c27104c603dc01580090e420ad402796b104e203dc004872104c60ad4027800d0081) (ReplayFast.packedGroup 6 0xfacb1b92cd147a28fc23480530a52118422e827103024ffa029c01107d616a4116403f80220fac2d4822d07d616a428a84231d5600fc02987a6807f418401f847f1e9e3e34035906a812b48fc5d1408f812a005403d821f0022023a04bc3cd0115025600a8546811f1c1c35a95c1247e53a40948ba2802b00540088095012e01ec2d2808f07fa2baa04bc3b906a1023e00a807b011e184c04a8097013a4d6c164409dad7616941068968812f001c047807b013a005400880970c26087c08e966f0dc60c9a04ec015013708e403d40978afa173a04ac07b002a08e4247808f059601ea047c4f100290236273828d0b9d022e2b885ff093101fe309931d00fe122a043cb3314b2532c605407b8b9e005424b861309661c1c00886b500f60eaca17407f8cfe02da03dcba30f02281203bc5a3004901d635e86e50dd60c6c57b4015823200540068bc0802b173c03a801500ee15f408c808b10e2105c3b040778b9e15f403a8077023201ea03bc07700fe009408c801500ea472c438886f0f821f5c41180871cc6544c08e88e11ea22b2c01d8c0c810f1f0408c8a0329d501de38386e90b9e046403a801500fe0094a6e8077011621e441f886f0f964504438882b0dd60c0493a808d1a7616cc7ac8086811b1f04a8987d71a562b4c01d8c1c810f16ccb1c940f10b24d74aa78387070a4ac4267862901661e8c8ff92a1265a161c280846c80ff0d6408c808700fd022e8e58bd8810f1ccc4cc8119191901de3838e630dd1005608c83590b9e01dc00a80870aee349a043c0db043e0464381407fa9ba1c2a03dcbc304c22a0200ac35900ea01dc00a85cf05f21a5c383811906de1ba491f8e631d0a472c10f8871056a1f043eb82872cee060a00ac11900ee349c23f85cf002a01fc03d802480ff005438381190dd2173c2bb91cb10de2584611407b8aee472c43c883f10de45043728295023216cc9ae8859281e1cb407284cb05a606bc4d985730d5101de003873306de01d408c85cf0b221c9425785a711de009410f80770dca01ec5289565148901ee003873306de1c94477821f0b2201d408c85cf134633a203bca8119da330c2b882a480eb04641ac8b4e80e317340c5808a80c70c041be87c280c315e42e7404f86021e1a015c3030055011e03486548083492443d87ef10de450443887d718da469c0c2940d24a223cc0db82cd01c612ec64f403b853a59da01cc37d0f7e1f048a087e928ba47941cf403787aa173a015c87b0fde21c43eb95f724a239a4af240258076004401585cf008200e4012812701b6087c1a6803714d22cfca908408804b0104012952719b500e601c80411a46004408c840910f61fbc02389eb1df22c02023c02b0b9e004401d8047009e049c261404f8082011ca938a4c808f010408c802b081221c43e085cf002200eca9381230642087c06d812719b500ae015804180823482015ca6d004a048c20c857d005600e40f094e922de497438682612c7e58f410f82c510e221bc43c8305060e0fec3c688230efa05cc0ba816f0f2a01cc03a81b9033e06243c2878923fe1dc400b879f01660524205838b0b865052015c57d083229b401281230056046433b840906c621c443c878d0f821a94335877d0242087c11283fb008e078462e404782ea05bc03a81a70342026c0d981d90eb501065368039004a0d5c6919541176500f6071850e8077345c0088b41182e0c0c0158c5d14da079469183f506f6202440687e90f8633e408e812b0fae087c0c68cdb2bca4d34143829d28362b4416d83fd1cd900e662e802b86a60d740158d21006f046468d402b86ba3484012802b01b6087c5d996ab0cde242c330402b804a2ecc536802b0646125c1fb83ed043e336c2e78571247d00ae18080a508a2336a012c0111681005608c8d3a801b0cbc2ea400981c606c428740078dbe1b8409a8007001a0094211801500121c7c39087192d52365c6c6827704de0a0c6c18d8515ea1272012c007001a115c0049523002a1c7c36287210e321b6c36f86c900561544b5494191b2e363c24e9691004900ae21f8014801b001c01591530012001c36e86c70d8a1b6c00680370b9e5a9c00a402b8012173c00a86dd0db60034a91800f1c4a10b47194015802a00ac00480070dba1b1c36286db0dbe38dca0c8d9304de199447c4037801e09bc332402b802a368c0048e390dba1b1436d86c91c6e38842a895230c92243c69e40258c9234f2006c009000e1b1436d8273015d00260038277001a0024b5a400d8012001c006801504de379471b86c70d8a1b6c7108669101d00561418006801b001c14186df0dc204d407b8721001a0af400486db002a2b82006c6db00121b740158037001a1f746c186311a710036003800d0e3e1c8438c86df0dc2127401294191b7a058c6d3402b800e003438f86c50e421c6436d86df0dc2454c015849d004a50aca0c8ec716c100de003800d0dbe1b846c68025283236c40b18d9c8057001c137800d00121c7c36386c50e321b6c36f86e122a619a47218d3d0c160094221401581ee360c6c4829f00050036004800701ee1c8436d86df0dc209dc02582bd29061f740cb8d8304b23622004c00d03aa002400a80370dbe001c03886dd0dc2031c441802b19da2d4c5e1812902ea1dfcaa34037800e005414180090dbe1b143648e370a96)) (q (ReplayFast.packedGroup 6 0x2814095950d064252ec5df403180fe02d41b68095249221c43e08031065e544c10f807a806301fc04a924910e21f0404780b506da02fc0188025006603f413280970b9d00ce0558613061a5aec10f822f06360bfc0738033078902ae03d8371006722dc2e7808b079a2462018c0bf00fe025492488710f8202d4309830d06da00442cf80c10b5a00c405b807b043e02aa018c0330062031205bc0b50c260c34b5d80df0a3e02dc1e240c1817e01fc04a924910e21f0405a8613061a5aec047836d290a1aac3cd92050916087c190812b140a037c53040bf811e156c1b6807f012a4924438881b125a21bc41180b50c2628144ed86570a3e22dc05b8a830b9e473c012409580fe023c05a836d092e087c3728a3680ff02542e7836d016a02fc047807f043e53f4544407f892e099403f83cd0116009204ac095016902fe05a808f0ae2173c04ac8b70e9d023e6798095189e0d4c060808e812b02d4b5d80c30192087c245809504ca1334309830d017e039c7bf80c10b9e472c4378823016e009467791cf19a503261b68835180d025605a836d00f6087c04a40c38afa173c060c0b5116e113205fc0b5018e0db412a8287234e301a03dc0fd00f502d63b080b18aea1d8a04dc439013502b624c8519004a13cc0e540abaa2648ec18f40898042102443c883f145a02240a68b150b1217bc0c04089804228b40128bc7011102960108d3a81470afc06888bc811330ac9ae8180810f006400a408380421c1c53e86b50aaa31aa038c0e300490106440802480430464008840910e21f04010862301060802010c041004208dc08c817b0336173c063840910e20db410f940707aa0f34335811d0f8248ec603893911b501060c9836d062e04640108041029a066c06386230e0e01c405a80bf0182030c49882fd04ea07c47ce868f062501c60c9807106da010408c8087003a00840bd85a9081221c43e09245023a25a2043c36d062e01041f78119004205ec20488710f8200d41fc8087248a0474a1a4087832601c60cd85cf0afa0db408c840910f61fbc438878d018e11fc5ef8a1b0246078420f81490cd501060c9819b0c46065c038804108ea0322020c36d062e066c2e78119081221c440d87c110f6031c0108295004a06446278c072476491411089430082090445540718042086c0c9819709c6066c1b681190e0e05ec0388087051e23040448013029e174415e8fb71f7e028407940898e0e008408c80c70336065c271836d032601c40438287062e1024438881b0f82320404482bd07560a2c922819e8113066c2e7802100960abc7ad80ab171e066c2e7836d0232102443887c100420a5431187070d1e191412d808910aa18ac10382c32482092a043c5cf056e028402580a3092a3d6c640869f05022e3a038c02109b6169c2e78317081221ec3f788711056206c38382f700e21c740c682a710c2119c23c8025032202c430285ad014a1cea038c02105ee136c056807105761254430407180420bdc174817b0b4e086c204887b0fde21c440d87d7018e0a1c043802508f201c444c9359266616640e491590dae1b42043c3170322313c04383a1234e078450840b183aa0ba405883a1189d066e0cd801902321024438836d0cd61f04922831d0d7e1b0435e86330632301a0cfc89f180d066e00c836d062e0eaa0cbc36d062e0eac1b68119081221c440d87c1032e338c44f8397296d065e1b68119081221c43e09245180e541c1b640d189be169c23b83de80e3007423c876d00e20c3c04f80d082fb10244379141018e0e448eb949f0d5605f2010c02103270d4c08c418b8b2a0092015c8e9004900863528623025a04642048623002200840ca838d00562b8a0a4c149074106263838328830b2dfc06d4183884a173a0bec17d00490606631846f1a5505d61e985ce82e715642e7416d850641da0acc12b1d2905261cd84ac828f169c0594143a416008a09fc28d08ba173a093cbed0c15001e00392ee824b001c8bb4121800e12d2081c007092503de00387fa81e7001c66e40ef800e0e8a074c0070565039e003877281cb001c3d240e3800e3e1206fc00711a5035600395d8819f001c1d640b3800e3e0a058c007076102be003921c815b001c8a840ab800e455a053c0070e4902961af80a50346031c204886f228202ac2ba80a68157313c0f0940d14b1029e5db86b4814b02946278c4b03460b5c0538951024a278a053c0c711861ad2052c623014a1ad4922880d0f8e1f2440f887b0812158467a892b15150296a418361030a250a00cc0110031027674a8c1c803300642d483eb045a014a03cc6f716f1014e34684608033004404e8019259a040c03c8119161e4da458a8011004a0fac2d4859d0e1a21c43e0882b00a502761f585a90a520f9c1244079a59a040c9b48025185a2a1c69884731a1d014e58a81432322132424f84670b0a44c43608b37125e297a01fc5411a61006601f840910f220fc43887c1018e16a41f5963700224b3402984c909be0dac1a98079004a05ec04e801107d616a411986d5023a087c00c826d014227d204ec94b26e627842f94079807e014c26f84c91136102443c883f06a6064c75a857b0be5014e02983eb00d716a400887a680a70fac03c845c807f00441f5812706d60d5c966835300a609242a681f50b2600fa029c2490b52) (q (ReplayFast.packedGroup 6 0xbec2868145130601e41cd93e480b3013c1f8805906ae024e00c80be80b3006467e8164809f0164337901f11622e2437e925f1826013c6858191012605145e2419d83220514049d003033e3a0a027c05906ba19bc80f801111622e2437e91970e621694339804f2c06024c2fc88008327231401c85bf235e2ce2027c5a507ee341469d8b4f18d6013c5e040938e620384339866f203e497c60984eb0cb256ec0978093033a19240cf8f12825f34ec6358bc106fa017a049d1f7012503ee2fc80f900da00aa049d26b0cde407c92f8c1300221cc42f180e109d603ec32c95bb0cde4d7c13192a5012604bc0858193207641a47b1891f033207b202cc66f001e0ff42d2802d2a5e25a402c931c83a712f423e41d1897e50920e7c17b00ee31640be818b005e54f20e5c1770049072603f818a838701dc0bd81808383108c1ec41bd884623720dcc44f0b9d06de20685ce836b103c2e741b3885e173a0d7c42d0b9d06a621585ce834f10c42e741a3886a173a039c0730b9d068622485ce833f10dc2e7419d8866173a0cdc3d10b9d065e21385ce832b111c2e741938896173a0c8c5670b9d063620985ce8313157c2e741858ad6173a0c1c57f0bc100962cb802483031664012417d8b3600920bdc479004905b623d802482a71734012414f8b9200920a5c51100490526289802482871684012412b8b3e0092093c50b0049008e01185ce8247155c1c940838c2609ea035c5a904b9008603580830706008208fd0ed0a723fea08dc11f0246046c19d41238c921f9208fc6e7067614dc88c411b8e8614dc325911682330b442e7410388b6060a07ec86500630c0c180803081e71184135409d813a2d22003c0071a71039e003848c807f001c01f40e3800e0f2206fc00704a5036e00385648197001ca4140c9800e34f2063c0070405031600383108187001c1b940c1800e08d205fc007198d02de003938c816b001c73740b1800e068a056c0070a9902ae003819c814b001c1aa40a1800e39fa04dc00713a1025e0038d0e812b001c680408f800e31ca045c007199102260038a78810f001c5434083800e2e9203ec00715c101ee0038d3080eb001c5de4071800e350a035c00719e900ce0038c2c8063001c5b74021800e302200ac007179100366788007800e00c40068015010e226c421400d8062003427880330812001c00880a501060652006c40910e21f0403a80078022008400380db04720034204873710e10036019800701b608e40068070800f01ac01880190b9e021c2be8237018e004413c8277011e00c404380c700d600642e7857d04ee09e4788803303b603e40a1800680d700c400c85cf0afa01ac044807b0062021c19780190b9e216c3f0827104fe208430b8c9c80f700c42d4806b012e022c03d8087018e0064019802100fa03c43058a2d02d902260358031010e031c00c85cf0112306c1418f6c8113004401880970b521e9c035808b00f6021c00c8033024e3cbc55c808880d700c400c85cf010e031c0a6840910ee200c03d80210afa16a40358931012901ae04b8031004e021c00c806b22a601ec2e7857d0b52124455c8025018e00cc383817b12d214f401a8109021603dc347829b261e1ce2035c06b0061025e0188027011601ec0438019029a173c2d480330022008400d801d07f202844b8857d045a12942518531186212f4081811b0c5609c413f8a2d023e138c14986050bca4ffa04ad6371322229420089b0811700c404380950e02022c1fc8011012e186416740978062021c00c814d113a022c1fc83e5117a025412d80970e3a061403d85a900660f2c2e5850904fe0af47ad809b2d1a482c338409b8b9e00cc01090b302a6070441486091459025e018808b07f21c740c2801900f90256018808b07f21c740c2807b003201f40188019010e0fe406385cf0e0e15f434785cf0066004442d8007011f2ec48c2829a811701ec38e8185011600c400c85cf0b521c1c298964d03f5022e018808702f6227438e8619004e540c4f280a10f6101fe282802480f713c40184075802210f406d403386a600cc018889b002900ce0198031010e210a019c03106a6021c010809b002200540148591162a1c12018c033006202c421c85cf0afa08e424b836d075e230c603403386da549c019407180420592019c02119d100c6018807119c602d4019832f00f6087c1b6857b247d01c62ba80b500660cbc03d821f247e0db2019c0b50066125c11f822f043e00c40638613005a0db40388ce3174e2a64372807506361b0403f870d10de032c3539141004a16ac5c9407f8066031c05a8a9900621c1c5c288b715b101d601980c7174e2a6401880b50e0e1f2443d86a723962e4c45b8b8480e302d40198323079a00c4063870700e21f1c3e4881f10f61ddc2b68b85153622dc53a4071816a00cc24b821f06460f34063836d002201d418d83210d8204ac50a8033018e00c42b68a00806702d4018803300fe1024438881b0c265aec04580fd091609942e784cd079a15c4038408b816a00cc03f840910e2206c3e0803106da087c045814b203622dc1e6831b0d82062428c408b843e00cc03f840910e2206c3e0836d0b9e15c404583cd2895022e48c80b480e3022c03880ac80ff33cc0188ce3089a0d4c0be8c4f06f6301a019cba3016a01ec10f803106da) (ReplayFast.packedGroup 6 0x3ef2055c177014b05ec0be4091a35e1c74391803900e1018603b817b093d00fe020817b0b5a163a014c3010de2091a001c003005204dc048800f0dfe02ac28180a50b52506c08e80ff06b21ad4b3e8021002a153c8d780c70b5a1f1c030883f007d02460018029026e024406280eb01fe0d6413b827901da08dc07784e7018654148928f0d026205ac08240ef81fe0d64048827904ee031400985a9091259f41db829a81db04dc06280ff00260244055827704f202942d48963091203bc96e83b7008a00540388383006503ae0628137022e0de2067cee921ce068c86d4091802204dc05580ff0042031435a948d012203aa062c137000602da052c003026e02fa001c0ed026e00a406788e1269e030c27380ab06be0424025827704fa51dc3218ebb01e202940018f991f563e4414f80c4814b04dc055835f06b20292084c029015604dc1af835901da033c470934f0186139c05281059cca3f1c0cf8fba81db033c9a080cf01da18ec9a640ed81da033c9a78137011503b608280ff01da04dc067801111c202ac00a86b50212523403e410983be01ea082c137010d03b6067934d019e1c8c38d934f01560ff47998fd701da479c1dd40ff826e02ac1af40cf84a204dc060823904a2033a075c01500f6128404340cf826e033c1bc80c0819f008409b810900520d64281816d12e204c408680ff00f6018401484e7026e030c847900d28464c742ee80ef019e18fc13880c90aa65a0c10e90e71e12443c07590cd21560b1403981b70d2a041419885c682133c140848013029904260c583f707fa04241f48113026e062c1fb80c083174b940b6c16d0a4e16a42d28029002250c4046416d82da16a40a6416da846149ca3f4029805200640a6c0c1026f05349a0871b2b0a185437d80ab026d053637d88d701570d5c0a68251015505360a680c0815700441ab80aa815f02bc2db40ab8fce16a40a680aa82970324379818d234502c618b80b0824b021c0ee800c81c31814070818281ef052c0b6817c819b46a48a0861900f6025c06684670d321aac4e38070806304ac059402180220d7435a812506a6169c08b835d036600bc0ce80310f7e1f2c00a80f70316032404b9517130600845c380b68317062c04b40f7805e169c39980f72646068207bc17b01ed062e43987cb0062545c4c18021003206440c5817b0391062e27d8338824b062c08bc11706ba021a08bc35306ba004435a802f022e1efc0ce411786ba045c00886b5005e1ccc0ce81db025604920edd22b06de1f1c3c880330842519c8ed41b386ba0d4c00a801106ba0d4c2d6802f0d6a06743df8071127e00ca0d0c0872c8600ca0cec0310639062e1ae80c0822f045c3099006822f0d7417c80b6805f0d740178011019503f61a3898481ef049c0c540dfa2c2013a06bcf15196e3a6a05ac0b520ce41cc0cf8ea6816b02d40d381b31d5902d675181a120d9013e2d285310c1618148a996670ce100be2d295b506ba0292016c66f0086013c37c8b8903b602d40218b09005e013c02186810e3614ac05a86f907c200b430c8691059d00be01784bf0cde013c02186f917121c5c0bc88cf0e36177c3f1813b0c2900be337804f00861be45c4802f06ba07da017c02f009e0d74337804f00861be45c4862c805f013ca53802f22a600ac47680df01ae067c83285832041035e74585831d4900be337804f00861be45c484e702f202d406b9657005e042c24240df9d56067c83540d78cde013c02186f9171205e4b1188cf2c16079205ac66f009e010c37c8b8907e60fe4273404f809e0fdc02180d70181013e003804f008618bc05a80b70922186434f8147050e01c401981112baa023a027c043005a076c0ce807b09ce00442d4849107f21ad40278503016e186434f82b10bba0a4418a81170066021c405817c809f013c0ce84ef09ce0fe424883e503b601ec02184c9012e2c240c480df13fe079206fcb09012e004435a8007005a13ec2d786250bda03dc41d80df01f906760ed8092809f010c33784c10cce096c02740cd80f644cc04b404f819a010c8a981eb0a4a1e8445d804f002a067404b404f819a07ac3d091530cde010c2608667017a19147ad81f306be013c1cc82690a1a4e8495381bd10a61ef20f5d153008612fc0668ef702ae45d433841e58286062a021c12f0086076c049800e83b30d74a8041658ac616e41be8686825f0d74021812f09ce16a40bc81db03b20cbc33781ed03ca0594b058f1f037607aa0f6c04303b604bc0f681d906fa53320f6cc6f0ce631aa0f5cd0b0ce634120f2d5bb18d213ba097c04303b60764197866f08aa006405c83a906ba0e540f2816502ae55d409741e586ba19bc19780b907520e540b2960b02ae55d402f81e518ca31d462a85630b7250020f2c37d0ec90766021835703b607645e041db87e230520ecc35703b219cc00c8cfc83b30d5c5e241658c2a1bec46b410f823a016603f81430a55013e08785c5202605847894043809e11541f88059008600642e940438cde137404988b1023a0d7439888570b4a010c63582d91a75010e33788b1023a0cbc92f835d02ca31bc62a860f0086051418087cb16be01e407d864d044e400a0b2c66f11620474197925f06ba1cc42d291af0072344469f860f0d4a2b8c08e91af0f7e1f2c18085a5005a2d7c07d860502a6)))) (q (q (ReplayFast.packedGroup 6 0x2342d685bf00a90236462800506ae2bca045c0571631022602b8957038a060a00ac057000a022c0448003011a1cc42d2808f2c06200408a80df261e005403f8c130a5221b409786890535023e02b8005000616943988f2d20aa1d1c74b818f12ae03c40c18927027e016403f817d0d1254ca046c0890006015c5a481e3163e07d4273877b20e1022e34981cc811300141ab800500ae0224008820f162e00640ec408981120044002820f00322bc43518ae88113001400d8003011200445a4873112ea16b4b34808d03aa04740c9808a811b001400d85310e620d22045c00500ae006c3988eed01f61812044cf230b5a16cc015805902ee04743c94087800a021c1ab8ba2810f015c62780832a8233ca041c011166101f61ab800480f703bc4624077a5ae210a03ac68d000901c6344800480d7454c07a846480bb0a240de405786ba0012029cb3916322d640b28af280a301dc0be401f803e014477288e521b901460cb81a91dd5007e86b8ee30346435200ec01b24be55dc295401b800a1c6c2d485a500361c5c367801f00a200744214051800a1c6c00d87170d9e007c2d48051124e083c4214051800a1c6c00d87170d9e16a4366863f003e210a00dc0050d1a006a018c5630b5e41d200dc0050d12006a011c6830009006e303801b0b4a16a4273804c8037148c00d8022803f006c00f8023800a149c2d2800306ba07d4018868d0d120a0c0118670806300142d283570a4e16a4001803122a600141ae81f50172055c33840318062118c4934031a60209dc345401f8a5214b44788031003e013407993010d150136141813e80631cfc00f878304fa09fc079401f84ee09e4079401d800a083c273401b800a006c1f9852d009a014a00dc9710b4a007c00d801d00d60144296804d006101464b885a5003e006c00e806b09ce25c402e80570f06014413f892680671c4c002403180b60232011c0050b52100ca82815500221bf419f80ae8043008c3d495d6802b001439890552c060382002c0110d6a0014058400f8dde1cb42d685bf0055001e0c49116800b0084003800306a6001400780e70129003e0388033000a0d4c007807507061f54044400f802a1fe40434005800e001400c800f2a9202fa002c353001e001c00280070006030c03d803300e2025c00a81890d7500160028030801f001c007889b012500c62d4800300fe05ec2eb8054801f001c0188003004202641a984f1001e1a3c0718bb480ab05ec00940318192001c00180210132139c061910f031a025a017c14300fe08c2009c07f03c9003627a86ef0e79001e00380c1002200bc0038031011e00cc05f8071001a005408080ad02561ad400980cb012e024403e400d801a025c0088013800e01c437780310066023c1bd80bf0c261ad40658217248a0a1c3df88c90d3500360038031006602fc309800d005e004c093830b0d6a0154095807d80fa029a02ac033011e01c403d9187010d00c61a98007005e00c403d808b001a005402a8175030a0d6435a83011582021a02ac007122202fa017c111000e00cc09280be800f00cc02a802f000e02dc04181471d1e0d6435a800d006e093c0434083802200bc043803301b60154003800d006e1ad40658159049e266c0bb81731d1e01dc0bd8181029e025a02ac0ab005e001c0068097016e01c404f80150066020c2d380b300aa036c0664055805e05ec03b80ab012e1bbc05b809b0166137c06882bf0146459c047803306f6021c02a86ab03c256aa02ac09b0bd61a740638035050e0abc156810b065a015204fc09700e21bbc27a80a100ee05ec07580b309be459c0478033013e0c2407690c30d3a032414384e10d8503b618486ab29820aac443817710ca060430681530b761a7a075c07101d6025a050c32f00e20284075c07b098a00ca050c0710b4e02cc0508033019b1f5404340ab805e033400680b70066051c03d80110d6a021cb2487c70f22202c3848077024e02aa066c011011e00bc00680070d6a021c40887e901fe0e7c0ea80ad09be1824019814f02fe056203ec127010e003406d873502b2053c0e5402f810e003401780110d6a032c075807d0066184c18180ed09ee05fc1bf878b0f7e06ac0d2408380f6025c00680110d6a032c46f40558d6a032c10b402f8c2603ac006809709ea020c2d380cd01ee190403885bf005e1aaca2888871056161423384a300aa127a017c0eb001a025c04180cd00e216fc309869908ce1d04075800d012e020c06680710b7e1bbc417888b0e5a20b440e84f5005e146c5f08172805f00bc07fc0db006503de075800d012e020c06683cd07da05cc8c58819235203dc23394e500e103de04b83cd001a0fb40b9918b103245040758083019a4cd4355945100e10336309817b116e033403893350d3e05cc1e686ef0d560a1c8c58819228248ac394872b0b5a070c0bb803301b64c6c48986b48107025c00680eb00f6020c0bd93350d5603341e6812300e103360bd861300ee190403080550945020e03d80970b5e0b7c00688b7019a0f3404194ab019204fc0c6817903a24452066c07b012e16bc8c58819019a052a075d6bb001a0044043803301d61ad2077c5ad0b660102076c127039d03ae07581dd00ed03ae30994892c9207743df817b24561a7c1438291263605dc063c0f702fa052401a40c5834e) (ReplayFast.packedGroup 6 0x1abc376860f00160024032803d0fd223ac01440098c1e19bc1be86ed002e002419b830900530044582401780ce01a4199400b8c1e000435686af0d8219bc1be86ed00160cdc3e880091092019c023400b89e600cc032813d014e16b429d854f0265000635686af0dda0c04000860f001601243378033002e0df4014806700124d0c09e80a7007a16b43f4886509e614ec2a78088802f0124000860f06020cbc37680172d2e21943df87cd02260cdc141813d235e02cc08e815e802f0124005800106020cbc27980370182000c00d80c30a5614a427e84ff023a497c1e68f7b023a19bc30786ed0c6a01d41128221031a0a0c8d796830f8a1efc00b884924561eac32a8205007500de024800100ea00dc180823d016d012604081130102018c325800b00020c04376808f0f9a221c19b80490186026429d872c81330204000800b00c6192c04788870dda0c043e683370092030c30796970f7e46bc18d811d0c6647040e385bf0e92016406040498006038c060809900925a5c050c7bf2b21026600180c107ae02fc04f80ef2381012600180c109f2041c12280670c1e0c0404c82250252005c18e87ab0f7e08140244099883a544a047c00101021bb4180860f10ca1f048d7811d011e000c06184fb00b1023e09480c08103018c033800b0002183c18086ad0d5e1bb41be8009268604f4053803d0b5a1fa443284f30a760224064854e80c7002c00083010d5a1abc031918f0d6e00a2031c0010602020404780c10132030c071811300c5026601b860f02e60e02047c001010219cc30783010dda000c061818d0caa212c3a6811306690206000860f06021bb408983350f9a219404080c109ea030c0718063813e217c077806281030064031c6a3017d002e3528001800202c400086ab120a0a1c00587bf009348ac01dd6770131002ea89821f00e24c72000c00b00e200ec18087bf233a1f2c000918e8077544c10f931c80031bb435786ad0002019c327824500764d0c329864b06fa0c043f58889073e0e74a2e81b105d602043fa86a705420a8c18d87c50f7e200c39e853b020e056c0b091bf02c6134c32f81b909ee14040e080490c4100ee1be87cd0f9e1f043f5951a80170004180803b231e002c611403b86fa0c0401d87d90fae46743e787e9236d00ee37686af0d5a0004033864f00c600ec611406386020c6c03189a52b164adc3df81b105d648ac39e853b03d2197c2c084f7247230140018c0c80171f343e787c10fae1fac3694001800202c407b80a080030c0435786ed06fa023c0328001001602a493a89a50f9e08a43f5879918e20e72047c0a5011e03241be83010d5a1abc3768009231e4d0c327813d014e16b401e87e910ca13cc2a7403d873e00f41ce40a586021ab435786ed0149029e462803d27d502961be80a701ee235405240a786fa26cc052c0091305023e56680f71a090226061954114c100f60d6803c80131d343e7888d0fd61cb41cf8009073900a6307830106fa1bb4014833510be06c43e887cf10921fac32a839d00d200f202ed09921da421c85e805d21b9021603a8283015901b604b805b80a2006c29586cf00ea039a028c05b08aa03c4036805100560714057405b804200641f0889b00b601d481480f901d601b4015405b80420f8400c805b03a6023a02dc02100320f8444d80752052016c36680ff0286335202dc0e70219008602d801129ae00841fb9171002203fc3ef892700660482010c0d90a4a006c052802100a3000c04b808901e9008606c91710006149402d945f0036050c07c849b092200b4075806d00a2035c01980d1014e0084079811101fe09fc07486b904e202140678191159a1a94682408585c206d40428d0a81b30044292801b10d9033e08d812d0296160c80590cb21523d9c87280cf01b2218a0a5d02b208a40cc81386471e8d04b6848900f219e43ac7b581872159046e08d910681af1ce406b81a30259050e01181428293031c95e4147922a33fa0a1c0c701aa04de06680968263004403e8af3025f028c5b68b29140904b6885911b0b0640f2093c0372b0104960668604802b00544f84123806e02de56080b6823744542c1903a822f006c0018e9881cb02cc07240cf8f5e447a056c0cf022e06540d78ee48127024c5f880ac822f3bac0d390dc81cb09343b381010236429a046c0c3175a303c1b28cfe80af015c046957c80af1ecc19280e480a7015c029402180ae008208ac0570fb5044e02b85068223015c905410d80ae55d2084c0570259041602b81508203015c22240ff80ae255a036c05700d90016458800481f7015c31640f7a4120012069c05701a503d6796800481e7015c3d440ed80ae2ab2075c057261d039e5c4800481c7407c00240e1aa9a001206fd4a90009036e340800481ab1c5c00240d18e2a0012066c7310009032e388800481931bec00240c78df20012061c05718a9030602b8c4e817f015c62340b980ae278a05bc057145d02ce02b838e8163015c63540af80ae07c2056c057163902ae02b8c6e8147015c5c040a180ae2ac204fc05718c9026e02b8c748133015c5ef405d8586193402e85b4810f021c52a409780ae07d204acfc51e120574806409380ae32b4ae84091847a2cc2047d3f90009023631b80d480ab001400c820f039900565ac80031672015c58c801503c2)) (q (ReplayFast.packedGroup 6 0x22c019800900024e6c44687ef003e0e7c02b8b70801301d4002400780e20016008800307560014008807d0166024c0038003169204d404b8f8f03d2078c05c400780fa001407180030022020c0f38b59002e022a002c007000a01f40974007800a01f45e54005800a026c00180050182028400186f1000a030418087cb1046001c00480e3018600340a2898300f213d48fc8543070e0e1410485450ef2170c328816f02e2037429f40098006001c8a086f1000a030418084170c7a545c9ee883b01860f3400480df001602fc35180b08017010403085ad099217b404f400980ee00fc084400780060014060855d0ade030c071809e800b46bc3df87c10f961fa40028007000a00242ae856f1a66038c6884009800600148d787c10fd21efc3e58cf3000f4d0c1be8368800b000c00280070012211c67180e319a50026001800519e5001e00191af0f7e1f2c0a293430d622962002d1af0f8e207c8d09453000e0014066812b00723442003d1af0f7e45043e3883f103e4684a9484f30f960cbc06480e301aa1c6c00380090b5a3c846994009819204e4012400781924d0ca2e813d11f500160a383a51a21000e03e80050006178c04b4003800e00d40058003000e00142f180090cb6016492f80b300be00bc01d400b800e000c00285e30012196c02c925f0016036c05980c30202342c02f81e9005e09bc82d90530c9a4122004c007000a02cc001801d001e17a4004805e801f00d400340098036002c22c84552b7a0352003c0050bc6002c001801b0012035436780c70a56497c003892704de593405d80bd13fe1ae407240078016002406a80c700361b3c29480050bc602cc0018043005a003c0808115000d003e2f390ec8013000c00285e30166003c00480130cb617a4001801d22a6017a009c01b000a178c059800300fe016414180ad008600ac00984e902750026001801500b2497c1418008802b0a0c0028003020206242d785e30cb641d400a8fc902ce3c3a00ac005000604040c4925f0506403c0b08f0e801f006c00285e30166000c294807f0506196c00f8101031216bc787910103524452002c003001e041400a8029000a012492f8c130032002608080230ece04540c893fd001100660078105002a00a400280030b4a049400580d50d9e031c9b88971022a00b48368a7b01a6075c7b28199207900160078105002a00a4005800300ea035400286cf24be4dc401684550535005600781050b4a002c00a806d0a521b3c03a80d4802b003c082800b002a035400286cf00424dc200ac0150286003c00181150ece045c080801918260084138827900e20644004807301da400c87b908d214a0cc40a0819b0c4d00660078105002a17e40a18003022a169408080590a625114476803d0322046a00ac143001e041400181150ece045c2d2800b0c021d1c013801500b214c40c180bd1d7604040c88009012a504c06240158506008409f400f8166005400c800f0b4a045c01880f9006e14c475d815e807b06fcb114037804200da00cc015016600640078049006e304c01680471dde43b40d190e0803300a4007c003001e33fa00ac003001e226c00c8015007a00a4105403d8036002c03685290d9e013406a4015816601d400d800b00060354367852b0a52497c028802d08aa0112007c0b30016000c0078015007a006c025925f0a6214ac22980e080970064001939f037500f601e800e808712fcb0584e90bad00f600180150166007479281ba802b02cc00a803d005a010c02380498016013a023c00308a602cc92f8c1300bd010e001800521c2497c08f403d8166002c7ab93710d9e035403a80379826007a00ac5f9022e06ea007c0b3001e0054018c085004f0014081805b0041005600780b30006045c00a806d037602b44ff8eba802b006c001852900fe196c0dd400f8052248401480b3062e005401380311a6616fc00790eb20b2221c3e08169046500c600193770375009e014802b00b205dc08e80268053002cb2a40158006196c2d683171a661bbc39688870f82043c119400b819a002c44d80192d3e01f40598029001600540368003003a004406880cd0062016408e803700760234029403b80be158c13b827d04de017201bc07d001600d600c889b1a2a1a8c07640318166196c2f48101006207a408980a28053002c00a806d000601f400e80d122a600b414d40278bd2027200ac71b0022002c068822d08c1002e38d80cd0016012c035800b04de000c03e801d01a2033406581031d7602ec05e89ff1da60524072400b8016033409b80d101f602d2005c00b026e034406680cb0c3a005407d8118802b033438d84e711a2009c00181792c1603441fc802d092200d44b480130216035a005c00300fa007409b80d1124e09ac021829a801306340c88efc800304c400880090002022a004c0150002004400482950052000c1be8b31047a002c5a480372b9e01ba005c0e3071a002a014c001002200541be832f00a62ce45a481450322063407e88250b5a16fc3f5812b073e07540924015800200440048075002a005c02a8b30802b0a540718b49006e19b2004c00100120044548801501ee2d3a00ac015169200dc2974015805200540434037865e07a403d80528053038c00bcb390f1e27c2004c00100120044005c071169d00261be80010d5a) (q (ReplayFast.packedGroup 2 0x14001800700fa0024141827f04e209e4006800117822e8c09486a5026a3eb47cd8e6704223e82000c003001a01d400380090602000406081230161000618080011a76049c0054001800207e2006c075047a002e00180868013000c00580090121002e002802316aa000c5ac807d0126001414180b31dd6) (ReplayFast.packedGroup 1 0x8800500020024001807d150634fcaa08bc4800b000400280230155000e01180048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34489 : (runProg 6 (evenMask 217) (s34489,get4 s34489 0) p34489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7273 u99 99),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R Z4959 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z5543 u93 93),Z1760,Z1760⟩,⟨(R Z2501 u108 108),Z6522,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,Z7513,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5046 u78 78) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1927 54),Z5670,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2700,Z6759,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z389 1),(R Z4311 u127 127),(R Z7812 u108 108),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5332 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z5800,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),(R Z6867 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,Z4582,Z615,Z615⟩,⟨Z1563,(R (R Z5440 u56 56) u120 120),Z1563,Z1563⟩,⟨Z2308,Z6110,Z2308,Z2308⟩,⟨Z3441,Z7051,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3715,(R Z7300 u99 99),(R u65 Z23 65)⟩,⟨Z873,(R Z4979 u78 78),Z873,Z873⟩,⟨Z1791,(R (R Z5571 u93 93) u127 127),Z1791,Z1791⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6638 u99 99) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z292,(R (R Z4068 u78 78) u93 93),(R Z7608 u108 108),Z292⟩,⟨(R u54 Z1089 54),Z5220,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1974 u118 118),(R (R Z5705 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6785,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z446,Z4364,(R Z7838 u108 108),Z446⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5360 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5835 u56 56) u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6888,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4639 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5466,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z6214,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,(R Z7103 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7388 u108 108),(R u1 Z41 1)⟩,⟨Z909,(R Z5002 u78 78),Z909,Z909⟩,⟨Z1833,Z5601,Z1833,Z1833⟩,⟨(R Z2611 u118 118),Z6713,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4114 u78 78),(R Z7705 u99 99),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z5741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z6811 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4416 u93 93),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u92 Z1372 92),(R (R Z5394 u56 56) u120 120),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2210,(R Z5868 u127 127),Z2210,Z2210⟩,⟨Z3325,Z6920,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4699 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R (R Z5496 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2415,Z6354,Z2415,Z2415⟩,⟨Z3564,(R Z7156 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7465,Z88⟩,⟨(R u84 Z997 84),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5631 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2657,(R Z6741 u99 99),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),Z4256,(R Z7780 u99 99),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2069,Z5768,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4482,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1461,(R Z5421 u93 93),Z1461,Z1461⟩,⟨Z2248,Z6018,Z2248,Z2248⟩,⟨Z3382,Z7007,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4938 u78 78) u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1740,(R Z5519 u93 93),Z1740,Z1740⟩,⟨(R Z2453 u127 127),Z6426,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3610,Z7199,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7277 u99 99),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z4965 u78 78) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1764,(R Z5549 u93 93),Z1764,Z1764⟩,⟨(R Z2505 u108 108),(R Z6574 u99 99),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,Z7537,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),Z1044,Z1044⟩,⟨Z1937,Z5680,Z1937,Z1937⟩,⟨(R u84 Z2707 84),Z6763,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,(R Z7820 u99 99),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5339 u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5806 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6874 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4592,Z625,Z625⟩,⟨Z1574,Z5447,Z1574,Z1574⟩,⟨(R (R Z2319 u46 46) u61 61),Z6126,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,Z7059,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7320,(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z4983 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1821,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1821,Z1821⟩,⟨(R u54 Z2566 54),(R Z6658 u108 108),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4078 u78 78),(R Z7619 u108 108),(R u7 Z303 7)⟩,⟨Z1105,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u54 (R Z2795 u53 53) 54) u56 56),(R Z6789 u108 108),(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R u54 (R Z2795 u53 53) 54) u56 56)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4379 u93 93),(R Z7849 u108 108),(R u12 Z456 12)⟩,⟨(R u92 Z1326 92),(R Z5372 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2183 u108 108),Z5841,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6893,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨(R u92 Z1639 92),Z5475,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u126 Z2391 126),Z6282,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,Z7119,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z61,Z3789,Z7414,Z61⟩,⟨(R Z938 u20 20),(R Z5010 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,Z5606,Z1837,Z1837⟩,⟨Z2619,Z6722,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z329 71),Z4196,(R Z7715 u99 99),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5278,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R (R Z5750 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2952 121),Z6816,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z519,(R (R Z4420 u93 93) u127 127),Z519,Z519⟩,⟨(R u92 Z1377 92),(R (R Z5400 u56 56) u120 120),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2234,Z5962,Z2234,Z2234⟩,⟨Z3334,Z6934,Z3334,Z3334⟩⟩,⟨⟨(R u71 Z745 71),(R Z4708 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5506 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2428,(R Z6374 u99 99),Z2428,Z2428⟩,⟨Z3570,(R Z7167 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R (R Z7470 u99 99) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5030 u78 78),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1882,(R Z5637 u127 127),Z1882,Z1882⟩,⟨(R Z2663 u99 99),Z6745,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z361 71),Z4274,Z7788,(R u71 Z361 71)⟩,⟨Z1182,Z5316,Z1182,Z1182⟩,⟨Z2078,(R (R Z5776 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u57 Z3021 57),Z6851,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4506,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5425 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),Z6042,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3388,(R Z7027 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z777 12),(R Z4942 u78 78),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1746,(R Z5526 u93 93),Z1746,Z1746⟩,⟨Z2463,Z6442,Z2463,Z2463⟩,⟨Z3615,(R Z7220 u99 99),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R Z7288 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R Z4969 u78 78) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R Z5557 u93 93),Z1771,Z1771⟩,⟨(R u121 Z2535 121),Z6590,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3923,(R Z7561 u108 108),Z247⟩,⟨(R u117 Z1056 117),(R (R Z5205 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,(R Z5686 u127 127),Z1951,Z1951⟩,⟨(R u117 Z2757 117),Z6770,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4346,(R Z7824 u99 99),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5343,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u92 Z3104 92),(R Z6879 u108 108),(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4600,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5453 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2334,Z6150,Z2334,Z2334⟩,⟨Z3456,Z7077,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R Z7339 u108 108),(R u65 Z32 65)⟩,⟨Z895,(R Z4989 u78 78),Z895,Z895⟩,⟨Z1825,(R (R Z5586 u93 93) u127 127),Z1825,Z1825⟩,⟨Z2576,Z6678,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z316 7),(R Z4086 u78 78),Z7630,(R u7 Z316 7)⟩,⟨Z1116,(R (R Z5244 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u7 Z1990 7),(R (R Z5722 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6797,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4396 u93 93),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1358,(R (R Z5379 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2188 u108 108),(R (R Z5850 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3302 126),(R Z6897 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4676,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z5480 u127 127),Z1646,Z1646⟩,⟨Z2403,Z6318,Z2403,Z2403⟩,⟨Z3525,(R Z7141 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R Z7440 u108 108),(R u65 Z65 65)⟩,⟨Z943,(R Z5015 u78 78),Z943,Z943⟩,⟨Z1844,Z5615,Z1844,Z1844⟩,⟨Z2629,Z6731,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z333 71),Z4224,(R Z7728 u108 108),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R (R Z5289 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),Z5755,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2957 121),Z6823,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4458 u56 56) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5406,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5982,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4724 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1715,(R Z5510 u93 93),Z1715,Z1715⟩,⟨Z2434,Z6390,Z2434,Z2434⟩,⟨Z3577,Z7179,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R Z7479 u108 108),Z141⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5035 u78 78) u127 127),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1899,(R Z5646 u127 127),Z1899,Z1899⟩,⟨Z2668,Z6750,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z365 71),Z4290,Z7794,(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),Z5321,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2082 u120 120),(R (R Z5786 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3031 57),(R Z6856 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4542 u56 56) u120 120),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u126 Z1544 126),(R (R Z5430 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2256,Z6058,Z2256,Z2256⟩,⟨Z3425,Z7038,Z3425,Z3425⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4949 u56 56) u78 78) u120 120),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1752,(R Z5532 u93 93),Z1752,Z1752⟩,⟨(R (R Z2478 u46 46) u64 64),Z6482,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3620,(R Z7241 u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z7293,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z4973 u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z5564 u93 93),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6622,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z269,(R Z4058 u78 78),(R Z7601 u108 108),Z269⟩,⟨Z1079,Z5212,Z1079,Z1079⟩,⟨Z1961,Z5693,Z1961,Z1961⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6776,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4358 u56 56) u120 120),(R (R Z7829 u99 99) u108 108),(R u65 Z431 65)⟩,⟨Z1296,(R (R Z5349 u56 56) u120 120),Z1296,Z1296⟩,⟨(R (R Z2157 u46 46) u58 58),Z5821,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3200 126),Z6884,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z654,Z4616,Z654,Z654⟩,⟨Z1606,(R (R Z5461 u56 56) u120 120),Z1606,Z1606⟩,⟨(R Z2345 u125 125),Z6182,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3491,Z7090,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7374,(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z4996 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1829,(R Z5597 u127 127),Z1829,Z1829⟩,⟨Z2596,(R Z6698 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z320 71),(R Z4098 u78 78),(R (R Z7669 u99 99) u108 108),(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),(R (R Z5265 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6802 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1365 u28 28),(R (R Z5387 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,(R (R Z5860 u56 56) u120 120),Z2198,Z2198⟩,⟨Z3318,Z6901,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4684 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,Z5488,Z1652,Z1652⟩,⟨Z2407,(R Z6334 u108 108),Z2407,Z2407⟩,⟨Z3548,(R Z7148 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,Z7458,(R u65 Z69 65)⟩,⟨(R u84 Z950 84),(R (R Z5020 u78 78) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1863,(R Z5624 u127 127),Z1863,Z1863⟩,⟨Z2643,Z6735,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4243 u56 56) u120 120),Z7774,(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,Z5761,Z2057,Z2057⟩,⟨(R (R u121 Z2964 121) u125 125),Z6830,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z545,(R Z4466 u127 127),Z545,Z545⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2244,(R Z6002 u99 99),Z2244,Z2244⟩,⟨Z3359,Z6983,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z764 12),(R Z4732 u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1733,(R Z5514 u93 93),Z1733,Z1733⟩,⟨Z2449,Z6406,Z2449,Z2449⟩,⟨Z3593,Z7191,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3863,(R Z7485 u108 108),(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5040 u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u117 Z1905 117),(R (R Z5660 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6755,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4304 u56 56) u120 120),(R Z7800 u99 99),(R u71 Z369 71)⟩,⟨(R u84 Z1219 84),(R Z5327 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2091 57),(R (R Z5793 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6861,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z602,Z4562,Z602,Z602⟩,⟨Z1556,Z5434,Z1556,Z1556⟩,⟨(R u12 Z2260 12),(R Z6086 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3433,(R Z7046 u99 99),Z3433,Z3433⟩⟩,⟨⟨(R Z809 u76 76),(R Z4953 u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1756,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1756,Z1756⟩,⟨Z2489,(R Z6506 u99 99),Z2489,Z2489⟩,⟨Z3644,Z7262,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R (R Z7274 u99 99) u108 108),(R u1 Z4 1)⟩,⟨(R u1 Z821 1),(R Z4960 u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1761,(R Z5544 u93 93),Z1761,Z1761⟩,⟨(R Z2502 u108 108),Z6526,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,Z7520,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1928,Z5673,Z1928,Z1928⟩,⟨(R u84 Z2701 84),(R Z6760 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4312 u127 127),(R Z7813 u108 108),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5333 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),(R Z5801 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),(R Z6868 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,Z4584,Z620,Z620⟩,⟨Z1566,Z5441,Z1566,Z1566⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3443,Z7054,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7303 u108 108),(R u65 Z25 65)⟩,⟨Z882,(R Z4980 u78 78),Z882,Z882⟩,⟨Z1818,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1818,Z1818⟩,⟨Z2560,(R Z6642 u99 99),Z2560,Z2560⟩⟩,⟨⟨(R Z294 u78 78),(R Z4070 u78 78),(R Z7613 u99 99),(R Z294 u78 78)⟩,⟨(R u54 Z1092 54),(R Z5221 u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1975 u118 118),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6786 u99 99),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4366 u127 127),(R Z7843 u108 108),(R u12 Z452 12)⟩,⟨(R u92 Z1315 92),Z5366,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2167,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2167,Z2167⟩,⟨(R u126 Z3209 126),Z6889,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4644,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u92 Z1633 92),(R (R Z5470 u56 56) u120 120),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u126 Z2382 126),(R Z6218 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,Z7107,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z7393 u108 108),(R u1 Z43 1)⟩,⟨Z915,(R Z5004 u78 78),Z915,Z915⟩,⟨Z1834,Z5602,Z1834,Z1834⟩,⟨(R Z2612 u118 118),Z6714,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4116 u78 78),(R Z7708 u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5742 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6813,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4417 u93 93) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u92 Z1373 92),Z5395,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2212,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2212,Z2212⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4700 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5498 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2418,Z6358,Z2418,Z2418⟩,⟨Z3566,(R Z7159 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,Z7466,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5027 u78 78),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5632,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2660 u99 99),Z6742,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4260 u93 93),(R Z7781 u99 99),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,(R (R Z5771 u56 56) u120 120),Z2071,Z2071⟩,⟨Z3018,Z6848,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z553 12),Z4486,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1464,(R Z5422 u93 93),Z1464,Z1464⟩,⟨(R u12 Z2249 12),Z6022,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3384,(R (R Z7018 u99 99) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z771 12),(R Z4939 u78 78),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1741,(R (R Z5520 u93 93) u127 127),Z1741,Z1741⟩,⟨Z2454,Z6430,Z2454,Z2454⟩,⟨Z3611,Z7200,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R Z7279 u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z840 65),(R (R Z4966 u78 78) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,(R (R Z5550 u93 93) u127 127),Z1767,Z1767⟩,⟨(R Z2506 u108 108),Z6578,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R Z7547 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5056 u78 78) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u54 Z1940 54),Z5681,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u84 Z2708 84),Z6764,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u65 Z418 65),Z4326,(R Z7821 u99 99),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5340,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R (R Z5808 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6875,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z638,Z4594,Z638,Z638⟩,⟨Z1579,Z5448,Z1579,Z1579⟩,⟨(R (R Z2320 u46 46) u61 61),Z6134,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,(R Z7064 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7328 u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R Z4984 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,(R (R Z5580 u93 93) u127 127),Z1822,Z1822⟩,⟨(R u54 Z2567 54),Z6662,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4081 u78 78),(R Z7623 u108 108),(R u7 Z304 7)⟩,⟨Z1107,(R Z5233 u93 93),Z1107,Z1107⟩,⟨(R u7 Z1984 7),Z5715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z6790,Z2825,Z2825⟩⟩,⟨⟨Z459,(R Z4384 u93 93),(R Z7851 u108 108),Z459⟩,⟨(R u92 Z1328 92),Z5374,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2185 u108 108),(R Z5842 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6894 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4668,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z5476,Z1640,Z1640⟩,⟨(R Z2396 u78 78),Z6294,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3521,Z7123,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R Z7419 u108 108),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R (R Z5011 u78 78) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,Z5608,Z1838,Z1838⟩,⟨Z2620,Z6725,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z330 71),Z4214,(R Z7719 u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z5279,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2035,Z2035⟩,⟨(R u121 Z2953 121),Z6817,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z531,Z4434,Z531,Z531⟩,⟨Z1384,Z5401,Z1384,Z1384⟩,⟨(R (R Z2236 u99 99) u108 108),Z5970,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3337,Z6937,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4721 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1706 u99 99),(R (R (R Z5507 u56 56) u120 120) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2429,Z6378,Z2429,Z2429⟩,⟨Z3572,(R Z7168 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R Z7471 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5031 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,(R (R Z5640 u56 56) u120 120),Z1893,Z1893⟩,⟨(R Z2664 u99 99),Z6746,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z362 71),Z4276,(R Z7791 u108 108),(R u71 Z362 71)⟩,⟨Z1196,Z5317,Z1196,Z1196⟩,⟨(R Z2079 u120 120),Z5777,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3022 57),(R Z6852 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4518,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5426 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2253,Z6046,Z2253,Z2253⟩,⟨Z3390,(R Z7031 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z778,(R Z4944 u78 78),Z778,Z778⟩,⟨Z1749,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1749,Z1749⟩,⟨Z2472,Z6446,Z2472,Z2472⟩,⟨Z3616,(R Z7223 u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R Z7289 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4970 u78 78) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R (R Z5558 u93 93) u127 127),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6594,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z261,Z3939,(R Z7562 u108 108),Z261⟩,⟨(R Z1070 u93 93),Z5206,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1952,Z5687,Z1952,Z1952⟩,⟨(R u117 Z2758 117),(R Z6772 u99 99),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R Z7825 u99 99),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5344,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z5816 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u92 Z3106 92),(R Z6880 u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4602,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5454,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2336,(R Z6154 u108 108),Z2336,Z2336⟩,⟨Z3458,(R Z7078 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R Z7349 u108 108),(R u65 Z33 65)⟩,⟨Z897,(R (R Z4990 u78 78) u127 127),Z897,Z897⟩,⟨Z1826,Z5588,Z1826,Z1826⟩,⟨(R u54 Z2579 54),Z6682,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4089 u78 78),Z7631,(R u7 Z317 7)⟩,⟨Z1119,(R Z5246 u127 127),Z1119,Z1119⟩,⟨(R u7 Z1992 7),Z5723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u53 53),(R Z6799 u99 99),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4409 u56 56) u93 93) u120 120),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1362 u28 28),(R Z5381 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2189,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2189,Z2189⟩,⟨(R u126 Z3306 126),Z6898,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4681 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1649 92),(R (R Z5485 u56 56) u120 120),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2404,(R Z6322 u99 99),Z2404,Z2404⟩,⟨Z3545,Z7142,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R Z7454 u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),(R Z5016 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1856,(R Z5616 u127 127),Z1856,Z1856⟩,⟨Z2632,Z6732,Z2632,Z2632⟩⟩,⟨⟨Z334,Z4228,(R Z7729 u108 108),Z334⟩,⟨(R u7 Z1149 7),Z5292,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u56 56),(R (R Z5758 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2961 121),(R Z6825 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4459 u56 56) u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5407 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5986,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3352,Z6957,Z3352,Z3352⟩⟩,⟨⟨Z754,(R (R (R Z4726 u56 56) u120 120) u127 127),Z754,Z754⟩,⟨Z1723,(R Z5511 u93 93),Z1723,Z1723⟩,⟨Z2438,Z6394,Z2438,Z2438⟩,⟨Z3579,(R Z7181 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3860,Z7481,(R u12 Z156 12)⟩,⟨(R u84 Z1006 84),(R Z5036 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u117 Z1900 117),(R (R Z5650 u56 56) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2669,Z6751,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z366 71),Z4294,Z7796,(R u71 Z366 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5324 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2083,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6857,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4543 u56 56) u120 120),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5431,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u12 Z2257 12),Z6066,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3427,Z7039,Z3427,Z3427⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4950 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1753,(R Z5533 u93 93),Z1753,Z1753⟩,⟨(R (R Z2480 u46 46) u64 64),Z6486,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3633,(R Z7244 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7295,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R (R Z5565 u93 93) u127 127),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z6626,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,(R Z4060 u78 78),Z7603,Z270⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨Z1963,(R (R Z5695 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6777,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z436,(R (R Z4359 u56 56) u120 120),(R Z7830 u99 99),Z436⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5350,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5825 u56 56) u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z6885,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z657,(R Z4618 u127 127),Z657,Z657⟩,⟨Z1614,Z5462,Z1614,Z1614⟩,⟨(R Z2346 u125 125),Z6190,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3498,(R Z7091 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R (R Z7379 u99 99) u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1830,Z5598,Z1830,Z1830⟩,⟨Z2602,Z6702,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z321 71),(R Z4100 u78 78),(R Z7698 u99 99),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),Z5266,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1997 7),Z5736,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6803,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4413 u93 93),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R Z1366 u28 28),(R Z5389 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2202,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2202,Z2202⟩,⟨Z3319,Z6902,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),Z4686,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,(R (R Z5491 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2409,Z6338,Z2409,Z2409⟩,⟨Z3550,(R Z7153 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7459,(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R Z5021 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5626,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2644,Z6737,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),Z4246,(R Z7777 u99 99),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z5301,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R (R Z5765 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6831,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4468 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5417 u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2245,Z6006,Z2245,Z2245⟩,⟨Z3372,Z6990,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z765 12),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1734,(R Z5515 u93 93),Z1734,Z1734⟩,⟨(R Z2450 u127 127),Z6414,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3595,Z7193,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3864,Z7488,(R u84 Z186 84)⟩,⟨(R u84 Z1012 84),(R (R Z5041 u78 78) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u117 Z1914 117),Z5663,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6756,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4306,(R Z7801 u99 99),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),(R Z5329 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),Z5794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R Z6864 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z603,(R (R Z4577 u56 56) u120 120),Z603,Z603⟩,⟨Z1557,Z5436,Z1557,Z1557⟩,⟨(R u12 Z2261 12),Z6094,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3434,Z7047,Z3434,Z3434⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4955 u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1757,(R Z5540 u93 93),Z1757,Z1757⟩,⟨Z2490,Z6510,Z2490,Z2490⟩,⟨Z3645,Z7263,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z7275 u99 99),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z5545 u93 93),Z1762,Z1762⟩,⟨(R Z2503 u108 108),Z6530,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R Z7532 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1019 84),(R (R Z5050 u78 78) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u54 Z1930 54),(R (R Z5677 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u84 Z2702 84),Z6761,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4314 u93 93),(R Z7814 u108 108),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),(R (R Z5804 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3069 u127 127),Z6871,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z621,(R Z4586 u127 127),Z621,Z621⟩,⟨Z1571,Z5444,Z1571,Z1571⟩,⟨(R (R Z2316 u46 46) u61 61),Z6118,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z7056,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z7308,(R u65 Z26 65)⟩,⟨Z884,(R Z4981 u78 78),Z884,Z884⟩,⟨Z1819,(R Z5575 u93 93),Z1819,Z1819⟩,⟨(R u54 Z2561 54),(R Z6646 u99 99),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4072 u78 78),(R (R Z7614 u99 99) u108 108),(R Z295 u78 78)⟩,⟨(R u54 Z1095 54),(R Z5222 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1976 u118 118),Z5708,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6787,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4372 u93 93),(R Z7844 u108 108),(R u12 Z453 12)⟩,⟨(R u92 Z1317 92),(R (R Z5370 u56 56) u120 120),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2171,(R Z5837 u127 127),Z2171,Z2171⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6890,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4646 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u92 Z1637 92),Z5471,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u126 Z2386 126),Z6222,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,Z7109,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R Z7394 u108 108),(R u1 Z44 1)⟩,⟨Z932,(R Z5006 u78 78),Z932,Z932⟩,⟨Z1835,Z5603,Z1835,Z1835⟩,⟨Z2613,Z6715,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4120 u78 78) u127 127),(R Z7713 u99 99),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R (R Z5744 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),(R Z6814 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4418 u93 93) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u92 Z1375 92),(R Z5396 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2213,Z5954,Z2213,Z2213⟩,⟨Z3328,Z6926,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z740 71),Z4702,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R (R Z5500 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,Z6366,Z2423,Z2423⟩,⟨Z3568,(R Z7163 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R Z7468 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5028 u78 78) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1870 u108 108),(R (R Z5635 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2661,Z6743,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z343 7),Z4266,(R Z7783 u108 108),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5313 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2074,Z5772,Z2074,Z2074⟩,⟨(R u57 Z3019 57),(R Z6849 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4494,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5423 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2250,Z6026,Z2250,Z2250⟩,⟨Z3385,(R Z7020 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z774,(R Z4940 u78 78),Z774,Z774⟩,⟨Z1743,(R Z5524 u93 93),Z1743,Z1743⟩,⟨Z2459,(R Z6434 u108 108),Z2459,Z2459⟩,⟨Z3613,Z7201,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R Z7283 u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z4967 u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R Z5553 u93 93),Z1768,Z1768⟩,⟨Z2507,Z6582,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3886,(R (R Z7548 u99 99) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),Z5197,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u54 Z1943 54),Z5682,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u84 Z2712 84),Z6767,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z421 65),Z4334,(R Z7822 u99 99),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5341,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R Z5810 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6876,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4596,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1600 u93 93),(R (R Z5451 u56 56) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2325,Z6138,Z2325,Z2325⟩,⟨Z3452,Z7070,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7332,(R u65 Z30 65)⟩,⟨(R u84 Z892 84),(R Z4985 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1823,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1823,Z1823⟩,⟨(R u54 Z2572 54),Z6666,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4082 u78 78),(R Z7627 u108 108),(R u7 Z314 7)⟩,⟨Z1108,(R (R Z5234 u93 93) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5716 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2842,Z6791,Z2842,Z2842⟩⟩,⟨⟨Z476,(R Z4388 u93 93),Z7852,Z476⟩,⟨Z1339,Z5375,Z1339,Z1339⟩,⟨(R Z2186 u108 108),(R (R Z5844 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6895,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4670 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1643 92),(R (R Z5478 u56 56) u120 120),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2401,Z6298,Z2401,Z2401⟩,⟨Z3522,(R Z7124 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,Z7420,(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R Z5013 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1839,Z5609,Z1839,Z1839⟩,⟨Z2623,(R Z6727 u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z331 71),Z4216,(R Z7723 u108 108),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5282 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z5752 u127 127),Z2041,Z2041⟩,⟨(R u121 Z2955 121),Z6820,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z535,Z4452,Z535,Z535⟩,⟨Z1386,(R Z5402 u127 127),Z1386,Z1386⟩,⟨(R (R Z2237 u99 99) u108 108),Z5974,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3339,(R Z6942 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4722 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z5508 u127 127),Z1712,Z1712⟩,⟨Z2431,Z6382,Z2431,Z2431⟩,⟨Z3574,(R Z7169 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R Z7472 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1003 84),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1894 u53 53),(R Z5642 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2665 u99 99),Z6748,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z363 71),Z4278,(R Z7792 u108 108),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z5318,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2080 u120 120),(R Z5778 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3029 57),Z6853,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4530,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 Z1539 126),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2254,Z6050,Z2254,Z2254⟩,⟨Z3422,(R Z7032 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z782,(R Z4945 u78 78),Z782,Z782⟩,⟨Z1750,(R Z5530 u93 93),Z1750,Z1750⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6466 u99 99),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3618,Z7224,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z7290,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z4971 u78 78) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,(R Z5559 u93 93),Z1779,Z1779⟩,⟨(R u121 Z2541 121),(R Z6602 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,(R (R Z3963 u56 56) u120 120),(R Z7574 u108 108),Z267⟩,⟨Z1076,(R Z5208 u93 93),Z1076,Z1076⟩,⟨Z1954,(R (R Z5690 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2761 117),Z6773,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4352,(R (R Z7827 u99 99) u108 108),(R u65 Z428 65)⟩,⟨(R Z1282 u93 93),Z5345,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2136,Z5817,Z2136,Z2136⟩,⟨(R u92 Z3115 92),Z6881,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4610 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1604 u127 127),Z5457,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2342 u125 125),Z6162,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,Z7080,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R Z7366 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z4992 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1827,Z5590,Z1827,Z1827⟩,⟨(R Z2584 u58 58),(R Z6690 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4091 u78 78),Z7641,(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),Z5248,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2863 117),Z6800,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R (R Z4410 u56 56) u93 93) u120 120),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R Z1363 u28 28),Z5382,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,(R Z5852 u127 127),Z2194,Z2194⟩,⟨(R (R Z3315 u120 120) u127 127),Z6899,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4682 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u92 Z1650 92),Z5486,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2405,Z6326,Z2405,Z2405⟩,⟨Z3546,Z7143,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,Z7456,(R u65 Z67 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1857,(R (R Z5622 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2637,Z6733,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4241 u56 56) u120 120),(R Z7769 u99 99),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),Z5759,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),Z6826,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4462,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u92 Z1427 92),(R (R Z5409 u56 56) u120 120),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2241 u99 99),Z5994,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3353,Z6971,Z3353,Z3353⟩⟩,⟨⟨Z758,(R (R (R Z4727 u56 56) u120 120) u127 127),Z758,Z758⟩,⟨Z1726,(R Z5512 u93 93),Z1726,Z1726⟩,⟨Z2440,Z6398,Z2440,Z2440⟩,⟨Z3589,(R Z7184 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3861,(R Z7483 u108 108),(R u12 Z159 12)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5037 u78 78),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1902,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1902,Z1902⟩,⟨Z2674,Z6752,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4302 u56 56) u120 120),(R Z7798 u99 99),(R u71 Z367 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5325,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),(R Z5788 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6858,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4546,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u12 Z2258 12),(R Z6074 u99 99),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3428,Z7041,Z3428,Z3428⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4951 u78 78) u127 127),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1754,(R Z5534 u93 93),Z1754,Z1754⟩,⟨Z2482,Z6498,Z2482,Z2482⟩,⟨Z3635,(R Z7258 u99 99),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7296,(R u65 Z21 65)⟩,⟨Z859,(R (R Z4977 u78 78) u93 93),Z859,Z859⟩,⟨Z1789,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1789,Z1789⟩,⟨(R u121 Z2548 121),(R Z6630 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z271,(R Z4064 u78 78),Z7604,Z271⟩,⟨(R u54 Z1083 54),Z5216,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1968,Z5696,Z1968,Z1968⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6782,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z440,(R (R Z4360 u56 56) u120 120),(R Z7831 u99 99),Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5351 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R Z5827 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3203 126),Z6886,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z663,(R Z4620 u127 127),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5464,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),Z6202,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,Z7095,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R Z7381 u99 99),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R Z5000 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,Z5599,Z1831,Z1831⟩,⟨(R Z2607 u118 118),Z6706,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7701 u108 108),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),(R Z5267 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2007 71),(R Z5737 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z6809,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,(R Z4414 u93 93),Z493,Z493⟩,⟨(R u92 Z1369 92),Z5390,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2204,(R (R Z5866 u56 56) u120 120),Z2204,Z2204⟩,⟨Z3321,(R Z6913 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R Z4691 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z6342,Z2412,Z2412⟩,⟨Z3551,(R (R Z7154 u99 99) u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R Z7461 u99 99),(R u65 Z71 65)⟩,⟨Z958,(R Z5022 u78 78),Z958,Z958⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5629 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2646,Z6739,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z339 7),Z4248,(R (R Z7778 u99 99) u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5302 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2061,Z5766,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6832 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4474,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5418 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u12 Z2246 12),Z6010,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,(R Z7002 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z768,(R Z4935 u78 78),Z768,Z768⟩,⟨Z1735,(R Z5516 u93 93),Z1735,Z1735⟩,⟨(R Z2451 u127 127),Z6418,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3596,(R Z7195 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3866,Z7503,(R Z189 u76 76)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1919,Z5665,Z1919,Z1919⟩,⟨Z2695,(R Z6757 u99 99),Z2695,Z2695⟩⟩,⟨⟨Z386,Z4308,(R Z7808 u108 108),Z386⟩,⟨(R Z1232 u120 120),(R Z5330 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2097 57),Z5796,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),(R (R Z6865 u99 99) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z605,(R (R Z4578 u56 56) u120 120),Z605,Z605⟩,⟨Z1560,Z5437,Z1560,Z1560⟩,⟨(R u12 Z2262 12),Z6098,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3437,(R Z7049 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z811,(R Z4956 u78 78),Z811,Z811⟩,⟨Z1758,(R (R Z5541 u93 93) u127 127),Z1758,Z1758⟩,⟨Z2495,Z6514,Z2495,Z2495⟩,⟨Z3647,(R Z7265 u99 99),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z7276 u99 99),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z4964 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1763,Z1763⟩,⟨Z2504,Z6570,Z2504,Z2504⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R Z7535 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1023,Z1023⟩,⟨(R u54 Z1934 54),Z5678,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2706,Z6762,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z402 1),(R Z4316 u93 93),(R (R Z7819 u99 99) u108 108),(R u1 Z402 1)⟩,⟨(R u57 Z1245 57),(R Z5338 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),Z5805,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6872,Z3071,Z3071⟩⟩,⟨⟨Z623,Z4590,Z623,Z623⟩,⟨Z1572,Z5446,Z1572,Z1572⟩,⟨(R (R Z2318 u46 46) u61 61),Z6122,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,Z7057,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R Z7316 u108 108),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),(R Z4982 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1820,(R (R Z5576 u93 93) u127 127),Z1820,Z1820⟩,⟨Z2564,(R Z6650 u99 99),Z2564,Z2564⟩⟩,⟨⟨Z296,(R Z4074 u78 78),(R Z7615 u99 99),Z296⟩,⟨Z1104,(R Z5224 u93 93),Z1104,Z1104⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6788,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4377 u93 93),(R Z7845 u108 108),(R u12 Z454 12)⟩,⟨Z1322,Z5371,Z1322,Z1322⟩,⟨Z2180,(R (R Z5840 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3231,Z6892,Z3231,Z3231⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4662 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u92 Z1638 92),(R Z5472 u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u126 Z2388 126),Z6226,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R Z7114 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R Z7407 u108 108),(R u1 Z45 1)⟩,⟨Z935,(R (R (R Z5009 u56 56) u78 78) u120 120),Z935,Z935⟩,⟨Z1836,(R (R Z5605 u56 56) u120 120),Z1836,Z1836⟩,⟨Z2614,Z6716,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z328 71),Z4192,(R (R Z7714 u99 99) u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z5276 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5746 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z6815,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z512,(R (R Z4419 u93 93) u127 127),Z512,Z512⟩,⟨(R u92 Z1376 92),Z5397,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2228,Z5958,Z2228,Z2228⟩,⟨Z3333,(R Z6928 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z742 71),Z4704,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5502 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2427,Z6370,Z2427,Z2427⟩,⟨Z3569,Z7165,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R Z7469 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5029 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R Z2662 u99 99),(R Z6744 u108 108),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z344 7),Z4270,(R Z7787 u108 108),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),Z5314,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2077 u120 120),(R Z5773 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),Z6850,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4502 u56 56) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5424 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2251 12),Z6030,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3386,(R Z7023 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z775 12),(R Z4941 u78 78),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1744,(R Z5525 u93 93),Z1744,Z1744⟩,⟨Z2461,Z6438,Z2461,Z2461⟩,⟨Z3614,(R Z7211 u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R Z7287 u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4968 u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1770,Z1770⟩,⟨(R u57 Z2509 57),(R Z6586 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3899 u78 78),(R Z7557 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),Z5202,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1946 u46 46),(R (R Z5684 u56 56) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2713 u120 120),Z6768,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4340,(R (R Z7823 u99 99) u108 108),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5342,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R (R Z5814 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6878 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),Z4598,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5452,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2332,(R Z6142 u99 99),Z2332,Z2332⟩,⟨Z3454,Z7073,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,Z7334,(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1824,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1824,Z1824⟩,⟨(R u54 Z2573 54),(R Z6674 u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4084 u78 78),(R Z7628 u108 108),(R u7 Z315 7)⟩,⟨Z1110,Z5236,Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z5718,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,Z6792,Z2843,Z2843⟩⟩,⟨⟨Z486,(R Z4392 u93 93),Z486,Z486⟩,⟨Z1341,Z5376,Z1341,Z1341⟩,⟨Z2187,Z5845,Z2187,Z2187⟩,⟨(R (R Z3235 u61 61) u64 64),Z6896,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4674,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u92 Z1644 92),Z5479,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2402,Z6306,Z2402,Z2402⟩,⟨Z3524,(R Z7138 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,Z7421,(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R Z5014 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1843,(R (R Z5614 u56 56) u120 120),Z1843,Z1843⟩,⟨Z2626,Z6728,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z332 71),Z4220,(R Z7727 u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z5283,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z5754,Z2048,Z2048⟩,⟨(R u121 Z2956 121),(R Z6822 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z538,(R (R Z4457 u56 56) u120 120),Z538,Z538⟩,⟨Z1393,(R (R Z5405 u56 56) u120 120),Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z5978,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3341,Z6943,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4723 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1714,(R Z5509 u93 93),Z1714,Z1714⟩,⟨Z2432,(R Z6386 u108 108),Z2432,Z2432⟩,⟨Z3575,Z7176,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R Z7475 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5034 u78 78),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1897 u53 53),(R (R Z5644 u56 56) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2666,Z6749,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z4284,(R Z7793 u108 108),(R u71 Z364 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5319,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2081 u120 120),(R (R Z5780 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3030 57),Z6854,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4534,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u126 Z1541 126),(R Z5429 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u12 Z2255 12),Z6054,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3424,Z7037,Z3424,Z3424⟩⟩,⟨⟨Z794,(R Z4946 u78 78),Z794,Z794⟩,⟨Z1751,(R (R Z5531 u93 93) u127 127),Z1751,Z1751⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6478 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3619,Z7225,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z7292,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z4972 u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1782,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1782,Z1782⟩,⟨(R u121 Z2542 121),(R Z6614 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,(R Z4056 u78 78),(R Z7598 u99 99),Z268⟩,⟨Z1077,Z5209,Z1077,Z1077⟩,⟨Z1957,Z5691,Z1957,Z1957⟩,⟨(R u117 Z2764 117),(R Z6775 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4357 u56 56) u120 120),(R (R Z7828 u99 99) u108 108),(R u65 Z430 65)⟩,⟨Z1288,Z5346,Z1288,Z1288⟩,⟨Z2151,(R (R Z5820 u56 56) u120 120),Z2151,Z2151⟩,⟨(R Z3118 u108 108),Z6883,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z653,Z4614,Z653,Z653⟩,⟨(R (R Z1605 u93 93) u127 127),Z5458,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2344 u125 125),Z6166,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,Z7083,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7367,Z35⟩,⟨(R u84 Z902 84),(R Z4995 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1828,(R (R Z5595 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2589,(R Z6694 u108 108),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z319 71),(R Z4093 u78 78),(R Z7656 u108 108),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R (R Z5255 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),(R Z5731 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2864 117),Z6801,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1364 u28 28),Z5384,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,(R (R Z5854 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4683 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1651 92),(R Z5487 u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2406,Z6330,Z2406,Z2406⟩,⟨Z3547,(R Z7145 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R Z7457 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),(R Z5019 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1860,Z5623,Z1860,Z1860⟩,⟨Z2640,Z6734,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4242 u56 56) u120 120),(R Z7772 u108 108),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5296,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2056 u56 56),(R Z5760 u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2963 121),Z6827,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4464,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5415 u56 56) u120 120),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2243,Z5998,Z2243,Z2243⟩,⟨Z3357,Z6980,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z759 12),(R Z4730 u127 127),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1729,(R Z5513 u93 93),Z1729,Z1729⟩,⟨(R Z2448 u127 127),Z6402,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3591,Z7185,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3862,(R Z7484 u108 108),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u117 Z1903 117),(R Z5652 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,Z6753,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4303 u56 56) u120 120),(R (R Z7799 u99 99) u108 108),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R Z5326 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),Z5790,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6859 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4554,Z599,Z599⟩,⟨Z1554,Z5433,Z1554,Z1554⟩,⟨Z2259,Z6078,Z2259,Z2259⟩,⟨Z3430,Z7044,Z3430,Z3430⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4952 u78 78) u93 93),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1755,(R Z5535 u93 93),Z1755,Z1755⟩,⟨Z2488,Z6502,Z2488,Z2488⟩,⟨Z3642,(R Z7261 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z7298,(R u65 Z22 65)⟩,⟨Z864,(R (R (R Z4978 u78 78) u93 93) u127 127),Z864,Z864⟩,⟨Z1790,(R Z5570 u93 93),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6634 u99 99),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z289,(R (R Z4065 u78 78) u93 93),(R Z7605 u99 99),Z289⟩,⟨Z1088,(R (R Z5219 u56 56) u120 120),Z1088,Z1088⟩,⟨(R Z1971 u118 118),(R (R Z5699 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6784,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z441 12),Z4362,(R Z7837 u108 108),(R u12 Z441 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5354,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5829 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6887,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4638 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5465,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),(R Z6206 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z7098,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R Z7384 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R (R Z5001 u78 78) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1832,Z5600,Z1832,Z1832⟩,⟨(R Z2608 u118 118),Z6710,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4111 u56 56) u78 78) u120 120),Z7703,(R u71 Z324 71)⟩,⟨Z1129,Z5268,Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R (R Z5740 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4415 u93 93),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u92 Z1370 92),Z5391,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2207,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2207,Z2207⟩,⟨Z3322,Z6917,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4698 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5493 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2413,Z6350,Z2413,Z2413⟩,⟨Z3563,(R Z7155 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R Z7464 u108 108),Z87⟩,⟨Z969,(R Z5023 u78 78),Z969,Z969⟩,⟨(R Z1867 u99 99),Z5630,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2652,Z6740,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),Z4254,(R Z7779 u99 99),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2067,(R Z5767 u127 127),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6833,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z550 12),Z4478,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z5419 u93 93),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2247,(R Z6014 u108 108),Z2247,Z2247⟩,⟨Z3375,(R Z7005 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z769 12),(R Z4937 u78 78),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1739,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1739,Z1739⟩,⟨(R Z2452 u127 127),(R Z6422 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3609,(R Z7198 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z194,Z3868,Z7510,Z194⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5045 u78 78),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1924,(R (R Z5669 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u84 Z2696 84),Z6758,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z387,(R Z4310 u127 127),Z7810,Z387⟩,⟨Z1235,(R Z5331 u93 93),Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R (R Z5799 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),(R Z6866 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,(R (R Z4579 u56 56) u120 120),Z609,Z609⟩,⟨Z1562,Z5438,Z1562,Z1562⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨Z3439,Z7050,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z814 1),(R Z4958 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,(R Z5542 u93 93),Z1759,Z1759⟩,⟨Z2500,(R Z6518 u108 108),Z2500,Z2500⟩,⟨Z3649,(R Z7268 u108 108),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34489 ok34489)
