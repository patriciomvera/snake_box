import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 7674611227969055965204) (lf 57349)) (node (lf 125905692565667) (lf 14630469690) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 105560230330426) (lf 55531042086981) (lf 55531042086981)) (node (lf 925803) (lf 1103509462121775126) (lf 925803) (lf 925803))) (node (node (lf 42334217805837) (lf 15033524320) (lf 828755801064947750) (lf 42334217805837)) (node (lf 783720904639398026) (lf 139653278580836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301325) (lf 1035944469373550664) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 1103509463195516966) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 125353654517818) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 819749697698054188) (lf 3691421747) (lf 3691421747)) (node (lf 14295802005) (lf 1008926170815397978) (lf 14295802005) (lf 14295802005)) (node (lf 17249018081) (lf 1130534362313244752) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 136347495825415) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814563866) (lf 98963563282484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140752589652176) (lf 134699301978120) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227943) (lf 6125012663782550487052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3506539) (lf 8781587009179482718228) (lf 1204363)) (node (lf 10846928735012479320070) (lf 136352327729216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276964839556) (lf 1144037459110920250) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856897103) (lf 1130534358689366042) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 139275) (lf 1008892084880637963) (lf 1044936280431722544) (lf 139275)) (node (lf 103915728511117) (lf 7084360458003596869660) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 1117019159478976584) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 138001058758704) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 126453166161992) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387137825643986964) (lf 8265060173910305767468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16644751572) (lf 1035951067114553440) (lf 16644751572) (lf 16644751572)) (node (lf 3383707) (lf 6272586614173472079880) (lf 3383707) (lf 3383707))) (node (node (lf 8117414155484147122316) (lf 126454307012636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823350956063) (lf 1035926877858742324) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778560549) (lf 1103478675124649996) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 7453223273088327909388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 1044919782924877850) (lf 4630683653)) (node (lf 12416589991) (lf 13691125836) (lf 12416589991) (lf 12416589991)) (node (lf 50032947060803) (lf 7822338327135587500096) (lf 50032947060803) (lf 50032947060803)) (node (lf 1144045712428351662) (lf 138004682096672) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433745) (lf 1116987273641295883) (lf 1071984267011932264) (lf 1433745)) (node (lf 7449468967) (lf 8043645193033766928412) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 1144026463994773580) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130793) (lf 138001864130628) (lf 16712130793) (lf 16712130793))) (node (node (lf 10256632915856606773254) (lf 1144030862041055243) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 1026915280154820652) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020317460381850) (lf 1144040757645885542) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293455) (lf 909828288926007304) (lf 3293455) (lf 3293455))) (node (node (lf 104464276209814) (lf 100067638165556) (lf 104464276209814) (lf 104464276209814)) (node (lf 9371810785588483047582) (lf 8265006136212335362102) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040927463) (lf 1130493676355878932) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 8781505939988143390732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 12080021511) (lf 936845484885409824) (lf 1122313)) (node (lf 828759099600830600) (lf 123159932829786) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 9150593972437638709312) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 1103509463061299236) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 864791193341919286) (lf 1044949469739335760) (lf 5435957257)) (node (lf 62126769446957) (lf 1026906484464451612) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 8412697199984778100822) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 1103512763341062206) (lf 1810621) (lf 1810621))) (node (node (lf 50031738740763) (lf 125351842578443) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 7527091336166825705524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 1103472077786349576) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375389) (lf 5682263784414951669772) (lf 3375389) (lf 3375389))) (node (node (lf 12013838499) (lf 105565330604086) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 9371927874227233570870) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1130488178931875862) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178833) (lf 7453178241490100633620) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548869) (lf 3244383) (lf 855785094202769428) (lf 548869)) (node (lf 15369347237) (lf 917562) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289283) (lf 7516782650) (lf 117111747289283) (lf 117111747289283)) (node (lf 925797) (lf 1130493676758532122) (lf 925797) (lf 925797))) (node (node (lf 81000834017453136398098442) (lf 917515) (lf 909828290939273254) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 917610) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 117654858416200) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007269) (lf 1103478677137915946) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 7516667915) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1026915279751823404) (lf 3959873587) (lf 3959873587)) (node (lf 1540295950055694418) (lf 9371972930014716657754) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3162371) (lf 1103512766159634536) (lf 3162371) (lf 3162371))) (node (node (lf 1279038238836817932) (lf 94568469331996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559197) (lf 9150539922645040398388) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 1130534357481406472) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 7231817308207136849932) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3285391) (lf 855766396733489174) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 14630469704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909071) (lf 1144039658134208570) (lf 15503909071) (lf 15503909071)) (node (lf 69826438324271) (lf 137999849668640) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647185) (lf 85769423388683) (lf 882809992917844030) (lf 647185)) (node (lf 846773498580123788) (lf 819740897981153308) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 8412670172889455689804) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 1130514568956166192) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283283) (lf 112157300195339) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 9150503889449974857772) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1144037459111051360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 101164196823048) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 139648446742556) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608856825886) (lf 1116991671688364084) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108474179749) (lf 1130507969470382092) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 7010528436916257636364) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 828755800259641370) (lf 11074084997)) (node (lf 15637880999) (lf 123159530176596) (lf 15637880999) (lf 15637880999)) (node (lf 58829979607107) (lf 9150503900445091135552) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584210993) (lf 1130496975964553252) (lf 7584210993) (lf 7584210993))) (node (node (lf 1695883) (lf 918833285130780683) (lf 8560199081786545356862) (lf 1695883)) (node (lf 12819243183) (lf 1008892084880998428) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 8486529211176512684116) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712016057) (lf 16443179102) (lf 16712016057) (lf 16712016057))) (node (node (lf 100615985488019) (lf 119853881704455) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 1035922479409578028) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 136347495825514) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 1071957875511640072) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293661) (lf 112162266251316) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 981884780365283382) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 1103478675661520916) (lf 15504007335) (lf 15504007335)) (node (lf 3547567) (lf 8560199054298754662412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989885118226438) (lf 1138746) (lf 114361557975072) (lf 1188989885118226438)) (node (lf 1044936280432230536) (lf 136354072559706) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5167996997) (lf 9150611986836148224064) (lf 5167996997) (lf 5167996997)) (node (lf 2056437) (lf 1130496976098770982) (lf 2056437) (lf 2056437))) (node (node (lf 9731940489) (lf 1026920779927552054) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1116978477548781596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 9371954913417183887446) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 138001863393348) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897477251082) (lf 1144039658134208523) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526455) (lf 8412535051706494795828) (lf 12953526455) (lf 12953526455)) (node (lf 105784551419033653416149022) (lf 1130496974085505032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522845) (lf 6272559594774731063308) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 117659958689846) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 9150611981338590085174) (lf 14161584323) (lf 14161584323)) (node (lf 13282160193960349040712) (lf 1130493676490096662) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293521) (lf 855765297221861396) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 1044936278552674324) (lf 286739)) (node (lf 99517413499013) (lf 116561118134336) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 116555749425210) (lf 117111747289221) (lf 117111747289221)) (node (lf 827437) (lf 134702523695130) (lf 827437) (lf 827437))) (node (node (lf 112710479093893) (lf 810733698323546123) (lf 1071957877524906022) (lf 112710479093893)) (node (lf 24741897609229) (lf 17046683760) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1144034160575987784) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 1130507971483648042) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 139647305891898) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 8412580083304722071596) (lf 12148170915) (lf 12148170915)) (node (lf 1761431) (lf 119854284488794) (lf 1761431) (lf 1761431)) (node (lf 3252619) (lf 6272523563778688778248) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 105563585773596) (lf 103914386186381) (lf 103914386186381)) (node (lf 864795044384964764) (lf 1008905280094470196) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15369789635) (lf 1130488178260787212) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 8781343810401557757964) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3359091) (lf 1044936278686892054) (lf 872488965)) (node (lf 15503581351) (lf 917576) (lf 15503581351) (lf 15503581351)) (node (lf 15436792014) (lf 139646433312826) (lf 15436792014) (lf 15436792014)) (node (lf 110621361578709332567638062) (lf 16443179040) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 385031) (lf 94561892663307) (lf 909834889216999492) (lf 385031)) (node (lf 3288719403) (lf 9371765730346996776988) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 9371927886321861476428) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 138000521216048) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283269) (lf 1117004865827602443) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 963864885774172204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558295504352788506) (lf 9371981942711529554020) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195149) (lf 828752500516749320) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 11543314476) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117039) (lf 981884780365168694) (lf 140200686117039) (lf 140200686117039)) (node (lf 1099004218327990436) (lf 137998105296908) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440955) (lf 828759097855049740) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 936849887898239002) (lf 13221601413)) (node (lf 15637815461) (lf 14227996756) (lf 15637815461) (lf 15637815461)) (node (lf 99740291233317385788735498) (lf 9150539929242110165056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161873) (lf 138001058660388) (lf 7584161873) (lf 7584161873))) (node (node (lf 927837191354318986) (lf 981883680853491723) (lf 1044939574134685758) (lf 927837191354318986)) (node (lf 16040452267) (lf 8265096193911231774748) (lf 16040452267) (lf 16040452267)) (node (lf 123159329734800) (lf 1035944470044786772) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105595) (lf 134706147819630) (lf 2105595) (lf 2105595))) (node (node (lf 117658348609682) (lf 119856096477274) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015642841255) (lf 94565517049900) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804045) (lf 1103458883646619656) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 8560145008904202862600) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919820304) (lf 123157382692916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 8486421108292781178934) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394278) (lf 1130507970007253012) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 828744804740546580) (lf 3342661) (lf 3342661)))) (node (node (node (lf 221195) (lf 1138760) (lf 1071971067906097184) (lf 221195)) (node (lf 58827026571307) (lf 15033253984) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388872717) (lf 105560633327680) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 138001058676774) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 1144014370239397942) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 810742498443296812) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681647124) (lf 1035945569153761366) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153061709118619886) (lf 138002266046538) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 711654513434574986) (lf 126453166243942) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 136902151184565) (lf 9371765743541136310324) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 138001058430984) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7231790286609372577804) (lf 3277089) (lf 3277089))) (node (node (lf 55528894341157) (lf 12214681654) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 100063075188790) (lf 1859779) (lf 1859779)) (node (lf 16712016103) (lf 1103478675795738646) (lf 16712016103) (lf 16712016103)) (node (lf 3424597) (lf 81370168950804) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 7674728321559367811092) (lf 1138821)) (node (lf 8412526040113556504708) (lf 125357211287616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954875284410613892) (lf 119854284357690) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574827) (lf 1130514567479771162) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7526974222789667537028) (lf 918820090991050763) (lf 8560145027595900534826) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 774704904928591900) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 125351842578504) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 1103509463463952426) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004465157) (lf 105560632983563) (lf 29139004465157) (lf 29139004465157)) (node (lf 819754100241744018) (lf 1035922479140896812) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16711950549) (lf 1026943867457142880) (lf 16711950549) (lf 16711950549)) (node (lf 3318163) (lf 6493920521460625080328) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 117658213859356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356244511) (lf 1026919678603984948) (lf 35738356244511) (lf 35738356244511)) (node (lf 1035953273856082082) (lf 1103473177566429196) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260721) (lf 882782497342226444) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 855768595756744730) (lf 1409392645)) (node (lf 11879637157) (lf 123158993305676) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 918839882200711232) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017630414) (lf 138002668584992) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 647215) (lf 981879282806915079) (lf 936859785516154954) (lf 647215)) (node (lf 3154468903) (lf 85769020981276) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 1035940071998275660) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161192) (lf 1130534360165761072) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954862087049461892) (lf 116555749425159) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 30239992635415) (lf 9150566939844758159404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020867820241098) (lf 1117018059967430756) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162383) (lf 7674611221371986198536) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 126455380754476) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 100063074795574) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65428391780391) (lf 1130485979774369812) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244351) (lf 936849886958714892) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7231862348606289805445) (lf 10469212167) (lf 8560172040397571784730) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 123159664394326) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 8412697187890150195264) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 1103496268921569316) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 1116991671687872523) (lf 936856480941473860) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 963856089681149980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1117009263874359380) (lf 6107619411) (lf 6107619411)) (node (lf 2105565) (lf 1130517868430622782) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 123152819290123) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1144008871808729132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034767) (lf 1130485978969063432) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 8560199052099731406856) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 12080513076) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231151800) (lf 963870382929657910) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273498697) (lf 137998642167828) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244363) (lf 6272586620770541846548) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 14630469639) (lf 828759099465662500) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 126459138850916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 1144019866925006912) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 1103496269055787046) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 112159514787898) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 7527091331768779194412) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916693) (lf 1117010363386036310) (lf 14295916693) (lf 14295916693)) (node (lf 1148555360443678910) (lf 1130534361910591562) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 981871590588432522) (lf 136347495776267) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576115755) (lf 864790089333997620) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457250336) (lf 1103492968507588616) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 8559955859918876213260) (lf 3227941) (lf 3227941))) (node (node (lf 11611185315) (lf 12885426234) (lf 11611185315) (lf 11611185315)) (node (lf 46734143692867) (lf 9372062982216054931510) (lf 46734143692867) (lf 46734143692867)) (node (lf 7449960491) (lf 1130507970141470742) (lf 7449960491) (lf 7449960491)) (node (lf 3424599) (lf 8560027921910960783380) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 828759098391920660) (lf 90117)) (node (lf 125906229436579) (lf 15033172026) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 105560632983610) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876645) (lf 1130531059885998102) (lf 876645) (lf 876645))) (node (node (lf 80999653353768227677749252) (lf 15301640203) (lf 828759099599880230) (lf 80999653353768227677749252)) (node (lf 95669055742090) (lf 15435907174) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793800333) (lf 116555346772040) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 1130531060959739942) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 7114014731) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 9371765739143089799212) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 9371954915616207143002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018049) (lf 134705744511070) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 136347495825419) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 1116991671688036404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 137997836861448) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 6272586616372495335436) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3539307) (lf 693636808134836246) (lf 1335435)) (node (lf 10847144907794593103878) (lf 139650862661696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430101699) (lf 125351439925306) (lf 14430101699) (lf 14430101699)) (node (lf 69826572574799) (lf 134701180551200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 139271) (lf 1026906486276390940) (lf 8781505959779352690736) (lf 139271)) (node (lf 103915460010125) (lf 8043591149838238384156) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695947) (lf 7517061192) (lf 1695947) (lf 1695947)) (node (lf 17114800375) (lf 1130507971886301232) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981059645553156114) (lf 9329049672) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 169328347742228) (lf 8412634126500250615852) (lf 169328347742228) (lf 169328347742228)) (node (lf 16644833494) (lf 9371981940512506298464) (lf 16644833494) (lf 16644833494)) (node (lf 3178761) (lf 7231817306008113594376) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651824268) (lf 10469851164) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 69823216705591) (lf 9150620987438333214772) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474425541) (lf 1130500272888872972) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506485) (lf 828753600296828940) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 6272640667264605274138) (lf 4630814725)) (node (lf 11879637129) (lf 136353133035596) (lf 11879637129) (lf 11879637129)) (node (lf 58829979623499) (lf 8265060184905422045248) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144045712428351662) (lf 1103473179177041956) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695889) (lf 1144008871808172039) (lf 7674728344649111994430) (lf 1695889)) (node (lf 7449600047) (lf 864776897476165660) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 8265123246295321624660) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130745) (lf 138002266783818) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256777031044682629126) (lf 117654858416139) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 1026915280557473836) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 1117019159479058534) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 936849886690279432) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749213) (lf 12080070708) (lf 35736342749213) (lf 35736342749213)) (node (lf 1144019320927797406) (lf 8412580088802280210486) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16577798375) (lf 1103473178103300116) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 7453367388276404027404) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188959098322862084) (lf 12080734260) (lf 1044931877552914464) (lf 1188959098322862084)) (node (lf 1044936280432230564) (lf 125358956118106) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388921925) (lf 9371954901322555981888) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 1130531060825522212) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 918834388870463542) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 9150611967044938924060) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 981902374027870294) (lf 14698602707) (lf 14698602707)) (node (lf 1153058959936684220) (lf 1130534361105285182) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 50031738707987) (lf 125353654616164) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288719541) (lf 7822239241346715402292) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451407) (lf 1130493675550572552) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391773) (lf 666609712812425228) (lf 3391773) (lf 3391773))) (node (node (lf 15235063971) (lf 12214403126) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 9371954895824997842998) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 134700240994326) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211601) (lf 7674539170375017906196) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286727) (lf 3277151) (lf 882806691967041556) (lf 286727)) (node (lf 12148056197) (lf 16643981370) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311491) (lf 981896874993221690) (lf 125907840311491) (lf 125907840311491)) (node (lf 925773) (lf 1130494776270176282) (lf 925773) (lf 925773))) (node (node (lf 95118293082253) (lf 17046683659) (lf 936849888703545382) (lf 95118293082253)) (node (lf 26941055131685) (lf 16643981418) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 117655261069384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 1130500274902138922) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 9329049658) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 94565114003500) (lf 3959840803) (lf 3959840803)) (node (lf 12618104422856248672278) (lf 1035947768177016922) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 1130534363923857512) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305586188) (lf 98966515908636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058221) (lf 963869283820683316) (lf 12685058221) (lf 12685058221)) (node (lf 6913024067) (lf 1103463281961631756) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 7453178237092054122508) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3309935) (lf 828753600967917590) (lf 1597603)) (node (lf 12282290339) (lf 15033172040) (lf 12282290339) (lf 12282290339)) (node (lf 14362984642) (lf 126451354222650) (lf 14362984642) (lf 14362984642)) (node (lf 69826438291535) (lf 138000118136864) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253963) (lf 85771236016156) (lf 936853188446388286) (lf 253963)) (node (lf 846771849111306380) (lf 7084369465202851627036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 954875278302806092) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783975) (lf 1103496269726875696) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339626117) (lf 112159515033676) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 954857686116761644) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275530) (lf 1035953265735155812) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293449) (lf 936823494652723208) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 98967589650476) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 1144013269855240244) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099005867797004484) (lf 1130514566540247052) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3522871) (lf 7453250294686092181516) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 7453250302382673575962) (lf 13221568645)) (node (lf 15637733513) (lf 125358553464916) (lf 15637733513) (lf 15637733513)) (node (lf 99739700883462732043010058) (lf 8043735284817523802176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913489) (lf 1103478676735262756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433759) (lf 918833289358835764) (lf 936853182406590526) (lf 1433759)) (node (lf 16040468655) (lf 1035913683047874588) (lf 16040468655) (lf 16040468655)) (node (lf 114912791199888) (lf 1026937270790029396) (lf 114912791199888) (lf 114912791199888)) (node (lf 9445854497302812360888) (lf 16845832286) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 118209782145171) (lf 119853881704459) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 1035922479812231212) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 139646433362026) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 7231979435594699227144) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293649) (lf 116560312827956) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028256) (lf 1035927976699035702) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577847527) (lf 1130500273425743892) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 8781559983183671934988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9664798852) (lf 12885426183) (lf 12348801056) (lf 9664798852)) (node (lf 1044936280432214152) (lf 139652607492186) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 42336231399437) (lf 9371972915721065496640) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1103478676869480486) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 100062672109579) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 1116978477548830748) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 1026938369899003990) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 1103509465208782916) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590957989897410068490) (lf 126450951569419) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 8486322028001467220020) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658228184424664121374) (lf 1103478674856214536) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 6493920523659648335884) (lf 3178785) (lf 3178785))) (node (node (lf 15235113123) (lf 123157516910646) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 9371972910223507357750) (lf 15235326147) (lf 15235326147)) (node (lf 13282196226605860044872) (lf 1103473178237517846) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342673) (lf 882786895388737556) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 1071957876316946452) (lf 548883)) (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 981902372551442490) (lf 125907840311429) (lf 125907840311429)) (node (lf 630829) (lf 138001058578458) (lf 630829) (lf 630829))) (node (node (lf 112711552835717) (lf 810733704162213916) (lf 8781505954281794551846) (lf 112711552835717)) (node (lf 26941055082509) (lf 139654620758136) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1144037459110920264) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 1130514568553513002) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 963875879145439243) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 864785693569187884) (lf 12148170899) (lf 12148170899)) (node (lf 15101255893) (lf 1117012562409242714) (lf 15101255893) (lf 15101255893)) (node (lf 3260675) (lf 6493884492663606050824) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 10469572636) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 9150593965840568942644) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 137998104789004) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 765688905285763084) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 747682203089240090) (lf 1409359877)) (node (lf 15503646887) (lf 16643981384) (lf 15503646887) (lf 15503646887)) (node (lf 126458200178882) (lf 136347495825466) (lf 126458200178882) (lf 126458200178882)) (node (lf 110621361578709332299202606) (lf 16845832224) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647175) (lf 864785690750451723) (lf 936856486981271620) (lf 647175)) (node (lf 3288719399) (lf 864776894657544220) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 1026932872340865100) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 1103509463866605616) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 1144026463994478603) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 8412697176895033917484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765570287405265141786) (lf 125351842627684) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117023) (lf 1008906378532044854) (lf 140200686117023) (lf 140200686117023)) (node (lf 1099005867796758692) (lf 1103509461450686476) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3473723) (lf 7453277316283856453644) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 101165405290522) (lf 11074183301)) (node (lf 12416491657) (lf 136353669906516) (lf 12416491657) (lf 12416491657)) (node (lf 120410416455883) (lf 963875880487796800) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161841) (lf 1130507971080994852) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187857) (lf 981883684142137396) (lf 8781695118660283990078) (lf 1187857)) (node (lf 12819226791) (lf 954848890023739420) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 9150621005030519259220) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 138004682702958) (lf 2056413) (lf 2056413))) (node (node (lf 117659959222418) (lf 1144034160575987723) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015642841239) (lf 1116987273641803820) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 1130480481410842632) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 7453367386077380771848) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516225552) (lf 125356405981236) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744817) (lf 918834386655871030) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 1103489670777962516) (lf 1908841) (lf 1908841)) (node (lf 3408201) (lf 7674521155976508391444) (lf 3408201) (lf 3408201)))) (node (node (node (lf 352267) (lf 14227767307) (lf 1071984262045827104) (lf 352267)) (node (lf 58827831877675) (lf 15033303136) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448781) (lf 1116998268758081600) (lf 5436448781) (lf 5436448781)) (node (lf 2023651) (lf 1130507971215212582) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 105557411708939) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 9371756731943835041836) (lf 12953460911) (lf 12953460911)) (node (lf 1531270608053633044) (lf 1035945569556414550) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445881521099734106302) (lf 1103509465611436106) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8043492070650799079562) (lf 7517061127) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 98963160514612) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 1103486371437723656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 7453151215494289850380) (lf 3326241) (lf 3326241))) (node (node (lf 10773348927599370608674) (lf 12214730806) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14161633475) (lf 1116992771199942710) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 1130500273559961622) (lf 16712016101) (lf 16712016101)) (node (lf 3490133) (lf 1044916484389994516) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 7674755343157132083220) (lf 1204357)) (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1144034160575987770) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929871) (lf 1130517866014703642) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7527046280383705464964) (lf 963856087935844363) (lf 7674755355251759988778) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 774704905331245084) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1117018059967332424) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 1130531061228175402) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 1144019866924613643) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 94565114118188) (lf 1482805) (lf 1482805)) (node (lf 136354475983060) (lf 1026943867859796064) (lf 136354475983060) (lf 136354475983060)) (node (lf 3350935) (lf 828743704423596040) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 119857237147676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823350956091) (lf 9150611980239078457396) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 909804095509102604) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 882790193923620890) (lf 2483134469)) (node (lf 12416508069) (lf 125358016593996) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 981890277923422272) (lf 57729796874249) (lf 57729796874249)) (node (lf 139654017630382) (lf 16845094944) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 81605370723245044590002182) (lf 981879286095626284) (lf 114361558089808) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 85769423634460) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 112157703094348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161192) (lf 134702926594110) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7822230220957683957892) (lf 116555749425163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 9371927868729675431980) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020867820241050) (lf 1144039658134306916) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3211535) (lf 828759097586614280) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 11543593004) (lf 10671579287) (lf 10671579287)) (node (lf 1144019871287656622) (lf 1116992771199549494) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13208400242012188368994) (lf 1130488178797658132) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3277119) (lf 101164465766412) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 10469212171) (lf 8560226083593100328986) (lf 73735)) (node (lf 15637881009) (lf 125358687682646) (lf 15637881009) (lf 15637881009)) (node (lf 927853687049044106) (lf 981890278997311552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 1130517866685792292) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 1144013269854748683) (lf 8560226106682844512324) (lf 5435957261)) (node (lf 1450033) (lf 8265123215508996046876) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1144030862041235540) (lf 14430150867) (lf 14430150867)) (node (lf 2105533) (lf 138001460740158) (lf 2105533) (lf 2105533))) (node (node (lf 32437539397651) (lf 1144037459110920203) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653869361651925142) (lf 9372062976718496792620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 1130488177992351752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 936823495592640520) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 136351522422836) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231151792) (lf 963870383332311094) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 66528037642343) (lf 1103509461987557396) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260747) (lf 828747003763834900) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1400971) (lf 14630469643) (lf 936849888569327652) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 15301689444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 9372062987713613070400) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 1130517866820010022) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 117653516009483) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 8412535047308448284716) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 1144031961552912470) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067257) (lf 138002668699728) (lf 17249067257) (lf 17249067257))) (node (node (lf 1286173) (lf 136348770959466) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 864790091615698996) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556703776) (lf 1130514566271811592) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309861) (lf 8781316788803793485836) (lf 3309861) (lf 3309861))) (node (node (lf 12148056227) (lf 589882) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 981890277923356730) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181262891) (lf 1130514567211335702) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 828753600833699860) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 7674638249566820237332) (lf 155653)) (node (lf 12148121765) (lf 15301640250) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 1116998268757737530) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876621) (lf 1130534358420930582) (lf 876621) (lf 876621))) (node (node (lf 81000833945388945089052676) (lf 15301959780) (lf 855785095410728998) (lf 81000833945388945089052676)) (node (lf 94569476931722) (lf 15435956326) (lf 94569476931722) (lf 94569476931722)) (node (lf 990906280989769924) (lf 116555749425224) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224480056518695862450) (lf 1103512761730449446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 9329000506) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 864785690750566444) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 1026940568922259546) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 138004279394398) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279039888305635348) (lf 136348770959472) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559221) (lf 918833287546896436) (lf 12953559221) (lf 12953559221)) (node (lf 6913040483) (lf 1103509461182251016) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 828747003226963980) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3162479) (lf 6272586621870053474326) (lf 1597579)) (node (lf 10847144912192639614982) (lf 13690830920) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843523) (lf 125351842578490) (lf 15503843523) (lf 15503843523)) (node (lf 69826438324327) (lf 137999715434528) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 85769020735499) (lf 7674728336952530599984) (lf 253969)) (node (lf 846773498580123812) (lf 810733702350274588) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 136347495825480) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 1103489672657010736) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 954875276826345483) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 918828889097732140) (lf 101716973740181) (lf 101716973740181)) (node (lf 16644833492) (lf 123152819372128) (lf 16644833492) (lf 16644833492)) (node (lf 3211529) (lf 7674539163777948139528) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 10469900316) (lf 1302559) (lf 1302559)) (node (lf 69823216705583) (lf 98963563561012) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474425509) (lf 134702523580428) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522869) (lf 7453232280287582666764) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 828753601236353050) (lf 9463472261)) (node (lf 15637815463) (lf 139651667968076) (lf 15637815463) (lf 15637815463)) (node (lf 58829174300739) (lf 8412634137495366893632) (lf 58829174300739) (lf 58829174300739)) (node (lf 7584211049) (lf 1130494776941264932) (lf 7584211049) (lf 7584211049))) (node (node (lf 1302667) (lf 1144008871808172043) (lf 882809986878046270) (lf 1302667)) (node (lf 11879702699) (lf 9150449837458353291292) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 1008922871877861460) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018089) (lf 134704134553680) (lf 17249018089) (lf 17249018089))) (node (node (lf 10256777044239291965446) (lf 117657073221718) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957911) (lf 9150611975841031946284) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 1144040757645934694) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 101164197330952) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293663) (lf 105565196386356) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 864791191127326774) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 1130494775867523092) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 7674728317161321299980) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205138888510980100) (lf 12214951990) (lf 1071953475719790624) (lf 9740205138888510980100)) (node (lf 1044931881714614408) (lf 14630600794) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436448843) (lf 1026926275271098432) (lf 5436448843) (lf 5436448843)) (node (lf 1666396739890462770) (lf 1103512761596231716) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436088337) (lf 954863182198259723) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 1035913683719208988) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 8412724221582542372950) (lf 14430134467) (lf 14430134467)) (node (lf 2089087) (lf 1130514570298343492) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 1117018059967332363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 8043600170231632674868) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451359) (lf 1103473177297993736) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440925) (lf 6051198665889813790732) (lf 3440925) (lf 3440925))) (node (node (lf 11476983971) (lf 112162400469046) (lf 11476983971) (lf 11476983971)) (node (lf 1614019) (lf 1026920777712959542) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 137998775877654) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244369) (lf 765693303332274196) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 936849887495585812) (lf 155659)) (node (lf 15369412773) (lf 17046683706) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 1008918473160097850) (lf 125908377182403) (lf 125908377182403)) (node (lf 925741) (lf 1130496975293464602) (lf 925741) (lf 925741))) (node (node (lf 112710479126669) (lf 17046790270) (lf 101166210596902) (lf 112710479126669)) (node (lf 26941055131661) (lf 17046683754) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 1008926169741606984) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007221) (lf 134702523826218) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 136347495383051) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 94565516656684) (lf 3959840787) (lf 3959840787)) (node (lf 1761491) (lf 1035947768579670106) (lf 1761491) (lf 1761491)) (node (lf 3195139) (lf 5460866824533992112136) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 981883681927544884) (lf 12685058205) (lf 12685058205)) (node (lf 6913024035) (lf 1130484879725854732) (lf 6913024035) (lf 6913024035)) (node (lf 3244331) (lf 7674539165976971395084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 873787397950750852) (lf 3342703) (lf 882806692101259286) (lf 873787397950750852)) (node (lf 15503515811) (lf 15301640264) (lf 15503515811) (lf 15503515811)) (node (lf 15436726466) (lf 7517061178) (lf 15436726466) (lf 15436726466)) (node (lf 110621361578709332567834702) (lf 134701985955872) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 385035) (lf 1116978477548142603) (lf 1044939579503476798) (lf 385035)) (node (lf 846773498580074636) (lf 8264961085922410414108) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62127843434569) (lf 954875278705459276) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783959) (lf 1130517867491098672) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670533) (lf 112157702848523) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 954857686519414828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558297154224275482) (lf 1035953266137808996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326217) (lf 6272631650169745866760) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 11543199788) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 9372062981116543303732) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099005867797004452) (lf 1103496267310956556) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359035) (lf 765688908775505932) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 7674611231267590848538) (lf 10000375941)) (node (lf 12416589989) (lf 126458065109076) (lf 12416589989) (lf 12416589989)) (node (lf 99740291179273090748661770) (lf 954868681233039424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856913457) (lf 1130500274499485732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695903) (lf 954862082686615563) (lf 8560226103384309628990) (lf 1695903)) (node (lf 11745452199) (lf 85769021095964) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 9150611997831264501844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2089211) (lf 134705745166440) (lf 2089211) (lf 2089211))) (node (node (lf 118209782210711) (lf 119856096428122) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 9150620983040286703660) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 1144050653250650218) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 7674701293364533772296) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808796176) (lf 117659824472116) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 175926222913568) (lf 100063074910262) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911015) (lf 134702523645972) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 1071933684510867468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 12885426187) (lf 127555697704992) (lf 1138699)) (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 1035933474525855808) (lf 5167996941) (lf 5167996941)) (node (lf 2007251) (lf 1130500274633703462) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 100064887128118) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333678096) (lf 1144000075715706908) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 1026938370301657174) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640382) (lf 1130534361507938372) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407194837147) (lf 126451354222599) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 819754095341912116) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424395685918) (lf 1130500272620437512) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211553) (lf 828743704692031500) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1035927976967716918) (lf 1663171) (lf 1663171)) (node (lf 136904835916005) (lf 1130494776001740822) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375445) (lf 909808493555613716) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 7674701299961603538964) (lf 548899)) (node (lf 125905692565637) (lf 119859653066816) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1008926169741606970) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 1130507970409906202) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 85765799510027) (lf 7674728331454972461094) (lf 112711552966797)) (node (lf 3288703013) (lf 8043555121041219354652) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 1035953265466703944) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 1130517867088445482) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 105560230330379) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 864785693971841068) (lf 12282388643) (lf 12282388643)) (node (lf 16711868629) (lf 1144034160576118874) (lf 16711868629) (lf 16711868629)) (node (lf 3285391) (lf 5682263782215928414216) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 112160655638556) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244535) (lf 8486529193584326639668) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1103472078054785036) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 101164465258508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 765696601867157530) (lf 2483101701)) (node (lf 127005875298467) (lf 116561923440716) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874309) (lf 139646433361978) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452495) (lf 138001460477984) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 385055) (lf 918828891312324652) (lf 1044942878038360132) (lf 385055)) (node (lf 4228259887) (lf 918820090991296540) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 1026932872743518284) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 1130531061630828592) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 963886874261880843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424645268) (lf 981879283881033772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733373595) (lf 1117018059967381604) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 6494019600652427411464) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 123156845821996) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833775) (lf 1026920777309962294) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 1103512759985618956) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 882806691430170636) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 1044936278955327514) (lf 13221666949)) (node (lf 15637880997) (lf 139652204838996) (lf 15637880997) (lf 15637880997)) (node (lf 120410282221763) (lf 963875880890449984) (lf 120410282221763) (lf 120410282221763)) (node (lf 7583965233) (lf 1103489671851704356) (lf 7583965233) (lf 7583965233))) (node (node (lf 1140957193) (lf 98965375500340) (lf 7674755369545411149892) (lf 1140957193)) (node (lf 16040452263) (lf 954848890426392604) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 9371981933915436531796) (lf 5839167571) (lf 5839167571)) (node (lf 2056381) (lf 1130511271360757822) (lf 2056381) (lf 2056381))) (node (node (lf 117659959279767) (lf 1144034161448697946) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015642742935) (lf 1144008871808679980) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 1130484879457419272) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 882780300064096264) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (node (lf 869299194305118384) (lf 8265105215404137693238) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129454243941) (lf 1130514567077117972) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162443) (lf 693635708623208468) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 14228217940) (lf 828753601907441700) (lf 614411)) (node (lf 58827831894059) (lf 136354475212896) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 1144019866924957760) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 1103489671985922086) (lf 2023635) (lf 2023635))) (node (node (lf 936845489248239752) (lf 105562444922938) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953460909) (lf 819749694074175532) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 9371981935014948159574) (lf 186922681532436) (lf 186922681532436)) (node (lf 1153061709118619838) (lf 1130531063375659082) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 981871590655615114) (lf 7517061131) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16711688377) (lf 98963563167796) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818512) (lf 1130507969201946632) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178789) (lf 7674512144379207122956) (lf 3178789) (lf 3178789))) (node (node (lf 10773348923200854310916) (lf 136351656640566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 1144014369366818870) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093924) (lf 134702523662358) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539285) (lf 828752501322055700) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 936830092662407188) (lf 1335429)) (node (lf 56628540137507) (lf 12885770304) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276495052932) (lf 123152416636986) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856929839) (lf 137999044821018) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7527046286980976582794) (lf 981870486713761803) (lf 936842187290312746) (lf 7527046286980976582794)) (node (lf 103915460059277) (lf 6715425576528734748700) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 126450951569480) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 1130534359763107882) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122309) (lf 1144019867797536832) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347856932) (lf 94565516771372) (lf 169328347856932) (lf 169328347856932)) (node (lf 15034138836) (lf 9371972933313251541088) (lf 15034138836) (lf 15034138836)) (node (lf 3514795) (lf 7674512142180183867400) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651873428) (lf 123155772080156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738356211759) (lf 9371972909123995729972) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258149) (lf 1103475376589717516) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 936825693675978764) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 909811792090497050) (lf 4630618117)) (node (lf 11208532105) (lf 126457528238156) (lf 11208532105) (lf 11208532105)) (node (lf 12101532530700077006856) (lf 1008911876090298432) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407076245678) (lf 134705744511008) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 94567328989228) (lf 1044949475108126800) (lf 1187979)) (node (lf 7449468971) (lf 1116978477548388380) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 1117004865827848268) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 25233924214) (lf 138001461477438) (lf 25233924214) (lf 25233924214))) (node (node (lf 954862087519248516) (lf 116557561593940) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11437512784544503578662) (lf 8412724198492798189612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020867820175514) (lf 126451354255462) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3244303) (lf 855785093397463048) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 11543642156) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287656606) (lf 1144014369366425654) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 108203214782563847118798886) (lf 137998641659924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 1044936278015803404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 10470121500) (lf 101166210138144) (lf 188423)) (node (lf 15637815433) (lf 14362214486) (lf 15637815433) (lf 15637815433)) (node (lf 981897982156300426) (lf 9150566950839874437184) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974899) (lf 134701181026340) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 100064886734902) (lf 1044942872669569092) (lf 2214731785)) (node (lf 35737416622125) (lf 9150566931048665137180) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 1117009263874408532) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 1103509464806129726) (lf 2007261) (lf 2007261))) (node (node (lf 50029725442067) (lf 125351439925259) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076626847213796245654) (lf 7084369478396991160372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 134699301470216) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 1044909887320735752) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231119024) (lf 9371909859828724056118) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129454243913) (lf 1130531059751780372) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293515) (lf 7010456383720266088468) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1663115) (lf 14630871130) (lf 8781505953182282924068) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 15301738596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 1035940071326974024) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056371) (lf 134701315244070) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 119852807700491) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 8486322023603420708908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832804037) (lf 8412724223781565628506) (lf 14832804037) (lf 14832804037)) (node (lf 17249067233) (lf 1103509466014089296) (lf 17249067233) (lf 17249067233))) (node (node (lf 18143888236565) (lf 139646433312779) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 9150449850652492824628) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305041) (lf 1103496267042521096) (lf 15101305041) (lf 15101305041)) (node (lf 3162407) (lf 5682272791614206427148) (lf 3162407) (lf 3162407))) (node (node (lf 15369281699) (lf 13690830906) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 1008911876090232890) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 1130517865746268182) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 7674593213570546450452) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 8560081965106489327636) (lf 286725)) (node (lf 11611185285) (lf 868410) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943860034904068) (lf 1144019866924613690) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 876589) (lf 137999044313114) (lf 876589) (lf 876589))) (node (node (lf 81000834017446539126980612) (lf 917511) (lf 882806693175001126) (lf 81000834017446539126980612)) (node (lf 95668988559498) (lf 136354877866086) (lf 95668988559498) (lf 95668988559498)) (node (lf 936861435992506508) (lf 1035945568885194824) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 1130534359494672422) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 7516667911) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 981879282807029804) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470487) (lf 9150612001129799385178) (lf 52232641470487) (lf 52232641470487)) (node (lf 1157564758855778496) (lf 138004682096734) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1279039888305635340) (lf 139646433361931) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559213) (lf 8412670159695316156468) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 1103512759717183496) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 7010456379322219577356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3244399) (lf 7010456384819777716246) (lf 1335443)) (node (lf 10847144912193109417990) (lf 14227767368) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503909059) (lf 1117018059967332410) (lf 15503909059) (lf 15503909059)) (node (lf 69826438324303) (lf 134701314785312) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385041) (lf 85771235967004) (lf 8781587024572645507120) (lf 385041)) (node (lf 792728653582860428) (lf 9150395794262824747036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1958095) (lf 139646433361992) (lf 1958095) (lf 1958095)) (node (lf 16712130775) (lf 1130511270421233712) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 981896878281670732) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996995733) (lf 918828889500385324) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1144037459111002208) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 8559982879317617229832) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 136349911810076) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705567) (lf 1144013269855191092) (lf 69823216705567) (lf 69823216705567)) (node (lf 125909316706469) (lf 138001058463756) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359031) (lf 828755799320117260) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 6494019610548032061466) (lf 10000343173)) (node (lf 12416508041) (lf 119860995244116) (lf 12416508041) (lf 12416508041)) (node (lf 58829979639883) (lf 918839884214009920) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211025) (lf 1103475378200330276) (lf 7584211025) (lf 7584211025))) (node (node (lf 1433739) (lf 864790088797028363) (lf 8560172060188781084734) (lf 1433739)) (node (lf 11879702695) (lf 9371810766343270563868) (lf 11879702695) (lf 11879702695)) (node (lf 123159329751244) (lf 1008922872280514644) (lf 123159329751244) (lf 123159329751244)) (node (lf 17249018041) (lf 138002669437008) (lf 17249018041) (lf 17249018041))) (node (node (lf 84023517546408279781031942) (lf 1144031961552699403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 9371972904725949218860) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 9372063008604333998182) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 1044936277747367944) (lf 3195157) (lf 3195157))) (node (node (lf 35736342732817) (lf 12080185396) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356162593) (lf 9150449851752004452406) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911075) (lf 1130496974890811412) (lf 16040911075) (lf 16040911075)) (node (lf 3522881) (lf 909804096851623948) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 475147) (lf 107764488110112) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 14630649946) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388921869) (lf 1026926275673751616) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 1130534359360454692) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 981884783653765174) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678124) (lf 85769424027676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 1008923971792142422) (lf 14430134419) (lf 14430134419)) (node (lf 69826975227967) (lf 1103496271069052996) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85232590831888008332066826) (lf 1117018061242564708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 8264961099116549947444) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364418639) (lf 1130494775062216712) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490077) (lf 6124985642184786214924) (lf 3490077) (lf 3490077))) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1026920778115612726) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 1103472078725873686) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260753) (lf 101165002129428) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 101165002637332) (lf 286731)) (node (lf 15369281669) (lf 12885491776) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 112157702848570) (lf 125908377247941) (lf 125908377247941)) (node (lf 827469) (lf 1130500273828397082) (lf 827469) (lf 827469))) (node (node (lf 112711552868493) (lf 774704900767711243) (lf 1044936279760633894) (lf 112711552868493)) (node (lf 3288703019) (lf 16643981424) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 119853881704520) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 138001058709546) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 139646432919563) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1144008871808286764) (lf 12282405043) (lf 12282405043)) (node (lf 2023639) (lf 9371981937213971415130) (lf 2023639) (lf 2023639)) (node (lf 3219847) (lf 6051162634893771505672) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 10469457948) (lf 103914386186389) (lf 103914386186389)) (node (lf 12684992669) (lf 9150566944242804670516) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 1130485979237498892) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 693631314737446924) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3482023) (lf 936849887629803542) (lf 1089541)) (node (lf 12282355879) (lf 868424) (lf 12282355879) (lf 12282355879)) (node (lf 15436792002) (lf 136347495776314) (lf 15436792002) (lf 15436792002)) (node (lf 110620845065368920025317422) (lf 138000520839200) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647179) (lf 810742494416699403) (lf 1071961177267748926) (lf 647179)) (node (lf 1433647) (lf 819740901202378780) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 963882477960216652) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114783927) (lf 134701986332720) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136348821) (lf 112159515082828) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 963864885371519020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154224209946) (lf 9150621013826612281444) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178765) (lf 6493992579054663139336) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 105564659515436) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117047) (lf 864791188308705334) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003056068993060733092) (lf 1130517865075179532) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391803) (lf 8781415867995595816972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 765696605356900378) (lf 11074117765)) (node (lf 11879620745) (lf 14227947604) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385855918090) (lf 954868681635692608) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856716849) (lf 134702523777060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 963869282075574283) (lf 8781587032269226901566) (lf 1695919)) (node (lf 12819226795) (lf 85769423749148) (lf 12819226795) (lf 12819226795)) (node (lf 123159329751184) (lf 1035944469642133588) (lf 123159329751184) (lf 123159329751184)) (node (lf 2056411) (lf 138004280049768) (lf 2056411) (lf 2056411))) (node (node (lf 100066162565266) (lf 119854284357643) (lf 100066162565266) (lf 100066162565266)) (node (lf 135802102669463) (lf 9371981911925203976236) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 1144050653250650224) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 855758702299824136) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884652048) (lf 119858847760436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691421873) (lf 8043699250522946633782) (lf 106115691421873) (lf 106115691421873)) (node (lf 16577781927) (lf 138001058529300) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 5682272796012252938260) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106507) (lf 12886040640) (lf 1044949469739221024) (lf 106507)) (node (lf 32438747504683) (lf 126458870415456) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448837) (lf 1035933474928508992) (lf 5436448837) (lf 5436448837)) (node (lf 2007219) (lf 134702523793446) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 1144014369366392843) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 8412526040109193527340) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647172) (lf 9371972927815693402198) (lf 186922681647172) (lf 186922681647172)) (node (lf 1720444884563509310) (lf 1130517869235929162) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120407060603027) (lf 126451354222603) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 819754095744565300) (lf 12953526453) (lf 12953526453)) (node (lf 105785658223678075989245982) (lf 134702523547656) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244321) (lf 7010429357724455305228) (lf 3244321) (lf 3244321))) (node (node (lf 55528894275619) (lf 126456051843126) (lf 55528894275619) (lf 55528894275619)) (node (lf 1728707) (lf 9371981917422762115126) (lf 1728707) (lf 1728707)) (node (lf 15638257893) (lf 1130496975025029142) (lf 15638257893) (lf 15638257893)) (node (lf 3391829) (lf 936830091722489876) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7453367392674450538516) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 123158187999296) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839618) (lf 119853881704506) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129856929895) (lf 1130511268944838682) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6346382602072256233604) (lf 85771235573788) (lf 828759099868315690) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 8412490002516081475612) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 125351439925320) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 138000118562858) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 105562445267008) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 9371810775139363586092) (lf 12282388627) (lf 12282388627)) (node (lf 16711950551) (lf 1144034160576168026) (lf 16711950551) (lf 16711950551)) (node (lf 3293443) (lf 666607513789169672) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 116558702215196) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244527) (lf 1026919678201331764) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 1130493675819008012) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 855760899175350284) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 101165404782618) (lf 4630585349)) (node (lf 1035927981531652258) (lf 117661435084876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 1144050653250650170) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 138002265882656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647199) (lf 954857684640038923) (lf 1071964475802632260) (lf 647199)) (node (lf 7449485359) (lf 981870486714007580) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 1035940071595622476) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 1103512762401538096) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519248530) (lf 116555346771979) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 981879284283686956) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1144039658134257764) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 828755799051681800) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 125355869110316) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833759) (lf 100062672142390) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029942616103) (lf 1130534357749841932) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 909828289194442764) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 7674728324857902694426) (lf 13221798021)) (node (lf 15637717129) (lf 119861129461846) (lf 15637717129) (lf 15637717129)) (node (lf 120410416439491) (lf 8265123235300205346880) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129454063665) (lf 1130514568150859812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 98963563118603) (lf 8560199085085080240196) (lf 2214731789)) (node (lf 16040583343) (lf 9150539909450900865052) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 116555749605460) (lf 6107603027) (lf 6107603027)) (node (lf 2105589) (lf 1130514569895690302) (lf 2105589) (lf 2105589))) (node (node (lf 963870386419851410) (lf 123152416636939) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7010591510958326464662) (lf 1116987273641852972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 1103464381204840456) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 7674755336560062316552) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 12080463924) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545776) (lf 8486466144289054965814) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 1130517865612050452) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195211) (lf 6125012668180596998164) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 14362001419) (lf 828755800930730020) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 139653010145376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 1116998268758130752) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023603) (lf 1130514568285077542) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 112155286781963) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 7084369473998944649260) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 117655261233238) (lf 14295916741) (lf 14295916741)) (node (lf 1153061709118554302) (lf 1103512764146368586) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 981870491076804746) (lf 9329049706) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1116998273120780468) (lf 1116991671687921716) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 193520556818464) (lf 1103489669972656136) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195173) (lf 666609716973174796) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927599370608644) (lf 139650191573046) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1613893) (lf 1144014369366868022) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 138001058545686) (lf 7449960523) (lf 7449960523)) (node (lf 3359063) (lf 7674584206371291693076) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 8560226080294565445652) (lf 1597573)) (node (lf 56628540203047) (lf 12885819456) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 123152819290170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574823) (lf 1130531060154433562) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046286980775231620) (lf 981870490002604060) (lf 936849889374634032) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 810733698726395932) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712335) (lf 126451354222664) (lf 1712335) (lf 1712335)) (node (lf 7986798679) (lf 134702523875376) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 117653516124167) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347856916) (lf 1116987273641525292) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354475983060) (lf 1035951066711900256) (lf 136354475983060) (lf 136354475983060)) (node (lf 3547567) (lf 828744803935240200) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873420) (lf 125354795368476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 69823350956087) (lf 1035926877456089140) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731139018789) (lf 1130496974353940492) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 828752500785184780) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 936833390257373210) (lf 2483200005)) (node (lf 15637733541) (lf 13691076684) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 1035933474257174592) (lf 1663051) (lf 1663051)) (node (lf 139654017433774) (lf 138004279394336) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1302673) (lf 94567329038380) (lf 127555697705054) (lf 1302673)) (node (lf 4228243495) (lf 1144000075715264540) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 1117004865827897420) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 25233924200) (lf 134703329247300) (lf 25233924200) (lf 25233924200))) (node (node (lf 1237015) (lf 1117009263874179083) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 1008900882047959084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224362949183415074970) (lf 1117019159479009382) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 882806691161735176) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 136350985551916) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287591070) (lf 8043645207327418089526) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15638257891) (lf 1103472078591655956) (lf 15638257891) (lf 15638257891)) (node (lf 3375425) (lf 7453340366678639755276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 11543085067) (lf 936842186350477344) (lf 319495)) (node (lf 15637880969) (lf 139652339056726) (lf 15637880969) (lf 15637880969)) (node (lf 981897982089117834) (lf 9371927879724791709760) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 137999715909668) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 864791188308672523) (lf 8560226109981379395658) (lf 3288473609)) (node (lf 62126769446959) (lf 9371927859933582409756) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 1144030862041284692) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 1130531062570352702) (lf 2007229) (lf 2007229))) (node (node (lf 50031738724379) (lf 125353654567012) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 819754093060210740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 137997836353544) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326235) (lf 5534689831825006821388) (lf 3326235) (lf 3326235))) (node (node (lf 11476967587) (lf 12214288438) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620096901296) (lf 8486484158687564480566) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500755017) (lf 1130534358286712852) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342667) (lf 7231817312605183361044) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 15033171979) (lf 7674728330355460833316) (lf 1155085)) (node (lf 783720904639398026) (lf 136354743648356) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724033677) (lf 112157702848584) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 137999850127398) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 119856096297018) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 819749697295401004) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 1008926170412744794) (lf 14832803989) (lf 14832803989)) (node (lf 17249067201) (lf 1103512764549021776) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143888236557) (lf 139647305891946) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 1035926877187407924) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17248821457) (lf 1130517864806744072) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 7453160222693544607756) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499043) (lf 14227767354) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 1026926274868150330) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355938164155175485482) (lf 137998776385558) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3440987) (lf 8560036929110215540756) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p37584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c6c444ad81c6475c02f81cd0ed61dbc3b8870b0e221c5439c877d0e4e1e6405d822300d2018c17685b5095a00dc78091151dd946168ed8e9d077a0b2475c828b1cce0b4c74381db055e0cdc1a48e0504a6362472090f180be08843be870b0e46037c8eb8b5b000a018a5adc05f02822cee1108b398ea220a43c14af38282018c461c74b1173211439147db8eda161e4238746877b1b342c387db11860eec1de86cd0d9e161c59d87db11860efc16983bb23b2476c74e867d0ce20e4c702835d235e0db434d8b390dda43d487847db8d9e22ec45c91d923b63a7405f81bf037a3c1c7028e2101fa1f6c8dd48c3878a476c74e86cf0b0e2c1c59a82751172476403991ed23e116ae230844a8b0f230c36683bb077a476c74e91dd23c61b341df82d307762d5458791d90b56461433e86711c0a0d748d7836d06ca13645ad8af30d2a43c41818587106e213441848c3a3b63a748ee88c3238f0f4476948c3878a476c74e86cd161e2d5413a88c323b201cc8e351ef8daa1b441e191eb86d20f7a8edc07b23b54776783807323ba0f148f591e323b21b348de91ef07860cdc1aa8e8700be076c15c82210f021c4439e80bb01a6390406b80e51b6e3c0403b91d301a2388424e85291df147d6022806aa3df46f436780c7019e0abc16982c923a63a1c75c8e2100be474429491c901b247bc77c51f388f211728eed1dd23d547be22e8f0108f236da8f5d1ef1e0d46be8f580f701fa46ba8f8c6cd23e147be702805d23c6476436786cd0ac2479403a85291c4201e40bc91db01ee3a748f583c523de47c61e183691da547be8ec82af23db0b248e3ceb9238e39028f5c05d0d9a0eec1df8337055e0b4c0a38e8723d31d4c0ed822123cf1c643c251e58d9e46ea8f1c6cf037a3c1c71091e18a5246ea8efc78501761c643a051dd8d9a0ef41dd51d38d9e474a8edc2cf0505476672091d7834a1b3c0d381a91c4238148eac07923a546ce0ed8220963f0ef470245ab8d9a2c7c1dd91b90b56031c06582af05a60b241678e871d723a7402f807323663c1c36781b70366381471091d3820e05e28d9c3c51e0e46f48e880df1b1246cc03551d185ca473e05d91cd8f26472e4228738a3931b3c07382e50f261c2c39c80bb092246ea8e3c0e3238b0b943c9870b0e7202ec8e1d1bd1e0d16ae58f91b90d9a0eec36a86d10d9e19e433483c3018a03340d281bf037a0a0c7838e051c423a7402e80fd0fb63be422f83e70b5616c412a8a9584a20f7a3edce211c8247048de80710daa1b4c3678529166a2c1c13a8a9502ce067c0ce87590eba013404d870f0e2a118439d87db089602ec1f180e51dda11fc78051c182f605f40bf8ddf1b6e46fe0268096a37b1b3c24b91bba27e3be28dcc6cd236302fc8d6c0c107852c7e58f86d10ce219a42f9836d0d952c7e58f91b1235946de06080ef236b0f7c1df51b38cf219a4024804b0b6146c61c985d321f21b345ac85d3072643e4366860116a9455687a86b8963f2c7c8d88b1d1e1619e433885db163245542e851b19e16177c2f391b116952c7e58f91b1169a3c2c2ee8b56a36319e433882330ba146be8d38e20a35b2d4c8d5c60116ad46a6106913ca34f1b3c8d2c07902f143e634890f8a3470d1c76943bd86923b4a1ddc3bd01960eea8d0c6cd05ae190c3d5c0cd077d1c7e38f87aaa2d345a43d6519f8fe61af438ec71d10811c8634891930e42212a8cec37f0cc614b28cdc08d0919466634985df0d71465e0af8184a32b1fcc181871d0f460c7a8c9c6910ddd45868b087aca3230c7c8c7c8390f3f21243cf51898d1a4622390c721106e1af28c6c4d509e1462e34f8508a3130c3c197518782260c7a8c2cb430c022d028c1c663063d460634886bca2ff0784016517d839215da8bdc7210f7d45e63f884f0a2ef205438e87c5079545d626b852ca2e71a7437751718e421efc1e547a7909a1e9a8b7c7ef109220428b6c1c9079545ae4259169909a1e728b3c301063d20ce41986648fe320f43f847fb8ff621343b051658fda458e42687faa2c3213441b515f8a9e067a3fbc84d0fed45768ac8684a2b71d943d0c83d0f41456601380290b31455e1c486e2a2ab176c1198b18a2a70b3414051518aa2103c24248138aea134641d883d1025131e26380c309a1453e34485aaa29b1bec365514b89aa13ba8a4c01b005210628a3c07b03be45161678280a2870ca40818132a2830fb488d513f80fa128c1f6845ea27b1a341b78385065944ee17491398efa44de4228792a26b1b3437f9133870e1b8a898c42d0d6210aa897c8290ea144b6216912b8b7e170c34241e3819200b20f0c1e103c61a12894c4a30855449e1958132a24b15342445123892212fa402c8451009448607f8134a23f1534246511d8d9a30c288dc07d0946116288ccd7b0a52360a88bc68d041a16ca88ac49f22270f942165111893e133a887c49f08594436078806aa217127c2155109842e080c01651078aaa0e3c37151058aaa1b8a881c2d1050509fe0f2827ea20319ec33690ff8a9a1b8a87ec5630a66126437550fb8b9a43922c3c5870cc943e635d90f78dda43d641b90f3909a212a878c6950d7943be34b86bca1db137c270802ca1d743ac303820d174943ae104820d15e143a630d861d0175439e184839506f943960f282cd046d438e2ab84d90a55) (ReplayFast.packedGroup 6 0x3647658df70936017405d87390e161e4c174864d2426092c76740b3857a01cc90091db05a61b3411d8347048e0eec1e183c5037e02cc90c83bd1b26363c6cb92111aa548667178e4d1ada48446f943bd80e60a3406c921881671b3c0598499227e0ef2907c0a32402476c169815b0d9a3a3c1a3920f078548d63a78140a46744fc70c523180c600140a042eb85d602ea917c5fd1d8548b604182e524571cc43cac8470f29489e03e849d01a146d65dc8b0104e62fc2051c0a30476028c16980772416056c36a86d10d9a46d40d281bf037a0f7c1dd8337047a37dc9138ea0a453488405d5227a42e484a90ed21d0175489641a874ea4471b3463c8c710c4a31ba910c74f243f20d439e52139ae2017415b80df1c26484c07e921d8e7e44bc0a051b585a61b5436886cd23690bae3a082eb0e331c643cd521ba43638740db8de0a43706bc0d98dfea4330adc36782e523a21e4c005805d0e1637bc3c4913f04f217f46fd521780e201cc70640a385a61b5436886cd01460efc1e1834707bd48563eb844c9b8321143a540a38daa0b4c03b920b054a056c05f81a5037e06f49078073057a028c7268de91c12389472f80e30936477403b817b02fa025c0268dc08147056c16980772416483c15e8073037e06940518e2f1be63ac424d9211242a35b28eec05d23b948561238ea0a423017401a80dd2407018c05d91cba3961c8a051c15b05a601dc905920f03b20af403981bd037e069406686d5054a1b3c366828b0146480c1a383bb078a0b943c9913f0e161e2413c85fd1bf601741de5203a422028e03b86cf0146038c07392031c7247cc71b5211857a01cc90887930e161ce4909cdf71d96017424d80baa4230af403b86cf05d2193c6fb8ec700ba480c8f98ec2a41f06f40df81a51d1638346f78e971c560adc038805d0936038c05d87390e161e4c74782b70d9a0d1c1dd83c504920bb43268e9aa41b20a43ae5203857a01cc36784990bfa2cd413c878b0e1e1cec05d80e31c0e14a471d51fb8daa1b4436680bf23690ef615e80731d52395c71b8ef10516038c24d91d082b71b541de920300ee056c8e182d323f60a94905c1e5050d47ee8e18ed323b31b341e891d7868e0eea8e1d1d92385471e19b83c5241144e689c82e4a3873a1c8e18eb923ae0ef490182991d3a0ae4039805f0d9a3c1c8de80bb0e7a1c443c091b3066e471a8ebc3bd23863ae472086cd01ba36248e281bf23ae471e8e383baa3af19f4338825906b9471616486cd05ea0efa8e1c15b1cce3a1c0eb920300ee0ef414486d505b60a941678287004e4614710807123862c7c0718e40963f0acc02f86cd0176474439e83c50e220eec3c083370441056e90183bd05121b3414d829f1d3a3ae403982b102b606940df8f071c0a39048de805d01c602ec39e87110f022c7c74391d1234746cc878c3c5066e0eea58fc15b034a480c1de829b1d3a01cc14f8eb905623c1c8de81bf1c0a017472080e301761ce4385879305120b9436683c523460eea0add203077a0a7c75c829b1d3a0ac403982890d9a43c40bd91e31c42056c16983c3077e0d541e28e05047a01740d78d8901be47120adce4124060ef414f8eb92416362406f829b1d3a3a1c0ed805f21e205ec8f18e21009e47ec03b8099056201cc14486cd23ae2c7c1dd83c505ca47243c98f010e1611fc23c87090f123bb477c8277006e0f8c0ad8016917322e43be51eb835e0502878ce4121e2482c6c450f1a4060ef414d8e9d23d60b4c74381db053e3ae415880730d9a2c7c1dd83c509592c7e90183bd053e3ae414d8e9d03b60ac419b90f1163d482e1298ed2a4130b9489c8220a40f21143be51eba4060ef414f86d50da21b341e191eb077d480e90180c5240d480e6db83bd2402390406b806f0daa480c74e82ab240e06fc0de8f071c0a38840bf805d237a475c8dd80bb057208e47435207877a480416486cd238e0efa902c8470eb1480e6db83bd2402390406b91d7059201bc14486cf0d9a0a5c1438e67004e00ac01d91851c4205fc041872f0e161d5c90183bf019a06fc22f8f071c0a3be407e852902cd480e1de91c724031b5415482ad00f60b3c8fe51fb877a1b5436680bd017e03041df82f923f60aa48ffc2ad23fb077c14351fb877a02fc36680c1077e0be475c83c52372030c05e82890daa1b44367808f01da03a422e8f011c820f7c6c48ef923ae0d1c02d80751d0e0acc8e451f9908e1cea1dec3bd1da547de3b581cea37703f402e91baa36f1b5436886cd236d47c636683bf01a20f1424791ed839a02ec8e5876aa3c71b3c8e0c07902e946be8e0817f00ee36da5adc3c305920f7a1ded1db1d3a1b3472083bd1d720f441dd833706920d1c7028e8700ba076c15c824d04b208847338d890efa00d406e87158e161c8c03143bda3b63a741de828b1cce0a346db804f00ee0ac438a86cf1c82475c1298d89235e05ec04b80bf237205d419b8349068e38847028e8701fa076c5ad51af80b6038c8eb82b100e646bc0df81bd1e0e381471091bd23bb03f405d91bb8e721cec39e870b0e1e1c443b587590e9e073c0b38557028546be15880730d9a0f0c1df8347078a3a1c0ed84aca30b06f48d34715877a476c74e80730d9a030406382af05a60b247438eb903b60a2c1468e671b6e013c04b817b230a0eec1e28e41095a)) (q (ReplayFast.packedGroup 6 0xb9c02f815b093201d475a82b70daa0a2465c82a504aa094c74d8d690c9a037c31781a91c5532e690080770512380c93282e702b6126403a8eb501461b3c33c8671059e0a1c01381d5230a49ac58f80e301be381c6af825f0ba238fc32685b71a1a491c69e8443012a32e2935c1a9035e381a701d26505ce056c24c807505c63ad40518e031bde01ec1678283050e0a2401381d51bca46140718de1034e2c7a701c075056e1b54366826d0bfa076c701825f04aa35646f482a501be0a2c90f827916aa187c934c78b0f2a0ba2701c6790ce2174470192678c9a16dc69e526581460b8c8e952638516365a930c6cd17ea2fc430f8bec85cf028c1738e70a47700cc03142e781460b9c7145191a3221aea173c15b01463ad417182e71cd217f46f6849900ea0adc91d8e830c9a2a2291dc1a904be09546b392111c890b9e6f6805d093201d415b807b059e0a0c1438289004e07e48c28e451c1606bc8e98e2901c648446b3862f04be193474142e3814648ec05186cf05ce0b8c92ed13f1ced473e42387308c5f473c17442e382b6028c17182e724ba3ad436785b7227e18bc77a828b1cae0954761525f866e46ca920c6cf24650b9e92e81bf241e485c1718eb50146056c36786cd0bfa490470585b71c3e3874173828b1c12095492f8d111a9615842888cf6a4bf1b5436886cd0c3e0b841ef8c7485cf06fc90781db00be0adc36682790f121e2c385870f0f261dfc8d9833707760f1417382e50c3e037c5aa92531ab549060ad925d0bfa0b8c051925f1cfe1b3c3669240a4bf056c92e81bf241e485c75a828f03b6017c2fe82b70d9a09e43c4878b0e161c3c3c9877f23660cdc1dd83c50c920b9a92ec1bf241e485c171815b1d6a0adc05186cf0d9a39a4706805f227e495c7498e97093206cc29480bb0e721cec39e870b0e1e1c443c987d70f024974110833707760f14176861f0c2e345292ec6cf227e3a4c24c86cd002a114430b86251a2d496e07691b9809e025a171c1bf241e056c75a82b701461b3c89f82e3247639a474b8e0d1d26126c03a925700be3a5c36681b3237202ec8e8873d078a1c441dd8781066e089a92bc0d301be03646b491f51b3d46e60df8e970a5206cc03a805f241e0a248dc80bb01a6037c06c8d691b3e49569229248a3730a2403a805f0d9a1cec39e870f0e221d643eb8781044e088c19b8011002a46e41e181670896031c0bd8461010202746cf523b80f60b3c141923b24a74804413c04524990b8e0df920f02b63ad415b80a305c618bc2fe921f1c16209c73f521f80e6017c0ed91ef242b09e43bf8949908e1e2a413c15b01463ad40df82e30c5e17f424c826d00e60adc36a86cf0cf219c40d985291292342c59a85d1054a095412b882701761cf43888e710f0247ba413c0df1ae118be03981bf0d9e44fc9078e191cee3bc40d981db0936494c58f42e380e61b3c89f920f056e0a24145828d0c5e193c32682e105c6209c70c8e771de206cc02f91ef0936477a4b9d21f0f01209e36784990bfa209c4b9805f24ae25224b9c4990bfa209c03986d50da21b3c4b987110f0247bc7058e451d0614a412a83df18b525ce39e80bb036606b4703482780e636c472f8e7f1df601dc027805f01da026c8f7846108fe1dfc774870f07c64852317d20f056e495424c85fd0c5e209c388878112e639fc92cc05f23dd25ce36789731a2247bc92bc5291c15495603986cf227e0adc73b805f23de1e04388873d0d9e44fc9078e19056e3bc424d81b30176494e0718e36a3f747ec69e52518d9a2d245a786190779493e39c88450e5d48ee03d82cf050648ec900524d81d201aa925c0d905260ba2924c077008a025a923c6cf1a1a30ac0af8ae4a48b01ac921c6d50da6011402381a0a3e712748f9471b81761c6c3a1523f8e7a02ea91dc077037e1b34167828307860a6c1a48260a433075414351ef83b6088a75ad1ef1d6a034c8fa9218a3e701dc36791f2a43335b4909c0dd1c5d47ee1398c2aa3a71b5436886cd0cfa19c41ae83df07753ad68f7807702b648e40518e6d0582017c8e980cb034a06fc0de8e0f00e202ec39e87110f023a8490c8eb50b6e088c0ea81db050e3a2a8e9d1ef00ee028c736815b247e47ec745921323a648ea909c1db0582017c36786cd241e383c9098223227e3aa42fe8eb1248314a468a861f1a21484e9078e0f24720b0402f87810e221cf490980baa3f701dc36682cf05060a6c1df83c3050e0da400e91fb00d6098291fc07100e6383c74591a7059e48f60138286a47748e4160805f0d9a02ec39e87110f0248ec19b83c31d420b3c74581db044616dc75a921984aa097c90c523b80be08848d981d51d160b3c14351d380ee474c71751ef82b648e40518e6d0582017c9008da323b601bc745923b247e48f48f780baa3a7069c0d48e0f23a637ca91fc1db00de0b0402f86cf0e761cf438787110f161e0411185b71d6a44fc75485fd04f20a4472682551d4148ee91d8da2a47b01bc0d280bb2477035c71752398d9e126491bd13f1d5147be8f7920f1c1e484e0d98eb0a41f01e48e951ef9be606dc75840a38d9a0b4c05181a523de0efa1dec6cd16960ef45a840b3950a2a443128a888147056c90780a301650ef63128b5881670b4c36a86d10d9a02cc1ef83bb077e0cdc1aa81bd1d420af40398da7051a) (q (ReplayFast.packedGroup 6 0x19c4368835b07b22f123eec67d0ce21f7493d913d06b62db23eec6d50cd219f45bd8bc506ca0cb21d3c2890d9e1b34706807b050a0a0c00e802b03be079406080cf055e0b14168845f1c12382c7078e211c320a4c02f822100ea12646c887850136203423087410fba11341f18e1708fe386c073864f01760e9c6a54379851209bc1bc92a7174e0e6c9578e13253a08ec12a824d1ab6382c70f8e0f00b6037c8d9828d0f0a1df46c8880d108a01dc027872b0f260bb432b8e1b01da026c23f8e17256310e401b8066a55f38241458e0f1c264ab6334867904b616b49558bc517ca07c493d52ab86d20d945bd81f118c92e9e1c986690cf21b345fa92ab1c120a2c70792ad04b60d945d352ad8daa19a433e86790ce21b341ac832d048a2e9e5d385ad03e234da955ce130d9a09341b48e0f18ea0b846a552a786f20e4c36a86cd0da20e8c1ca8c75254e384c954c24d07b54a9e334867d0cf21b34704913d05162e9c70781f11a6e16b412d8e1286f30de4952c3a325371b343068d4aa36b1e943e4884321dd0de69078379072619f4338874707364a6c0f691b504760d845e2927b06ea2fcc18e8691254546d690782890cfa19c48da529ba41e0a2433e8671253646d61ad860d23694a6e33e929b06ca44f45e2529ba41e1d1c36a86690cf21b4494d8b6d178a0dd45f98691254a07c45f285ad04b60f6a952c31d25471e943e488430d794a6e334867d0cf219c41b08369049216b43088c648e8f19a433e86790ce21b345fa835b06c208ec12485ad0c2234da186c6d50cd219f433886cd06fe0e041868309060609bc3a28bf5174e0d94197832d0e8e49cc907835a8e8f19f433886cd1c2a3ad494d83bf037e0d748d0823901451d163a38745173e356c709929d84b2094c707828b1c111d161448e151aea4a746d4920f1bf238d40d4929f1ba201740a0874b0ea2211441487450f06047c8d9803f1ce608f4729529d85220a34729824f1d451d1e94e8e151c6a03743a3520f8376483a3a3d2a100b60a2403187230e4a2114423877d0e8e46cc739811f1b520a441468e5304723a8a08fc0790d9e4a7c6e8811f02f605d40bb80bf0036025a94fc0790d9e4a7a950c0790d9e00c40198da91ba24a7e080818d02ed4a7602d80730d9a3ad45cf929b077e06940df8de11c3a381c06e81410ea220a439f80bb2483125c920529b9c2649ee1b4836f16d92e7e75a86cd037a49ec5cf83be9d6b0b5c16482e2973f06f490792730daa19a433e86710d9a3ad417983d107860cbc1ae8233174a18ec5cf92998c3e056a75ac1bd0daa1b4475a82d70e220f7a93dc1bd241e19f433886cd05b60b8c16b8711078649ec1ae52978d9a4a5616b9293894218fa425c84d1096464a948c747108e1c92947ce0d0bfa38628dbc0bf236d446688c8d5aa51b12d42218eeea5170b6c171928985ae4a1e3669285894e18fa941c6cd0c7d4a0625080d0a4ff0ac41598e68a4fb16d431d527b846618ea8d0c6cd077608cc8d05279892e497293bc6cd037e0d241e1527581d24922939c101230946fe05f80c5237d49c693892731b1a05f46c85273830605fc6dd52719b7a381c0c08d92a4df0b5c366871124db033431f47118d9a1c42731c3031cc547e613c80bb23f21e2a931c8450f11494692892631b3d49ae0188062a4cf1b3c89f8e92963f01ec1678283050e0a240ea8b1ea4cb02ec4b991b2a4af20d43c05253828237ba928c293051a3922911c76f23f720d439351d380be48ea1dec5fd1ced0b9e02e80bb2442051a171c0a30d9e0b9c92e82e30146474c173815b1d6a028c33c8671077a09542e88cb91dea19342db8a849cc70c748b4837e8e1721343d643bd85ce3ad4051815b0daa19e4338870b0ba20ef472b8e63244619342db82a51c9247ec92843bd877a0992911c07d0d9e1b3416782870056117c0668711877e0da41e143bd8d9e44fc77a92570c9a494c1de470b80be1c2c173815b1d6a0adc367825f227e395c6bd81d701be00d492b871105d2185c911471180be1e5c388872700c5495e144828b23b63a4a911c2230e2a1df28d1c03500c51c2e17382e30d9e1c2c387d13f1bf51c2e38582e71d6a028c0ad86cf227e1c3a701c0cd07851c3e7498e7700f60b3c14182870512009c0ea8e37230a038c0d48e1900e22c7c24d8ef08e17028c17191d305ce3ad4051815b0d9e19e4338870b0ba21c3c933913f1de932e6367913e8e1f1b3c92e470b85ce028c367925d1d6a097c19c825500e60b9c0ad82b70d9e1c2c14585b9a27e395a19cc0e301be357a173ceb50146056c1739265197217f419c80e301be16e412f8d5e8673056c65c85fd1c064994173849900ea3ad415b80a3067206a4385828b0e1d38fe3668c6d2446187c63a470f8b720954712470b83b6017c36682790f121e2c385870f0f261dfc8d182e48b7319e433885d124ce38fa19cc1db00be0adc3668b1f01760a2c39c873d0e161c443c9878123de46cc2dc85b7066e0ce41dd83c506ea0dbc176861f174e353418e9201a31e1aea65cce0324ca0b9c02f815b093201d475a82b71972476c9008e2b035202ec39e87110f02495c6b4825f04a63a6c72485b703ae088a92bc05f035202ec39e87110f021ce43858723242239240318255000e3a6c2db8222a48f14a474b5201a3b6495a65cce0324ca) (ReplayFast.packedGroup 6 0x18fc12f8ee30c9a3b7a16cc6cd05b2468631f8ee285b3126c9564175a41e1d1c6fc8e350352017475192990daa1b4c367817902ea009c01481010346468474882d9250e3b8c956848f0932117c76b52ad856201cc07180bb0c5e1cec75e864d108e3b7c3c5824904f2076c73942d99d463a4415892990d9e1b34067845f1dae0b6416a8e7306f2487a16ccea31d220ac403980e31dc60b6424c862f242b3af432682491dbd46869078df90352038c02e86cf074e0a1c14d8095019e0abc1688e5308ba3b8c76b8075093218bc9088ebd0c9a35d489bc25f1dbd2fd60db8eda973f0a1c7484747a41e1b543688b9f0e8e4a6436a867d0ce20d841ad822f241608ec1b482a525392e7e94c86d50cfa19c41e2929d173e0d841ad822f24164682315d26f1c2a18ac90a8b9f878a2fd45cf911c8f131e2489b82e4a42b1b4436a8d4124de3854315874787b64aaa315c62b1a82383c9378e15056a047c33e86710d9a0cdc1178e0b06b20da490a82d11c42381c1e3874718e94a763668b0b16aa0e6c589521580be383490b81db242a46ca315d26f1a82047c36a86d1253a0f6c315529d9c2a4a6436a86cd0da2482c94e92ad16162d541cd8b1306d20f5a956c6d525594a7670a86d5253a4ab6152823b1c254aae5fa8c00a53b1b349568b0aa5331b5403d8077055222f2315ce0724de382c02f8d411c1e385415a811f0d9a06ac1e380e31802245463a82e523a20e8c3cb848f106a1e0411392830c563882937cd410d9a3ad4171926f24da0efa937cd4105c61b54368926f07bd468611d82a49a83047c33e86710d9a4a7475a8d412342483c5d381bd0e220efc1ae82f504662d4431d92991691468608f929d0d9a46841dd92a587a2384a8d0c11f1a824a7475a86690ce21b448d082f507a2476c5a88e0d254a091411986cb1c3e2d242ed8b52a54b1b3470582b9243e16d430f863b2385468608f929d1d6a19a433e86790ce21b341df81bf23420d74126825b06da387c2d68a7b1516178454451a19d6a1b341df8e1d037e37840d280c51c0e08e412191a1241638246ad815b1c1a485c24d82bd2421350694e8eb50cd219f433c86710d9a2d5417a8d4b07760efc0de81bf255e35041ae529d940e19a433e86790ce21b3494e8e1525560bd45fa92a50736352c95783591a8308e412282331c3e16b46a085d51a6d4abe33486790d9a093412d836d1c3e16b46a685e11a6d4a96503929d1c2a4aac17a8bf505de19f433892af04660d6412d92a51c3d4abe366863b1c7e3882955d29d1c2a281c334867d0cf219c43668b5507360e8c5898aff06d22d441ac8239048a08cc70f85ad169217545a0529d940e19f433886cd241e4a74120836125562fd417a92ad96aa0e8c57f4bf58d9a2fd41ca83a318e92fd63668bf507362f12955c6790cd24a74126825b0b5a483c33e867104820d847298edf254a4aac2ce8be4a557281c16d8309254e0dfa952c6790cd2093412d85ad254a090433886cd162631941778c710baa4a6c63652a7879245ee8bd87aca54b0bd41ba8b51168217845a9529da41e281c33e86710d9a0d6c94e82f516aa4a9457f529d8cfa19c41ad8a070d9a4a745e28c75254b0e8c75e529d8cfa19c41ad8a070d9a3af41cd839517e94a6e94285d0973f0e7c5db4a8d84720d623dfd18f06391d1e3748e1c823f047c503474584fa1e3441a878123de0de62da8638861b06fc1ae411f8cfa19c4366830d0f5a21343ce83791d6a047c3a2920f174e0d7411987470c760b8a3a3cba704663ad436686690cf208e412285ad0c76056c94d8b9f0fba07c4695861f1a651d1608f8e1284df1a6c2ae86ee823f0de475a828923b6047c18687ad109a1e7436786cd0e2249dc0d281bd1c0e378470692171c3a09bc94e8d5b151a27c453283650ac6275c90887dc86f3047c1bc830d0f5a21343df87451d461d1c1268e5307924ab23a3c3791d791d1608f83791c2a483c6fc8289074e3a441378747061a1eb4426879d05160a346d4929f1ba203e43a287dd86060c7208fc379061a1eb4426879d05120cdc18487dd174e0e9c748826f023e39cc70bcebd04760904729828b1d45047e19b8ba705120e9c7488073241e37e475e811f05160a447518da904b235d470b81a51db638d49089291892e49ee65c8ed69c2f03ac9078df900f21b3c0bc80291c6a06a4908848f01a2117c1658bf39dae126477143a780f20e9a08fcebd00f20a24729831d04a609346ba8ea3023e36a41468e9103be0a1208fc0df2542483c6fc929f1ba203e48e99291023d2e9e3668eb516db06f41e147dd86120cdc1bc830d0f5a21343ce82890d9a38548ed83bb1c1a384c1b783d11c1e0a2c18e89d686f34a941bc43a7850a0a0c01380cb234d0de61bc8393061a1eb442688370f3a0a2436a867d0ce21b443ee8ba707362db41d38079241e0d6c5e283d705e60a0c74743a7851238341d3807b16f52e9e1bc839305121b344bf8747241e38341d38b7b83aa0a125b6c6690cf21b345b6836906da0d9463a8c7316f61a4435d831d0ba607b42d692aa96db19a433c86cd17ea2f1493d8375063a2fcc0f681f10d221aec5f285d30b591f761bc83930cfa19c418587dc861b19f4338830d07260de41c1830b06121f7618183a7241e1d1c1cd87dd16da08ec93d836117892db690786d50cfa)))) (q (q (ReplayFast.packedGroup 6 0x32c36682c30c7e3a72398d2df1c56037438a41458e62392495781bd034a016c0a280052542050415d9228828b1cc472492af034a031402d86cf028a05dc07b8af28e630354398531f80b6480a8d0c2bb05623a8a0a2c1bd034a0334065805b0d9a0514398871501760aec15e91a08e2b016c38a53119b264a7c6de473182b2047c06680cb0d9a03740708e391b2647cc9888e36828b05ec0ac811f034a016c06a814504e2480a0a2c0d51c924abc0de81a5019a016c04187330e6220d4423874f0e76051405d850505760af477185cd086136e696f8e49255e06f40d2805b1db638ec74b80dd00e60aec98f80bb0e721cf442288350ed61d3c6dc83c71d960904758531f8d9e37e2724d2af11be06f40d286cf1c9239fc76d8e3b25be3a5c7658073057608ec72f92111bf337e498ed13f1de137e606680cb0d9a12646fc8f06a63717f47784e4991be06f40d280cd0196031402d86cf1c924b947398e2924f24c5c98c8e69074e0a1c1448027005605dc22f817b1cee01d498d88470e62020c6cd92eb1cda0f1c15a91d0a6371cec3b680bb073a073298cc8df262e49e40de8e7325ca069402d80730576480a98bc0310066366c94f8dc4a563016c95852798d9e49e2724c0cd01961b347249315893618fc8de531385863a72988c5fd260d4bee1e382ec9c931b3c72492fb0b7208ec89f8ec28b731b3c2dc52fb837a392493d92df25f6499a980d13f1dad4bee0398e49255e069436782bb242244fc71b4e49a5be4abc0ac811f037a069403a92fb0bfa3a4471582c31d1e08ec9088e48a5f70cdc97d93010b9a4c3e733823b1da54c0606680cb0d9a08dc32181dd1ccd4bee03a92df255e06f40d280cd01961b346fc8ee31c823a7415d9210a55f237c0ac811f241e37b496f8def197237ec2fe8e052433033406590e98d9a37e62e6864291e715cc26048df837a483c0d280cb00b623cc8748de51bf237fc06e82bf0e1e237c98080bb0e7a20d43c080cb018a46cc11092191bdd237e90781bd21d237e415f8de501ba23cc33e867104360d840ac811f00b61b5436883db1be60f1c46f92aea1d3018487492fb01ba0ce471752fb91e6069497d82bf26154c3606580c52366088490c8e2aa617016c918880d0f0a0884008800715e543a647981a50196031402d92fb057e4c2c8749231101a1e148d9822124323a5a918c05b0e561d4c918530ba5f60afc47981a50196016c06e80d51b264a7c9758dbd1c5603e48d98b39028143a697d82bf11e6069406680cb00b61b3487488290e7e1e0c1108227001e16d405d86432613126c8de50e9a5f60afc479920f037a19f4338821b06c2056408f81a5019a032c02d86cd26124bf498588ef0c7e2fdc720861721d225ce4b98226a617033406586cd0dd24c1a984c7710ea24bec479920f037a19f4338821b06c2033406586cf0d9a2f8498286e91b724c1e31f8e40a5f723cc90781bd0cfa19c410d8361034a031402d86cf0d9a4a8471a8edb01ba018c39187270e52211441a88290e961dbc97e8141028a2f8407b855d25f54c1636786cd17c20e6c5d852fd8ee21d440d280c500b61b3c0a0814501ee155c97dc17702f6073a6dcc1a5018a016c3678141039a03dc97e48f3a5f6056408f81bd241e016c36a86cd0da237946fc80dd057e36e41ed92f9078e4abc47983a312354abe9078de5037a37e41e38dff0e1e069406586cd23a20a241d38def04e64abc60353038c7e38126dcd20f1b72363c0188dff0e1e06f46fc82bf1bca03740d2805b01964c0490147158e2a1ce26dcd20f1bfe1c3c0de8df9057e379406e81a500b6032c98080bb0e722114391929f247636e2980c07300de37bc97fd2eb1b1d1c3e36784970e1d4bee0de80cb018a016c367833b254238d406e80630e461c9442288470e721cc497d80ad05660ae47518e91074e4bac14382891b52009c04192fd82f605da97dc1bd1c6a037476d81a500b61b3c89f8ed700ea125c05d52f99d460cec6f94b6d8d9a0b245b652f7a44a1d6a3c8c80d0f214bd60df8358a5e7393474591fd80f647f2978c34924154bbe9778e20a5b7077c96d52ef86f63a723e7c8350f9d4bb61628e68a5d701dc14c8282a5d30b2c31f52e7a49e02ea972c0dd1c514b8e07d80f91c16483c6f652e19d160dec75151d78d9a475a96fc07b25714b7695d83cc9b4f05ec0bf91b91b4d4b6e03d829705094b6691181cca53719e433886cd25354b5e8fd8732a5ab03f40a052d389b2155c29652d18aae3472967c6cd259b06f4965c2c9077d4b260398276a58f469c08081a2a58b0e6c1e452c388fe3bea960c84f0f5f21243d752bf80b603740d481cd028248943b7478f90521e3a95ec7eb0f7a1cda8dcc07701d60a7c8dc52bb90761f0a38dc71b0fd54ae60f282cd050d4ade4eb92b5949e046c4d152b3901a1c5a957d20f0d9a033431f8dff0dd23812956c0bb2397472c0325299803601140d181768e3b1c743f9526f89a215da905c6cd07a20eea8b8c6910d75350642787fd90921ff23d6d1710f5920ee41e883a8fdf1d0405d47479c2a483c6fc462ba41e384a16cc8490fdd05d6181831e823f1b3c366811f1a8249bc94c862b241e1d1c7518df900ba38d407181a902ea032c0668edb05b23a44143920b0056077c739845f1ca60acc76b8075092e18bc9088ebd1aea) (ReplayFast.packedGroup 6 0x1b540df83db1d4e088419b92af0dd249ac3cd8e370a521882957c5b50936069406680cb018a3b5c7488ea30a520a1c141802b051210cc17485050c3e15ba935c6e90f360f1c93586208f3701c424d86cf0d9a317c3cd926b8a523aa2893c6d10daa01a40df83db093605140d280cb018a1b347058e151c0e383c70686e9078e0a1c48d81d50f353ba636886d500d206fc6cb83db093605140d28073224e382c70a8e071c1e076c1e3879a9b2f126c38781450d9e365c08f8e0b1dd244fc9474ee9828a069406680cb018a016c14392eb005607546c8806f1b733ba47534d9789361c3c03481bf034a032c062805b00e202ec39e873f106a20a43c0880b224e477c6cb8e291c6a38dc71586e90a520a1c2b78027261a141419b81529b2f126c38781a500b601c405d912723be1cfc414880b0e722114391872f00d206fc06580c524d61ba46cb85291d260a0c97582891b7236aa935c07101960314748828325d60a246dc8da89b2f1c3c0d280cd017e15ac2b885731b2e48a62678e949b2f051406586d50da61b3c36692eb25b6067c56f817f2346365a8efc0cd01960314367843f08be00ac1439266a24f126c38781a500b601c405d873b108e1f5c3c58069037e1b3c89f8071093630c47398b9f1dae14a43a5c5fd0e9530c636686e906f617e461846158d9e185471a4da78bfa305a387c069037e051406586cf01ba037c06a80e11c0e38d471d8e411c5e364c71c92eb23e638ac30ace3706f617f42948c1680d301a40a281a50196031402d8de11bda37fc03886150e1e369c6f7828700561c2470282c1224e3a9c06f80d525fe37ca893c0cd1dd316d42164ea7a3be088a6d3c069019a032c366930300d237b415c8dff0e1e18540a28de100e2069402d8cb91bf614a42fe8de501ba02ec39d88470f161f5c3a5c2790c26113a30ac0cb018a07540ed82871bdd01a63a5861500d238d25dfc0cb0c7d237e2fe8e908f370b0402d80df01761ce439e8845106a1e4c3c082ed0446185c2da8e3e8e13033406592828c2b01a40a28e070e12033406586cd1c660f4430a93068f330a1c71546158c2a0b8a384c70900d2033406586cd07760cdc3cc82c1260d1e6602d81a5261a1e14406875325a91d2e1c9926a8e1301a471446218d9e1b349828395073e306a112c6cf0d9a2efc62f83a317f501a6957926b00d2089446f8337241639c2112d26b019a032c366863f05c501a606e805b0e124bf4034876f0ee220d441487270e9e1e0439f879900c6069402d80050286141406680cb00b6089497982b923de12b62da8430844b00c40038003005e03740d280cd0196016c36682b30f360bb405d822302f6188431f84ac80d31c2406e81a500b6074c0e6817b00d21d2c3a8884510521c8c3c9873f0f06018c0178003000e00c401b879b1d6215cc112479b834a033405f80cb018a1b3415982e505da02ec11182890c42025c31f8db6844b02fc0628da31d4e48a47564069834a03740e6817b03a64bf436886cd044a0cdc1dd86d50e120f7c0a280bf018a016c893807101fa05fc97281430f2e1e6c6d38835101a3ac46d88e5f0e4e1d04159804f0132018c03480bb006e12ac9618ee8a24f382470e8da7028603dc07c8dbb00a6449a97ec70901ba05140d280cb018a016c8d187230e4e211441a874b0ede1e5c0e981cd25ca383c15982e505120a2c1418e0ca5cb05ec0d280fd02fa05fc0a18da71d6236c46ec82b305ca0a248df4da78d9e1b342ab855d14d51c26112833701ba05140d280cd00b6482c7098ecb00e203f46d38e51006a075c8d18723108a1c243a5801702860f848ddc5050855369e0a28e1300e203740d2805b25b6369c74791bb057202ec24b8cb91d85468e02d91a2a5c747ec3cb52af8d9a0f1446f8337077649aa5cfc0cb018a07540ed8b9ea4d704fc0a281c0a45311fc04c4dc581ba2bce02d806891bf03740a281a500b6237c1128e0b00e24b543a58751108a20a4391873f15e602ec6e291a31c89371606e80bf018a016c031802f0062366c8dc80971cda0a6c93f4db9806248a2579d2791cfd089606e8145034a48d45798e0f044a382496d8db91c19089606e8145034a0334065805b0d9a075c985923105822034710878504492bce0d2923515e6037402d92d50e9621143918dc524d6368a91ac0dd05664c2a6e2c05b034a4b543a888290f061d2c422872301ba033406586cd1b8a4c2c03182c1000e00d47248225844a16d4321522982fe020a724ce9d25b6399a6e2c1a501ba36e615c930a91bf237c36a86d3028a067c579c05b034a2bcc96a874b108a1c8c3a888290f0603740d280cd0196016c366930b00c60acc15c82c1000e00d4979822525d616d43218e9c95e703740a281a501964c2c15982b91c1e4bac70648df828a05ec0d2805b0d9e382c03880fd25aa1d3c41a875b02ce49742948e7e828b069406680cb018a1b3c33e8671241e06f446f92af1c9205141b092e51ce639fc7149317263239a41d382870512009c015817708be05ec73b807515e60f1c9828e6d25fa4bac4148d9b0e6a020a579d31725ca073495f877125c620a46e28735253e020c6cd4145819a032c36692df1b721cc498a81448e6301cc03a9266828b4b7c72492af037a069402d81451d2238ac06e8af301761cf43988835000a48d2579d2df019a)) (q (ReplayFast.packedGroup 6 0x5140b280d501c201a46c88e1b23e618fc8e4406982ca037c06e80691c5e18548ec8e328c2b059406e80d51b26038471c91f300d24b7c71587091c82185471d416580d2033406586cf02ca44fc87491c8851f38141478ee29bf31ba42fb8d14851f03f41bd816a82cb01a496f81650e12032c066827b02b60af414791d91d1d05963848069051e37e40b2814525be485c0d2805b017643c48ec81bf02b6051403492df242e069402d80bb0e76211c3eb81650d9e46bc89f91dd002603f471f8dfaa3bb46bc367913f028a01a496f9217034a016c05d873d106a1d3c39d88470fae05946fb92150a0a477471f8ec2a3bb03341f0842aa35f01a496f8e8ea1e31cec42387d70f161d6490b81a5019a02fc36790f102d2059c00991af06f63b8c89f8e3f1dad46be39f882910161cec42387d71d22499c7158e971d3a112c37484610ad615c42b984c91d2943c60d280bf018a1b3c0bd90f1235e477471a913f02fa05fc76b8dd11b5217f4026844f08c202628eec6cf0d9a0dec60d8c17227e46fe374931aa35f390477191af06f60a240b5801104ed43c636786cd1d223a5c74e8ee98dd229aa3a1c7430175188e1bd85fd05d6188a6eccdff0a5237ea2dccf070a52479213dc27b05760af48748ee284f74b7c74890e918e9070663a926a82cb051403492df242e069402d86cd248e37e40b281c11bb2056c15e80bb0e721cf442288350ed61d3c13d85b91bfe43c471d45b984f601a496f9247028a05940e08dd902b60af46fc9217034a1b3c294913f1c6e47746fd427b828a01a496f92171bf2069402d924702ca07046ec815b057a02ec39d88470f161b3c0bd815f04f6057c0bd814500d24b7c90b828f1bf2069402d924702ca07046ec815b057a02ec39d88470f161b3c294913f1c6e05f40bf8dd51b5646e48df82890b71376690c806882cb01a46fc92df248e051490b81a500b61b3c0df92ab06f60aec05d8dd90e76211c3ac878b0e120594008827704fa0a249578ee91e0d4abe0a2806925be485c0d2805b01761cfc41487bb051e02fc065852923ca1ba41d483c505f937e606680cb0d9e4a0c9848df89bb305ec03492df248e06fc95582bb06f6051490b81a500b61b3c05d873b108e1e2c38492af1e0e09ee71d913f02fa05fc7788dd91b6217f48df828904f54abe955837b0a52479437486cd14194aae3678edb227e14a476b5247a48e499a93dc619183149ae74882bd1dc543c60e690f125a916e60a2806925be485c13b827b03b2399c2fe85b8a4731404292521580b6050a8e4c06925be051488ec11f251e388271fc5fd08a1385e0bf8e9715bf1b3c36686e90a522b7a63ac2bb262530068fd87e4851f01a406680cb051e300475190e90145300614780cd01961b3460092390c7e3ae2600c06925be0a3c74582bb028a383c1bd9217034a0334065805b0d9e02ec39d88470eb21e2c3eb913f1d520bac8748eb90bfa188e13d861308990bae15d837b002600540b5844904f90a3e06680cb0d9a18fc1758e4100b6051403482eb01464b7c8de8e35051e17e4715428fa42e047c71581a50d9e0dec88e86e9263a126405d873b108e1e2c147827a85d701a406680cb0d9a18fc05182eb0c460f1c90a8ee28c4701a406686cd019618fc05186d10daa0f6c1758e1725be46f40a29217034a016c3678c750c46388474e92ef239a2fec60082a923a247242238f0123e63be2311c14500d24b7c90b81a500b6188a63ac14500d24b7c90b81a500b63b8c311d1d10d9a186c3118c749c2f033436680cb0c7e01a496f8e171dc63a44326828b1dbe08fc7294e1785c2033436680cb0c7e01a496f81451c2e300495592ef046638fa70bc2e1019a1b34065863f00d24b7c70b8c070c323a74145930e9c2f033436680cb0c7e051403492df25de09cc3268e9b04923a3a175c6d10daa01a406686cd019618fc05183db25be0bac70b8c79180631c41398e9d1d221ba474b4e17a5be0f1c70b8e9085d701a496f80cd0d9a032c31f80a3237a1b4436a83db028a069402d926b242e1b341758c79180631c431392ef1dc549ae1e38ee324d6126493d526b828a01a496f9217034a016c31751e18e7202ea8e6c3c706f62c128ded1a1056a3a42034c0cd01961b3431f8068a24f485c70681db1d4d1e6606580c503aa076c3cc4d97a39a0bb2387c37b182901a603481bf0e1e1e6e3cd82c1058639ca3cdce87057e3b8a387c70f00d206fc0a281a50196031402d879b1d0e38847208ee31e0e46f403880bb0e72211439187751b2e3a74143828303aa077c1448e67006a3a9c03381f50b6a166c2ec8ed31e161b242fa4d97828a388403881a500b646f405d873b108e1e2c3ac80bf0d9e0dec0ed8277051246bc8f081688f371c3c03481bf028a1b3c3cd8e7f1db638746cb8e9706f6449c8efc4992639449e6cb8e9703b6051470e8071034a016c36780bb0e76211c3c5827d1dd317f498e4d97828a387403881a5019a032c062805b0d9e0a1c01581d508be3bc424c8db88f371c3c03481bf0daa1b3c36686d11b2e0f6c774912723be1e6c7148e731cee39b4374926a973f0f1c62f479b8f361b4436a81bf07b6032c06286cf0d9a07540eb8b9f050e4bcc3748e2b1d2649ae1e3852918bd1e6e24d81a500b601c405d873f1052202c39e88350f021ce442287930da2) (q (ReplayFast.packedGroup 6 0x306c999c6e91de14cc625486d30d9e1b3499186e90ad612c42258cb124ce1d1424453239de23a5c225874508ce36c26fcc05b02ba129c247807103621e6c05d932d00d21cec42387590e7e20a440586cf227e37e439e88350f020f84009801502d60dec9918505085e16d411153238362123c06780c9043a4cac6ff8e97050e1444991532d8e76211c3c58759036201c48f28e4905d64cb26fcc6cf0d9a39fc73b8df91d0d0516367913f0e76211c3eb815d0d9a4ca49968145265f1ba464841458362123c06780c902ba01c40a2532d8e76211c3eb87590362123c06180c902ba01c48f28e4908960dec230846308ce05a47768db702f6014404c4145828a3bc471f8e96a6571ba42b753298e7221143919276a64f185c68b470f89521b44369858102ba1b3c7838e411c9215cc38753259b521d147485323804e0542990c17f10b94c6e05d922102854c663669216a62b056436681a7243638d41aa83c2a6271b3c987c07d08bd4c1616380d0a5fb36bc3a28e94a5e73a743a28db6a5d710dc25d52e98d9a4ba28eec6cd23b94b961639282a50f18e4878c05b21e108760d88071043949de02d800900cd392639e88350f023a7403d92b91d0e0e4c3cd806900b6392416281d7050e088401383370676053c70251dd85aa18fa8d7c33b26153b9615a82bf1cd9087607e833b05cd0576367913f043a057406e8e3a8e8b0b14975415d843a3bc40ae8edb0e8a0874171862380d21b3416492f3077d11060d38e3a82bb1d1410e8f07093201c402d81b1058602ec39d88470eb21e2c3eb815d25be188c74b415d8e8a0874783849900e206c402d82c301761cec423878b1cfe057474b85fd06f6076c13e415d843a1d14783849900e206c402d82c301760574758864900f60b0c3178289050a077c14a8e5e82bb01ec39d88470e1a1ce4422872f043a01c402d82c525d60a0c1438db10512075401883a9010611040ae80169dc70cdc1e147bb80fa1eea618c3e701d612323ddc49d01e6034210ec6cf227e08723dcc15b1dc50ea60188086843b14a43dc93050a5208747498745186108763dc82af0e8a14a477c9309036601c402d82cf058a3b5c75486e901be02ec39f88290f76087494383a8843b1d14984807103661ee4157805b0a520b1475480df01761cec423870d018e4ae473b8ef9059e3b5c37480cf235e058c8ee85b5222a3b9401b8431085a14141f08017043a14441738dd8a3bb02ec3a0880d1056192431947b9a35e1d142948ef9261206cc038806900b61b343dc8e93057a4bf48ee8ed707860cdc98380bb0e761cf442388350f161d3c3c092e524ed477674986cd06f61ba448880d101e64772983c0dd1c6d4bf624f91aea50f0f1c71b47b98e8a14a477c9309036601c494387b926054a1e06f80d51d524bac6d551af8e8a14a494392fd1d2646bc982ceb51dad4bf6984807103663bbc070805b055e02ec3a0880d10563be416782c51dae3aa4374864f0c62181c31752878a523bbc07087451df24c240d9807100d2016c36692fd26063a4c15e80bb0e761cf442388350f161d3c3c09277250e3b5c1e1833725c94a1e77c837b0dd23bbc36986cd0da2160471b8573184149de15e80690d9a39dc93b8ed707860cdc94352779cee076c15e807106f649dc13b530380b601ec95c82871cee00ac0ea82c11b714bf62948eef01c21d1477c9309036601c4034805b0d9a1ee474982bd01761cf441a8781235e4aac1e18337250e39dc1a38ec2a50f016c8d951af8a5230c66188ef88f7303243a285291df24c240d9807100d2016c36692b9050e39dc01381d5058202ec39e88350f02088419b814f0786376419d8ed68e8b1b3c89f87b9235e01c402d86cd1de24a1c25092fd055e0b2c16a82d705a23ac473f8edb1d2e037c0ed81b12606111c3a2530389424bfe02d92af8d9a4aba97ed219250f1ee4778807100b61b3477d80e109224a1c06782af05aa0b5c1688e7f1db63a5c0ed81b1255d4bce1e88ecaa5cb0d5496a8dd8828b016c95c82871cfe077c15f81451cbd1ee694382d725564a1c29481b3235e01c4367913f05a20b5416582af019e016c7498ea91cee037c0ed86cd0c7216d41118ea70f02158c41a8c350f1a1ee413b82e1075112f63f084bca55f0de475352778c0e09f28eecea91d260e4c36a86d101da38dc1ed91cd9b560aa48e5c28d2399472636a807b05060a1c06881df239546be0b0815f02c647748d7927705ae472476d52779bfe01a436691c91db60f0c1df8337078a4afc71d521989424a0a8d7d1af24320b5c9555219a43246bc29491dd02c6057c03486cd1bb23b5c16b83c3077e0cdc1e292bf1c6d47760b091dd23923b6c16b92771d95499677d807109224abc74b82b924c94abe77d849100e201ec1418b1f05ea3ac28e4c0710d9a0dec74b807b25720b448e482871cfe3bc40ea82bf255e4b0e9498efaa55f016c36680e1092249f475351dda35e4aac16b91dca4d7129431f51dd8a52477490cc4a52505477676b82d723b9485e16b863ea3bb49dc76151af8a52058403886cd06f6491c03d92b905a20a1c0ea91c9252646ba8e5c0ed0559472603d82d1050e00ac36784a508bd46be02d86cd1dde39dc25380e109260afc32190f18b6a3a9a874c4a10c2b1b340b2c2d10c7d051605d8035239501a636680cb019a) (ReplayFast.packedGroup 6 0x12cc225525d8d9e1b3432786e91a2d36e60a2837902ba1b3c3668ea31d7244fc7548eb10dd24c9c0d8807100b60b0c05d8741101a20ac39f882910161cec42387d70e722114391815d0dd215ac31984b7096a36e21bcd28906f2476625391dc86f3188c8ec84a700e21b341bc8e730c2a0acc6fb8e9086f301c402d91d9056a02ec39d88470fae1d6439c88450e46129c0ae86cf0d9a18e41bc837b17e605ac60c8013002212cc878844b24b90de636684a70c7218fc16883790b8210ec74d51d9828a01c43668ea30362129c30a91dd1d1639b47728df783b64a1a6d3c64f12990de603886cd1cd20de499a4d0d9dae17f46884bf382ba01c402d8bf2929b1b3c3668d171a221894686470f9d464bb475c427ba4fe0ae4736414582ba01a436786cd028a4b7c163827b091e4ca494193090e1e1ee477d80f301a22554313894c8e1f4c24387427b828a0b1c0348df704f6051416392df02ba01c40ac806900b61b5436986cf0d9a369c1df83c3078a0cdc1aa92d52506056c97282bd01761cf441a874f23b203cc3dd80d100ee25340cf85fd113e38dc0bf8daaa5cb01a474a8e2b1bde03cc07e80d1257e01dc0bf8d9ea5ab01c402d91df24520af405d873d106a1d3c24f91d980b64b546fe4da784f6051416392df02ba01a498a928325ca369c8ec932ca5cb3b643dc80f30f764b9406851d98d9e0dec97688ff23b14cb636786cd1d3a3a4474a86e901e625540685315894e477c91491bf26071194976c6cf0d9a0dec3748c1aa453129c24f8f00a3bf127c74a51d981a203cc780427b828a0b1c034827b1bef06c498a427b84f6051403486cd058e0f0c1aa833723b20e4c91492df1bee477a13dd229028a09ec8ee8da71db54b9646f8ed69b4f4b7c387c15d08cb1b3c74b8f07227e0dec6d38ef084f701c402d9229028a0b1c13d80bb0e76211c3eb92df02ba1b3c97284650e7e20a4405814525be057436786cd0e1e1ba460d856b06f615cc71552e5a4524b940a2492788ce249a914c145058e4b7c03486cd24520e4c1e191d9262a0cdc1aa84a702b637de038805b1d1e0af405d873d106a1d3c96a8df6a453188c0a292df094e07040ae807100b61b3c05d873b108e1f5c91484659d221ee489f8ed70bfa11942275229828a4b7c25381c100e2016c05d815d0d9e1b349968cff1d2e0dec60b927b183533fe96f86cf0d9a1ba460d8d1506f617dc9334bf382d600140334623836206cc76d414580d20514311848f26524ba4164815b2612126477d87bb1de1188e0a2815d17e6188c974815b059201a436683bf07a21b3c763913f01e63b0c068807b129a17f4747462397e6051416486cd02ba1b4c36786d1095216043118e291cfe15cc6818cff0c7e340430c815a8c47110416486cd0726188c8efc63f0f712fce5f98145059201a436683bf07a2127c7634bf388820514253815b059201a436683bf07a239c4311ce49095201a436682c907860cdc36986d10b022fcc3114e4980d21b3416483bf07a238ca5f9c07100b60b040ae86cf0d9a15cc6818cff0c4a25ce4b980ba888306cc220474b857246ca0a2c6cf1c92051424792e9227e2fca0a2ce491db605147248ed901e639cc0ae807100d2016c36781b323be4ba43cd87b901761cec423878b0fae44fc76b88df01a20b1474881db0e95237e367807b11be25328efc1451c9246fe24f8ed89c93392436791bf2612477c78351bf891e4ba2724c14502ba01a436786cd26624ba47248e7f1cf63a1c37480f318362554068837b25d939260d8807100b6051499892e90f3602ec39f88291016057436786cd227e3924914837b182e46fc60d52298d9e44fc0d8807100d24cf49149267058a4c0a99ecefb1d2e4cee0799276a45306c40ae80690d9e1b3437489550ad615c499d80d1058a48a299dc1590daa1b4c07980eb25fa38e40cf933982fe2b7a724c1b100e2016c05d873b108e1f5c3c5875902ba1b3c7808e4923ca03cc1bd81db05d6112c47f816904ee1184040817b051202746db5331836205140ae807100b61b3c36684a70f3602ec39c88450e46127c77d8f010dd2306c1bd8e9525b6468c72d532f8bf6305a93ec6cd24f94c8e42387d6a4ef01ec16280d09bf301f422e4db9a4ee112a0a2c15d00e2016c367814526524c8c76d8e73036644fc76b92e90f361ee405d873b108e1f5c6dc8df8a6531b3c249849126394c8e0d8814502ba01c402d92e90f3602ec39f882910164c8c73f8e870dd215ac2b98e28a6471b3c89f80710362016c05d873b108e1f5c0ae86cd26464ca4998837b18364cbc0d8807102ba1cec423875906f605ac07b8069051e4cde2888150a6631cfc414880b0e76211c3eb81b102ba01c49988e48a65301c40d8805b1b730f8400a8db8a6471b3c89f873b108e1f5c0ae80710d9a4ca4991837b18361c3c997ce3f26654c8e367913f0e76211c3eb815d00e21b34724932f26454c9e9938d14a66b016c05d8739108a1c8c03380071d4d05160ae807100b61b3c06480cf091e051476d81b3227e129c76b879b0f7202ec39c873b108a211c397878b0fae37e40048015266a1d2c74853358e8a0a0c6d4828908ce021a6fcce3f08963a4423387451b510516247815d00e2016c36786cd0362129c3cd80bb0e761cfc42388290fae202c89f8145265a37e4998837b1c7e))))) (q (q (q (ReplayFast.packedGroup 6 0xef46d487b900ee47cc76b85fd093e03441778b350c1a34421dec37904da05740a293030d9e44fc0ae837906f6051460b85fb1df10de600480df242601a40ae800901be0354070814504ee4c941bc92df058e3a5c24f932c86f3002406a80e1028a4bcc034815d01a61b3c33e86790ce21b341bc933d0dd234544aa80d105e6345c10e861706b2343c12d85d086f3057400480df01aa03840a2849f04ef3ab476c8f0125fa4bb477d4145828a128497480090383037c90941458012038406a80df01a601a47568daf059601dc033c4a701a100260a2806705c6019c004848f2631019e004815d0d9e1b3403381c1261209dc1bd8c171836189c783428f878e2fea13bc00903824c2476d41c180120704112c2d50d9a123c31f41c1801207049488eda83830894367815d00ce0dec0e080691cfe09dc5d8833b1bfe14440aa427786f60574367867d0ce20d641b48bfb078e38ea112c06706f6057436786cd183600242b38c13028a1b54368822507b60872112c67d0ce214441b041c1828a00240e084971d610876310822480cf002403393091e0e126404e4169878e089204ec6cf2639019e004801524ce125c74b4015891e1852004c145002a0b8c366801505ae0024033929323b239ea033c37900ce0ac403486cd002a0b5c1e18337001201c402d91b30f0a20343a080bb03664b0a033c3790012005416b929700d21b341e18337077e0f1402d8e9500f64ae48ed82871cf60a240ea82b3241100561bc8009028a0574038805b0d9e188c03392df237a02ec39d88470eb21e2c3eb821d051e05a476c87b9227e3b5c46f85fd1c7e113c009801508c2059c13c817b05120a346d480ed013905a68de862300e21b3c1bd88ff02d605a41de801101f605ec13b8289051a0a2c9818ddf1b6e399c0298da6877b1b343678c1b182e49ec780428f843a0024311807100b60de40a2806725be46f405d873f1052202c0ae86cf0d9a3a747489315051e119437483bd1d36193468b43bd8b8a10c2147ce9d02ba14149958464843b0024311807100b60de40a2806725be46f405d873b108e1e2c3ac828f077a087476c43bd85aa00240ae80710d9e0dec47f816b02d2004407d817b04ee0a24146828b2432375c6d78e5b23ba014c0618096851f4b7c74a821d89424772033c0090c460de40ae807100b61b3c686879b01761ce439d873d108a211c41a87930eb21f5c3c0821d00ce3b6473987b9227e3b5c8f78e3f0b6a0f8c88a8ed480cf05743cd86cf06f6305c65c8067077a3a1a033c62300e205741bd816b01ee1b3c3668c1b00d2016c8d991ef066e019c0a7828e843b0024311807100b634343cd80bb0e7e20a4405873b108e1f5c0a2815d00d21b3c10e8ed9237e39cc748913f23923b5c06085ab222a3b541f1844b08c210c426485050ae215a476d45ab81761cec42387d70b6a16ac753421d8012188c038805b1a1a1e6c05d873f1052202c0a2815d00d208747438e691cf6127c73f91c90dd22fcc2b5421d8c4601c402d8d0d0f3602ec39c88450f260de40ae86cf0d9a2e7c67f8db9019e16d410e932700cf1b3c312861f00ce305a10ec21d08612e7e6868379028a057436a86cf0d9a1b4474e84650dd20f6c5cf8e2a9b7301ec05d8739108a1e4c4b98ea7066e0754310828505120b9267fc07b19fe0de26d3c0ed012d366e14282890c5d33fe1438cff05053436311814500e21b342538d0d2342369c6cd8df71ce5366e038805b01761cec423878b0eb2129c1bc815d0d9e0dec47f816b02d200440bd827705120a3414592ff1b35369e004862300e2051468691a1094e1b346fb8e7a9a1b129c68686151d2134366868623094e0de415a861524ce39a4038805b01761cec42387d7094e0574366863f0c72030487885ab899600542d54d9b9b36496c7224d0d86f2002473d8e951db20afc03d82d1050e0a0c0d88cff83aa0a2493f4379828a0de417183790012051494b8eac86f300240a28ead00e2016c75181b106f23ae416180bb0e7e20a4405849f1d463ae40d8815d00d23ac438786e91d1615ac8e48bf38ae22dee060911086f300240a28ead0942057436781c10c2a3a2c970932e80134ca400442eb86f60cec5d841c18d9e48da004c14506f20b8c1bc815d1b72070431183790f3636e40ae807100b600243dc8e7319fe193c6d3807b0b6a18bc753828916f500261bc879b00e2016c05d8739108a1e4c6dc815d0d9e1b34004864f1a2e3064033c39b05d900265f9807b06f21e6c038805b01761ce442287231b720bac8f28e870012019c21b8eed07ca10ac10ec5050a220874702400980e2016c05d873b108e1f5c3ac815d005e002400280070062112c0b3927f1b6e11840bd8289013d2fce1bc879b17e636e2175cdb906f2057492e81c1a5be070467f81b105d533fe36787b91d22193c89f8d0c85d701c402d80bb0e76211c3eb878b0eb21ce4422872325be0de40ae81590d9e119467f82eaa4bb188c367815d06f236e489f879b019e0324038805b24ba1ee476b864f1a2218bc2fe828905063a4292ec15d06f2033c0648bf3050e0a0c0ea828924fe3a1c92e8e7ea4ff01c402d80bb0e7a20d43c0815d23a2088419b862097e701c402d80bb0e76211c3eb878b0eb21ce4422872306f205740ac86cf08ca4974175d1e51d3a4bbc1758bf31832) (ReplayFast.packedGroup 6 0x514366875905ae4a120e0ccb9028a002408f80690d9e1b3413b92df05a60efc1e183c5066e0d5413885ab260e09ec03c91e302f207040bd80f7077a2e7c2fe815a84e3051413b80690d9a0b4c1e18355068e0efc96f86d50da218541ef86cf0c4201e4034817901ee478c0bd814524e61b341e18337077e0f14004811f0daa1b4c3688b9f03460af413a827102b628044d683bd012a16044fe8a09251a280a310c6cd250a1d6230ac14504ee01a436682d307860d1c1df86d50da218541ef86cf00f201a40bc80f723c605ec0a292730d9a0b4c1e18355066e0efc1e292df00b61cec5cf80c3091e01cc8f880bb1b7a00cc38a4615828a09dc22ec0690d9a0b4c1e183470012384a13bc1450cfa19c413b827b241e07041bcd2cf16da0f441ae427b81ba00247034277828a01a4367867d0ce21b3413b82af077e0f0c1e2833706f201e490791e302f20d740bd802701ee0f44143827b173d0de60a280690d9a0abc1df80091c160acc9528e0e84ef08940a282e304ee123c98c814484ef051413b8eb50d9e01e4034817901ee009c8f1817b241e051402d86cd077e0f0c14383c5066e2e7c03980bb0e721cf442288350ed61d3c0e681411bc909de11280091c1e38647058277092e387213bc0091c3201d40a2806900b61b3405d8b1f0e7a1d64706883505ae1e0492f83c2844b051400480690cfa19c436682c9077e0f0c1e8862b06b905163678145260200240a287471c2a09dc0e092a1023e01d422e8e7325be3a441bc85fd0f7208945fa931e88bb00240a2874717ea09dc0a28ea300123854367807900d205e40808dd10382474c39188450e720acc03a805b0176125c76d41458d9e44fc004811f08ba051496f8759241e255422e814525be1d64367807900d205e40808277038231d402d86151baa3a4c01980730e2a02ec9848ef08c2b11740a292df0eb21b3c03c806902f2040413b81c118ea016c03a86150fae02ea30ac009023e4b7c02d8739108a1c8c30a85fd2476371a30ac739108a1c8c02d923b1bbd0516004814504ee11743cd86150382483c3a8845d0f3609dc30a920f0cfa19c41b088df0c421f5e24b84991e0d18861d380750d9e01e4034817901ee0704907805b01761ce439e8845106a1c8c3a78bf30fae188498b80628c4301d402d80bb0e7a20d43c08739108a1e4c39782890012047c17491d10c2e188475382270886001c0eb833b010e37a414d8d8e8faf016c6f987d71cd9237e367807900d205e407b920f1a1a304a30ac0091c421d647078e191c1601d424c814501be01ec004811f00b602ec39c873d108a20d439187810c2a378419d89730442185c0ea8d9a8c2b037c004861501fe474c6dd461580d24cda22fc8df1c09117625391dd08ba09dc253861503824a0c1688ee500b6117c73493171cfe01cc93c920288bf09dc2538615241e070494182d11dca30c46d38cff08bd369e366863899ff076c039805b0b6a43c48f784970f0a37fc406833b246130c68d78dee8c2b002470c80090c2a1eee70685fb023d1d4673b845fa35e37ea22ec00902890de68d091bd1d1509de004811f0d9e1c3c13b87b906f217f4980437984ee0de41628e9084ef1c3c03486d30d9e09dc3a892df058e1cec3dd8759095201f422e845f18624c123a8c6cf227e1c3c3cd827700d219f43388cff241e1cec1b087509827016c7028e9d1d0e06d419d91e917e51d4616286cf00f201a40bc80f7241e002408f805b0d9a05146098d0d24ce027473b8dfb03b61ba419d81410ea220a43c18bf70c2e08a2686c6cf00f201a40bc80f7241e002408f805b00ea12642fe8e691bde0cec0a0875110521cfc05d80dd1c55304e00481450d9e01e4034817901ee483c02d8e9d1e0e2fcc03993090ea220a439f8c13017533fe034875900f60b141418c1b85ee0342609c0dd1c811cee36a86d30d9e1cea3acc009223909de004811f0d9e1d6413b92df2452477c2fe913f093e3bba5cfcdef257e38aa3ddc009023e01a470d8e210f764a3a13bc0090eb2051406780c90e1e01a4367879b173e483c0bc802701ee0a1c89f8277093e16aa5cfc49f1c351d6606780c90e1e002403486cf028a304c96f8c75173e483c0bc802702021d6489f85b525be31d4004814501c2123c08f805b0b8a306c03980bb0e721d04422880d0e4620ac67f85fd013a3bd4374864b0c6533fe070805b1bbe3c2c019843b00c9306e3668e9d1d2e3a6c374864b0876329a609c009028a1c3c3cd80e1019e032403486cf173e483c0bc802701ee0a1c89f8277891e002408f805b04ee01cc05d873d106a1d3c5f985fd1cee1f5c6fd4bf380b638143eb8e8684ef123c06780c900b609dc7348def00ea0cec05d922124a52e7e070848f019e0324004811f00b61b3c710913f251e386496d8745050601d47048d91051202ec01a8467249e021a4aac1b51c0a37ec46fc5fd1bdd1f5e19d81408eb319f4338823704820d6a39dc07923c605e4080856701a11c3e36682cb250916ae06e80e11c71159e07581a2877b12849744379801201a43678e151d22057603c815c84ef002403486cf1c323a4c0aed23d02f105160da81b91bfe483c70e40098012037406f8e2f028a002406e8e48828b002406f815d028a0de413b870f1d6109de1bc806902ba002406f80d501c2051413b80d30d9e)) (q (ReplayFast.packedGroup 6 0x21143f08793078e00246ad85ab25f616e4710825f0c9a387a2dcc05f0d9a128431f863905a216d489345ab9c3a381c07180091ab6386408f86d30d9e1b4470d85810ae6315c22191230cae097c70f4015813a005476b85b90b55188e0eb80e709220acc02f92ae8b7339cc03886231db6125c2948ebd001235d4334867904a616e43158ed50b6243a47298ea3001235d436a86cf1d220a941458b330b3e44da315c04b221916e675180091aea094c72981d70566017c3668ed901ce3a9c2da85b905a218ea2dccea301ce394c0048d751d220a2c3178657226d16ae0048d751db614a42d5825f1d7916ae3dc8ea30cf219c42e88edf0c9a2532232c2d10c85117e05d864f1b2d051630b8d0e81030a2c58340158da21b5404e83db002a02047548e37078e3bc40048d7b1df21b5436986cf0d9a1ba462f8c0702be2b1c921924d033d020604e801508ca1b4436a809d07b60054040882700121b3c3668d891abe44646c183c70dd2317a040c6d10daa0f6c369819f01021b54369819f08be1b441ed867d0ce2390471d852915be051410e927106c2011c07f8365026502061e385ab010236c40bf85f7158516ae3678f071b6e14a40bf8ac088bf00246c48d5f08be360a232ceb901023ac222ec05f04450a3e03d86d523fe0a0a040c6cf0d9a14a4774401581020b4403d82830512027477281b100e20a3c73b8ea91c6e017c1e380e3002a4742147c09d01020b44366926d0daa01ec1688283050e077c1568289002a1b4436a83db1dca06c4038828f08ba03a4033445d8012359c6af833900be0f1c8e8428f80121b4c36786cd0da235b47178eb101d214a406884a10b023ab42b98c57182a0e6c6814271819a2efa040c09d010200246bd86d50da20f6c71b827101d20114004806b1af509c67498ea90daa4732040c271010109ee39f80ba84e31b4436a809d07b609c413d8045221909ee36a86d30552067c13d837b051e11742948e3b239636c222ec6cf17f62c1c1e3828d1b250a3e3678e2f1b463ac40bf8529156d09ee3678e8b1b3e38ac74b817f078e14a4560427180121b3c6b48d6d1abe44641bd828e828b1b5433e86710da20d641eb821c810305144138080838303a492a40818da21b5404e83db0da612240cf86d505521b4c36786d10b0207041bd82710a522adc6058c1517f62c1c04081c91b25070636886d30b023a2c6cf8e2b1d2e3a5423383c70ae6310a0a2c0091ad20dec0e0409d813a031406580bf019a06940a28e151c32382c03a805f057e09ec88e8e2125b61d1414184991c123644144803b08ba09dc06b8e0688bb118423384cb1c3509ee06692e8828b051413d80091af60964761427b84f6027405f80cb018a16ac9228465003a0114143845c88cb02fc035445d8d9e18ac1bd85b908ca4bb455b845d1c8116e629485b91c7636c42fe817f157118ae74e8d9f1c2e38aa2d5c0090daa1b4c6c491191b06357c9768d690e8a067c22fd3391aa509ee384809c84e336c471d8efb02fe119c55a41c18da21b4c2c080090d9e44646c18d7f1abe15cc60a414580120baa04ec09d0012051204ec62b038201ec1628009013a35d43dc80ef01a209742d592ab237e3b7c325894c813b01c431581c100f60b1414182890e8a4b6c136867d0ce21b340d8873b04f609c41b085ab04ba117c77a8e771df23bbc04e864b0b6e1ba46a2445f8da6122422f87510e2a1c3c19d894d1cf6192c74147158d9a1c5493086250c2e2fda3a8ce8706761d422d5c6790ce216aa3a8c6cf1e024bcc2dc8467179d09ee004827b1af51cee079849f01a109c60e0807b058a09c4143427b8012362424c8d6700be09ea38ac6cf17be2fb42218bd08c57070425382c52505117e36984890d9e1b346ec8dfd1b1e119c6058cb107462f3a138c0270cfa19c4138427b8012359c6bf8d631aa60afc01d846701b609de9738086838300240e08277223a09ec175867d0ce20d84366837b08be39dc6fd8ef906764ccc5de445f86f619f433883610d9e18ac38a8c1708be17f419d8e868e2b18ac387c5291bb20cec73f462b86f61b3c5d88bb70a5218862fe8f0685d70bac6ba461595520e7c559427b84ee447433e867103820d847488e691bde3a7419d827a8b5709742e8427b8d9e1b3474b92470dd22f8213bc2770f76386213bc1c104ee129c1de82cb0cfa19c41b086d30d9e09ec07780d100ee12242d58ed725563b644938da88b571b3c1bd88dd11fe241447c8dd908860cec73b42eb84b23af213dc67d0ce20d8400486cf1ace35646ba911905d509de1de82cb0cfa19c41b080090da61b3c6b48e911d2639a46f780ef0676129c068807711da239c244844311c507060e0870f223a09ec288827688bb05fc6db427184e2053a13dc0090d9e35d46bd8d8906f617f488c8c1684ef19f4338815504e309641ac42258012357c0728d7e838300246b482591d1d05166ad82591c2502962948eca80d34a6c31d40098382051400480690d9a0b4c05241c1828a1174004c2250012051417181450d9a0b5c9354009801208940a282e3028a01a436682d7014b0efc1e183c5066e1b3c03c806902f203dc8f1817b241e070405292bf036e38ea052cde5035a37fa004c2250382029405a8145001201a402d86cd1c16383c138807b23b60b3c1438289077e0f0c0ea91c684e3) (q (ReplayFast.packedGroup 6 0x5a386c70d002d0ce606e805b06711c3e02f874a8e1303f402e91ea8df33ad438846f780f6454a37ac07b22891bce343914c8de3014c8a1445980fa116204fc077013d026e03b809a8b5b1a242d643318d1a0cc2199c68d0665116e03e845a850f01ec143428180f60a02141c07b050509fe03d827e850b01ec14246cb8d9a1be2311c6cd0ded188636686f28b731b3437845b38d9a1bd229dc6cf0a7514f6367853c8a7f1b3c29f45398d9e14e204cc0770131025e03b80968b631a242d945af8d1216ba2d5c6890b61140e3458502865f1a3419743358d1a0cd2196c68d0659150634386ca82e701e40b9417180f205c20bbc07902ed10fe367854080d310fc034444987da44a2222c0091af511060048d6c87bb00246b443d58012357a1dec2d725010de63c4827886734b64031428f8e0e1b8a111c727106a1e5c172860d05d9066e95a8b728333066c370819883830e2c152417982f205fc0be8f7282f33e6c0c08fec82b70ad407183c705c905163ca878a814b01c40b5827d0f1e1d72040c3dd0db60f52034c0150cfa19c4034920f06f101a600a82c90d9a01a41e180cd24161b3c33c8671014a020468a82eb04ba18fc68885d10672056a040c0a5023e00540348080814b0054034920b1c260054034920b05921b341e182eb019a1b3c33c8671014a097431f8144814b0054040d20b014901a600a82c90cfa19c4366808106ba06fc1df806905ea476a034c179002a02040e08223023e0b2436786790ce21b34127825d00d217440ad828f0a5234544a683398c3e342a147ce7f1d2e36c472f8f0505720a442db921e838319c433e835d038200540df91c484471b4c00a82c90d9a19c433e808106ba06fc1df86d10446381c70e8e0d223a36441de84891c3616042b98467181a09cc17a8b208447005416486cd0ce219f4040835d037e0efc11180c9051e38ac2fe863f23850a3e36a86d3033e1b3c1478529113e23fc0bf8d9f04e60bd445d428f81921b3431f8620844700540bc80ef0ce219f4040835d037e0b2406882231c5617f425391c2844b1ef43ef4223802a05e416486cd0ce219f4040835d037e0cdc36786790446097403481458ba2056c4a686190289088e16484410d9a0efc2948e7f0c4236c402f83bd01ae49920bcc2eb0103096419b808100121b3c88c8a64810305e400a92f1243601d404092db0e8a476c14482590012356c6af91191ac6354c07e803b02fe035c04181670e5e087642287568103005416486cd07a20efc06292f1243609640048d671ad20ae42fe80811b1105e600a92f1001209646ac40bba36609cc89c4015802a02ec1758179017e1c3c00a41798e1201e436a86d30d9e478c0bc810102d349340d140bb802a089405d80091af6091c73b82531cae075c76b8ee5241e37ec02e833b04421df442287930cfa19c41b08ea902b2047c36a86d107b638dc07183c7175e0b941398289074e3a4a05dc169048e097c129920f0b7201d40ac86cd01761d1c7398e351d463b7c72981a90566038c0eb821d234e032c0668edb25223a9c2da85b70c861ee210ec1d7056601d40ac811f005203dc0808dd1007e08747538223088a1d6210ec0750b6a16dc3dc84a7221e188c76c40bb8da21b541ed920f0b7219f4338836102d201d40ac811f1dca0874223844908860ce40da874f019602fc1478e2f1c52389419d8799261a1e1440687410e2e02ec06c931101f21cfa147c1b51dca483c2dc828f253e1cf407183c70176474439c8289108a49243b5817b03990a3e2d5828f0f020f1c92891d08f03368c7268e8b052200ec13b474fa41e16e4772833900f21b3c0bc80f702021d3c7148e251b7a0cec0eb803f04421d6600b92b30f091d3e367807902f204048f1817b036a3b9490785b90e7a038c1e391ec8e7b16e47368dcb1c9a4be40eb8b3b0ea10ce69078de51be637a40d580e3078e4744144828b074e37ba0b4c07502b2047c907807900121b5433e86710da235d46b68d59056a01740da83db0672357c39e83c7074e4ae4144836123a2111c0b4473d80ea483c0048d6d067235646af805d036a0f1c3ac8d5501f2360c24b80bb0e721cf442288350ed61d3c0e9814102860cdc2ab821c8eb300246b48d6d0daa4a7c6a982a9051a17ec94e475181f20502112c009044a09041218d708c43188474b473f807e005a175c0091ae1089600482eb002a483c33e867106c2089238ad22f1da5089611280ef0e1f01ac384c04700f21b5436986cf253101a636680688b73017402f8dec844b056408f920f00f2002436786cd1ace35ec6af8d5900be0afc03a81ab067602046c484990bfa35a41d392db0e8a0a246b18d5301ae00ec13b844317c21ba46c1408180ea017c00482cb077a35fc112849101761cf441a8781010208a40ea81db050e35a2040c2cb24f9005600480150102356c1238e128103005400485b9002a4b7c36a87090e1e0204123823d054a3b0c1bd86cf1d423b2c2948b0705163942040c70f06f61c2400a92df00121c54040823b1ae102060048d6d0daa1b3c6b182a501011c5600491188e1f005496f80091ad2091c7474709802a090c00482411ae116e66ba82471d7916ae07180d71b45027603d9102802b027400a8e150da21b541ed8e0b1dca384c7078e0701c6386403a81ab00be387492080bb0e72) (ReplayFast.packedGroup 6 0x3a5674a89770c1a22f274ac6010c0e22fa4b1c2f50551257e4af86090c0625da4afc95f0c02258a749c20505551c7e03b80790cbf196432f433f8d2e0cfa32cc6591fd206047cb465f8cbe40e219fc33f0d7a1c7c4214daf8d1a36ba748c4cf09113a2e271853e8fa31a5c184831f0fa20cfa743c18302fa3e323ccc79910a137b61c38dec9d071b841ef465f9fba060c7c3465982fa05fc7b74509918605020f5c6590cbe14220f4c1e903d61a122bbc7fd102215da73fc07305621fba73dcdd5071e026273bc0fd1c2939ce22d930f0a8e377a736c075092e1e2a734c2bf037248fa733c0eb0532026a72fc1bd02e1396e34c86ec9caf129c2184e53893e132a14bc2971ab13936024806a993f17942f08c9e9c93176c2ef85d71931212e42588369c8b119c2318f709c83359c8774d419a8214b271fc4a70b7138ee1f885b90b8e10b271cc64f1c6f17f45e84e358062119c0424e2f8a52112a715c053027138a62e682369c4b1c04371480b90161cca710d2d70105387e2fe86309c3b01ec16780d09c3703e407e8f609c3304348d24e178f820f2a70ac05d2635384e37e85b89c1f1acc3424e0d85f20e1c04782a8828b0ac417281452591382e15881d9051609e26ecc4a31bb13826187838d065d381e0de82cf0771381628984189bff03ac04d4dfd8aaa02540d14dfb85920f0a6fbc26f1be715dc6f7c77710a937b617a83de9bd308141964de58e061b8a6f0c54b0dc5377e271853a827b04040b84137827a006c09b4dd987da10b2210c0950559105e20b801f08413756076809a9ba319cc2d64dcb8d0216aa299c5610a65371e26a82d909dd36f626e85029b770e6c1c04db984260cca6dbc40f0a0536c61c2820d066936be1c286e29b530c3c1984da7881e16aa6d1c7b10f4205d26cdc7f10f61365e16c855d1b2720442ba4d918b2600b2297c55b0a5d363e03880751a1a135c8bc87fe9b130b3c1df4d839aea0c7a6bfc12d0a0535ee2c98591005935d632e86bc9ae3137429c4d6d8cea14e26b4c6890dc5359e95d83ca9ac704bc1994d5f85ae18f24b7c11b031125ae4b7860112d5356e385876087070c0c1c14d5983be0a026aac2f507ad354e038806f0392061a687c83b0d79343626b85308d971ab43654d0b80ea12643c54d038dc2121267fc3e5085532c6028809898eb37e498783e7223d317e85382b5219d1d4601c805d01ae317c3a88dc10e5d317e0c1808298af00dc06f843900c9310e2a781a29863011404c4c178596304e250863c981b138c29c4c0b8376041c0b84c078186030431f48ed810623b40e74bf7821a05c25fac3c703560ce25f9c1b5067605025f6c5a908352f8627185430a712f7e0b891c1021e14e25e8c28b03b220521a7c51102a60d3c8854bcf979e1eda2e5c5c70b961a125e7c60b09752efe2a986e2977b032c31e4bb785920bf21a7c345069e2ec61f883ef0d092ebe1c6832c973f15342424b738272154c0cf4b6d89ae14aa45cc1d7234622e41104b3b8ce61502599c30f06592c7e249878a960f0f94288910a95bf06fc0684ac38d5a2ae637e85b2956f00c421b847100ca4b5c0424ab587a20ee2559cdc123ed20a615c81db00e6017c91f925710512aa606a803100c526b62a886e292e703ac14f82fc8f1b076413c878d03e925560e787270e21253609a813d02060cb2493c05708310ef60df83bc920b054447cc029085523ce0e7808511db473c3b648e7980212ea471d223039d237e181837c91771f748b4837c913f11c4042484d863a1e7c3e083c89093050c8978710908f127c264484585461b8a41ec3e5083120d615985b70c9a44ec22e48338f1647da25ec78b097920c616b8640905f009c10c482d82864bdc0b3482b8e8218c240bc817077120a61108337077120960f08218903f47ec032481d894e444a40dc68d0d0e0dda40cc3bb07721ab440bc2d70b712056158926904f100fe01f860903e9203e1e283b8901b001c405d1fb00c520061f2841c86f301cc14581d906f11fe646180628fe71e041e543e987d60fa434247eb83661e2a3efc06311861c223ebc6fd0fab1ab42dc47d18f4e1e723c6c7790f191f363bb85748f93036401d82930f910d7e288842a86af0d5c33b835e8177017c05d437985620de23e4c06f245909de03782768f8f017c75347bd80be25ca3ddc1a924211ee607092ea8f6f124c47947a9856a4bea3a8c1a90ea11e960d492148f3706a491a43a980de0ea2031c05b00c5019602d80648443017c110408780de021a13cc07304f1059e038816682d701c40b5408380de020a226c075089908a602f8228844f017c113414780ba051a0a1c05d0285050602e8140889701d4225444f80ea113a042c06f01090226037808884fb01cc13e445180ea11423ccc83d10651e5641e88188f2720f43fc478f907a1ea23b1c8490ec51de641a87788e9320d43a4478b908a47823c4c84510491e1642287d48f031f243e3477d8f921eda3bdc7c90f491da63e487688eef205c40a4771902e20023b3c8170fe51d7640b87668eb320bc40f4757905e206a332c84d0cc91d3e3de882c8e971ef440747478f7a1faa3a2c7bd0fa11d06406882a8e7f203440e473d901a1dea39cc82910151c9e41487708e1b211c3864717908e1f32389c8470eed19964188664802f1c5c00b47118e26)))) (q (q (ReplayFast.packedGroup 6 0x4912921c0eb2485483e01c920ea34315548d05103820e440a714c2d51c5149b61cf91729cf703b473d4db186de36c21d4c0d5075148ce03886cf00ea48ca934c6cf02ee00a48e080cd261e06f400a4ef987163be2933c04f043149966fc845b09ba0f9c281526180e201cc1c1525f835246ba92ec68306b9496e4618064a4b30a2c0ad5255894a0b4431e4c0d83b63032929c053027532ee65a8cbb0c1618246594cbb996a34cc3078cba996b1804302860319694946595860d19ad392634f86950d36351a697c6b50d6610ba650c5e30bba179c6974c9b8baa178c2f08ca0992b326c7248c949b9700c46e54c3181d230c2927c0472241493626e853aa493165c01651558d224554375524787ca442a922c3e308c6112a710c5c120651bde0f286f69b9703547108062880b010c21a859f080919861c58dca8c77077411b46398c72033c31d45bd8c3e1bb4428878f0f2a0cf433085bca4870a640288096a483012c035523d8aaa068a90cc183243148ee15992028ef31ccc3bc81f4a46f1544281523589ae13ba918c2d9102215ea908c033242123ce01c88f2a42b096c90a522f8352038c70a522da3ee133a914c3371c0d3f663448fd8a44301bc03a8fa48ff3037401987f8a43f0f342bd87770f891cf639e81f4a43717cc28d52198526020a90ac24d0b59484e276851ca423037403148e38352037447151f78afa47da907c18301ae02123adc7490eb523ce0c188f2a41719fc28152098a4a148c8ffc55109b6140a8fbc57f0dc547c619d879a91c7238c03151ef8526021a8f6c58f229d1d562b4874b0ea91c6e38d84bea3d7075c11051e984e6439a8f2c61f0b75478e30f839f1cb547863fa877b0645477e06f82b30f163854391800500c547760ed87c6a3b30ae492c484b909645c28e9c2930c5d474634b920122cd47360348444a3974a8c0ba51c990721e7c8b351c78bde10728e2c6b90cca20da8e1c58f0b59449e3469126a35f0afc8d751bf8f3e0c8a8dec03124051c7638e914aa36b03e43fc87a49b6f136c2a88db6a3671a4437551a1812a12328bcc1d7223939de0d78e76923b247435f46f38d461bca8afc6a906d63bea426c3011099454e97182e8a29b0e4c1b0514584522ce40a3514386e604e289dc6ef0f9b1f3442a5139873e45cc89bc3c922671e0442b4dfd871e37f2894c79f063d449e1c69104a24715243714dcb8426372c196511d85661f1a88cc10d02060672881c1bb266d207e40f87e4a14f078c2165033894e10b2772c52902d5359e02e81b70fdd32be1fa8684981b0ae41144b51831a04f24bbc1b5028d25462a38453181920b60d780fd02fa20b24a2cd670d7d24be0c7813c92171a4c34b86fd128a2b0c3eb82d7125e2544615890b177218d41db80d1185a18146718c0e92a315346078605185924be349892f1a7a251456186970fae24bc5f883b7195e0e4c32e865b0c6a34444a88ae702be0dfc3d887b50fe21dc429889770a96153466b8b51197525de56187d705ae25dc06886fd0cb6144c66b8b5119c632ea5a8c46909dd254656187d705ae18d44bb80d10dfa153c2c084c5220624f665d861316a124be34b89f3125e1534867492f928a1f5c37e892f09421602497c9450a262b0c1db865d0726181c65787d705ae1bf4366865b214e40cc00c802500ee22fc4a8893d0c0a24bc24583f7083a1a2437184ef071e1fb4455870b1dc940ce37e894515861f5c16b83b72066433a881c0d101da43a2878c605195943a61c7819f188604048d250cf8c0a2902853c07d1bf240ce0688ce3898a1602657c5430dfa16044a28eb11bbe1f5c5f084a5158606f416b83ed01a2131422d4b31894a0fd422d49458dfa1a4c34a86970d1e2f6c4a28cf32066338c2d985b9076a0edc31a80d119ee150c34a86b70c0e2cc4301860519da32bc262808f091a103c29050338d261a54679869717b6429c1da83b7128a1bf434785b90c6a40ca853c68f157140ce0688cf70c0a32bc2628cf70a4e181c598808f18ea44923fdc9d3133e046c52541878ff6061a7f2c6ab0b713f6e26d86b50d093f6638291329faf196c32e8ea69f9f153c2c04e978d5e0ebc74b4f9789c6376429c4f9386ea3bea7c6c31302520cca7bec38f012a0aa2785c39f07953c1e028809e9e0b420484485fd21213c063528efb8e06150277acef51d293be603b807b04260aaa77ac07700f60bd410282a69de3081419a4eef870a0cb2776c2931f4d3a4606480bd00fa01dc7484ee98aaa1222495c61312553b960af837e9dbf3f9c7ed817f1ed93b662a18eb0923b20e43cf8174916b247445a4ed7a5460c7a48ec60511791c7e478871f06f6247276ac38900ee01e48af4ec38c661d043f74ebda36a05d248ec07700f2247438f4eb990721e7c3ee4eb180fa01e429e48f180f623c4758817f03023f92758c8f100ee01ec7b4817d1f253ab606380c500fa1b341e180149d53174c2d6492b8c0e24aa74ec4d709e121d603e80790a8a3a72431c85d10c6046c43a4ea789e23a8e18f8ea18ef61fd25b9c0770042006403c8b7303313a7626e853e9d3701dc03d82aa923b247419d8fcf2046060c7be498592f618044c24e978dfe16ca749c38b1d25247603b807920663f5c0c18f8091e301dc03d80791f0640d40c18fd891c32474478839b11c124761ca83a31239) (q (ReplayFast.packedGroup 6 0x38962a78e24a7a3040c0828684a79f0c5c1ac53cd8aaa122a9e5c5490a714f26181830117654f1e080819ea1d3034404590e8a78b13ac29d4cf58d2633d29e1c38f012a082415553c189d2116a9d7c021275d4efe35885d0a77b175c2f08ba0a777193c38d53b987ca10ba9dbc2691c9a098a9dac5d91a85142e34d850a9b5f1c146d753b3a74a0cb29d8c39f07914ebe00c813903414eb630b85baa7574af425f53a996ae07c45d45249847e0d726a0c37107b11bae34d856109b23504375514d898a130c06847f78d621a142ca92488a171fdc87984d90ac2142c377813f22994e9e2048502a74b07ec105802ca747181c63253a1968a181c69a539fa57a12ea9cec7850e5d2d4e308860316a54d4e073864f056e18ba68cd3531a3148f613d87390ad1348e048923c9a4334846918d289be737cc377539b86ea31c29ccd3730c02181c3018b42a72f49b48b58b2894af156c2ae8a56a72b00740138138a72706740cf804d027143de87b86bc965f33dc3068b2ea723042c0a944cd819a13328a5c4e50d09365e6cb914aa71f1504353851ca71b0e4c986538b8be63e4a691c6171a452f4e271937895f32be4309860515fd2be65e9860715f14e2600e802b08314e1e02582649c1f1a242c78e0ea4a34944300860716594e162aa801f0122104c99345bd8d3a16f2663d30f09113316663860119892fbe34886970d262fba9c1c601151d4e060a88356a6ff164c0fe85aaa6ef129465752a9a5520f625bfc5e716fd068603c807703414c9e993848aa69b03b426747db82421f6c0e74d1187ce116a5acc6911dad2d565aa860716b12cde11d8540927b24f430286070c022c9a59acb351a22181c59b4b358c022cd28d5d3770c0e46aa591cb2326994df63038601160146ce2ae87cd23653c0635982330b1e17bc2e844d389a6198c7805137a26e1bb29bdc5930b1e429a9bcc5d1230f129c2155155a5fe0e7c89b4b598c022d6288dc55d22a93c068c385029a9717c42a04c718be23c025aacd4b0c1a2d52589cc710c1a2c4a592c3e7223524f649e860b0c1a2c929bbcd490c1a2d4a657c6fb195d2cd63068b34a31f463c1915375809a025a9b9ca7b0c2226ea9b8c611162533862ad8ce0a6df0e7c137536b8aa24daa9b6c06b04d54dae048841109191aee0e486ba99cb158467253698b2607f42d653678d621a129b2c0e322f14d8e2a284dd00ae45c602985029027204c8b8484d873e21328cdc55523354d861ff84eea6bf015c20e4ea39d4613d29aec55d0dd54d6e18086a10cc936462d885ad082636429acc6b306b93a8626a8ea122cd4d5e30193568f7f1efc87753578c222a629aac07f03154d4e3038b3ca6a307244e84cb386da1502657c6a30b712ca6180831c87e70fcc6574b238c0a181c594460f964632cc308860f164932ce5a0861319654d3e33a853aa69b2d4c3098cbc96471814301860716454d2e08d92ec995318143018ca8a6930b6c15252ed9fae4bb21fac3f50b314d1e339914ea68b127422d5183a30613ca9a1c3ed0946116a3f9c7f310ad4d0610482a48f7f0c043df533f8c0224da99ec6011151356e4b78d5b24c125764ba860912b9363e08d8d8ea67325d4999c60312c14cc61e386e912354cbe36686ad0d094cb624e84cea65707245365231870e48c28dfd1bf0d794b0e96190f8a31f463c35f53298bc217945675327a61e12742465325819a0f0298ec1c9134533862ae8ce09aff15442088d7e9a1f1ec43488d0ea6370da41ab5319870e379298bc10102654c5698a86030c02326298acca30c12325a988c4b70af54c3637d9286a6130e7c7205307804e00a414380cf261d4bc606580cd25e14c0e0de83bea60300a400f81389c4b1a1c71252dda5ba1af297fc69d073e1bb297ec11302b2068297dc3f5261d3f9637e8fe4a5f31bfc2dc51c58b121a4c8e25169a2d2237a97bc175231e45c2979c4a505a24bc6143802b261d4bbe0dd810702e54bb635e92eb90721e7c16c92789d433a8427852e98f7e1afa94bc5f3252d4b962f691eca5c31a6430f86eaa5b34b6466b4c6d98e2187c6365013a026193c80652d98c3e333a690c6190c4a348296ac6190c4a3342967c11b13514b0e30c8625174146fe8df8838a57f139c34252b989ae34348b284eea567046c4c844bd81ce12f235dc3cd25761aea957c6670dc5467e8cf84f4a557180c3008c249bcb1a1c6f244d18af6134435f52a5870645a43ee4cd58c2e33522ffc5890c4a17fa6fbc55d073607246fb523185ea0ab28c6c11b039248c48c652a38bde16b2950c6030c0233b294fc057091947268e490eea01f08542d55009a012404c374900e9cb7187c72d4c1f8c02307a94ec11b13394a6e10485aaa5330e6c7315297841216c2948c2090b594a3e53f8603151547868f084f4a51b07240c25289818202fc143802702e14a1e35185b2a50b180c3008c66a507182452e527f893609da17bc2f7055949f6300860315c149ee5d08625175549e68c184f0972f2e945cb860117312e963048603174943a62a790e89c77143c71d4bed80ae2fb2476c0d711d949c62528e72a433038c90c48f381ae23ca8f2c69923c939a602f8e68a3df00ec8f74ee583663b927edc68b1fb5327e2eb8c9e913f036c44f453389b214ca55bc0db156d1ede07287b68f53038c3d452458922) (ReplayFast.packedGroup 6 0x4c142e852018d2e480459454fb9502182454854b588f203b4a5a54f98c121feaa7bceeb29eb015c53554f385820acc75b54f183ae53be159845ca9db09546b7441f88f6107aa75c47f196153a654d8609152d539e2c2935a99a708dc1304ccd81c2518a664c04b100129ae344868b1001178634486870d16333466e85d519a5175e344868b0bae176c2f08cc88baf1a243458ccb0bae334252bca5714d629da22fc0e708bd53963598360a9c7423c818833b21594d261ca90e7079209b49a44bbf8d160e3c5df48bb860622eaa70d3d10059537e089891c9aab1bfc1c383af1aa9537606f91a2813f013404f54d9a9b2536e536860914e553662c78a730bde183494889b4a7df4fbc0164cb38d5232caa6bc6ad0b654eb62ee93ac9e57037c7954305860a0c7a795c0e301ce3caa0e8c57303a1534607080dd20c11f261e382b50f914b8e97191a28107060c01c80d70106184c90747db81f206a43ed54c58dc20aa2989d31307ce00527cad4d1298a3e52a6ac101020a14eaa69c5530a052cce1b28b32a9a3060c7ca4f81830605f47c054cf8d1a0cbc36a8684a99b035403254cb8b6618e2a64c2d1050d531e24f8430a54f439c1ca92a6a07708cc1314f998dfe510c2d94f0ba2663c2a7c4cf89030205f47cc4f899f12060c81d4fdf9fbe05fc7f54f959f2a05f47c254c5830240da3bcc03b05261de48f7432b870a0cac1ef54c3804e04caa60c60d134952fe07e8142a97b4f4409954bb8712067aa5cc1e9050152be23a94aea96f16a470452e3a5c60b92a2ec513248e5172a5ac49d0995409e0d59026a9670afc3c554b1817e033426554af893a3442a2ec70528b952b60b894a78036529aa55c30906fd52a603980711f054816902876c88bf0adc22f414583b20a2c0a243799ed63d941bc8f68a94f00a420d54a5805600a418c83e8a94716d40eb845ca94311d426547458e8a1cdaa4fc58f0bda16b2a07c107281d52760238138a937006c0354a1389460fb421949998aba284c0e48998a933288c53b81c913514a8e2c792a2a92f209c13054958a8614eaa49c1bf02a9454e06f915300c9524616a863a9c13015c10c4b3b86e60834704832d0db62cec2d64e098d0216b2403c12f1c111e663cc86ee82cf15a40b39205100d214e3ab8852a9170e14a45548f870a0834a45548da7360dd42f9915f21ca098a8c4c3632311522e1b18b32a913015ca02538da71a0f2a38ec71d230145be8b784ee8e230f8c0218710a55b016c9565487806603ec0be80dd02ce50a4032548588c61012a41c07b059a0342a40c0fb034e059aa3fd4750f8149362a2924ca8fb1bfca3dc3890d162efaa3cc3930b652d661818b58a8ef1adc29154758f5e51baa39c15f25a551c608d9166a8df0c0c1bf522381ba07349118064a4df49bc8cc546d823613d2a35c6810ce60d72332c3030cc951a618483950679519e0f48286a43300e490c53cd812a4f329e2c7051f9d47be06c91eea50f1bec943521d8a924f1213ac05d243902ee13a80baa8cb06a4a015463886e00dc03254618f061ca4031800708b939de0388e76a8bf01248bf42f185f20bc4068545d8a961602a2dc6fd28b3150c2c052878d4616e416b9286a8af0e3c71254558412470aa29c04700d537a61c58de8a8a31aac31b8620a89f305c311544d823605d2a25c38b0dc5512602a8418a2b7456c0ba54478dfa1b34371544588a614e2a21c3b30762034265ed4431a92182c65e54438c02181465f54418ab645caa1fc079287b01dc0cf543b80ee01f424554399bb2443c242543782960d72a1ac35b04760d829f7d3e527dd23fe1bd852911fd50ce207914ea863163ca17c6b304664de2a16c591081a453aa15c6810ce60d6aa14d2050e49509e1c48c4293bf0e6c4ef542581e209a29f1c41527c5508e6c481bd033d50862c982010b59507e0d1819f020238aaa0ec0550271452e18b91a497f32fe463d4e498d6a452a67ace4919e930de10b8c36a5170e340d1819f024a425a220d28b0881506e207848ca8331034a0bc4df0a05237e14588dea57f1ac495f509780f200b283bc6db03453bb684b8eed20ed501603e9404a82b0e7c1cd8af4a8270e6c1bf4bd38cea2f4a9e2c16f278950461628282a58f1b8c963819e899b02fc266540f83760542a06c057229d227e01e889ea817077c1425409837a4692a03c19f034601e48c2810124e6015400a940587ce00b2a01c0f9028550061678286a30b00ac01386cf234a46140669313a62600529ffc5030a2619d434184e121da0774884c35d06b206fc0a84c37871a44225fccc37072a2fe29fec39b07954fe60b6853aa21344249f493f8978f1acc9f2868497772eec5e353fb858e17429fcc125065d4fde1f293e8a7eb0d749f9c10b0d094fc606080bf077d4fbe35a92bea7db16b434085910b260ccc9f5c12500594fa6188831300594f8e1c6840d27c54f9618a93e48c8703040618642a7cf138c9e553e5862e00b287bc69121ed477e02f91dea7c704bc9ef4bc7980a0e8c5e353e1896215ea960c39b0dde4b041c053df9f1a0ccc188802ca7bb04bc19a53db8d6a139c18b8684a7b302547744a0d872a283252bca5714c2158452c4a6b94d6297e2ab8a5ea7af0c643424bbb873e0e6c5dd4c6198ba156c6304ca7994e12c466053d58f1e21429e9c6a9279d))) (q (ReplayFast.packedGroup 6 0x476422e8f6903aa032c14354559eee125c6ec8f7297d7038c7b1427f9eda091c13f951f1b8254740d281bf037a3d7c70d8beb02863deca2a8e28aa3f1c8ca8f951885db0adc176551faa3e3de4122823f1ed653747b2551fa82a547406680cb01be315c8d18f711eca18ec2e68cff1ef614445f58f5eaa3b2f0c7b2941527f23c3401a833701be018c3918dc104fe4b8e0df81bd25c63d7a78acf151ef1546e2888cff0856148c29083ef2a2b152c2814bebaa2a2fac7b15519a7f23c32a8ad3f904ff09fc7b15415aa2e3daa5f5d3f91eee126c0de8f61034a033478680dd17d60adca8a941484ff545c13f52e38e123d8213fc0cb1ed63c347b783c7056a03745e18f6525c60a24145827f1ed1545e1208f6c85db19341765515819a032c2e98f0d014e0af416182b71ed23dbc7b581e5037e06f47b18f5f1ec2386c11c8f65006a018c3ef8723066e370411b87a50a0a172467f8f710b5e544c21c8a2c97d701c473b931f0a0a00dc67f8f708abf0b04247849f094618cc7bb8f751ee610ec0708beb0abe1302a2ac5cd0a0a00ac2538432889b12441f1844ca82b3de41228f6aa7f3091c7b653f384b63db29bdc439267710b41f28f7086bf3dec327849501ce16d415780cf0a0a0d7c7af805d036a00447b382cd1ed239fc3a086330dd23dda008c1b500ba0cec8a2923f05ce495c0088228a28b0034007914486bf109c1af532180e6076c88e44bd8c9e12f2945cf7b24fb126c7bb41ab835206ac8eecf5f06aa3dba8a1c10927e540f60ec82b908b940260798ff19e5e3dd27f6c14f1ebd203e158828b101e4b8a7f4c1ad1ec53f867b6823b1ec93f76008845c9f2b03bc0684f3582f605c2797c4931eed3c6615982b91ed64cec7b443e99b1a362c8d180631eca00bc0ee8037005a0fa47b84f17806a3c4a78ac25d1ed53c4e07080649e233dac785c2591ed93b7e073865709813ab614582e89c0f0d2c7b64da3868e3db2635c07323b92ffe7b48e071ec10a0e32685b717fa01cc0078f69106a0b3c144828297fb0acc02f87c70c5e07540ed82890dea3da25fcc2531ed92fae03a849126692f0e11d8f6c976b09247b64b1784be3db2587cda328dd022e1c7808b03452c167ca8ede96072fac635839518512bde57b8bc307462ffa57bc39f07362ed2511c50f0a1a1a12506ca0d15ee2c141d18b16941b50545818395161d27de47a8a0d144523d647a89f697772eec5fc4bc197820e8c5fe4ac598a22b1408d8b7c9d2723c452a49ab9366262408d89aa9d1715249fc4e1f8aaa12125d9d27d134529ae722901893bf277c80d846b1ee9277e23884631ee5261636e86d70d0e1a2c2c085248277013409d441f80a21a24345841e92ff015409d441f87ce107a4b8c2c12669248e0de8110924301445354911857a387a47fd5090d0923d64ef89e091e34b3c4ee48e187360e7c5d948dd81e2514a46ac01d00561072469c1c9232d232e26d9366834304bc0d046598cb2257a45fc0c7017a3c4a32cc6591d2922f611982688cb319642e988bd1246176ca2a8920917b19642e985df0bce51544b841a1871a154c0d04893841a4a8a221c07700f63a4a0bcc8d31126232c46a844300fa01dc03c8179117a40f40c18f8a917b01f403b807902f23f82455c551081e50ea453c1ed2545228e2a79446912f3c2c936487190ea01dc01280210032008c09a81390a924a2a38fc07d00ee122232cc985004a008400c8023214e174c35286590e3e150432c801901920094215807700f20664010851522851c7e36c86db287d19660648025085614549cd80c9004a10ac2e9865906da08cc488851106ad19669cd8f2f0cb2008400c8135017a01ac06485d3099e1c7c59d83730de609ac10288bd117e229c30188a28e3f00640108135017a01ac03b807910c61c7c4388f751fc64c847f74871887621c238fc07700f23c5478b8f0d1e323c740bf8657115519669cd80c7018a0ee4797939b0032008409a85d30d4a02f403588dd10c625fc062814f1d5a0324012842b0d0e01f403b802300f20c644708241049a1434342930d087e225c9bd8659083a544c38f48e192fe1a9406480c700fa01e437985410c7e1b6474588972012526246ec0c7017a0dcc2a086db1e223cd244bc07d00f23fa47f88fd511fe3fb232cc0c7018a0efc03c94990cb23f74437839b10d1196632c8896917f031c06283bf00ee01e4478865f117e238446e88f4912f05fc44b4f2f819200944c2851708553c4e13382691e23081417e48dd87360e7c46e4f0f818e03141dc465992fe0dec32c497f91e2217232cc0770cb22172488c0c7018a1bcc1df48bf922209cc4bf48bd917a180445f4901818e02f417e48e99e2223a4787828b1e2523a614682911e5d1c7e03b8079033223a4451871f1201544e7b2859f1ee15446243893caa1f05fc0e7550d8a02107279ac0c7017a01dc03d826b05560bf24b1c07700f63a541c389629e5b1c2ca374f119e223cb41498f3492cf25ec3018966aa1737648878488aa1300ac0148318a4171544207920b1b4d403e20a900eaa0f0aac0758098aa0b164c1008da6860f0e2c10282a4822b0c1c08a831ea5af0e6ca3f93fc87534b5c1d454f7886e53daa81c9c113ce046c4c653bd8d0e1a2c2904b95a77a2e542ed8b98aa0303e40db8142a9ff038406f8eaaa9fb) (q (ReplayFast.packedGroup 6 0x3dd413a910d1e1909d613a8f6b005210ac2738505085a02947af80f71eee06dc0a3912f17d616d40528f5f0f0e36346c594611ece17242e6810d1ef63d8424d8e7684eb11447ba8021017209d4079816b251511467bb88c3005210b42da842b09ce14140528f5f0f0e03dc6c68d8b036e124c1738071228a3d847b3810d0b9109d60528f5f01ee00a413a82c705920b147b38f6f1ed210ac21685050b6a25dc59c8c0c84eb02947af878701ee00a401080b91b1a362c068873b1f2a034c7ba8f0d1ec606a40a08275225e01c400187291ec20194086810f087644b47bc4433aa2e3d9a09fc33b0441029605280cf01721444482410b806e4cea083c527261d029609f8f73014a041c08580291e2904fe0528029085610cc372813f1ef6126401080b9014a03440698d671ece017c0838f6100e21e1c2828f77036614a413d87390add10ce05c87831ede10cc0a583c2886704fc7bd8499004202e405280d101a61e0c7b78d671ece041c7b08787005210cc2da8f7700e206cc77187bc827f008405c80a501a2034c6b38f67020e3d8408587870052009c7bb81b31e2a3dcc24b82871ed231ac2da863c814b359c7b38bf30e9e3da40ed848f0f063dbc02f81071ec201c4085813f0f0e03dc05c84a3094e3ddc21f8f731ef606cc29485fd0fde1d0c3e380a51052479c11285b70e1e11447bc8db10be62e343e88d12843b08747864bf39186381a228c48f0052006c228844f07c6118420d8f708f07041c7b080f7004e38143c1920d1dca12945f98f769dcb381408581091b1a362c2e5863d1c092fce7b98ee506f62fca78ad30f08b6151c29d47839c0a041c7b081b100e21e1c6b38f6700be3c5413d848f0f06009c31e85b523b22fca78ac0210172034c46180d109423dd2702c0210172381470dc0d311860344703c49f1ee938167028511005210ba702c5b51ef6041c7b081b11ace3d9c3c38027050e3da493e8c6a9acf381c0858109004e36346c582370b9317242e7868497e70a1c7b447878f0e2fcc7bd82b728292fce2538787055e173431e48e78a0a33fa3c3cf6705723da4157874f804e0a1a160c2c11ef602e42508f188abf16dc160845d0f0e1d1c3a7855e8f97009c05c8fed0b6a1f2c1168f668f97101446181d5004602e416087cb00e601d47b48f73058a077c2518f651f2a3c3422e87cfa40e1c8c8d147cb8582125446181d50f8d10160db8f76867306a407b80051c363cd419c429785663d8c07184a70352017c13f85b5085a37641f083e51ee63ddc7b88e6d1c8a097c3e584051ef109fe15980e30352075c22e878323ce1ce47bb84931ace15cc03a8f73089244fc28285270ad105ae165928081733ddc14b8f0d02d602e47ba88c304fe3d9c0d280cd017e124c726806b1eca007c025842d1ee216d421a8bf322f23c5214bc16b01723dd4461827f1ece033421b843b1ee23de48898cff0b6a170428285111eee3dec7af8e050582004473b8f6f037a3d820b5c0b91eea3cbc4738f0d01723dd47b18f770ae6230c0b58bf304fe3d9c0d280cd017e39340358f65003e012c0eb917908563dc43e38f6b058209747bd8f790f9e0a5a785c8b908552fce05c8f75118609fc7b380cd00ea01c40568f731ec20fb40dd81bd1ebe3dbc8dd801091cf02e47ba88c304fe3d9c4738071000600347b081bb037a3d7c7b7925b17e5239e7b180b91eea230c4738f791eee2bcc396874712e319443db48e79ec602e47ba88c304fe3d9c06689711ef617048898f711e160ae47b492551eee518c4ef857311cd3c2e05c8f75118605ac13f8f67034a4cd24b8c0b91eea230c0b5827f1ece06944b848c381ca3d8a0b5c5b502d6230c78647cf87da09fc7b382bf1ede06f4938429781723dd413f8f6700be06940658f7313be0f8c25d87e50fc21f3c3c5948505720acc7b28f69052e3daa461c0cd017e10b445cc01f00d505ae2da81a5019a05ac2168dd907ca3dcc7b88075117105ae13f8f67057e087c7b7816b25c522e601b92ac817322e47b580b91e163c3245cc0bf04fe3d9c15988b91ef202e478680cb0c5601ac7269513003a007c0178f6503ae230c22e877f0e2607d4144828b05023da2461c5b5221d22e605c8b171e1902e613f8f6700be069405c8f7911723dbc0df81bd1ec63d7c7b08e1b1eee03740388e05118644bc3d28f6d0a0a096c9238f6b1ee20acc953c0372405230e05c8f7911723dbc7bb81bd1ec603747028f6100e209fc7b3805f034a1ca48d18f65118609ea702c49b092e3dec7028f72918709fc7b382b3118538161f68e20917322e47af80b91ef203347b686c92a3522e613f8f6706760afc05c8f791ec603748f888b91eca230e1288f6a817302e410ec0dd1ec505ae4618af2817338147b9807504fe3d9c7bb80b9034a05ac95891a300c63dc47b28007222a16d43e3911d05723dac96d8f6882d701d413f8f6700be069406680bf0e461ca48fd8dc1043a39b43938e6905720acc7b781bf037a4b8c7b18f5f1ec2133c70d85290ae205ac95381d29c0b0fb413f8f67019a032c6c68d8b1bb2112489885b5295e3dc401b843900ca1c8c90391d91ed244fc27194668173033405f8f77092e3dcc05c843929423dc205cc0a91eee02e439184971ee60fb4032802f006e3dc422484751c0a133205cd207017209fc7b394550b6a) (ReplayFast.packedGroup 6 0x3c347b781b5016e505405480d301763c3413a8f5f1ede06d405b82751ebe3dbc0da80bb1e1a016c05480d3028a1e2c39181e31ee20884017803502af3d940ee80a9017a02940ab422184ea3d7c7b781b501763c3402d80a901a6051490141e381763c3401b80a901a602ec0318f0c828b3dbc7b180bb1e1a01c47b08003014a02e479a8bf4821715cc2b640a9852e078c7ba80a9021605147b382b301763c345f580a5017209f47b4827f1ee200dc21b8ccd255a1c8c03a800f240e3dcc11084a3066e38741418f6e84ff0f9413e8f6900f6078c7ba810b017209fc2168e1d01a210ac7b782d106bd09fe0f18f750152042c0a28f6717d6129c2518f7b1ee6193c03a82cd085e16d413f8bfd1edd0b3608581451ece0acc5f580bb1e1a016c05484a31ee601d40f18f75094e3dec327862f0512033c13e8f691b1a362c286850f297109f60f18f750152042c0a28f67056602ec7868beb00b602e403981db18d639fc91f85b50f221d048fd8ccd1ee20f946ec9033085a3dcc7bd80cf0bfa193c22f827d0c620f141cd88291edd078e0f182979fd23dda0f1c1e31ee601d424f80a9021605147b382b317d602e414b8c6b04fe114214bc10b028a3d9c1598beb03c63dcc03a80bb1e1a016c05485b5222a4a9c7b8427f8152042c0a28f6705662fac05280b9052e1ef20f1cdd90b6a051408581e31ede02a47b382b317d6112428280110a223d7a0f1c3ed093e02a408581451ece2fac05c8e1d1ed2442c6ec85b5264214440f140a984ea3d7c08580bb1e1a02e493e8f7b1eee124c24b8f751ee6489c0548f6284eb029405c9336846b1274a5041e3880a3d7a0a2cbb5028a0b547bd810b04ea3dd41698f6f059a3da41578beb01763c347bc843b03c608c47b28dd90469078e039805b006a0a2c0ec80650e461cac93187191c164b240f182e50732186c3c54275828a0b347b482d51ef6042c5f580bb1e1a2ed47bc864d17863d945e881e30bfa1e5c7b991fb295e315c7b8423583ba042c05d8f0d028a0abc06780c7014a3dcc13a8c571ee2015c0abc3e5005905160a28f750172127c06880250cb23de42e2910e828b042c16d80b9176a3de432c80d1068602ec7868f7902162fac05280b90b9a128c2148f7b1eee3dcc119822d02ae051419c421d85121bda0f1c2b11d5905160db8f5e82173dac17684330216196405c85b700ce3dea085c1451ef6196405d80b902163d9c13f927701a23da410e82c900e647647b7925724fa39a47bb410b821605147bd865901724c1424782c70cb2029405c873b084a10a47ba834d005e078c11a87ca869b02ec78682c70cb202e439d8f750876192c4618f130e561cb439f87470bd6130435b85710a45042e21981451ef602ec05c827f24ee3da410e91d9240e1c8c05d8f0d26f602ec786810b00c909fe32c80bb1e1a02e4067873b1eea192c2af81db1ed24b6c0eb8f64828b196405c80678596019a0a1c2b7247d02ee7888bf9162e3de405d8f7b0cb209fc7ba80f10172127c0688f6502862c5c7bc864d055e2fac7b185b703ae117441a925705161e5c7b487a9059e3dba05dcb171ef2196413f8f7501e202e424f80d117d60b6c7b180a505aa0b4416b8f671ed23dbc1e38bf91eca0de40a280bb052f0cdc141c33b1fd909fe0a180a5017209fc99b8f5e84ff3d8c0d482b300be2c5c7bc865717d609fc79787ef0e321ea47b78f6d0506094c7bd82971ec909fe03a8f7309460fb47b18b171ef219640528d8d1b1611246ec91310a1a16d4a2f827f1ec90d0e7b5865717d6129c2518f7b1ee60d0c0ee81e51eca38dc7b4434389463dcc7bb84a71ef62fac05282370686546419cc43b06710d0e0db81b923b90ce602d8075056e123c25e92ad1c8a00bc1f281e2835706ac19b8f6b17d6029405c8da31ede0f1c1bd8f6d06960d341a18f5f07d20ce4284437b9ede3da403c8f6106f621a21d0c3e51c410bb69f98f7884eb02e4a418f690e561c64391878900b61964068930505aa0b4c7b58f7b1ede2fac32684991a160bb41d08910844f06b4736416b81e605aa05bd1af1ecd02a616a82d71ece47c47b740a5814a3d7c02e87871b1a362c11382750b6a02a405b8f670b9a17147bd8f790ade3d8403881af0e721fbc38c87410b9e3dbca8b8f6b0c9a0bb41cf86328b9f09d405b8f670b9a08c42e78227066e02e4387473984ea02dc7b38231004202e470d470f87724be41e1456f821a043c2e440b7814a3d7c20280a51ebe089c19d8f6f0f0e09d42da80a9016e0cdc05c8f6d0ade2ad47b5456f8f0e2fac05482750b6a31ac7b480a51ebe089c19d8f6f0e9e02de16482cf1ed63da45f58c6a815302a47868227014a3d7c05b8f6f0676050e9fc8f66816f02a4786848f004202e405b80d105ae4a2a05bc0f11fe102a605480b7091e09d42da80a51ebe1e1c07b8029085614140a1912f28c23d9c2e6928a88a33dbc70e8f6884eb00a421680a51ebe1e1c07b848f0946127c7bb8f731eea06dc03a88c31c2a00a4282842e844f02947af878701ee00a413a848f0946127c7bb8f731eea06dc03a88c305ce141421782751eee02947af848f036e127c7ba88c301ee1e1c2518f7300ea0b9c02e87430e8e1fbc3a091e7094e3dec061801b0b6a01ac78684511ef217141138f6688a310ec32584c10aba18ca13ac01b08a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc25f9d15b17e530469768b75931e046c4ff4abb98222aec08d8b749ee72f9c3018bf09ee329ec53e8f6f8c062a227b6c60915113dae0de861a94f718243008a7a85770afc15d90809a03103c6804f698566075c58f813e9ecf0e3c1c586df0daa403ca5e4f658c1618145444f6394e6287c0e489a49ec307b494c4f5f966214e279ac17d27f93cbe1fb82968e430e6c3904b0395c22e64665934b1a712bde57b8b029e330e6ca374f178cee19bc33e868328cd3c4e9948ae083d31a0433b867d0d0607a496f94c90ba13c463d4853e9e1b04340bb4ee5874609ba771c60119153b0e06680cf01924f941dc4d67834e359a429c5d510a53ae60d39486827f0afc09f4eb58d364d72465c68b11952f4e33f8bd2889b118c2264e7f88763c5a689c66b1a2539de0798b3884230e2c1084e6d8aa24e9a6aac543288917861b48d548baf175c2f04e6981be534272fc0312999059625281649c8b05f4a404cf58d6e33d2671c54d19c538be37e87ca9ae315146b84e1d80de52a259dc5f31675386e36684a70d9e44fc90b80149c1703b4a754e078a964ffa702c38d27d9375618b93f49b7312549a94bd389d22f4a6d1c6d5280d33d63488cf499c71c146714d9b87ca505a3aac7552805363622492470911362e029917e9acf035ca874d63835e52fa6a3c0d923a535060de8e1c87a70f3c1e986e29a2f19d492e4d1583721ba47614d138ce61a0433c856e9a174c7450e4d018a8a4d0c6b84cc1a7fa4aec8c04ca58392487a650c55d2275327e3c7833c993715749b78def22f932569bb863c9027191c4094c8f8712205a635c1df2991315e34d839b258a44cc3774c1f8a9a511a60ec449090930362c78da697ff044c6fe4b378d4a163c2f6949f166e4de25fec68921fd2fe60de91c08a1307f42844bf5870e0bd49a04bf3823606125f5cd1702be2bb25e8cbd11a8618946a44bd18c32187c69f4bc39a8e353c30b8d4c976b151c22a840b09152e36037805b01aa46f259cc4a1099d2c7e3bf9257239e1e5c8f7860b24952c5e301937090a71614970885323c91e9628087a4956b01cc8fc4a8d80aa5432532c58f26cd2936a848bb093ef1b3c891497784360b6c131497180aa14048a4813886430c0c19049118be6457a47ac26105a70b4c11b47458d8a1b8a201c03d08061d1404248c39d724602414c1e50ba1205e17d83de901f366ca3747ef8352073a3e8c703070a35023e5c6ab0c6b18d42dc47c7a3261ef642787af0ffa46723d4c53902ed1e9602a930108391e4603f828d1dd91e265d8842a8f0f007401381348f07009c01593891b22107239cc5f119651c764d08633949a046c4ea46318d5616ca30dc8170b6517ae24b8e2e8b9f067c026819c8b6f016c91d45af9af6084c2d545778716084c9ef4173820205ca04cc04d013115be5d8842e8abf18143008cc08a6b156c2bb852c8117022c65085350bca177c6964535994234e42cd8ca1276914266bd85ae897b2ca48b592fe895b0e2c9f4833288bf104491b44518db21232219c3852916014c8c4437b871e06721a1c3430d220dec68b4405a9164fc21f4c38b1b710dee34886011a290de61c5820516650d0e1af834286c70e14187948b06c62a341eb435f8c0229921a6c601191d0d0e4858d00867300a400f813285db1b841ec42e98cea1a0c1ad42e58e0a0e241ec42cd83764752160c06f05620a3431742978236465427a42838d1a512a13fc6cd1d6a0efa13ec38d1ac509d660f8c1c8447038c317422187ee1c72108c21102620cca10ec0ed012d0796340867306b1078e3708eef066a040c02681970132154409a41ab84124a8a0abc47b1649050e0718142828b23d44fb839f074627e207ac38907b502ee36c9076817306f40cc40b788f2375400f93448153039458f40a5870a4622045cc95193e326c6524005800a3d9ca8b808b1ed500167b6800501520b047ba82b31ed602ec7868f6301a602947b291a30e5a1d1c12d8f79087625c47bb40a5800a0acc1268f6a8117001415a8f6f05623da415b8f7b05663d9c6d190fa800b022c05d80b71ee63d8c13a8f5f1e1a02947b380050e46370490384491bb214142da8fdd0f4902de24b8f76800b3d8c0528f6704ea3d7c05d8f0d016e02a407a80d300c6078c0028f71222a491c2da850528c244bc3d240a59fc202ec78680b71ed6029405480d3018202e48d1872b0e3205147b49259101e3dba0a2c72b0e3202dc7b580a50152034c87290fb0b8a3dec7bc864d043a0ba205bc08b201202a2052c08b066e02947b38f2f04ea3d7c05480bb1e1a3dd40798f630f363daa052c0a901763c347978f7501e63d8c96f81aa81170a5c05b81451ece022c05480d301763c3402d9203005e00dc01a81571ee1022e05480a5017201cc03a80711ed23dcc7b081e51cbe1bd48d285350115051605480d3028a3dac11083c5044602a406980bb1e1a018c14b800304f9088605b82751ebe0884202827d828a3dac13a8f5f0152034c06180bb1e1a016c91f920323be495c0038505095a1172110c2751ebe02a406980bb1e1a01cc03880ab1ed23d84914930a828b02dc13a8f5f0152034c05d8f0d1ec606a49858f6d066e0f440a2807300e22ffa0a2c2751ebe02a47b181a901a6030c05d8f0d00b6480c00280371c2a239c7b840b784ea3d7c05480d30176) (ReplayFast.packedGroup 6 0x1a442d98c348017194c0e484ef056a167418286bd0cba0c7c3d1875d0eee06140c58d5322fa15ec0d8849308e6351c0058778860b20e442087630f3e1ddc0c583050af611cc3bc4277839213bc15a82890d7e463c41c88410ec61ddc0c2818b22fa15ec0d8803b01b2124c32a8473120e09da1ccce9d22ca45d20f7c177022e3ddc1c5838702461b6c4e189cf13a227140af81c9251a1d743e28f95079627741c994d68337058c7ea417787160e3c552838b0c29058e0bb810f00521332091c56503de3ddc1c7838b0246058c551412387160e3c08b81ef0aca274409186b503360e1c4e2898b09a207244ee8399071e0e2c29a89d503562e943fd45358716176c4ec4123871607bc091853516d218245b7453583de048c1c5838f153a15945b18f7716ca0e1c08b8b5d16ce07240cd815f09ae14d45b886ad073206ac5b585db16dd159636a86e1070e0e2c1c78f77022e1adc0898123033607bc0bc8b96899b1ad478691c125de03340de85c9085905e626d8503283236dc20a84cd02f21592266cb6716be2d945b08377153a2d740e484b102be40dc83484cd238107be09181131eee0e3c1c386e10daa07bc390881509b6140ca0c841510de27842b2c4db27ca3f6c7078d7b0aca4704066842c902b0e1c0f78a11070e0e3c0f792b28e4307bc1c38a19070e07bc3048a1e8e3343c466b4633871e06ac5d945598b1e16aa295c1ab1e2513462ad872087331b6ca3c8944861351fc1e541ef871e07bc0cd830302263ddc1c5899b13260c244cf8399132e13440d5871c89a3135c2ef91c513450e666db833f932a18144d14309871e18244d241ef9ee2044c091819b0612046c1448f7703de0cfc0e48387022e0e3c1c586db073206ac08986331b6e111e51e860515050e6666081130bbe46644a2884110860e4c3bb878127c20e646db89e7072e3f721ccc9e5148a0e5e35a85b2867f28b45138db7144a181451741ef8c1228c430481c90606179435f92e9128a20e4420884303de180c1cb83990ec61ebc3bb87811aa615ec1e684ab09722054317838302be21e2184c19b0246045c7bb838f0db627ac5308a2b133a1ad40af8d0f14ee5364537919910721ebca3c946e83371b84089819b09b6140c50486090c16281420789fc857312dc2f384d083370e2c1c78abb07160e3c300819a83b7160c2d54123871e048c4c78387024627e419b81170db6280c0e48e410726535c0a2412383b60e1c09182798c0228720edc387143e048e18486970a0a0a241ca855921de390419f8839106e210c07c94650f5e1ff43d387810e9a1d4c87394ab067a0f244a485870e3201cc0be882d0572076c071922f04f2111c295860109ae3ab43df81228ab314141ca830921de390419f8839108606b407c94650f5e1e0491290e729560f243b78073056205f441680e3245e15640e7485985ae0efa41dc60115d1203e1c392cb1fd91f1e300860517091f0e5c79197154d185630089d68bf3181460745658d0219fc0a581108ac7180462643f982be046c5f9437d80ae16a44004321838e1852185c1f9040e00b20e3cab1158e0e8c5554163948e046c4e741618b7e444a08bc5711eee0e3c1c585170a260c8408b86e5038e0c2c1be86910d7a20e4421899b132e263c42d885913263fc43d782d90f020c7491a811d06060e6c4618cc1258a058c1fc80e302c10df656e89a715ae0c7455e430b954e2a7c34886bd0736210c87b8781258a192455241c7822e0c8428b838b0a263ddc1c7828906fa273c4e189db0736057c3e385650ac61a441cd886119821af487b81c710721ebca09838106160af42fc8ab486fb0df44d3811b16ea343c0af8a4686fb0df45298b5913fd0df69768a6914163a74181815f0fda1c2ca0941178a26145c7bb838f07161b8436d811706fa1f0c08d92ed15261ab42d9839314d2282c74e815f101d1f0e3e18393158629523e1ca4714a627fc513815f28de1ec441d86bf0bce2942277c3cb0f821f0c3cf883b1b050df64e5837d134e23c443186ad0b7216cc4e789c3138e0b5c1c9815f09de25541db89c12956458487744ef89ae13bc95c87ed0e160e042fd92b692ab0fec4e483a5a29a16021bec9c313ba1ab42d9839313b6273c74e815f0fda1d9c38588411aea0dfa08bc38f0716262c1c58517071e0c842898f770db6265c4cd811718222af208bc31d022e269a18ed1951d39045e181857125da4b3c08e81170d5a16cc42d885913260e4c1d2883910861e7c16c8781063a48d41e583c907f2038c3d7816186fe0df40b081d912a90e9635f85e713490c8628985171eee0e3c1c583870642264428989c5074a4d2c508486b8bf6275a1d2c5130a2e1b6c62e8c51134e31ec6028e9d0d5a16cc0af87ed07263cb2190c38707160e3c14489c5144226443488a1510d628444fc815f09ae046c27887ed0fea43cc8b1870b0ed21dec298852d21fa51bc8cb896f064215941d2846d0076035c13b4ff19352262c687898e934f294c4d3811b13b53fb66c482a69fd3035c0434fe1872a52aa558c39b072a2ac27eec9971d2628445248f9583924ff27bdcf7b20c219348384f7b8cae192c8324cad97ee45740b84cab995618046564f21a08e40d482190250f363c8214bc3ff052d3de635b85249a1f343c78c45c98dbe1b542e483609eef1b847cb8f758356)) (q (ReplayFast.packedGroup 6 0x21e609593ea90df03fc0a8486ba2860542430c589275920ee2a78dae905b15346d747c38e0a0e241ef43338f860cca40ac12f04fa1a0ca6947f59e523d142b98f428fe715146de47ed8c7a16e23f5c8a30a491f0e341850288430e3c21047ad825e0e34a6987a78d060cba0f5c79303d50b3e1678f168bfb434c86485fd213113ee34593d109f6362a3d1c59303ba16b23c6c555091906063c6818102fe3fba3c6c00502fa3e723bdcb9f18611da61458f9e8ecf002c1564721a3861072350c60119391a4603780751f1519768358fbb02fe414a319c0c5077d021e248846709764af404345fba1da140a2e4ce4927dd16763008d348adb1b3c2b645798dfa51422b6c6850acb13ac274802c8a6b125432784c08a5b494c4bf85aa8a5717cc65944f39c8a50a490841b1836206bc0d481b5207106c627981a7036240a2279d027204513be1c58ef089a3348469244cd8dee476c1ac43f9894a116a1ccc0710fd50c8605f80cd099d071e19081c7157d0e5e6728d1c87071a2c4d6437fa1de43d497f431d808e5382182c35505a50a5e4d2811b13b109de5a68b570baa2d120f7c073056248fa0e1c0f3099d066e5e88bc2830b1a0c26f84e1274a09f20bcc7f31cb505de33b86810ba1058e04a932682472d4c9d0411d8d5e2ae208bc3b528a1002e08e838f0016045c575800b023a0e3c41d8117822e002c08e8a7502f2002c7bb811d0246058c0bb815f14d105de0e4827713e9058e09181790392002c7bb811d02ee1b6c35a8a6902be07ba091c11d0016282a08ec17902ee3ddc1c7838b0a2a070c091811d026e1b6c0e48163030a046c14b89fb13c6057c0cd429789ae072427887f505b21da440888d30af612dc504418593ce32cc52885f30c12292a0b1c1c90602058c18189fe82c7135c08d8ea6823b048c1c786db02c614540bc8177051206144cb898f1342264c26b86a1063a047414b87ed0fea1e9c385935b0ef651a487385850b122ca410f878c852f135c91a936107ee4a5c4cf4185931a32cc4d285f30c12267a091cf77071e266c28a8f77148e3ddc514838b071e145409b81770236070c0bc81c91eee3f9c3648ff302460e5c0c28c1883873ddc08b838f0a2a05e40bb828903862b6c6618c15191a0a5c0c28cfc8387145450181c315a24a7418e41c39492057c28284d702360fe4a2681c30f3a1e8c8b1870b0eba1d9c686852d1e3225bc279849708d600f47f4856d100a1cba0bccf77070e0e3c0bb800b02f231745608bfb0a2a312c1828c59052e30ea182c1791eee0e1c1c7800b18ba14546258bfb158205dc0c2cf2f252d05e6005838702f231dc1c3800b079605e60bc83870a2a158c1c381790a2a313a0bcc387071e05dc4fc92b3063905de1c58387138a0e2c0bc81171eee05dc0c289d88607057c13b41858db6061436d86c9138627444e78cb30609061635385410be618244e94179822e3ddc1c5838f00160e1c37086d506062ea45538b7d172607240bc88110af212dc5c1417996ee2a9c5c7815f16fa2e4c0e487630f5e1ff43e18fe122ea044c5c4817903090c0e1c58387022e1b6c0058f77171e2e4c2ad8bad0d5a16cc1c9838f154e2df40e48e1707162ddc1c78aa702be1ebc3fe837f0702198c4358530830b18245cd41638716002c0b181850c2a2ea20c2c11700160e3c7bb81630c661ac41c583870db60e0c6028c5d0606057c0c28ac518a213341bf8393073231842d98c7a899b1ec43f88e9c830b0e1c005816307061ac463b86090c1631a462481851b6d0f2e3008c72870718cc7bb800b02c629a4505815f022e29d40e486b10db607be96b830928f22a4a0b1c3cb070618cc0f7838702c6134408d84cc89a30c74266c5151421058e0f786330796057c1c1811702c653648ad928c82c718cc1c18117023614545248515070618cc08d81ef0796057c7bb838f099a0724513839704ee058c4f344cd8a2a29421e5c3830c66045c1c7838b070e27e41e5811b0a2a27fa1e5ca03039228242f88515026e3fcc4fd8397896e194c65243838716270c1c58387138a0e2c08b863303de1b6c1c1416382c640dc364904087071ce44e8830582be07244e08277872a1eb47f041ef8c663ddc1c581ab0a2a273c091ca01148e298c14b8a2880170c1413b81ef0016048c48e85e70bbe17941c1838718dd0e0e1c381ab18cd0d0e35683e51c7e10b2182c27703de002c1818123022e3ddc1c786db02ea1e748b1870b060a0e5c1e592f72322196c347834302be0dfc1c18531072617ec2d98d26879709dc2f386db071e3ddc09181ef00160c141cb81750f3a1c2c8b181172396196c1a1815f070614c42fd8d24872f05d43cf87c10ef6210c3d1875d23024a348b691cb0d7e0e4c34785e70b662faa182c1ef0246002c0ba877b108609dc1c786bf2332179c4d0838f0a5509de0f7800b02463ddc1c78277060a3af44c981750f3e1f043d1875d0db645b47ca88d307262f241cb8c90860b0e1c5074277822e0e1c61e81ef00160c0c0918f7704ee0f2c0af83048797045c1c78ac8860b0d0c76b427783de048c00581750f3a1c2c181837f07263c6408b86db29ae324a0c5d1ef2456492a005c11704ea0e1c00589f8830b163c7b3400b871e263c0f781230392002c1e692dd0f821974894400b839213bc1c986db04ee194c00591bf0d1e) (q (ReplayFast.packedGroup 6 0x1a8633f8b5d1af5179e095820b03f6179a095c38d175e0cd409593e88bcf0e3443c93e9065d179624d8d148bbf177c57d860315fd177e303861117c9111e029802c87d31adc32c85d31216111c0458b7116a61a5c56794212522445c340859107ee0fa40898a9f233e2d322edc6950d2e2f5a223c90b0ba6176c22393150bbe08245b185b08bbf26b4223c90b0bbe179c2f28d2d0bb6174c56582090b62103c22345db92162b3c5b886a1169a242c98a82090ba616c41fb8b770bb62d4c8e481131bfa2a0a5bbc90b16a62d7e1808b5e96b3150c5ac4b719216179c2ef8a8496bf046c7514acf935a2b2e2ef890b1691176e56585db159d2d663398b9e96a704445e585db17992d3664085db1909080e10190ec963b163ca194b1b8b1e50cc49e4b19881a0c4454f4a158d1628524aac82704c9242e4aa81ab121626b2580c689183d27ee4fd816d0c352aae09b800493872b0c6719442935b26b4300860d1635242e48585e703da255408890eb0f7e2fc43038b0092172d7c4aa44058a863c421d7c5e70bca29f21aac3010d2e4d2c76b8ae1022637f465a42218dfa270a088cb8f04421abc36689550ba60ebc0d58209252216c45a6867f0d02103c5b8854b0dfa237c5c28b9f177e47041aa850102210ebe110890b16e22aac1d78404955708845b886fd16ee2d62202c955171e1014110854b03fa196410790ed0d5e1b3434485d3285a511c5b493e50722049c5a98502921725545c78b5f080a08842e98b71170a0ebc1c9890b0a961a84344865926d216b42d88b4d288e2aac876868106aa0e44093811102b21af441c88430f5e1e04a378b1d07922e842ed85e705c22c625d0cc2b0bbe302258ecb1d18052dc65b8947696a71a242d38b52973f19fc7af8e1297270e3c6b44b8f96e22e2635b8520970b1bf45ac4b8381860bf2485cb710442242c34a86930bce321a5c0d3d102691c66655860b0e312dfe027805303452dbe2c783e526f12d2e3e389d696932d245a54b6784d60d1c1324b63881e2a0e22385df0bb62a0a5acc6af14410d561a4835513c12c762ed85e7187d10161b2820d1b52140420246a19702176c5bf4405841a2d8a110cb1d080a179c2ed822112aa174c5b38955080a179c2ed8b590d412d9e207840d2862182c63e4b598ba647b258ec4050bce176c4aa8b670d412a0e58e8ca2880b2dbc11089550ba6163c5b3942d285d088654189550ba608841b2830f291e08341bc8da9175e16b46e8911700aa04d407f942b06ba101411782fd26d908864aa8b7104422d645c0cba10bbe2e025acc5d30b1e2d62110c22115072ddc5414b7d8c0233c25bbc9550ba6163c5b88b5996b250ba461c54f16ed08864618b71044233442ef8c8484432a445be85df191608846514b1d8c0a31fa110c9550ba6181c1108b1c96fb33cc4aa85d31696088610482210b612dde382915691872dc44aa86890d66163c1198f010356386c13884a7242e2a444de886b263628244618a1e96eb2d645b44b33841a2cca5b8c95516ce2dc4541c5db0c022a0a5b8c95516ce2dbe54285df14612d26300860d16912dae544860713792d9e344858f1e02109c70d93db16cd2da610781fd00592d9e32c85d325464da4107802c96cb130c2c04b638ba616c25b0c5910b262a7a5a5cd3d0c0e2d2a5afc58f1d512aae00d8415169a174ca1686890cb2453c33f86790ce62aaa5aec12729a5249e1f2892696b30f948a74927a29e249c2d64b5389ee1a1242cc1bd10b12d3632c85d30b6216b420a8d7a968f26ac30392b6962f102c8a74aeb8b62102c6c84ae99bb2443c2434adda2b24f4246fc6af076e16ca461d18110861e0441c87af0736230c46f92c489ab13543324adb8c0a28ea56bd15927b52b462a186e29593006c04d4397872e33f22e7c5cf013652ea563c7f3295a4932562c4dd0a8a3c44080853e956b2ad41ae4ac18d161b3c26e8684957f011c2814abd8d1643b45e34abb9b8e213a55ac30f0692054407f832e953f04c454f4ab187ca461a555cd8b0a052a9e02b9386953b2c5c54e4aa3893e1e224aac9550bca4c524aac95514f92a7e094802c90531acc16482cb1051115e29c8d55278a115c9a24a9da7462c42329c6510ca6487a549c379273125562f3895494eb0bd49cc4a698aa21212531cdd522111916328864523651fde3068b4689cb13943fb47bd874651042ad815f0f7906160d0818494c30e3c52ac0950aaa067a529c2f5292e48c2523c70501e928f62a68282945300d44714187830e14c2510d4cb0c41285626d87f694170bbc60d435186a20982500ca011407280c23384631f69280e85884711f6d28067dc90b908d642ca4ffc6cd28f927f674a944293f7502455c46358d5a18d24fcd1a5297523fe47f845a93eb2ffc8b349e7995e4a1c64a8d708af30ed42bc49e585b610824c6c38f131902e605d861b017216ca4f1c26713ba098a4f0c26704c6012c4eec0ef00d5276ea84878893a33f3c06880ed1885271e4c9811b138d273e2008a249397180c3048ca2939352549e0853c938b35b470949c389c62b0c7458818935b2c743038ca293370d24a49498f8df6263a4cacbdf0a7926463558e2f1f31263e3669126931b025415549558c1232643008c9692930e1c1ef4945a1ba435c2949058920f072451548f19f2e1482469d1770af5) (ReplayFast.packedGroup 6 0x33c7014a75865a0cbc0299120943b0154546802902690d8e8af86a9061e522c3818371070a0d8c1d6823f15691d8e85e8f43087242ca330c6cd0ec615dc1c1893c8aef15dc3304a058cc2084c4fdcbc7066927d659d83710e060e1453a83de93e31a941b98d4a93a71b3c2a48d68939b35ec9f28fda931b35143068b4e8d4322ac20786a0809f482c455840f0aa25064993804f0bf6541404b80c301da4c3c8a8498b97ae1abc2a18e13132a129422d89c912db00a40b848a388422634162946690333c6479a81748fd70b5431047c79532046c59547ad9616183461646bda416103ca8282150bf512b637e89fa83ff07fc2564697881e1fca314cb692545189e5b1832e8bf31eb40d0840d0255157e3fd8fe686ff4acc5084355a416369c199c12d024e35ea192d1a1280a4f620e0c1c113e2300c0e0c1c110c20c940e083e90d2e1ae4421878110721ebc199800b06fe08141aa437f8666002c19281c107d21a5c35c88430f0220e43d7879f13ae2ca40f68355a692281a192c1c11439088e8ac932e84232b7409a41c18abe0ccc1aa8b7707d21a5c35c81c1064a210c3c086011ef220dc87982890446206454841c183820d542218333001608341088415081a14049ef43558abe0fa434b86b910721e7c1aa837f0c020a5c8b389d8852f0a5c528437f87d207041aa832506660824300851300161a5c35c88390f3e18141bf8aa513161f1c35e81131b6d0dfe8b381131b6e29021aac3e903820c941aa8b770abe08341c686970d72210c3c0883721e620e43d786b726921fac3008289186a088e936837f169a4c249d886270c5206b44b5896d04450d561aa855f8c022daa1aac6b706ee0c941f486970d72210c3c0883721e620e43cf81c1066608240d5800b09a60b6c1aa85f913ea4ec42af45f98c022b3c97f8baa86ab1adc00582090d2e1ae4421878110721ebc9a48689114614941aa86010bf1270610185248fd7080c1c686890fd526de300860716290d5626d8689115636dc6bf840f024e4dfc6bd8319265d0c963008a1e83834e64942860306aa2ddc192835516ee070427683330d6e149440ccac30dfa242c066881886ab180c0e084ed0c020d520e0c1c10c06292a0e0c9b703824e6213ec63d0d95070634b833307d21ae44218781250a180c13e851303810c963008b5283832ddc35b85f5040a0e2c4cf83cd05b6070415690e512a909f61028b9903420c9413e49b793822a741f486970d7220e43d78603136e47a450249c187d21a5c35c88390f3e27043018b8722ce044c3fd8dfd1951270619983e90d2e1ae4421878110721e7c35b8377250a27043018adb172e136c345800b07d21adc594916703da044c17b845f0a2601ac4cf82eb20da0f342fa82db0d622efca3382a493830fa434b86b910721e7c3018cbb13ea274a199c333171126ee163823693174d444c549b195fe18345f848619376183454445df8c1a34ca101c20d0405134e15282ad21ca525a192c32519750cce58d85db07d21ae41998c0510c220e44f8879f106e27044f785890bbe2be42a8840f09a619945dc860d15e9218635b85230666301460888610c0e26c2430c54b17f60ccc6028b1b0bb630441f486b90c0a20fc3ab8b490b122184607840f181121864ec8861139930464eb89bb26e61efc8e481ed0226482c3098a3e981f20e43cf883709a64d6a604ca3710c229025b0cda711562d82602c33317f6083474a893d1b4e2d865b0920a97f74e64199c6b70a460ccc7b882091636176c2d78bfb180718044f94bfb8a960fa435c88390f3e18044ec8301150a471430284d3081e29022d7c9d713e24724089920b147e182c54443339ee21adc199852284230e2c7c685af0b561a0410843338412152c1998577881a1054280857686670e2c7c685af02620cca5f9cbeb1c752d8e3418b6297871bf42c04829858e20a229ac0e70a690d0e1a193b883d319bc0f4478380461e0a085c4930215074607281d084072f0c0d0820297d71ab471f4be58da6368a5ebc6fd11bd2c5e2c88b168d2301c43484bd189be39b258fc2b3163d0b0606c82c08b6f037c2db41678366059a2bbcef90aed1e4616d87908f0700743c140a9835a02a2085c1ad0215004615f8010979b10eca7b41d1835a0742388c0750e2116be77c85ae90c31a7c430412b986e04aa40acf730c1220525e5c5ef16392c6e58d8b8897931fec30192b6933f267c9958a1896373dd49cc85ef16352f1e02a894c978706849f14bbf84620bbc13042f7811e0bda5d9c42727d12e7e102838b09de37a41888bad129a024c155c2ad173e0aaa5d6c98d08422e7e177828696ef3dd45cf43258d060c945bb4ba5958a116c066813d2499147e60f851e946b0ffc1fe8a349743209c1564ac7819a2b1a5cfc8932731138634184e109be4e941984263a822098a5ccc38d27b918ce0638632971f082c02a8334970b1a0c5bbce6d16c52dc654f93a506692d8e1888a9f08be4fa25aec54f284e0404a5d43559a66332c1aa8b98902b18045f242178db60a92101c12f102a534c10b820296a734cc6968d3b169b18941bf4afb8dfa3f3a567d27b13ad2b2e14f8dfe8ec70e0c65d46bd8d7a4b7441c82db0ec64d541564a83a89e0f6a4d6c4a10e1d242e5618d5f0fad21e630c8d30872f33841cb44f38a5213ca2edc6930bb5)))) (q (q (ReplayFast.packedGroup 6 0x153c03e8baf065e07ec1058125084e179c84b943c80fb04a40f983af0622145c03484270bce02f411c88bf1c52070403e43af80d207cc28b85ef0252109c2f381c112cd07de067932483e704a40f985e7287e15541d7407d8cb201f403d83bb12f62eec2fe41f3805604a43d387bd03e62c5c9cc41f382521e9c01587bd03ee2d3c0f946278c4e4b5496c47bd840a2eb20fbc4270f4e04a42aa87bd07ca28ac24241f3938217d2003c1f3000e07da3d3c7a700d21f460e08cbc875f110c1d747bd80fa0fb42f347a7967632ea3b1cc2118c60e545f146338d3a1bb464f88508c4f337c66a8cda8aef541c15244d384d626ec13343af925622d21b7c0cb017e0dba196c1c123550a3e1d78a7e825304a401280c90032008403483bb065a04d41478513085504a609484d309de08144fd8de90cfa28141478577147a32ea2bbc94d009a1b642bf848d1975134e5a784d28ab31b3c56844d3825201a41dd9399041a27ec2ac8639038210065dd819b215d04a609485771ee104a6147854b02520cd43d3820d0c4e32ea094c501026204a49cc820d1af616aa147c069051e18cc196887110ca2204446886910ba1ef443e432d80ee01e40a2865f10b90a3e196828f173e281465d428f865a13bc6f48311153e08142008069077615dc28084ff0ec6145498a828f07da2b1452b81452196431421b8f4e851f08142008b1b051e134a3b1cde90cfa01a43838282865b0cb45a78524865b2f1c19a832d27321a0458c85aa8bf3241c507428f84d60cb433e80690d1a17c41474433819e2e0a200c239104e0f0e07782ac870b032c05f82fc86e318244cf436f85fa334a1b1d2d11a110cae1288080863b185c43c431388023372052cd390c063522034c069014908e6726806b008e0cd2034c67d0da201a41c2836f227a0cbc127832a814b0dbc0348363070a1a34052948b08660c3c35a823d06ba01ac0a580bd17624eca052c0a51dea179c00f8069070a01ac06080bf05f60f7c04086ff0785029605280690d1a3bd48d4820d1b6219dc3408311063a011c5c0840d0b5502969cc8069070a081417a8ba080d30e14346836f00d20294a45843304723b542a787050f860b941d683ab258e2b2c8a693c484730294034836f100e522c292837122bd0296034836f070a02943e183130cfa0cb411c8cb923990c4e034883b014b3bd4189806906de0e142f3820505ea00ac5cc80a486274e6459d806906de4e642fc8524814b23d42924069870a0dbc052867d065a01a465c80a586de02944658313014a1c141b78363070a1a346f086b5061e522c1c28a7504720d72189c0a50e0a0dbc1c283df0fa2029410683130ec620b420b4763814a0d8c1b787d1142a0e141288817041a20b498a87632962132c25087d71bf528561c280a506de1c141ec47d1814a0dbc46582f50fa1232e1c2870507bd1f461b780a506260e1419a8eef0d0219dc3468b870b564e62220cb450bc62d5a189c51306c502961b782eb0149078e36986cf002a4c4c5a64069802a1114220823900d102961898b3b06de0c4c0529399070a4c64102923105ee078a189c31306f20c4c1c28b332731165613585c504c10c4e29280a506c6136c1b783850d1a3bd4313850f241204a418985951b160ca45d8459586de3bbc5b083110bea2a5417988ca8627109c18940a586de0d8c1c2859529160c3c35a80a50a2a457c53a9248814b165418783630d6a1a345d88433014a522c0fd8b77214e04a429245958b2a1f441b1836f0d4e3bec1b8c25106e11f461b1836f0d4e3bec28a8385066a253400f8e2125f21f449cd842c8b2b149450a8ef5070a0dbc2ca81fb04162b6c1f2820d04a2131c5df45958b2a28541798ef506de0e1477788cb0d022e3c2d585f491973bbc1338311046d165677a836f06c60e14213852506271654465831306222dc250ac52506de0d8c1c28a15066a36c40fd8bf1070a0cd41058ef5070a2ecc1974a1586de2854188832904c2290450a81311dea4fa42138362942b04a40988ef506de0d8c1c2832d235228540fd8bf18bea2a523e8caa50fa12e3e5c793f695eb47dc26345bf8b7e288a535c5291eb1139695f84e50059277e4ef8a6b202d2a0e014841c9457131c224849f09160234267436386de0d8a512d443150527d65188a25096a28aa1b1c9f5070a0d8c57a82fb102e0dc42914a9584d2290616980808967290453984b314710d8e4fa83630a962a54777867d1b5d2a564fa83630a962a545f88269089247346d74bf18e0a0e145f84a7f951e178c53f4bf184720f7a54ac363070a1c1454a4bc7841a4e621b1c52306c627d256dd3e915b5290625884b714811e9e3d38502977f1d8c98a4b978aa2122a47ac703273623d21b8c38506e21c0c1ef4b8780aa2e025b1c05508392d4e23b934493eb27d42904b4f96764e625a6c48d1bf12ca6014801f026913d627a9250963f2a9419091ad099d2c6e24f81c2962b00cc018800487af09a416983d695ff03740e948f591ea0f5a57cc23b26f11d8e3b18af9087610d479f4af99e8e10dc85a4af59c9a01ac0988334902f1c1440b46278a021024313459783ae2c7ca7743638b2e0d8c3e8466189fe37921b1d39b06c62a942184597870a0dc438186608b2b1a042ca859715b72a7c1974acf9cae32ba55ac5dd14f127262a189c8954b) (ReplayFast.packedGroup 6 0x22d604985fa9127366c185420397ae1abc10143fd87fe0ff4620488d8062454a440c019004a1074a1d487d804e0c5411591088887110c152487998022bca438c41d16c6348a434c55501224a7a417c095071e15546fe882f033d21962248e1e90c33d1c1988fbc88af19d422b485d96b60f62415c82b00d520ee2538622905f0404a0e482d84e205ac93593d8905703c48cd48258ce24aba40ccb7f0431147e26e83728813147c20491a4902f2a641c58b2a8fd72cb41c58a9a8fab18243088af08f7b180c7b647ab80a620bc09947879072210c3cf87af0f02206213ec27d0555168608d83230b42460a3bcca3b14960fec516432f946a0cba3bac2fb05e6258c0684023803a008a3b1c70528b1028e13f80cd0d9a0eec11988310146090c8eb82ea8bcb001c412450985861792011c0230a111d5634d8ca08ea725b49a246ad8d5a4be2358c1a302025022277d34f25f10dce76a854f08ae1ac2094c54b09ba0dcc09484ee8e330adc9dd4697aa120fca332c38913ed188637e85b918263f3a043c0db010d09f6026827c8b9f1364332433f8e322d2c1c5833e8aef033c3d543338cfe0ccca694565882a10344e644099592102228fc54f0712173a27ad3d10a5913be1b987f289c317bc81d4443a5be0982204c54f16ba27e21f5c5431f2d0ebe17a82e2875318d47cc438b82363f5c97586b886f32cb4a388a9a86e70ce45d2436586b6433c544435b8c02182c51f433187522aa2193c6e105590a0e0eb877884fb15dc04c80c1050d08be9be89b0842320ac3a9420b836e1d52102cb6b0c022182101d14d076a2ae20ffc4a10c45013e34b804e83f7152ca0c41859d3a4942098c3b302e1001e5bb8006825f03fc884404780a20aaa003c12f16762a4c097800703f60d6a003c12f1676011c5498006808f04bc0c2812f026214540ff8b3b0d9a1a9c346804704160842023c12f02620dcc28a81ff0df62ca437986cd008e0a0c710827c808f04bc09883730a2a07fc3c386fb0d9a1a9c59d80690d1a011c10841ff825e0dcc2778b4e826304bc59d8a9306b604c409781fb931e001a098c12f026206161bc8b4e826304c428e8007025e2cec366835b0df628f49cc4131800e04bc351806903f6061409784f91676179c098835b0df61b342a882830d461a341c183270d0a10244f3821c83f71a8c37d80c50c3506161ad8551025e0dcc59d8b8509c207ea0b1d14d224904d6271932e825f04d4117838d04060614097835b045e155434686cd0d5a13d410287bd08861084451801d005607fc5cf825b09c638145b18162830b08bc1c68135030a080e00383791666048a0d0c56508aa4f2a0c2c12f045e0e341ad868d0a3d04be09a835b045e080c0d0812f030a117c1c68bd1075e4f7a117c22f000e0de427a41498292248ca1a41fb866207ec1f5422f845e13d4102835b026a2a3c2ce838b16c2281213ec6d90fa908be366835b0d1a18843568763045e151c4a884e31bbe32b40de80cb04f908be3b180690d1a13d41c5835b183e0d9409a8a8f0c1208ba3b1c68d09ea0e2c1ad8c1f040a2d842924621826a2a3c2ce84f506b6081440b44f5826a46aa259c23d0eea01aa234c2d70ec51016943863c86df02f403541298252529c2024047808e1ab41b7861a86270c4c65f435b997604d459d8cbc8447139c11143079f123f7c0024303846e0b4c3f5422f98d2267c117409d813a476c310422f9a0e2b8c613830317d104d6034813506f20702106c4b313e904d69cc820d00d20c1c1b28b33061e36a45d786e1127a2d8441681350b5619fc3398591043a11a4117876306b6302c29d4135a732083418383651b5224f45b08055061e2ebc09a80ff105a01a427a85a328564fc45db936c89eb4e64106830706ca36a449e8b6100aa0c3c5d78135020a0fdc0898b330daa044434686850d1e1ae441c82d909e920b69cc820d127a2d841838b330db620b42d586b717e6148210ed327009a087404b848501864bea416d399060e1adc49e820d06ca36a418786af16c22ccc36a86db175e1a345c38bf3041a205e5b08520900f1ab42904775a7e20d62234c30f175e0d7497a84688ec74c0c29d4469861e0d640348da925960d74927826087d7533c28183eb0b31102620483f3172e087468143cb879618243088b0c87972c243068c24860f01a40e041258ec623845e040a588d223ca03ecdd91ae1001e03e837300d20704547806900fa0dcc0e0882d063602942cd80690776083403e837303822eec4038639033641f40928289000e1dd490383cb102e396c42787af14661774869825b0492428c183909305be09b430091eb21ce30ba1e5c1c1079504960e08124905b18046a6481783822a1a403c893014b01a40e0807d06e60294034807d06e607042cec6090b391fde3fb8d3a8f4f4e0c54546b19d1603422fec0cf046d179e2808a1c88031ac429043af840a048a19acd7114ad0cbe51389cf14590cb6a2984d2847334643088609167d01f603e8b3b047101f6034807d07160cb211cc07d07164e620f9d32d091504a65928ac724c901f603e8b3b025237a49cc412983e604a403e867d1c4901f603e863900d207041dd8400824b18344df407d80fa0cd410681f3065e08e203ec07d03e60cbc0928128865f1c044f8423980d207049474125825e148203ec1f30252)) (q (ReplayFast.packedGroup 6 0x2a3423089e5a41e3fea4e3c0f321060adc0788f3301da3e8c018806f20ba034c846849b035a4c7a4cbcf33211610dc8899086923b29240e48996909737746ed86e2861b17b4186482d8d1244123d1c639218115b65ff891c88430444425441383da2792200c3f3059620b21f9c42118d63df21d7c2e110990d5658b8b6915d50c3635486870d9e4b942c7841313761a142b687a317a509fe352840082af06ac10481570b6209fc00593b885c71c742ee82c5938e289a13fc689014608240ab85b128421b8c24182aa82af055c0d585910b4609fc2a6943884ff17cc13f800b0a4509fe2f980a3070614920abc2091b4e17cc05186890a4a43fc005852081471b3433c86cf0daa06ac10492910c7216ac051801502ae0ab412e825b05d5028e33e86710d9a0ebc171827f0776028c12d830c84031a2404a8201220e19e45f2929a84034f0c52086d11bfa0e3c52a810100f2025434482c50402102c5da93cd07e64bc470c42c59bfa0e3c52a8101142a1084162838f14aa01e46fe810115d60d5452086d1012a1a240b6946709c614dc0b1921a94830e3c52a80790cea08242108a4102da294c2298a0a94a7155429c4a41a7860e3c52a8dfd020228568d280bf019a4bc49ec857f142928f697891a6942b133c9ec49db873602544ed87c10f3e1ebc0ba92fd28dd276e96282db14aa10840ac8f60937f34fc3008d4292f748c4980830a92ef037441949638f7a2bda497c54d0dfa19b4333853b1c2616cc0de82d710274534a2d46458aba191440947cd8aba1f3475a492b87c611ac2f5939d01092446280941c91eb23d45cd401d803a530a0b3c52902cd22d61c486890d9a1bfc882489383da25da437c2950799203e8b481748cbb1a9450a433d8d3a0cf49ea91728c83163c2f686a515f117be48893988b430b643cf85a08bcf3b8c64445799c5e2f5c2bc80d086df00641b7421586820dda100c215040200b2031cb1500c5078634281e1021a5222093c1270345152e6338ae10392346a1cbca97167a0724588404780ae011a1b1c363072e33ba28fc449298e4ee424244e18776005223bc9db085511a62e08e5688b3124423187b886c70e5c1b1441188ee1b8a195caa30b010c961f9934485d31c0451e422b80362a0a0d0c3f308b10526218842f018622e2097c98f085d04b6809900280b3016409685230df61ce2096c059159e148a093d3c72939016602c83230a46147435481270e7225ec2f886d908d204b4097868102ee4de42129216825b1ce436c85f10d5224ac191850313c226fc4498029062e529c0a492cb04d24edc413862b0186331a093c32300b2148c21880cf019a0efc28f40598466148c9cc8acf1976148c354822b00b21504174851d0db2148c3548687065604b409387a5005a0c9419081a08657025405d42e98a3a2544119842e80b308cc29186a90d0e08ac1258245047e108402c81370aa21044190832b10de0a24156880f125e0ba429d8a571e8a3eec32e8dca882308ac1198245047e108402c85e7026e154429186a90d0e1234195c04d21da0cac09940598a3a08fc125822b0aa2104445a8058882308cc122823f0842254429186a90d0e08ac20884f7065600b21d6c4a10c810cae18b915c84c7502c1314323945a24442908369148228b452984e106560c8c72680c308610c8e1b48a530bde28b474b8a410a9627ec270832b0646083c1348a75075a51744b18e0694eb1a2453a94328657152c525836514fe23742078827223d0c8e67a811106d207b410785a91c0e044c19586b9072620e43cf832313ae4b0c30a8a9094ff1a241b4826106ca369c53ac3d303c929065208a2c94a728b44888521145a244434483690a461c144fd8a53071244141d64a538466258c5294a6386ca103c2d84a53945a24442908233145a29040fd842e9497482c1b2405980b217ea2f7ca2d06d229044fd85ee948324442914a3f945237d2491c675124528ce36c8e82945b0da45198705145928ce51985229477044487c4a35852e3a4c30f871c94670da43818a2d9bda4e62515c06b24822afa32dc65b22dd28766c492cb055128562f68540941f3dec83790730c9e418a0d0c38f012a4f340d0819f22960fca202c405195d06060c0903f03023a1c7f148139026446a502c6cf0a8e4c6217bd1a105ee07ca4b3c6b512cd27de34389f693f708245fa92df14a527e641791a093ef1b3437d910693eb080ca2d45ef8e0a14ac8d544e19d2e3c0425384e105e618fa270c2330b1e1acc34485ef1e02386c6ea8b7509c1279e2ae89e693e3344c9dc914e93cf15d46f792e08667168c19949b7936e2c4a4e7cab51459270635485ed0a824b948e186d10b1e1a1c1198dd507ca2da24dfc6a90a2a21f449582191c1245c24ddc40b08264f924d8c61f1a6d04be359812e83e707cc263498f8672366a4bdc6a9046617c41ab93d303ca1744288827102a1241e1198007120e38aca4e826692db1c0c6f64967862e50da4b1c339085d254619c8bd08a3f4f4c9c043ad8e0a1f0c1728c8f05e60eb428f840888d31b3c1198469281e14ec495c6a90d0e248e33f868314c511a6119935906ae345c234817686bb092c1ae4907862e03fc45f48f5975217545d148e195763ad2429c55d10a5232e2248d8d09150bb636c82ec917f08cc9ac412f825e4d622b3c56705f9) (q (ReplayFast.packedGroup 6 0x20040f785a304cd07be02a880107ca39bc73893d10b5a170c0f4c50f085d04e609d805510020f94095813883bf1ca406e91a320e9074609d8055100201e40808d7b07ca10640e88555031a18a4a8541d180aa2004003852c827704d4845813b026a422c2809087039a13b400094531e6600dc66687250e2e272c20341cd800210dc0a7d4531e6504ee280846f210d04d6000911081db124c84640d388e2100a054c001293642347fd80012482421c020904502fa209c0358fa3003e035c49590891cde39c4288815102a603344918f14813f001c09b408388924222001c299050100060008fa301d23ccc02d80eb2106423482e81ad0106422c2b9809f0926000c07680d3017e371439187290e5a1c9c3a38e1903a61edc82282df0731022602d81ad092607bc8fd8dc48003423482e8083211615cc24980ed01a601bc0e684bb0fc61f843f391cf0e4e04d40e88085000200ec01880a920ea3ccc127908305ba022209ac13b1ff6417404f80bf02f605fc09a413b8106422c846905d0ae6124c07680d30072060c1989087044e4e7c04240b5a10a0b3c840409f8a4e02d40a79045013e3e8c0bf905c813f000c3418527029e14ec2a386e1249a411405a817b20ba05f47fd8103013e04ec194831104f9053e05a817b000602fc5fb40b5a0ba02d47d1808321164234249800301da034c05f8573035a07a4842814f20560cc484383530ad22024912946503bd0d4e06188e6866311c49cf889e83d342340d68083211615cc06981cf211a06b4041908b0ae6124c3b588050ad61b943748c07212102d6041908b211a124c00180d3017e03a40758f332106417402d8573035a07a40a79085078e0ad40e8876b100a0e642b480b52089053e0848353029d0b063b981ce83d3020c845908d20ba15cc07480d320561fbc3b791fb1e6603b46e241df9ff6001c0818910839b020c239908a826b05cc822410b896a28c2001c0832116423400180bd8ae6417205ac505281d000e041908b211a124c001810b21120fb405a8fa301d203ac7999083056e04d484887e507f247ec23d81cc816b4234001810b2112020c845849301da02d4399873723f61d1c09a908301de290205ad08d0006042c84483ed017a02d479980ef2106417415b82b1212242041fc8461227e47bc907854720ea3feca6a81df088d02d60859089016a020c845849301da034c06182c10e461cb4402874709761184238914103d2421a160c0ed1cbd042e041908b092603b408587e50fc647ec99191cf0582420c07580ef14823e8a160c083211639bc73882b5056e0ac4842909121020b047d1846723de41d40ef8535210e015c19889e520b914d6922889f0a4e14a40bd8bf920890cc606180bd07ca00b421691310b8e4f42160d0810106422c0748f330582423c73f90750536451a160d0910106422c1d081cd999a421a085c0ed0106422c06984bb08ce118c7d1908701d6420c15b81cc8007020c845908d092603b40858fa301d203ac7999083000614d476f81352122423c84483a108b2421a001cf3320ba020c84580ed01a6000a09ac0ed0106422c06984bb08c204d2001c05b0fca1f848fd80a90006019209ad14101da020c8458e6f0a6a3b7c848908f0b822cc450981350c85042e041908b211a124c07680d3018601bc085902b00ba06dc3c587430fc21d2c25d846108e2119c8439089228207a629388e70ad1042e085905c839b3b7c84881618742423a085c06f0106422c846849301da0304085850502c202a402d80011e6603bc84184492112021c1448293051a41d46ac908082c303b4041908b01a6030c3f084bb08e233fc843410ba11a06b403780832116124c07680d302161e2c91e87e10a4e12ec230846702c1042e0768511123d03b6041908b018639bc73880ed211e10ec21a8f33210e03bc07483e519fe420c7d1905d085a1414288850d211a195c2b981ad205601740e682b72122042c2e541cd8106422c249806f01a61c6c91e846108ce149c0b0d1412111042e15881e9210103b6041908b018603b41d084690b82141428889971bb240ac84680ef01d2280c910805d21063e8c82e81cd0e5e2014054810b05621b94232908081db020c84580d3018602f47378e71212212548468331210e444c1f28cff02c216d42df85c30a0a1444815805d036e03b479982c1210603ac7d1905d00de15cc4e38ffb0a0201549e88bb30d9625fc842817b058625da4e3c18315665192365c0bf018202f49f2870e8583017484690910106422c06980bf018202f416d864f05823e8c02893e520ba1c3c04090850d964cc428442c18106422c848864f211a06dc02e849501a601bc2849085059e0b0484040ed8106422c24a80d301de03a48418fa320ba0adc03792e701d90cc684680832116125406984371e6603bc07490831f4641743278471039a15cc9d542278106422c061846108ce344484440ed80960734230846721120f9c07684190a023fea0e6d1ef04ae41d2076ca15243216a483a408381da03c47d18f331552073484480832119073607980f1138e42441f68e2104d1020e82e8a2701a603b47d180f11e66020c7fd87290e4e1c8c02d80bf044e0cc40e6817b02fe04f4822433181e6420c0788f3301da3e8c16e846d0661020e39291cf0105290672f8f32944f06b48464a158836) (ReplayFast.packedGroup 6 0xef2001c0b1055e00e48448045210e0f8c0188ffb008242340d6807501f2519442480851e6603fc7d1800300fe420a001c1d5049e41d40ec8003210101fe01c908900020ad415882b7210a4204848807f094215c42674085a25e1ca40544045960e40ac0188ffb01125194912876f010a011405387ef0ae200e484480ff1f4611fc2634045a11a2c1c815808900623fec07c80392112125c0d680751cde39c470a80d701ba3e8c799804508fe39ec57a40898a0a491a042c0311ff605ec0c18e0b1f45004e0188ffb0306004a01cc0391f4641740188ffb0306004c24e808901d900e60428479211602f4843844900721c8c66680d3904e3cca042d05d01da422c07280bd210e423424981ad0ae602140e7817b18623ccc21b8197179d02163b5844900733704082908c8027422c06d80311ff600e40428f33002642244058e34802702f40094085839a004a033c4b10215004e8459087156e227c799872f0f0a004c21a908f010a11a42249091211217dc2264013a116421c55b8f3300623fec00984ed010a019c28e4013913e1ccc3a480db0072034c0098120810b036c0188ffb00721444846902b020a03e43a691cf0b0e227c0428121210e1184276804b107904160188ffb0a0a1444a80902a81ab035482e40bda11a112400081052282149c05e8235211502f628280311ff6124c288902b017a082a082c4490a0a118423d8fa3020a1444815410580623fec0db94030e9a473c907905c81ff00c47fd94650e9a473c236920e811300c47fd800108f202247d1873501ae060c39380d5099d03b624e8001099503562b88a27039d02a601892111ff502260188ffb08c211e49078fa2810f12741f69343296a39cc5a988ca80ff000484680311ff6128482e8d4101c606b4822817d0a52073c9028e4480cf000403f924100fe0f942b8908b00623fec799803301c210ac066848f010e423c21d881f00cd021e03f93b9010e0d942a688ca810f0f9402891c681071184233841900a23e8a033c6590002130476f864b2106019c848407f8ae2422c843807f010603340008f0a80ff421c2b8908b20ba01fc041cf33007a020a03fc031089201fc8159103015101fe843908b2112118c248807501ca15c40188ffb000201740d488f31f4601dc3bd817b0fde20cc3b68773055e4c8c3a380d1089a12fc253861d212100f66668c0108b100c601e81391cde39c40448031210e015428083e503de2004a2481030a9a232ca85858f257d00c603f80010272514c79980891f4600c406a857120ba42340d680872112125c1f1846b01da41140828aff025603fc3ec412b878a422401e844b0a4e05cc0de9085078e0e1484141058ede03fe8fd8aa881db05fc4954087827200f42248513013d01fe043908901da422c0008139007a514c79984490016144c8468137092601fc84380551002084c4a6408781da422c1448001027200f4a298f3301123e8c01885710922021c03f843b210e423c02a850103de041440040ed8512000409c803d28a63ccc0448fa3006215c47378e710afa417484681ad11da47dc0bf800b208a1124885810101330fbc3d44089800204e401e94531e6639bc73893750132022483a803501da422c23c91f720ba423484482a1053a03740d6849700ea420c84082b1263d03b609c8001007a02642a684a901da144c2808c1c81db0004a298f3301fe421c076807e81ff0224000803d0132118402683e503de107401380ff020240ac82281e9020a1c82044c139000200f49ba94531e6639bc73891b905360a8c841908123ee4234795908b0926417403f8089210e10ec280837d211d01fe01e81390ae204ec6668c010f7100f609c8571000205ec01e8fa3031a417482281a700fe421c095908b01ca073c3b791fb199a053a095c03d1f460654113407f807a3e8c0ca8139033e000403f92411e6501fe01e8fa320ba063482281a7027215c40bd908b01ca073c3b791fb1b8a00f47d1905d031a41140d381390ae205ec84580e5039e1c9c21d908f0a020df40ef403d807a421c03f904500f204041f28a8d02562442113c139033f39bc73891f680ff41741138f330062035401e908700fe04e42a7817b0ae205646b3819f0eda0e348e7808508c225c2113c03d210e07360009240807b00f406d80d5039a422a01ec03d027205ec2b88001211a514c7998ab7211641740d681cf0eda473c04284611ca5073646e8f32832f039443c413b8002118423880991f4504e682e8227027204ec03485f9132504ee09c813b026d04e600094531e66098c09c908702f604d48458197156e3e8a0cbc1cd02f600040268195031a065c8228071034e28c403580e51cde39c4799805b006e333491187230e520f1439381cf095e1e2c15782df210625cc3a2826684c704ec29242278272421c00081cd2222422a0e8c461108d04e602a813b1cde39c440083e5083211840e89045027207bc013810301fe40ac0f4858f257e4f44352851a83d30f946ec842f085a20748448505019e123c8468d630a521d34991844f050e3c12082c10502060f947378e710b4644ac0f493d083df001c4bf4139827601541f284190aaa3a4409d805510020f9420c8201000239bc738813928a63ccc0f7837d0b4e423c9e89131093e128c253908b04c610ec7828a2e83df0004a29813b00aa))))) (q (q (q (ReplayFast.packedGroup 6 0x516c04d8bbd015102fe05f88f11ae208d43f940a9800e01941bb80a528b6026c76c816b0152509406840a980fa516c2a180130cea14e4a57951511e102962a187d71c2619d450985388137150c24e84a1138901f603e945b0dfa0294261809b0cea52540548623037a04f2054d45b014a150c261809b0cea14e4a578405000e3b64101807d11ba019460b863d05aa23c41bb80a904c1029603e945b014a384c250809a814b516c2a186750a72001c19c93448137004c31e8e1280fb1bf42a1807d0cea52540c7882480fb004c310407986fe2a82032c07900fa1bf42a1945b00ca02942778623076627f4671809a814b0194a2d80790a86029405f8ce301a7026c4e440a580ca516c03c807d1db2150c4c889fd1f324c3433a8539292a0294065813d013652bc91b88f0814b01e476c89910c790196a2d86fd014a291c55c8623059603cc03240a5814a3b641d8838900f21bf41d989d100fa27f40348ce313fe516c9809344814b516c03e807913fa03cc3e18d7117c20dd4290407980fa3a5c37e8543019e030c066945b093a130c0ff84a100f2265203eced90dfa150c36783871ad2035403e80d701ca14e405287cb26ee001c09488f0814b01f476c80e501c501f606986ab00fa0292069c54301ee14e476c93c501aa05b406983b1070e1bf474b80ed13a22d44034914d16b2487436788ff0d1625ea07bced9278a03540b680d307623a5c07680690d9e19b433a84e308ed03b62a18457135903962a1892f2269038e2a186fd01aa035c29c838708b600a40b880bf0ec6264451240d78cea13ac09885b281ab0e1c37e8543292a14f427784e922020fe2069c6fd148e07fc17840bd8c321f3205acda706c902c690080a68153137429d87f326c64c5a053c61513b10296351880681371d4c5ef40998b62453c2c88b68812f0d140a94089a81a16b2042c699226d020e2c885aa80ff1a24532407b934e2aaa03cc70f0812019633a8372808b209c093403f84020d9201ec04d02020634099401f8056007c10c4039972a23d2018c39b1475004e70982d71571000e06082cb29f9000682e908d035a000c845857301ca004c7d1803d210e000401f8461196205ec0e7876f244a014404d8039211200c47fd83e50106106c2a98d7106f60b3481594650a0a06ac9dc403f8006004c7d1803f00b6034a01fd08d0006422c2b980e50072422424b81ad00ea00c47fd803f247e20cc38d922502f605f482280032116302c81580450c8e424201fc03d210e00fc815806521220adc03c908280cb0f94020c511230d00fe00180131f4600f48438051211a422c2b980e5035a00c47fd80010082420c0328079212201143a692250e261dbc0e7817b012e490c8dc8289210241d40ec803e808b00c47fd803d008a421a03cc2af0006004c7d1803d210e01440008e6f1ce20b0c15e90852102399c14c848307a60bf2032c0311ff603e401e90870006004c7d1908d211615cc07280392112125c0d684bf0fca1fa43f392250e821c9ca328141039e074c282833702f60f141ce8cff2772490c84284a703ee16d48488f050dca18b2020c0311ff600f4843908d0006422c2b980e50072422424b81ad00ea1c648488041097e1f949128045a8ca14145584041807a421c001908b0cae058201ec00300263e8c846908b0ae600e4844803d01a5000e0229087211a06b401c908900623fec020807900063e8c235920f014a1ccc2ab922528ca40ac24f810503762412001c041000600e4844908d092e06b403a80011cde39c40328511020a40ac897805d04f603748fa8f3280f3010401c9089008a421c1f180311ff6423424b80791f4600e4844849700623fec0008e6f1ce201942828511020a40ac3a6820b264615c40e8844a80f30f8c235920f273a112a032d10b07de00a424f8e53090248b40c887a88083010401c9089008a421c1f1908d00623fec82285291c8a1d7c11285eb08d60fec7d18eb901a501060188ffb008a421c020908d0072422403c904501f605f42948065024101e60229087211a06b401c908900623fec7378e71026a15c40528fa300f603740718f33210647dc150807880f700c47fd8039211242340d68045210e04d42b880a51f4601ec81588270afa15c400180392112423424b81ad00ea3ccc02d897702f64bbc5f0853909d2442a03dc1350afa15c400180311ff601148438041007242248468497035a01d407c87db1c2a05ec282910b0052026203cc19124e901963ad8e448007019479980030002141403bc8b9221501960018505008a421c7378e7100ca10e4847849f086217042e190910f120b0c15e80b480cb01140018505014e00c47fd90870082000403287290e4e127c88583ef00ee0354a8a817b000e0b1203bc4c917a21472001c045210e000c81580771e660abc000849f0a22442c21885e7004a10e456f908f210a1704161909080ef000c815803900623fec03b80f701f641140dd82cd18164f9c0a84077800640ac03f9083049e41d405880a7008a421c84681ad007242240188ffb000201ec84082bb057a076484290910e220ef473b872700f201dc2b88f81039d01ee001902b00fe420c157807b010a42441619085037e1cea042c0392112423424b80311ff605ac73b81bb0ae241140be816680ff000415a82b1056e4214840909100f6) (ReplayFast.packedGroup 6 0x1c40398903258224520ffc9690c0625f20fdc987073624220f7c913128e0e6c47d41e98c1225a20f0c09503a30744305860512e9074649686011251073e0e889588217073c1c7810b1c49075697893072349042e03a806f00e61b3c91981d51b3e042c6d541d5a466461436780950e6250041438015019e37e20e7c85f039b1834444407d80fa06ec28c8069039a0e242a7804500ea01cc71286cf24660f74222810ba60e042a0e6c07d037601a40e780a7039a1c1442f838703a9077e934923283ab1a1c2ac885b03a7363c43d41cf80fa06ec28c8872839b14644398069039a0a2428c885b0712153c0228e2500e648cc1d383dc839b06243b287a10fe2029c08d9278831301c4037896f014d01f643f807d0376001c038887b031221cc28a887709b2155c96987ff0f26462c0e74189814e01d40388d0d10061df4930886680fb06240dd8007111201f40e641cfa73625aa0e6c60d0c1622c450288f680fb2224381868700fa1994053807100de49843da875d12de073203ec889039e074403e933f24c21df442b851503a618044be41d38c0223ac772894280fb1c0c343807c839f073c444407d919a145403e41cf8c021b3c03681cf126d07463008956839b183430581cc80fb236c467866500fa22420e7c515064506ee4c1860112f10626038806f000e06ec46c890d24c21ed43ae81cf115a25bc0c4893f02261fcc0e8868b0a8a44d446041d18c222594309840f1261073e0e789650c0625e20e7c3890dfe274a0ddc0070376073c4578a051192182c46b41cf800e183446b41bb83761a8c308938b1105073644c8a05111d06ee34386ff0cca06ec4478a051132182c45441bb8d9e06ec2a2931910bd06ee038806f039a06240dd8764839b046c45b8a05124a182c49d41bb8fe21e848b3831f0cc613c474b88e483531a2c2924175814e05d4098414b812a32ea099c38306c9014e84e905f2002413479c84f321350126366804905d5013612d8358808f3dc4023800b01463f6c2c8805304123a6c099814b139a15942d881a9009a096c3b341a98412292a099c2091496011c05185130016082402985150d6a136c34584ff247235a42d8824906d2096c1b08707042e0ed4a334053808e028c7ed85930016136c1048053082a04cc281804d055504ce36c80d680a7011c0518fdb0b22002c1048e9b139a259c0d38053048a298a029c2090885011e340804725360c3c18a8317008e32ec2a8943b00a647fc016813307da4f32023c513008e140427e836517a23a449f24047862a002c02340538016136c049845f00a60aaa0d3c827078601aa04fc501013d067e14780fa832f1a244dd85a70b9106569478cbd040246aa0c6cbc91b9a373c3714097a722025c3424183814e203c098417f80be52ca0b9c42f086200ac2fe411d823a2a120b3c98f0855058661485cf1739057e2ea85d9146105464a8821c829f001c0524141931226bc0e489b482772474508407d8c16180409d807d0aba1824682815f28e61bac3fe86471b2504ee304807d027619142ce86011bee31945029398823b182453c40bd8c02293a03ec13b02820e6c1d186450aba03ec25b811d017a1f342ba88110f3e1ff4a39814f00d201f40bd89d7289a05d43ee811303da013ca4f8cce80fb1e7c4eb944d02ea46ac66c811300f9053e639891718da316c1868bc48283157434d826f109e21543cf87af0eee45f43aa8df3096e05040a7800716f1053e0348614828351bc0be8174827737dc0a0813b187212dc05e8c4682774e6c09d41418c8a290a09dc0fb096e047405e8cb68273348468f4135800e0dda098ca090c02281a095c36d000e145402c412986d60baa07dc0fb145d04862a78b92823b12dc4f3410b8d9e28f204bc109012d01f6455807c820b151ca224023804e008a07fc1bd1c31012602484b281f7180451840f799064d2c56640ed82221afa072c7dd02ea038e0f681131495035e0ab836481ab3b2c02c40d38716331205fc2f517ea0824a4640b98de61e8a054c36d1381029630a8b9081371b6c36c8566810f1b24806407d8aa21af2032cd4f073631da009c08700ca004c6b887f308ea516a009c06500263f9431b86fd0c623b6403e9495037a204a03ec07d09c61482032c09b00fa01944c587d08137004c7f286371db2150c57d809b0d0614e4745914d2685026e04380130d563b6457d80650136029410184790171029604d801315f6021c7f286370dfa18c471786ab1db21b3c4e48325037a1b7c4e8409b80fa35c45f08520810f001c04380a5026e137404d40a5810e01f4032822101361374290409b80261bf431886ab00ca3daca4a408780263f9431b8ed917ae516c8a6808700fa001c9808521268a2f82043c513089235c203ec0130be2004c71786fd1fca18dc03e8ed928b645344e485430a2e1a1c31886ab00ca1b3c3798087243a12b41a0832a810f004c03e8ed90a863f9431b945b229a38bc069407d80261bf4a2c85430c6206f4043853c8027004ca2d809b0809004e00380a528b6026c03e80651db21b3c0548bd70d5e04744fa816b00262d6406880f107d6148434584dd249a35c43f98ac103c208541a840a98152029416a945b013618f2054c00700ca0ddc052807d28b63b642a180a90bea23c405f81fb1ae21fcc0b584750c562fb413040a9814a)) (q (ReplayFast.packedGroup 6 0x149201ec6ff0d1219942a28013000e493468087f3007a04f41b28321283507a634f84d483c72df467941e194c60ccc05a41df8ac6313a0eac40d0105074e3ea8aef0c1a27620e8c233281e53920e7c607185907362a680a31fb1012633e80491ca105fe34484f4801b00340bf41bb801a4d920d0c00d0a11064e00685b6828700340a14191801a4c7a0c4c00d1b71061e006917882df003488e416d801a1c3200bc00d002d057600682e682b70034317410b801a1eea080c523008e149207fc0c3236e078a075c1bd261902de1a68a30815f030406190e8815b0d949c286a1016902ae055829105263a22055ce47051a392a050ceed0f220a4483c409d8dae1b7c1ed881a808314440208029277a0d3a04bc5c10be901f61f68f1480eb206c04b4073a21e03c445c4071812a509a036c10112210036036800d0d7e0fa4006406f800e029a036c06d1212001c41c87af24c22762036c0070c02275c41c87af24c2240a006c1cd001a217a007d17b258900360dd800d00ea003c003807300de1454036889d1142224444d90e310061df4930889480db01f4436806d00e606ec43f8d5303921d743e2938c80df01cc003800f001a01f4038807500de027446888c71122029405784d70392061a04ec00f0156074c4394073837614640dd807100ea01cc3b091630e160274686853109b2145c49a409d800e003c468926111f901ce003800d10b60624439406d911601b443f800f00e620843b880a110461df403e8601013901ce0dd800f00e201d403980a10c02253c28c8d0d1275028603880751296343429989370a26250a039c07312ba180499c407390061df403e807100e602b40508914815b01d403985ff035625aa055c00d015501b6006806d114a003499e406d80fa003c0dd807100ea01bc0368953123607240c384d709b2250428a894680db003c038807500da354c3b091630a5e252c300894e801f003c09840aba67a2292007c00d10b6003c0dd80ad015602dc28c895a816f004c43f40ab815a01c403780ab000e004c0528d5b198902ae007807100de250405b87b50eba25bc05540b7801e498405540ad801e01b40dd807100e6354c3b0870b24c20e041c980ac815f001c46640ada61a02ae00388da80db01f4436400f80da25d4036807d001e02760388073121236ec48c400f80da01d403987b30eb2180c2ff896b001e235c04e8908801f06ec0078960813b25840dd807100e6527c0f692a480db0034036809d0c02229204ec07100e602746a987610e161804050cdbb1205027603e80fe80db180403e81bb001a077c038806f00e62294481891512ae36ec3da875d0c1624a417489d712de146449b400f8426527a006c1bb00fa042c007800d02b5003e007800d10ce0e6c038807307021ebc3e0806d0791003e007800d118a18344c3406d90be21b41708888801f0034343817b014202bc055807100e61b9436680070d461bec0079377015a4c34943809d1c3a413c0368697206a02dc987904d0a4e15cc2b5874b058101b61db806d01a20cdc03880731c3a412407480eb06920d1c790415b9166183448c40ff8c022452056c6fb0d46003404e80ad00de01cc9869287037a0ee41b68fa6801f003437d86a300e201d4039800f013a412a007c00d001e02b637d86cd0d0e06440c986e2801f1bec351807500de01cc04e8faa801b01d4037807303c205b407f8fab0d22003498692870e9e5022006c15d03c203fc348806f00ea01cc7d5800d1f7e4fc46a0400d80ea03fc03781e1001e3f2c0b7816d0d220b347bf8fc7001a02bc05580ad039e1ba4282891b121e24cc1ca81470c161814108400f82ba05b40f080ff0d2201d403788591f7e003c282807500de1a441668f7f00e63eac23280a1015e01d403785b50341003e0f0806f00ea03fc34888591f7e05740b682cd1efe3f1c1448cff1f86056c00792e506c5056e037807500e611947d5400f80de01d40398fab001e02b42da85cd0b823e947e4833b0b3e08a47d0925725b61e5c7d9815b1f3505be03a80ff00de07840b68691059a01cc7d5838f0aaa27dc24493cd28463efc0b78fcb05a20eb492385b500ea01bc7bf80a1015e14140d0c0110b9a3e920b7c38f03c201d403780ff13ee01cc7d5855528463efc0fd82011f8e1ba40f4415d82da078407f869100ea01bc0398fab019e03340ae40ff82da03fc06780cd26ee12941df81d502dd03fe0b681e10d0e01bc03981d11b3e38740b781ef0d4627dc98680ff034107be0368401228105be0f08e1d071e32bc0b792cd055105be03781e100e632bc0b68fa902de450410089690c1207ea0e8c16d25e632bc0e88d8903ab0754657816d03c201c403a806f1f1e3e447c381cf0dd2145448d890f12a625041ca8d0d11de200c3be8f8524c20d9c46d41d182da4bc20e7c6e903de256c2ab895282df01bc0398faf1f5a1ba47d4416d83a227dc10081ff071e07444fb81e10402082c0b68a1d00da01d4037840112ba05bc7df82151f9505be0e8820113ee25740e7838f03c2082c29b845513ee01b4200838f0402082c0b68a1d00de05bc7e08619266505be4fb806d0d9e10041c78201041605bc343806f03f618647e6855d03de1a9c18588a284171524038806f00e61a447c1816528463e447c381ff0dd21b9c10582158c3207ee0fd89188417) (q (ReplayFast.packedGroup 6 0x361400f8e61056a1b7471e851f1bb214447798e01092e042a01bc6d702c63b740018eb30dbe0f6c71e83c70d16077c34491151dd603ec1fd83fd1889007ea7a803704aa03bc0828d8504aa000c75980df00b6127c07d81ed0d1219ac33386d70d161a3411d8e810566010478485d11bb210c48878ef30a22007c2dc8f03093238041448627036e056c1ff80ca80833a040018eb30cd21a1c34680411c0238f43cd80b10f4d041607d86890d0e0a3a077c03704aa03ec3448687051e3baa01bc03729ea3afa070c6670dae1a1c181819a806f35bc01b8ecd012f10e407d40379ade00dc04b86870d1608fc00085211ade000c74f8ed10a223b246fa849b036e064a065c121063a34aa04bc0030d121a1c02682690b9a022c766404d8d121a1c04b4013887210d46be400380064ef2008cbbb1dc1000e00181350d121b7c34582fb009a004412082451ade3b3432c8429260a032c21380fb296210e400988711d7d032e0be80fa802304d421480030eea0314026800305f60bcc36f86d70022031c2b880cb04a2096c7278d6f00260f64718817b15be28fa065c04d000636147668e811c7a14441e880dd1c02497c76e4011826a000c17d80c5002219ac2e98271277d013600182fb0d0e0964a2980130352209ca1340138dba1a2436f86d70d161a3409b818c8023199c36b83a88007013409a86890dae004c48083850006096c00880f30e762edca288104802304d4001825d048a096c009804d0b6a141436e86871d8a06a46b7800101c2032c75d85c10a223b446fa84950021000e009813512020e1400182fd01de05ac02680fb103605f67668ec5087635ba001c66b0cce033c001416b870a2404335866701e605ac9fd82fc81970e141648bb7078203cc5e14013809a1a2434380cb033e004a065c0cb0dae04d40268f0f030a06fc0de85d304a2096c12e86870d1a06a46fa8e4f1ade38c47088571006a037451487a7014e1f7c0be91d0830b0bbc50586350781032e065804d1035032e09a86d70c62013475d868703822eea063c68703510136026814d019604d436e866b0cde1b5c343868b046622fc46f825b277e14949498580809b04d433586670cde061406380cf05920b1c0268002830b1a1c0c281a90dba1b5c2c041858dba1a2434580f30e76032444084ca82a318e40a84135826a058e34386890be905460cd8ed0826b1a1c3d3868b00161a241f486391e1204d43de81218242189430b8d3a826b0fa4345800b0c723c243448135026704cc69541358c06182469e4133863a34b2090c9b11a65045e77e8d8501f6207421b8eea820b258c75d40e3897a192442640d3a402038c8e840af904e514c62140a38e0a028c090403d871e276a005c0a101da210c3c088410eee034c057800b007a041466281df022e180456981c92622320a08bccc507d2335c6688ad51272181c34981c922da1aec15a8a3124de15ec0dc849301ce056a082c0af020a269405781050c02268a082c007020a0fa4003838b13b104169a5861481ef03b441c879f03a61f741e540d3800e029c05780d31462180407b40d3801600f40508f7101da210c3c088410eee0fa4057810501a64d2c0ef81c922fa45b41e6857b03720ad425c84ab096e24e466b860702b504161f4810515ce2b4c976860d03561f1a082c6010c0e06ac3f540f590d2086205ac0b50c1a073a05acb0d0c022c2a057c205007e3dc2005c00b0141004e09a8ecc8017002c37e8205000e0e3c05a801317ae02bc2bc8b8917d6242a05ac54f275d002e05a86fd007a002c00386cd06ca0e445fe40b5814203b441c8007001629ec0e980b526ae18442d08b2c816b1adc05a40178b1a162c39e801681af53044c4400b800e02840888b89067e2b0c1da800b17ae1bf42a68b01074a1534440408f9c5e1bf408b8bd7002615e48a6808f18ea058a05aca7b1605028601e81c0809f3bb405087691f6100f607a86ff01ae3a5c05a893d1d2a00f437f854d16ca270a01ec93d01ea013c01e8689026602d4356810522a23de2082c4a50209013e05a804f16721ab2027c13301ea24f445a86b702a2013c292415182661bfc07a80c30182163c3f640b581ea24f445a803d1d2e02d40f681fe816b001c0a88184809f1a2400386cd016a013c0fe93d109f24f5a0c2c3e9000e076c45381fe82a302d42a88a4b081e05420a5c58f107a453a099c007007a1abc1f4868f0d7220e416c867301ea04f459a813303da044c05a8184826720e416c83e90d5e19cc07a8007027a24f40f688b5241616ac1fb81fa81eb4e640a581330dfe0bd407a414b8266052c099803d04220bd41d88389298a47f4156421187121ac4a5d4133800e4e641b286cd0dfe0e1c1c187bd02661adc0458a7b15c227641c58cca82674e644af8387026638bc35586ff04220f6ca218ce31975084617c8f9882674e6437f86cd070e04cc7bc420b8d6e17d2082c0070d9a1a5c987403d8416041401e8cba820b1bfc2a391351d6219b433381050a7616cc97c944305f238341f99288841700f49cc41ff800e04f20edc5db0d7220e441b879f03fe0fdc09e9251014e2d2410881ed03b6082a108c6070c020de49be420b8f5a07a459741ff8d7220e416c81fba4a2029c0fd946d298107ee92880a728da205c0f7c601153504f605387bf045d00f601e86b70026) (ReplayFast.packedGroup 6 0x27600191068117000c9ed407b80064f42038c00310890196001868480c7127c0b3400b8016001c7b881ed041204f202bc8cb093e4d32005cf7106ca002c100820480173dc41b2805707d2001c03189d90016034c5dc40638c0216ba02bc057149e015c3008a5080af0fa4003805713ae0e2c55792b523a1015e0038f7107d24a8c30080a117de1ae441f875713b20e2c5738ae515da162431285ba809b000c461404180061c141c38071220e0254530918524e64aa415540398d52150201bc703071220b4338938a8057177407d401387fe03ea008c35f14cd002e1f494df2415000e00580110cd61a1c34589850006004c2908247277e01ca009c0030d121a1c0cf8ecc80071a2434385f50b6a004412b825f0496004400188271c9e3a7c00085971b49002e07d800b0026004400186dd0d121b7c36b86870d161a341298827008a0ab44d3803900f636fc6e4829304be1104425400b8016031a00fccc5253a0292005c68b0016004c00880030dba1b7c36b868d0b0203c4a29825304be091c41380af24820ab41b28f650916059401589ab1b92374c4258dbf1b8600142cf828280270044344868b00263b1407d801f086a332475f401f80063a7c00886890d0e007c76640138022000c74f86890d0e004c00fc2570bea393c12585b50002165c4138da480271a1c3448ecd0116004407880030b9a4eda008c0fb006e004400186890d0e004c6b2801f1aee01041328d610bea16d42cb89211aa10106344868b0026007c6bb83e526bd007e00f80131afa10d46c294ed003e004c6be84351b0a1a2434385f50b82361c24a85b5006e039c0088d651ac201040c38d57036e3602009c0370022007c00186890d0e53fc02b8e7900c63b9c0098efd0bea16d47628255009a3962031c0570d121a2c20b801f002239e401b86dd07ca24849af950b1b5a39642da859680af00dc00886890d1610dc21d80571d0239d420b892106fa0e842308d991c863a1415b864f0315015e21b8057179a095475f868b06f9015e01b82b3086e004400f80030d121a1c13285f500ae395449083a1008236547328e5d1bce12540db8b8c80af16d400194ff009b1f3ca7840378022007c00186890d0e1a2c7558d6b1cd653fc01b8723240e03ec21b843b1d4a3acc1be83a10bea392ca7994a280731a2c3468136806f000c6668ea50d121a2c1f2892116c6018a008c01f009a1a243438011006e022c77e403784923b12008c011007200dc14486f705120924344868700ae0fa4091405780063acc730828b1d3100de01c82490022000c01b804d0d121a1c02b90e516ce0d2c0458003003e016c7598edd1c0206d40c481171e11015e01c82490022000c00f803729fe013436f82a500ae3acc7308e99022e37647848e391de5015e344868707d209da01cc003002201340b1826a802300dc026801f000608ec0088e9f047608fc76683e9179a077400194ff0cae027414480650bc2015c01c829b1d76369415a888c813b1a1c3448d390dba1a2c3468e0924ce3afc2468312807309b434686870d1200e40f68393117630ca032c68702a1015e11d823f1d9a195c34383e9137e175c3468689007207740f68e8d0562015c1c983051bea1a1c3448d390b0a0cdc36e8c330fba398c3ce8159035e03f48b181e919f205746ef849109262db405b40578cce1b5c3438ebb1866288403240118476077411f804d0006199c36f86d70d0e524418182d307ae07040708010806f00dc11d8d6e806f013404e8d8507d21a1c34480031ad6007c6be86571a722604346803901ce1b7c1358d61006e4ea40f882ad054a107c8728d7916ce0d2c2488d731aae0ad40da815a809b015c026801f015617142e68efd1e1202c4730823b1d9902c632782b70d121a2c05884371dd6105c4908461031636ca058c0350c9e0adc14a9152815701340584057809a000c2e28eb2809b015c001804d04763a7a02bc0ab000601346b5801f1d5610ec2da8e4b1cfe1cac39f80568157000c026801f0ca23aaa026c01f009a193432b85cd1dfd0136055801f0099015e3de85e8809b1a2434580fb002610ec77388010b9a105c49080571dfe11846d6804d1cb102ae00f86890d1635f432b80fb002635dc20b8921100217342308d5100ae361c6b0804d856e062a01bcd610b3e35da015c003015636846ca828b1b39007e0828037003e000c3448687009a17d45b3826505a600ac887404d809a03bc065801f000616d40b5859500060924020816f1c9638b475b8e6b1be2126ca79810a82df016c06f817d1c46399472181ad0936050c406816e82fb05f424d84971d0a3bdc2cb94b51b6905f606f817d1c4e378c0db818682fb037c0d681871d0a37ac15b810a82d7000c7598e611c7a3c2402082b70936042c700404d809a4a5401b404d806e007c00186670dae16e40b5804d16cd05ae33386d70b72007c02684a10006099409ac5cd1c5200ac21640ef8196007c00186890d0e3b247818e5d1d5e17d412485b51cfa53c4903872329b9032e6c28d5d1b0202740d686890d0e36142fa85b5003e35840018d6b1aca165c0dd8d51092e52d46bc40b19b0a02761248d6e806f02c401b801f000609ac132823300060272058c037003e000c02086670cde17142ca836101390106343868b0a22148201bc1631dba3c0c01b80031d66)))) (q (q (ReplayFast.packedGroup 6 0x67c0234141a1b2438404b8f5a817f00fc2a983890e0602fc4128540817f00fc38186c928f600fc0a085530e0619ec2818c8f017d050601f855307121c0c6f281410d92323c92082ea828300fc2a983890e0620947c94133800e3d8c09b8fe6805b00fc01692e4823f00fc35285ed16de4b92089d3b9298e42a40cf90aa81db03b452f8a7681db15842ad8a5881b717c401f40d9889202b2007cc57001e15840ac8164815b05ac09940938aea196c89d40838892121402bc057098d01c63408677094e1742018c515006201c2023d05b21c214a486f40318a2a00c46db8082806313fc049840f00622c7458b9438806300c402386f10b4a095c12a82eb0155024e28a8093041200c627f80ad081e30340189438815b145404140478a2a011a047cf570a523d6a029c0532171002e00580ad011d02fea2982ea815b002c05640af81b60364802404d81da1de200ac0152021002e28c8375000e002c2a78389008a1f0c17282eb015d002e28b851927360dd4003800b026e0054808804d201602fca638086817f067c0a48f1a809b4e6c28b93b8802b00549dc900a802b0654a63900c8017005400381b9052e2d1c00a80070372002c05f94f8808304440b340158226509c02087050a9e16041c4819d009a05643668671023e47cc00a81bd174e0eac37c816325261c52084cf5d14d63c9a029d0bb0a524142016c6590152073427b858f0d4a103c2068415037e174c9cd81ab1e0e14540e48065005a1bec8e183bb0c8208340a290aa805b06ac35285d316de196437b822d005a0424086858f039201ec9cd865d0c82091c120842b0892461c2478ec3107606c40a088e9033639a458a819100a60af462f414182822834507865f1535073632c80a909ee103c9cd81cf0b1e1a940e68064839f4d0c07b41cd8aa6163c352840d0cb2174c33e81cd0db6470c31484fb021a06720e6c40d0a2a2cda0e4c6d1166d06fe0df8515248d07064cf818d1ec506fe038840f222a06ac04941338266059a0dcc519007d06d63068afc8367148438081af8a4209fc2a040fb887a03ea0d4c4ab01f5067e21b80fa833710ec07d4195886a03ea0c9c4b701f506362f180fa8313149c8d240118a7a00420c3c53f002105f621f801082c3114c00841358a920042099c545002104462718010820b1b3c008403d8aaa00f2024c67100910406253813481ff1544a0d40e981d203fa07bc6cd09c103b62cd832e81cb514c281851c816b041421640b1820a40ca005c00b134d02b60058083039a4a3a049c00b1645023e00591aa8107002c65e407180164a3a023c00b032900fe00587a68063102c041400b816a070401880ed10721e7c00580e4806302d43de836501f603b44218781007e002c003839100622a7407b80b1008e152c4378b42808f002c11c803f016a1ef43068397057100c605a80ed10861e04005803f000e061c54e83cb006205f2005c365031a00fc005804701260824a3b80ad0dfa081c00389510aa2023c38f93e503f243b403882550476147c6978449285e14e42c18160815b06340058551011e011c2c09476811f063401f800b008e001c0c94071831a002c0238111012651dc103855108c20a240568ecf011e15fc262807100d62182047c18d0016011c2a8851f031a002c0498207000e00fc4a885510e3e4f9418580ad022242f4023820928ee0a24359823326b24f3c000808f281e0e4c02f905529f6108451d81b30312428414f88ca815b02b40498209041502b60c6800b0126081c003803f12a21544056871f27ca011c1049477047e1acc9ac808f281e04ca056c18d012607e4103803f0016011c104823f04ae0baca3b800712a21adc2fa895f157a080c0cd81e4812706340058551008e147c0c680ad001600fc003895f0202024c4a893e4812706340058551008e024c4654101815a257c0c6800b0d6e04040478047015a1acc119819b03a204ce3de80ed106e0634a7d924d0022142c099419b800e00fc0c68951016a15dc215416180221ef409980ed106e001c3de86950a1605820c9c951221502b60c6800b008e06ac0ea842e807f02b40cd9399032600fc0058111000e15b430089d88337064c05692aa832702b43de803f0016044400389d703262d042b68c22832702b43de85de82674a846754121824204ca0c2c38f012a0bda0b5c4dd002102b601f818d0016044400380ad081e07b40fe820f02d6044c8c780a6807f32ec01f893c81cb06340038184816b002c07688390f3e064c0c68007016a03949cc41938016064c0c680471459064e1b489fa831b06343008a4f040a3dc41f4803f00de0e2c4d1418d9ee208141f4803f00de29441c589a480634b143248030830f1ef43fb4185816a039607280a682fb1ef457089d90f0e319a056c0ad10ea07820b7c7f3002105ae2a8943b0bf5059e29c801082cb493400840a387f603ea020c0a3008232ea0b1c67d099a3a3a007c00f1e3102f605e8a5082bb029c75189b282a33c8c2948f52827b0e3ca0f41238a2e1c040918e2f159d048e35180070d9a2b3c39c80ee822f14645e4410b98aa1804629400380062b72082c003149903f6001841081df000c23b40e78006088a070c0030add034e00184e48197000c56b40c78006179205bc00310d502c60018c1e815f000c1e940ab8006288a050c0032949) (q (ReplayFast.packedGroup 6 0x32c1f29187203a32bc0764027804e00ee02082471ffa094c7fb81d7001a4014159825f203e209c00280af052620d4810803529e216d472b403580760a4c3bf92570e261e5c0fa818d2495009e01f800302460034802804106da3c7402d80df0d92407c04b901927720f9467f85b5230e40740fb9021202a19340d0400d808209047fe824d1fee075c00381150e463704903800d0a0a14447e9813f014e358c5878130801b00fc001804104823ff41268ff7022a1c8c90380dd03ae09641b68dd7006a05540a9899b034a009c80e9015001a0afc24b845d0d86040c03a901b0b6a0fd201ac003007e01041b681151fa61b1c361901d01ce186c01f8003000e010405382411ffa09347fb81d70e46481c09f87250e26370412c8f1d006a03ac1c28fe3030605d414487091ac640f43ce81f50a0e539a073c03f000601041208ffd049a3fdc0eb81150e46481c09f80e72029045606e804104b23c7412691a31fed037602082591e3a03747f74103807e3c7402086c90206401406f901f0d86025c224901920364ee45b781ab0b9a08ec37b90211fee40043268e368203144401f8fd300820db4802901f1e3a037c02d901d036e04547fe823b02023fdc81082b70c9a126c0ad828905161bdc8004115a03e3c7404b90191bae086c13281ed03fa08242d380ab050a0bfc800901f1e3a025c0188007014e04c40ae91e104e6293a081c1030082163c90a4107800610ca081c04104b200fc001901f00823c7404b86c720320d0c889881d019e030c81082fd016603ee0ab835a81cf0db41dd407f8c022f62036c00304f1012e3c6804b04562354a028ee8808300fc03687011f9e0102029c03f0a2e17c40d94041807e01b428b870100a601048068007052e01fc85e81af05c501fe01f85f3022d01b6834806d00fe000c01f8007014e010480680530276046c1bf88630de642f44d48297038200ac38e949f035602a40f68989075e540a03fc041201a014c01f8003000e17cc1b8829680db00fc83480530082001c053817b00da0fdc03f8061104e012c7dc80bb033227749c78159213e174c12b80fb20f61f4c3e49475026101fe8348f4301ba0104806803300a614742828511236a40ba036c0530a3a14148348041201a42cc0368f430a2240bc3fc946480db00fc41380bb0f1a4e3c2f9804c80a7041c01f85190062036c37981410195010601f80e70de642f402080310a32140422490b3012e3d0c4138a691402291451c8a370aba42ea020c03f01ce42f47638007026e4c0402086a50a821c0428e850d00a642cc9728097009a3d0c22880911055014e48887a5020601fa020c03f01ce42f40038dd901b210bc06186a728a615047a186d9012e0104859806d00a5041e01f80310892146456783352175039e01f80071d8e035c85986c10d8a17cc2f88dd92176036425385b901ce00c428c833481cf04dc70f804c81b310c421680312601035e48887a5007e1b042d1807a81a3064c65340cb8062036202fcd290c02349a00bc39f23c6187c30685bd109e214425e805f0f3e1e548b3811523ca04642c280168103145c01f401d86da00fa005c003052e04ca001c03f06ea00fc0018703001600749c785f314fa3dbc001c609010200fc0018703001600749c785f3000e1fec09b81930caa08e417a9002810300fc0018703001600749c785f3000e1fec09b8081201902869dc94c72016067c8064081801600fc0658003003a1c0c263832101a211f423f84750102217436a838717be4e3c01f8003000e1b042f980a1151a2c1406b4081807e131c068847d1d2211fc19080030d52457c07381292632127c0e18081020e168c4dd806523b604bc0878170820f0204001801d045623540b886f5020d04be0018007003a041c2d485a3009e05fc58281ef1531041e0018007003a08ac46a897f296e2c1402794e881cf00fc8af870304ba25242f740d1807e1c0c6f6812f2731032e01f87031bda00fc351938b273100de2f9803e80471e0c0114003807e000c0058703003a4e3c2f98417098e0074106804d2165000e01f855507121c0c1ef83d9000e00740058045271e091400186cd020a04a45d391cd154a06749808106800700fc01b8703191e4e6c00e800b0a3a1a9c00383890aaa4ebc06585550712001c00e819d00064e4a065c03f0e060f641ef82c9037a03440658189022205840b340cb807e1c0c1ec81bd01960434073885c826b064c4f3412f807e4e2c2f99346817f1b4c1758ec7104e02fa084c55b022102fe31580f103e5023e2ad81351bb2059a00ec03f06ea007401893b918e200fa034c06914fa057c5424069831a273a00ec03f003a17cc2f8808f00d200c409785511975007601f808f00d2457c1ba939b1f261bcc33a8673021202fc0408a33229e140c8d887ab003a0cb205fc03f1f2619d41ba86f30a3200c417d80bf13ba514c22f816f098e08340a0c0ed217502fe01f8f930cea0dd43798519006205040b79237098e083405f4141807e05041e78f930ce219820a0c03f02123e4c339867527360dd48af808f00d20bb4281914f003a1eac2694109807e0dd44b640638062018a05fc0ed0281023e01f8375017d011e023810902a2058c04b808f1e49058e86a852920ad05460cd819502a10426084819b032a3d52084cf5b012e4362023c109128a) (ReplayFast.packedGroup 6 0x3fc089403b802e00dc95193690079008e00b8023021600ec95180448077005c1048023035d00be018814a8047005c0118015005e2f2c089402f805e008c00a803b0a3a005c01b81b10b1e453c1fb92a303da022436d86d90da206ac08c8015027e001c0a58e9100f201ec08684e700ae064c020847f08ea0674582818702ea156c30680931365015e05280e313d500ee00b8023254607f401b81b10b1e022436d86d90da2005400381c700162dcc0a580d3223201e2017c023002e00dc09f81ab16a9008e00b802303c601140f68209150a00bc0da800701c62752017c017006e04fc4c64023802e00dc09f8015005e008c5ee8ce919f6005c01b813f002a00ac0c9804126d22dec58f823729c5008e00b8037027e005400380310236008c02d808d0da21b6436d8b171d2201e400d803b008a015c03480950c7501a613481070859015e413950a808b005c01b8031004600f62d889e109a608dc06092408077005c01b8209034e134a017c02f0076005c01b861f005602e201dc017002a27cc01b806f0076002c01b813f008a023c09c402f802e00dc003802f17b62e2c01d862519ed00ee180839f22aa12f44498632805f00bc00b8037027e005430f802b032601045bd8b1f075a434c1cf807e805f005c01b813f002a339c5ea861f00560e7c856810f2181005e02b8007014e024400a8017102a0c0434e803b073e0474017800b14e629f4443808f0c22225c19e913b227207140e5821f0352056a017c0150076005c08e8091102a0e7c304817919764e6404181a0802f005428e8091007600540038031014e044c058802f016a005c53c81e3150a02bc5378c9b032618444d080bf013a26e200bc0b500d2005c53e8a5b026a29b200bc0c70c22034453989b5002e267401e813081a318449418c9b0aba214c4d29139272e104c4de40b593e627a406889ec816300c4048803b002a02c406380b513e627a4068c9ef10a627aa063c10b015e037442980ca816b00ec03480910dca0e7c08a90ac816300540488007014e00c452d89ed01be29b42ae8044813704ec5f5842c812b033c05a4091a9f600ec08b86cd000e02c40ae40838062020a046c05f098e03440204083802a001c2aa812280c706847f3405783860372022c301073e4e5c89c8893067900ee65d80450076005404180310232036c02d86d900ae00c49b5806300d60254432810719fd018e08c80db00b64dac36d86d90182466c28081690135011601d811901b6016c00380450952018c0e38091011a466c3d280ba8137026c04a40918952046406d805b000e024446a8e09248227843d280950462026a048c4a90232036c02d86d108a2209c048809502020b1c28680c713c5025606d800704d209ac11680f480c7046406d805b0db61b6404a91a127b20f9c54681a2808b00ec00a811901b6016c36c8007024600540208b7b0076046406d805b0db61b640038063008a09a4135822d1031018e0798100807704f408c80db00b61b6409f8015000e063403181090016040c05e80130076365c5c58ad916be2f6a01dcaed00762eac8c68cfa8213005406d811900b61b640318041027e2c7c09f8007021206940c287fa80c70104003806282c3058c0b0418d8326002c0bf906d03363ca441388ca8207063408141c7802a14720c6cae117ce33b464d8d3a8017001c018800a830b063485640838232036c02d86d9000e37f409187a50062020a09ec01529b5048e04a882f027a0612084c007026e40440918fe6811f042404741499642064c5934113898e0286106804080a704e402f401580a60054040803f029210c455281131e79005600381b9038e04dc040803f034a00547e881c901423c6a0e4c827000a095c12e824b1fea400c7b48000834b3a4ca81839f034a029a0e3c053010204cca638fce8097209c0dc862b0096105a029c1b900a501de0788076827304e430f84d08387182406f410f954a20c2033c0a300ce3312086c10f021a01920e0c193003d06f62ab856100bd008e01b81fd004501e601b83548007000c03c41238006070201fc123007d00e601c803e8093000c02440eb81d600fa0d9c0030aed03de00180f6817302e401f409b8006026a095c12b007d06c632e803e835f000c4db40a9815200fa092c00302490696001837e8343000c4cf4191a8ae00fa0c5c52b007d060e00192ca82ff000c7b141758006071a0b8c0031a1505ae001861a82cf1ce401f4145800605120b1c00313310586001949882bf4a1c01f415d995e00fa0a8d297007d0506986803e827f1bcc01f413b8df600fa099c701007d04be361803e82531aa401f411b8d4e00fa08cc6a5007d045e351803e8217000c085411580060eea081c00318cd040600182fc81cf000c1dc40df8006286206ec003143d032e0018a16815f000c50d40878bda00fa03ac6c9007d016e2a0803e8077000c63c402f8d8a00fa013c6c7007d0036020800d200a00ec80f8027048e094c7fe8ff70566075c4138005015e0a4c01a883529e240842da802b1bb220744ef818a804f00fc00690051e3a037c02d80270076040480f803100820db404b851120323f4c80e83e51002105c46a81b726be00bc0288aa708c238a47fb800520420a4c15b927e8077021c01f4027807e010401386c9203d009e01d803f004e3c7404b851d2032))) (q (ReplayFast.packedGroup 6 0x14740008003082e04ec5f98926800704ec00181570409000e00580070012000401f851d0456235418c86cd02762fcc0554001807e000419080090276045c0b540018016001c01f851d002e209c0088015033200640048001003a008400180a5003e0034002800f002606547ff8ff9200e028c141400f83320c1c75183011559000e0058007007e05041c9851d002e209c008801503320064000801d0042008c00681810006234c012909521b642947e2907f03ae003ca7882b30069009600985b10341008e005803f0a3a005c4138011002a0664003819302fe0a5c7f581951fe5006600580bc802b04ec5f980148023002c008803f0a3a04ec5f980eb0d9a045c032810d0312044200ac00b000e1b3408b807b29390046005803f0a3a005c00e8683104e00840088015054e544409d8beb00f9005e09d8beb0a1a005403e804702f90056004813b022e03ac0b540118d9a04ec5f980ab059e0502007c02b02fd002e0058117000e1b34004803101de002406780cd01ce0502005c0090062004403b8011037e004401181150062003c0a2800b1db6005a005c00b0ae200c4076801502c1003e011800707aa003a00bc007001d005600c810502ca02b40b7818f002d004601880230036045400a867b0cfe1a0c27b84df028a0044000937901c1005600d8115002a154427e814500220084413801d064e16c430740158046006c0188007001615c408a844901ee02b407780c3028a0094920801501da432a00ac57101da0052012c01b00620394008400b801606e4092400b837200c40058a58801f127c077400b8372053c0dc93c904ea017c34d80cb001e002c34d84d9037a1e6437781eb10a1002e02f831b04ea05940ac800b061251bc3d8877d0f1e215c37686ef093600940d681bb28d227aa012c6250c3e2a22000c2470001008e097800080430964000401d84a6000200dc0750001006601380008023004400c8195033e3d4200ccf4d012e4332008d0c31e96066c863400b814a0494731827480130074000c009006200040048031004a03242154001800200fc09d86cd0022001c0c580588013000401f851d02762fac004815f02ba109c31e4009800204fc04d85c102b900060048011000204cc0c593988013002400081330022059c00580810a9a147a005c001002206e4099818b009a00040088133031606e420b8007026e2f24805400980160044000813303160064009801b1d82002200dc1b90266012c20b82eb0139006600081330022059c31c818b03720484769809d082e013485b400b800206e405e4009813a32ea000c00b0002004411980db117a20a400488bf02ee01c431f40098022000411980db001622f4175800903060062004c011000e03140a6800880330044094835703ca144405b400b8002002c00d8011000e0dbc00c803102ce1b4402c401981b6209c0088039120e02ea005c0010036006425488dd01e2133c064802100160684003855e8017182400540218022001c01880bf00b1002e00c800102fe002c07884cf0192006c0088e33242604ac05e40198002010400d8007003200c400581370326007c3048062803700440d8858f010e4a8c3688089229e08f408f80ab005e0dbc4dd40198022001c1b7851d00760026054805880030044003801900620004004882704ae3934127823d007203c432189670db21b6c020949d024e002c0c9801f02590026004801100363c6c00c8505066e14446ec8f1f1e8a3d0402e80f9036e051c24b922500422c6c5bd83ad1e763ca40a18f488043002431c802080370064008800103da012401880071c56008c045400180320044094851100360004368867d05d60d7401c401b8032144400883f128d6079c21680c90186008c03592410496006c04c859880470fc4887903300120082000c0190012004404580ab062a008c01480011e61008e00c85110062004406480cf0186127c21184a703660d5c016882728a6090c12587670502013c9208ae90132008a016c0091e8a1fd47a48f3d0dd2017a000c019002214440048505066e001c88980d9085a0f840148f3f1e3e3d1478d804300ba06dc07c81470e9a05b40eb81d900024b7c79b4029a22637644138073090e0282004c009221e00a401284c700f23dc2004c041033e002410680191bb2010470f8031000e04dc00581c12015002600c8041033637642888031103a444c06480cf01860834004802d006e20040288ee9001618240c98a6c805b001c85f90c120da40c48088a350ae600cc0bd88e28013004400480610062001c04f93950f4a035c02a89f9032e04041354023882e131c011804100ce0522011c011066e40b48058fb50ea2419a010c7f500a63d2200cc02d0a3a00ec011859b002204a4003887d00b200640108025214d00ee33d86d305d603a4515402d8a3a008c2cd8011000e12a426380bf0aa23a4402c4023804600dc4f8402394b622145408a6d0aba004400380d48023004401180810059008e0088023006200b60aa8153019a23e2011c0110a22147200bc0fd098d0056868819b1e9d004600b8037007a06c42c7914f0db21b4408c803b0046141409f8015089233fc21280c916d2043400881bd0a3a00b485f403d807a005c01d82090046141401b81730862041c134403d8046141400a851d0076005c726882701e2) (q (ReplayFast.packedGroup 2 0x29745288f71000e029c4f992911d4219e40c8829680030814005800314e629440008a91000e029c0028f71001227cc0a881ab04120c041cf83f7150a02cc04288e10c660b6c52e821b12aa1d9a001c2051ee200140038601001629c41ad8201026e4adc0b88002800b01b406e40038ca63fca000c00b007e) (ReplayFast.packedGroup 0 0x3608147b88003000204cc07d40038012002c10280010102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37584 : (runProg 6 (evenMask 217) (s37584,get4 s37584 0) p37584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s37584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,Z7113,(R u1 Z3 1)⟩,⟨Z897,(R (R (R Z4818 u12 12) u76 76) u93 93),Z897,Z897⟩,⟨Z1729,(R (R Z5517 u93 93) u117 117),Z1729,Z1729⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6226,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z267,(R (R Z4024 u12 12) u76 76),(R Z7568 u28 28),Z267⟩,⟨(R Z1072 u117 117),(R (R Z4893 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1965,(R Z5667 u100 100),Z1965,Z1965⟩,⟨(R u121 Z2962 121),Z6442,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4400 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5219 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2177 108),(R Z5820 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3302 126),Z6688,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z657,(R Z4721 u120 120),Z657,Z657⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5360 u100 100) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z6018 u111 111),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3501,Z6919,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,Z7166,(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R (R Z4836 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1764 u100 100),(R Z5571 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2831,Z6292,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z302 7),Z4095,(R Z7695 u28 28),(R u7 Z302 7)⟩,⟨Z1116,Z4939,Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R Z5700 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R Z6496 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4496 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5261,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5844 u120 120),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3341,Z6767,Z3341,Z3341⟩⟩,⟨⟨Z703,(R (R Z4746 u12 12) u76 76),Z703,Z703⟩,⟨Z1563,(R Z5409 u120 120),Z1563,Z1563⟩,⟨(R u54 Z2579 54),Z6058,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3566,Z6953,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z7305 u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1876,Z5598,Z1876,Z1876⟩,⟨(R Z2876 u120 120),(R Z6348 u80 80),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4247,(R Z7768 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z4983,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z5751 u120 120),Z2055,Z2055⟩,⟨(R u108 Z3105 108),(R Z6540 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z514 u12 12),Z4587,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1368,(R Z5299 u117 117),Z1368,Z1368⟩,⟨(R Z2347 u111 111),(R Z5865 u117 117),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3388,(R Z6842 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4784 u12 12) u76 76),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1604,Z5436,Z1604,Z1604⟩,⟨(R u99 Z2645 99),Z6116,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3615,Z7008,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3985 u12 12) u76 76),(R Z7439 u80 80),Z141⟩,⟨(R u84 Z1017 84),(R (R Z4876 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,Z5636,Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6394,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4320,(R Z7846 u111 111),(R u7 Z341 7)⟩,⟨Z1197,(R Z5044 u120 120),Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5790,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),Z6598,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z615,(R Z4683 u120 120),Z615,Z615⟩,⟨Z1393,Z5316,Z1393,Z1393⟩,⟨Z2413,Z5974,Z2413,Z2413⟩,⟨Z3451,Z6885,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4800 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨Z2677,Z6172,Z2677,Z2677⟩,⟨Z3689,Z7062,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R Z7128 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R (R (R (R Z4823 u12 12) u76 76) u93 93) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1743,(R (R (R Z5529 u93 93) u100 100) u120 120),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6240,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z271,(R (R (R Z4039 u12 12) u76 76) u120 120),(R Z7591 u28 28),Z271⟩,⟨Z1076,(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120),Z1076,Z1076⟩,⟨(R Z1974 u118 118),(R (R Z5676 u100 100) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6450,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4411 u93 93) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5229 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2210 u35 35) u44 44),Z5827,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3317,Z6710,Z3317,Z3317⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4734 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z5380,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),Z6028,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z6924,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7193 u80 80),(R u65 Z32 65)⟩,⟨Z943,(R (R (R Z4841 u12 12) u76 76) u100 100),Z943,Z943⟩,⟨(R u99 Z1808 99),(R Z5576 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2840,(R Z6300 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z306 7),(R Z4111 u120 120),(R Z7733 u28 28),(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),(R Z4952 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,Z5711,Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z6512,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z476,(R Z4539 u117 117),Z476,Z476⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨Z2310,(R Z5851 u120 120),Z2310,Z2310⟩,⟨Z3355,(R (R Z6783 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4750 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1577,(R Z5415 u120 120),Z1577,Z1577⟩,⟨Z2602,Z6068,Z2602,Z2602⟩,⟨Z3575,Z6973,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z7333 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1005 84),(R (R Z4861 u12 12) u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1888,Z5606,Z1888,Z1888⟩,⟨(R u54 Z2882 54),Z6356,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u71 Z326 71),Z4271,Z7785,(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z4995 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),Z5774,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u108 Z3117 108),(R (R Z6558 u28 28) u111 111),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z531,(R Z4633 u117 117),Z531,Z531⟩,⟨Z1373,(R Z5303 u117 117),Z1373,Z1373⟩,⟨(R u126 Z2384 126),(R (R Z5869 u117 117) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,(R Z6847 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z774,(R (R Z4788 u12 12) u76 76),Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5446 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2655 99),Z6126,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3620,Z7025,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R Z7448 u28 28) u80 80),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1021 84),(R (R Z4881 u12 12) u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u54 Z1930 54),Z5641,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2950 121),Z6404,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4348,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z5052 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),Z5801,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R Z6620 u111 111),Z3231,Z3231⟩⟩,⟨⟨Z623,Z4691,Z623,Z623⟩,⟨(R u84 Z1425 84),Z5321,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2423,Z5984,Z2423,Z2423⟩,⟨Z3458,Z6889,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4804 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5497,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2689 u20 20),Z6180,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3694,(R Z7073 u80 80),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R Z7135 u28 28),(R u1 Z15 1)⟩,⟨Z907,(R (R Z4828 u12 12) u76 76),Z907,Z907⟩,⟨Z1756,(R (R Z5548 u93 93) u120 120),Z1756,Z1756⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6254 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z291,Z4059,(R Z7596 u28 28),Z291⟩,⟨Z1082,(R (R (R Z4902 u12 12) u76 76) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5686 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z6460,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,(R Z4420 u93 93),Z436,Z436⟩,⟨(R u121 Z1270 121),Z5241,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R (R Z5832 u117 117) u120 120),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3322,Z6719,Z3322,Z3322⟩⟩,⟨⟨Z686,(R (R Z4738 u12 12) u76 76),Z686,Z686⟩,⟨(R Z1547 u93 93),(R Z5400 u120 120),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2541 121),Z6040,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z6931,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R Z7255 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R Z5583 u93 93) u117 117),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨Z2849,(R (R Z6310 u28 28) u80 80),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z312 7),(R Z4199 u93 93),(R Z7742 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),Z4965,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z5731,Z2041,Z2041⟩,⟨(R u121 Z3058 121),(R Z6524 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z486,Z4547,Z486,Z486⟩,⟨Z1338,(R Z5282 u120 120),Z1338,Z1338⟩,⟨(R (R Z2320 u46 46) u61 61),Z5856,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3373,(R Z6796 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1588,(R Z5423 u93 93),Z1588,Z1588⟩,⟨(R Z2611 u118 118),(R Z6092 u111 111),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3593,(R Z6982 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R Z7357 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1009 84),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1897,Z5615,Z1897,Z1897⟩,⟨(R u54 Z2890 54),(R Z6364 u28 28),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4283,(R Z7794 u111 111),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1171 71),Z5014,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5780 u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3195 126),(R Z6566 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4640 u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1378,(R (R Z5307 u117 117) u120 120),Z1378,Z1378⟩,⟨(R u126 Z2391 126),Z5954,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z6854,Z3427,Z3427⟩⟩,⟨⟨Z782,(R (R Z4792 u12 12) u76 76),Z782,Z782⟩,⟨Z1637,Z5459,Z1637,Z1637⟩,⟨Z2661,Z6136,Z2661,Z2661⟩,⟨Z3641,(R Z7043 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7482 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1027,(R (R (R Z4885 u12 12) u76 76) u117 117),Z1027,Z1027⟩,⟨Z1937,(R (R Z5647 u117 117) u120 120),Z1937,Z1937⟩,⟨(R u121 Z2954 121),(R Z6412 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4368,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,(R Z5205 u120 120),Z1210,Z1210⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5807 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3258 u111 111),(R Z6664 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4700 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1433,Z5326,Z1433,Z1433⟩,⟨Z2454,(R Z5992 u28 28),Z2454,Z2454⟩,⟨Z3472,Z6893,Z3472,Z3472⟩⟩,⟨⟨Z882,(R (R (R Z4809 u12 12) u76 76) u117 117),Z882,Z882⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5503 u117 117) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u84 Z2701 84),Z6190,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3710,(R (R Z7079 u80 80) u111 111),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,Z7147,(R u65 Z20 65)⟩,⟨Z915,(R (R Z4832 u12 12) u76 76),Z915,Z915⟩,⟨(R Z1760 u100 100),(R (R Z5563 u93 93) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2827,Z6272,Z2827,Z2827⟩⟩,⟨⟨Z295,Z4079,Z7658,Z295⟩,⟨Z1105,(R Z4933 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R (R Z5695 u100 100) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z6486,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z457,(R Z4459 u120 120),Z457,Z457⟩,⟨(R Z1282 u93 93),(R Z5253 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2280 108),(R Z5839 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3326,Z6737,Z3326,Z3326⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4742 u12 12) u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1556,(R Z5405 u120 120),Z1556,Z1556⟩,⟨(R Z2556 u117 117),Z6050,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3548,(R Z6938 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R Z7298 u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R (R Z4852 u12 12) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1834,(R Z5587 u100 100),Z1834,Z1834⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6332 u80 80),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4221,(R Z7754 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,(R Z5744 u120 120),Z2048,Z2048⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6532,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4577 u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1355,Z5290,Z1355,Z1355⟩,⟨(R Z2342 u111 111),(R Z5860 u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3382,Z6824,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4779 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1600 u93 93),(R (R Z5428 u93 93) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2631,Z6104,Z2631,Z2631⟩,⟨Z3609,(R Z6996 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3973 u12 12) u76 76),Z7375,Z87⟩,⟨(R u84 Z1013 84),(R (R Z4869 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,Z5626,Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z6382,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4307,(R Z7809 u111 111),(R u7 Z337 7)⟩,⟨Z1177,(R Z5026 u120 120),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R Z5784 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3202 126),Z6584,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,(R Z4663 u120 120),Z599,Z599⟩,⟨Z1389,(R Z5311 u120 120),Z1389,Z1389⟩,⟨Z2403,Z5964,Z2403,Z2403⟩,⟨Z3443,Z6872,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1655 u80 80),(R Z5477 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2669,(R Z6160 u111 111),Z2669,Z2669⟩,⟨Z3665,Z7056,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4017 u12 12) u76 76),(R Z7512 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R (R Z4889 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1954,(R Z5651 u120 120),Z1954,Z1954⟩,⟨(R u121 Z2958 121),Z6430,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z5211,Z1222,Z1222⟩,⟨(R u108 Z2166 108),(R Z5814 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3263 u111 111),Z6672,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4715 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1458,(R Z5340 u100 100),Z1458,Z1458⟩,⟨(R (R Z2478 u46 46) u64 64),Z6006,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3491,Z6899,Z3491,Z3491⟩⟩,⟨⟨(R u84 Z891 84),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1714,Z5508,Z1714,Z1714⟩,⟨(R u54 Z2723 54),Z6200,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3719,Z7093,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z7118 u28 28),(R u1 Z4 1)⟩,⟨Z899,(R (R (R Z4819 u12 12) u76 76) u93 93),Z899,Z899⟩,⟨Z1734,(R (R Z5518 u93 93) u120 120),Z1734,Z1734⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6228,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z268,(R (R Z4027 u12 12) u76 76),(R Z7578 u28 28),Z268⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1968,(R (R Z5668 u100 100) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2963 121),Z6444,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4407 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5221,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z5822,Z2187,Z2187⟩,⟨(R u126 Z3303 126),(R Z6702 u111 111),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z663,(R Z4723 u120 120),Z663,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5361 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R Z6020 u111 111),Z2507,Z2507⟩,⟨Z3503,Z6920,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R Z7173 u80 80),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R Z4837 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1802 99),(R (R Z5573 u93 93) u117 117),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2833,(R Z6294 u80 80),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z303 7),Z4100,Z7704,(R u7 Z303 7)⟩,⟨Z1119,Z4944,Z1119,Z1119⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3045 121),Z6500,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z463 u12 12),(R (R Z4504 u100 100) u120 120),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5262,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5846,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3351,Z6771,Z3351,Z3351⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1566,Z5410,Z1566,Z1566⟩,⟨Z2589,Z6060,Z2589,Z2589⟩,⟨Z3569,(R Z6961 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,Z7320,(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R (R Z4857 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1879,Z5601,Z1879,Z1879⟩,⟨(R Z2877 u117 117),Z6350,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4249,Z7771,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z4987 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z5761,Z2058,Z2058⟩,⟨(R u108 Z3107 108),(R Z6548 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4607 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1369,(R Z5300 u120 120),Z1369,Z1369⟩,⟨(R u126 Z2377 126),(R Z5866 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R Z6843 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z761,(R (R (R Z4785 u12 12) u76 76) u93 93),Z761,Z761⟩,⟨(R Z1605 u93 93),Z5437,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u99 Z2647 99),Z6118,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3616,Z7010,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z3988 u12 12) u76 76),(R Z7442 u80 80),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1018 84),(R (R Z4877 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1925,Z5637,Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z6396,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4328,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1198,Z5045,Z1198,Z1198⟩,⟨(R u121 Z2121 121),(R Z5793 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6600,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z618,(R Z4684 u120 120),Z618,Z618⟩,⟨Z1421,Z5317,Z1421,Z1421⟩,⟨Z2415,Z5976,Z2415,Z2415⟩,⟨Z3452,(R Z6886 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5493,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,(R Z6174 u80 80),Z2678,Z2678⟩,⟨Z3690,Z7063,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R Z7129 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z904 84),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1744,(R Z5534 u93 93),Z1744,Z1744⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6244,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z287,(R (R Z4047 u12 12) u76 76),(R Z7592 u28 28),Z287⟩,⟨Z1077,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1077,Z1077⟩,⟨(R Z1975 u118 118),(R (R Z5677 u100 100) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6452,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4412 u93 93) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2212 u44 44),(R Z5828 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,Z6712,Z3318,Z3318⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4735 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5387 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2521 57),Z6030,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,Z6926,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R Z7217 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R Z5578 u93 93) u120 120),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨Z2842,(R Z6304 u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z308 7),(R Z4112 u120 120),(R Z7736 u28 28),(R u7 Z308 7)⟩,⟨(R Z1127 u118 118),Z4953,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2035,(R Z5713 u117 117),Z2035,Z2035⟩,⟨(R u121 Z3055 121),Z6514,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z483,(R Z4540 u117 117),Z483,Z483⟩,⟨Z1328,(R Z5273 u117 117),Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5853 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3357,(R Z6788 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4768 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,(R Z5416 u120 120),Z1584,Z1584⟩,⟨(R Z2607 u118 118),Z6080,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3579,Z6976,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7337,(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R (R Z4862 u12 12) u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1893,Z5609,Z1893,Z1893⟩,⟨Z2884,Z6358,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z330 71),Z4272,(R Z7788 u111 111),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z4997 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5776 u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3119,(R (R Z6560 u28 28) u111 111),Z3119,Z3119⟩⟩,⟨⟨Z535,(R Z4635 u117 117),Z535,Z535⟩,⟨Z1375,(R Z5304 u120 120),Z1375,Z1375⟩,⟨(R u126 Z2386 126),(R (R Z5870 u117 117) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z6848,Z3422,Z3422⟩⟩,⟨⟨Z778,(R (R Z4789 u12 12) u76 76),Z778,Z778⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5449 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2656 99),Z6128,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3632,Z7026,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R Z3997 u12 12) u76 76),(R (R (R Z7450 u28 28) u80 80) u111 111),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u84 Z1022 84),(R (R Z4882 u12 12) u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1931,Z5642,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6406,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4355 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1206,(R Z5054 u120 120),Z1206,Z1206⟩,⟨(R u121 Z2128 121),(R Z5803 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6622,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z625,(R Z4695 u117 117),Z625,Z625⟩,⟨Z1427,Z5322,Z1427,Z1427⟩,⟨Z2425,Z5986,Z2425,Z2425⟩,⟨Z3469,Z6890,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4806 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5498,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2691 u20 20),Z6182,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3696,(R Z7074 u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R Z7136 u28 28),(R u1 Z16 1)⟩,⟨Z908,(R (R Z4829 u12 12) u76 76),Z908,Z908⟩,⟨Z1757,(R Z5551 u93 93),Z1757,Z1757⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6256 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z292,Z4060,Z7604,Z292⟩,⟨Z1088,(R (R Z4903 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5692 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6472,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4435,Z440,Z440⟩,⟨(R u121 Z1271 121),(R Z5243 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2269 108),(R Z5833 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3323,Z6720,Z3323,Z3323⟩⟩,⟨⟨Z687,(R (R (R Z4739 u12 12) u76 76) u100 100),Z687,Z687⟩,⟨Z1553,Z5401,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6044 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z6934 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R Z7294 u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5584 u93 93) u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2850,(R (R Z6312 u28 28) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z313 7),Z4203,(R Z7743 u28 28),(R u7 Z313 7)⟩,⟨(R u7 Z1135 7),(R Z4966 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,(R Z5739 u117 117),Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z6526,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4551,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1339,Z5286,Z1339,Z1339⟩,⟨(R Z2321 u61 61),(R (R Z5857 u117 117) u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4774 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1589,(R Z5424 u93 93),Z1589,Z1589⟩,⟨(R Z2612 u118 118),Z6094,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3594,Z6986,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R (R Z7359 u28 28) u111 111),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R (R Z4866 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1899,(R Z5621 u117 117),Z1899,Z1899⟩,⟨(R u54 Z2891 54),Z6368,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z334,Z4284,Z7796,Z334⟩,⟨(R u71 Z1172 71),(R Z5017 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5781,Z2083,Z2083⟩,⟨(R u126 Z3198 126),(R Z6568 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4647,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1379,(R Z5308 u117 117),Z1379,Z1379⟩,⟨(R u126 Z2393 126),Z5956,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z6857,Z3428,Z3428⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4793 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1641,(R Z5460 u117 117),Z1641,Z1641⟩,⟨Z2666,Z6138,Z2666,Z2666⟩,⟨Z3653,Z7048,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4011 u12 12) u76 76),(R Z7488 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1032,Z1032⟩,⟨(R u54 Z1940 54),(R Z5648 u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2955 121),Z6416,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4371 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),Z5207,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5808 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3259,Z6666,Z3259,Z3259⟩⟩,⟨⟨Z647,(R (R Z4709 u117 117) u120 120),Z647,Z647⟩,⟨(R u84 Z1435 84),(R (R Z5336 u93 93) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2463,Z5994,Z2463,Z2463⟩,⟨Z3475,Z6895,Z3475,Z3475⟩⟩,⟨⟨(R Z886 u20 20),(R (R (R Z4810 u12 12) u76 76) u120 120),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5504 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2707 84),Z6192,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3713,(R Z7080 u80 80),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7158,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4833 u12 12) u76 76),Z917,Z917⟩,⟨(R Z1761 u100 100),(R Z5565 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2828,Z6276,Z2828,Z2828⟩⟩,⟨⟨Z296,Z4087,Z7673,Z296⟩,⟨Z1108,(R Z4934 u120 120),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5696 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),Z6488,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z459,Z4467,Z459,Z459⟩,⟨Z1288,(R (R Z5254 u100 100) u117 117),Z1288,Z1288⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5840 u120 120),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3328,(R Z6738 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4743 u12 12) u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1557,Z5406,Z1557,Z1557⟩,⟨Z2560,Z6052,Z2560,Z2560⟩,⟨Z3550,(R Z6940 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7299 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R (R Z4853 u12 12) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1837,(R Z5590 u100 100),Z1837,Z1837⟩,⟨(R (R Z2873 u117 117) u120 120),(R (R Z6340 u80 80) u111 111),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4224,(R (R Z7760 u28 28) u111 111),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z4976 u93 93) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R (R Z5747 u117 117) u120 120),Z2052,Z2052⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6534 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z491,(R Z4579 u120 120),Z491,Z491⟩,⟨Z1358,Z5291,Z1358,Z1358⟩,⟨(R Z2344 u111 111),(R Z5861 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3384,(R Z6829 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1601 u93 93),(R Z5429 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2634 u35 35),Z6108,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3610,(R (R Z6998 u28 28) u111 111),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3975 u12 12) u76 76),Z7390,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1014 84),(R (R Z4870 u12 12) u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1920 u117 117),(R Z5628 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2940 57),Z6384,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4311,Z7810,(R u7 Z338 7)⟩,⟨Z1182,Z5029,Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R Z5785 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3203 126),(R Z6592 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z605,Z4671,Z605,Z605⟩,⟨Z1390,Z5312,Z1390,Z1390⟩,⟨Z2404,Z5968,Z2404,Z2404⟩,⟨Z3445,(R Z6875 u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4797 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u80 80),(R Z5478 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2671,Z6162,Z2671,Z2671⟩,⟨Z3666,(R Z7058 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4019 u12 12) u76 76),(R Z7526 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R (R (R Z4890 u12 12) u76 76) u117 117),Z1047,Z1047⟩,⟨Z1957,Z5652,Z1957,Z1957⟩,⟨(R u121 Z2959 121),Z6432,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4387 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),Z5216,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2171,(R Z5815 u120 120),Z2171,Z2171⟩,⟨(R u126 Z3291 126),(R Z6680 u111 111),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z652,(R Z4716 u117 117),Z652,Z652⟩,⟨Z1461,(R Z5348 u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6008,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3495,Z6900,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z892 84),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1723,(R Z5513 u93 93),Z1723,Z1723⟩,⟨(R u54 Z2729 54),Z6212,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3733,(R Z7097 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,Z7123,(R u1 Z5 1)⟩,⟨(R u84 Z901 84),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1735,(R Z5519 u93 93),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6232,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z269,(R (R Z4028 u12 12) u76 76),(R Z7588 u28 28),Z269⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z4895 u12 12) u76 76) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1971 u118 118),(R (R Z5669 u100 100) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2964 121),Z6446,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4408 u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5222 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R Z5824 u117 117),Z2189,Z2189⟩,⟨(R u126 Z3306 126),(R Z6704 u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4724 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R Z5370 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2509 57),Z6022,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z6922 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,Z7176,(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1803 99),(R (R Z5574 u93 93) u120 120),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2836,(R Z6296 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R Z4107 u117 117),Z7707,(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),(R Z4949 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5705 u100 100) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z6502,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z472,Z4515,Z472,Z472⟩,⟨Z1317,(R Z5264 u117 117),Z1317,Z1317⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z5847 u117 117) u120 120),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3352,Z6774,Z3352,Z3352⟩⟩,⟨⟨Z705,(R (R (R Z4748 u12 12) u76 76) u120 120),Z705,Z705⟩,⟨Z1568,(R (R Z5412 u117 117) u120 120),Z1568,Z1568⟩,⟨Z2590,(R Z6062 u28 28),Z2590,Z2590⟩,⟨Z3570,Z6965,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R Z7322 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),(R (R Z4858 u12 12) u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1883,Z5602,Z1883,Z1883⟩,⟨(R u54 Z2879 54),Z6352,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u71 Z324 71),Z4251,(R Z7773 u111 111),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z4989,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,(R Z5770 u117 117),Z2071,Z2071⟩,⟨(R u108 Z3114 108),(R Z6550 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4612 u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1370,Z5301,Z1370,Z1370⟩,⟨(R u126 Z2380 126),(R Z5867 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R (R Z6845 u28 28) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z768,(R (R Z4786 u12 12) u76 76),Z768,Z768⟩,⟨Z1606,(R Z5439 u117 117),Z1606,Z1606⟩,⟨(R u99 Z2649 99),Z6120,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3618,Z7011,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3992 u12 12) u76 76),(R Z7443 u80 80),(R Z163 u12 12)⟩,⟨(R u84 Z1019 84),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u54 Z1927 54),(R Z5639 u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6398,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4331,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),(R Z5048 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),Z5796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3211,Z6608,Z3211,Z3211⟩⟩,⟨⟨Z620,Z4687,Z620,Z620⟩,⟨(R u84 Z1422 84),Z5319,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2417,Z5978,Z2417,Z2417⟩,⟨Z3454,Z6887,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4802 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5495 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2680,(R Z6176 u80 80),Z2680,Z2680⟩,⟨Z3691,(R Z7070 u80 80),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7132 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,(R Z5535 u93 93),Z1746,Z1746⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6248,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z288,(R (R Z4048 u12 12) u76 76),(R (R Z7594 u28 28) u111 111),Z288⟩,⟨Z1079,(R (R (R Z4900 u12 12) u76 76) u117 117),Z1079,Z1079⟩,⟨(R Z1976 u118 118),(R Z5680 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6454 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4415 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R Z5232 u93 93) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z5829 u120 120),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩,⟨⟨Z683,(R (R Z4736 u12 12) u76 76),Z683,Z683⟩,⟨(R u126 Z1545 126),(R Z5393 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2522 57),Z6032,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3521,Z6927,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3825,(R Z7249 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z947 84),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R (R Z5581 u93 93) u117 117) u120 120),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨Z2846,(R Z6306 u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u7 Z309 7),Z4115,(R Z7739 u28 28),(R u7 Z309 7)⟩,⟨(R Z1128 u118 118),Z4959,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2036,(R Z5714 u120 120),Z2036,Z2036⟩,⟨(R u121 Z3056 121),Z6516,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z484,(R Z4543 u120 120),Z484,Z484⟩,⟨Z1336,(R Z5274 u120 120),Z1336,Z1336⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5854 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3359,Z6794,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,Z5417,Z1585,Z1585⟩,⟨(R Z2608 u118 118),Z6082,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3589,(R Z6979 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7338,(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R (R Z4863 u12 12) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1894,(R Z5613 u117 117),Z1894,Z1894⟩,⟨Z2885,Z6360,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z331 71),Z4275,Z7789,(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R Z4998 u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),Z5777,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6562 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z538,(R Z4636 u117 117),Z538,Z538⟩,⟨Z1376,Z5305,Z1376,Z1376⟩,⟨(R u126 Z2388 126),(R Z5871 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z6851,Z3424,Z3424⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4790 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5451 u100 100) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2658 99),(R Z6130 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3633,(R Z7035 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3999 u12 12) u76 76),(R (R Z7451 u28 28) u80 80),Z194⟩,⟨Z1023,(R (R Z4883 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u54 Z1934 54),(R Z5643 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2952 121),Z6408,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4356 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u20 20),(R Z5055 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,(R Z5804 u120 120),Z2136,Z2136⟩,⟨(R (R Z3233 u61 61) u64 64),Z6628,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z629,(R Z4697 u120 120),Z629,Z629⟩,⟨(R u84 Z1429 84),(R Z5323 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2426,Z5988,Z2426,Z2426⟩,⟨Z3470,(R Z6891 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z864,(R (R Z4807 u12 12) u76 76),Z864,Z864⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5499 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2694,Z6184,Z2694,Z2694⟩,⟨Z3707,(R Z7076 u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,Z7140,(R u1 Z17 1)⟩,⟨Z909,(R (R Z4830 u12 12) u76 76),Z909,Z909⟩,⟨Z1758,(R Z5559 u93 93),Z1758,Z1758⟩,⟨Z2825,Z6260,Z2825,Z2825⟩⟩,⟨⟨Z293,(R Z4067 u93 93),Z7607,Z293⟩,⟨(R u54 Z1089 54),Z4929,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1987 7),(R Z5693 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z6476,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z446,(R Z4455 u117 117),Z446,Z446⟩,⟨(R u121 Z1276 121),(R Z5244 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2271 108),(R Z5834 u117 117),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3324,Z6732,Z3324,Z3324⟩⟩,⟨⟨Z695,(R (R Z4740 u12 12) u76 76),Z695,Z695⟩,⟨Z1554,Z5403,Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6046,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R (R Z6936 u28 28) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7295 u80 80),(R u1 Z38 1)⟩,⟨Z958,(R (R Z4849 u12 12) u76 76),Z958,Z958⟩,⟨Z1830,(R (R Z5585 u93 93) u120 120),Z1830,Z1830⟩,⟨Z2868,(R Z6316 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z314 7),Z4212,(R Z7746 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z4968 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,(R Z5740 u120 120),Z2044,Z2044⟩,⟨(R u121 Z3060 121),Z6528,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4555,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1340,(R Z5288 u117 117),Z1340,Z1340⟩,⟨Z2330,(R Z5858 u117 117),Z2330,Z2330⟩,⟨Z3376,Z6818,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4777 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1597,(R Z5425 u93 93),Z1597,Z1597⟩,⟨Z2613,Z6098,Z2613,Z2613⟩,⟨Z3595,(R Z6993 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R Z7360 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1011 84),(R (R Z4867 u12 12) u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1902,(R Z5622 u120 120),Z1902,Z1902⟩,⟨(R u54 Z2894 54),Z6370,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4300 u117 117),Z7803,(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5018 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z5782,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3199 126),Z6572,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4648,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1384,(R Z5309 u117 117),Z1384,Z1384⟩,⟨(R u126 Z2394 126),Z5960,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z6860 u111 111),Z3430,Z3430⟩⟩,⟨⟨Z811,(R (R Z4794 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1653 u80 80),Z5474,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2667,Z6148,Z2667,Z2667⟩,⟨Z3661,(R Z7053 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4012 u12 12) u76 76),(R Z7491 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R (R Z4887 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1951,(R Z5649 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z6418,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4372 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u84 Z1219 84),(R Z5208 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5810,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3260 u111 111),Z6668,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4711 u117 117) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1438 84),(R (R Z5337 u93 93) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5996,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3488,Z6896,Z3488,Z3488⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4811 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5505 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6194 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3715,(R Z7085 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7164 u111 111),(R u65 Z22 65)⟩,⟨Z932,(R (R (R Z4834 u12 12) u76 76) u117 117),Z932,Z932⟩,⟨(R Z1762 u100 100),(R (R Z5568 u93 93) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2829,(R Z6284 u111 111),Z2829,Z2829⟩⟩,⟨⟨Z297,Z4091,(R Z7679 u111 111),Z297⟩,⟨Z1110,Z4937,Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R (R Z5698 u100 100) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),Z6492,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z460,Z4468,Z460,Z460⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5255 u100 100) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5842,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3337,Z6743,Z3337,Z3337⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4744 u12 12) u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1558,Z5407,Z1558,Z1558⟩,⟨(R u54 Z2573 54),Z6054,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3563,(R Z6941 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7301 u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R (R Z4854 u12 12) u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1844 u44 44),(R Z5591 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6342 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4240 u117 117),(R Z7761 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z4977 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,(R Z5748 u117 117),Z2053,Z2053⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6536 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4580 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1363 u28 28),Z5292,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u111 111),(R (R Z5863 u117 117) u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3385,(R Z6839 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1602 u93 93),(R Z5430 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2635,(R Z6112 u80 80),Z2635,Z2635⟩,⟨Z3613,(R Z6999 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3976 u12 12) u76 76),(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1921 u117 117),Z5630,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2941 57),(R Z6390 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4316 u93 93),(R Z7815 u111 111),(R u7 Z339 7)⟩,⟨Z1184,Z5034,Z1184,Z1184⟩,⟨(R u121 Z2115 121),(R Z5786 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z6594,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z606,(R Z4679 u117 117),Z606,Z606⟩,⟨Z1391,Z5314,Z1391,Z1391⟩,⟨Z2407,(R Z5970 u80 80),Z2407,Z2407⟩,⟨Z3446,(R Z6881 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4798 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1657 u80 80),Z5480,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2672,Z6164,Z2672,Z2672⟩,⟨Z3668,Z7059,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4020 u12 12) u76 76),Z7538,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R (R (R Z4891 u12 12) u76 76) u120 120),Z1049,Z1049⟩,⟨Z1961,(R Z5658 u100 100),Z1961,Z1961⟩,⟨(R u121 Z2960 121),(R Z6438 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4391 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),Z5217,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2173 108),Z5817,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3293 126),Z6682,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z653,(R Z4719 u117 117),Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),Z5350,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2491 108),Z6010,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3498,Z6901,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z894 84),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1724,(R Z5514 u93 93),Z1724,Z1724⟩,⟨Z2735,Z6216,Z2735,Z2735⟩,⟨Z3735,Z7102,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,Z7126,(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1738,(R Z5520 u93 93),Z1738,Z1738⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6236 u80 80),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z270,(R (R (R Z4037 u12 12) u76 76) u120 120),(R Z7589 u28 28),Z270⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4896 u12 12) u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1973 u118 118),(R Z5675 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6448,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4409 u93 93) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R Z5227 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2202,Z5826,Z2202,Z2202⟩,⟨(R Z3315 u120 120),(R Z6708 u111 111),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4727 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),Z5376,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),Z6026,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,Z6923,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,Z7179,(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1805 99),(R Z5575 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2839,(R Z6298 u80 80),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z305 7),(R Z4108 u117 117),Z7726,(R u7 Z305 7)⟩,⟨(R Z1125 u118 118),Z4950,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5706 u100 100) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3047 121),Z6504,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,Z4524,Z473,Z473⟩,⟨Z1320,(R Z5265 u120 120),Z1320,Z1320⟩,⟨Z2295,(R Z5849 u117 117),Z2295,Z2295⟩,⟨Z3353,Z6777,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4749 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1569,(R Z5414 u117 117),Z1569,Z1569⟩,⟨Z2596,(R Z6064 u28 28),Z2596,Z2596⟩,⟨Z3572,(R Z6972 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z7332,(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R (R Z4860 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1885,(R Z5604 u117 117),Z1885,Z1885⟩,⟨(R u54 Z2881 54),Z6354,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u71 Z325 71),Z4263,Z7774,(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z4990,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5771 u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u108 Z3116 108),(R Z6552 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z519,Z4619,Z519,Z519⟩,⟨Z1372,Z5302,Z1372,Z1372⟩,⟨(R u126 Z2382 126),Z5868,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R Z6846 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z772,(R (R (R Z4787 u12 12) u76 76) u100 100),Z772,Z772⟩,⟨Z1614,Z5441,Z1614,Z1614⟩,⟨(R u99 Z2651 99),Z6124,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3619,(R Z7024 u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R Z7445 u28 28) u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z1020 84),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1928,(R Z5640 u120 120),Z1928,Z1928⟩,⟨(R u121 Z2949 121),Z6400,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4340,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1204 u20 20),(R (R Z5051 u117 117) u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2125 121),(R Z5799 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3229,Z6610,Z3229,Z3229⟩⟩,⟨⟨Z621,Z4688,Z621,Z621⟩,⟨Z1424,Z5320,Z1424,Z1424⟩,⟨Z2418,Z5980,Z2418,Z2418⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4803 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5496 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,Z6178,Z2683,Z2683⟩,⟨Z3692,(R (R Z7072 u28 28) u80 80),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R (R Z7134 u28 28) u111 111),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,(R (R Z5539 u93 93) u120 120),Z1755,Z1755⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6252,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z289,Z4055,(R Z7595 u28 28),Z289⟩,⟨(R u54 Z1080 54),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1977,(R (R Z5683 u100 100) u117 117),Z1977,Z1977⟩,⟨Z3018,(R Z6456 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4419 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z5234 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z5831,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3320,Z6717,Z3320,Z3320⟩⟩,⟨⟨Z684,(R (R (R Z4737 u12 12) u76 76) u93 93),Z684,Z684⟩,⟨(R u126 Z1546 126),Z5395,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6036,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,(R Z6929 u111 111),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7252 u28 28),Z35⟩,⟨(R u84 Z948 84),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R Z5582 u93 93) u117 117),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨Z2848,(R Z6308 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z310 7),Z4191,(R Z7740 u28 28),(R u7 Z310 7)⟩,⟨Z1129,(R Z4962 u117 117),Z1129,Z1129⟩,⟨Z2038,(R Z5722 u120 120),Z2038,Z2038⟩,⟨(R u121 Z3057 121),(R Z6522 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z485,(R Z4544 u120 120),Z485,Z485⟩,⟨Z1337,(R Z5281 u117 117),Z1337,Z1337⟩,⟨(R (R Z2319 u46 46) u61 61),Z5855,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3372,Z6795,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4771 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1586,(R Z5418 u93 93),Z1586,Z1586⟩,⟨Z2610,Z6084,Z2610,Z2610⟩,⟨Z3591,Z6981,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R Z7340 u111 111),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1895,(R Z5614 u120 120),Z1895,Z1895⟩,⟨Z2888,(R Z6362 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),Z4279,Z7790,(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z4999 u100 100) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5779 u117 117),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6564 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4639 u120 120),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1377,Z5306,Z1377,Z1377⟩,⟨(R u126 Z2390 126),(R Z5872 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z6853 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4791 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1634,Z5456,Z1634,Z1634⟩,⟨(R u99 Z2659 99),(R Z6132 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3635,Z7037,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4000 u12 12) u76 76),(R Z7481 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R (R Z4884 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u54 Z1936 54),(R Z5644 u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2953 121),(R Z6410 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4367,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),Z5202,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5806,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6656,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4699 u120 120),Z632,Z632⟩,⟨(R u84 Z1431 84),(R Z5324 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2427,(R Z5990 u28 28),Z2427,Z2427⟩,⟨Z3471,Z6892,Z3471,Z3471⟩⟩,⟨⟨Z873,(R (R Z4808 u12 12) u76 76),Z873,Z873⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5502,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u84 Z2696 84),Z6188,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3708,(R Z7077 u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7146,(R u1 Z18 1)⟩,⟨Z910,(R (R Z4831 u12 12) u76 76),Z910,Z910⟩,⟨(R Z1759 u100 100),(R (R Z5562 u93 93) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2826,Z6264,Z2826,Z2826⟩⟩,⟨⟨Z294,(R Z4068 u93 93),(R Z7633 u28 28),Z294⟩,⟨Z1103,Z4931,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z6484 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z450,(R Z4456 u117 117),Z450,Z450⟩,⟨(R u121 Z1277 121),Z5246,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2274 108),(R Z5836 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3325,(R Z6733 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z696,(R (R Z4741 u12 12) u76 76),Z696,Z696⟩,⟨Z1555,(R Z5404 u117 117),Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z6048,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,(R Z6937 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R (R Z7297 u28 28) u80 80),(R u1 Z39 1)⟩,⟨(R Z969 u67 67),(R (R Z4850 u12 12) u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1831,(R Z5586 u93 93),Z1831,Z1831⟩,⟨Z2869,(R Z6328 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z315 7),Z4215,(R Z7747 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z4971 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,(R Z5743 u117 117),Z2047,Z2047⟩,⟨Z3071,Z6530,Z3071,Z3071⟩⟩,⟨⟨(R Z489 u76 76),(R Z4575 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,(R Z5289 u120 120),Z1341,Z1341⟩,⟨Z2339,(R Z5859 u117 117),Z2339,Z2339⟩,⟨Z3380,(R Z6819 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4778 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1598,(R (R Z5427 u93 93) u117 117),Z1598,Z1598⟩,⟨Z2620,Z6100,Z2620,Z2620⟩,⟨Z3596,(R Z6995 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,Z7372,(R u65 Z71 65)⟩,⟨(R u84 Z1012 84),(R (R Z4868 u12 12) u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1908,Z5625,Z1908,Z1908⟩,⟨Z2897,Z6380,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z336 7),(R Z4303 u120 120),Z7806,(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5019,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R (R Z5783 u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3200 126),Z6580,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4659 u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1388,(R Z5310 u120 120),Z1388,Z1388⟩,⟨Z2402,Z5962,Z2402,Z2402⟩,⟨Z3441,Z6869,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1654,Z5476,Z1654,Z1654⟩,⟨Z2668,Z6152,Z2668,Z2668⟩,⟨Z3663,Z7055,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4015 u12 12) u76 76),(R Z7502 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R (R Z4888 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1952,(R Z5650 u120 120),Z1952,Z1952⟩,⟨(R u121 Z2957 121),Z6428,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4379 u93 93),Z387,Z387⟩,⟨(R u84 Z1220 84),Z5209,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2164 108),(R (R Z5811 u117 117) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3261 u111 111),Z6670,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4712 u117 117) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1443 u76 76),(R Z5338 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5998,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3489,(R Z6898 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z4812 u12 12) u76 76),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1712,(R Z5507 u120 120),Z1712,Z1712⟩,⟨(R u54 Z2722 54),(R Z6196 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3716,Z7090,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,Z7165,(R u65 Z23 65)⟩,⟨Z935,(R (R (R Z4835 u12 12) u76 76) u120 120),Z935,Z935⟩,⟨Z1763,(R (R Z5569 u93 93) u120 120),Z1763,Z1763⟩,⟨Z2830,Z6288,Z2830,Z2830⟩⟩,⟨⟨Z298,Z4092,(R Z7692 u28 28),Z298⟩,⟨Z1114,(R Z4938 u93 93),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5699 u100 100) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3032 57),(R Z6494 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4477 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5256 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5843 u117 117),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3339,(R Z6754 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4745 u12 12) u76 76),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1560,(R Z5408 u117 117),Z1560,Z1560⟩,⟨Z2576,Z6056,Z2576,Z2576⟩,⟨Z3564,(R Z6949 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R Z7302 u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1871,(R Z5593 u100 100),Z1871,Z1871⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6344 u80 80),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4244 u120 120),(R (R Z7766 u28 28) u111 111),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4978 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,(R Z5750 u120 120),Z2054,Z2054⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6538 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4583,Z493,Z493⟩,⟨(R Z1364 u28 28),(R Z5295 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2346,(R Z5864 u117 117),Z2346,Z2346⟩,⟨Z3386,(R Z6840 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4782 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u93 93),Z5435,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u99 Z2642 99),Z6114,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3614,Z7003,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3983 u12 12) u76 76),(R Z7429 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1016 84),(R (R Z4875 u12 12) u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1923 u117 117),Z5631,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6392 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4319,Z7835,(R u7 Z340 7)⟩,⟨Z1191,Z5035,Z1191,Z1191⟩,⟨(R u121 Z2117 121),(R Z5787 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),Z6596,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z609,(R Z4680 u117 117),Z609,Z609⟩,⟨Z1392,(R Z5315 u100 100),Z1392,Z1392⟩,⟨Z2411,(R Z5972 u80 80),Z2411,Z2411⟩,⟨Z3449,Z6884,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1658 u80 80),Z5483,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2674,Z6168,Z2674,Z2674⟩,⟨Z3670,Z7060,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4023 u12 12) u76 76),Z7541,Z247⟩,⟨(R Z1070 u93 93),(R (R Z4892 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1963,(R (R Z5660 u100 100) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2961 121),(R Z6440 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4392 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5218 u117 117),Z1235,Z1235⟩,⟨(R u108 Z2175 108),(R Z5819 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3294 126),Z6686,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z654,(R Z4720 u117 117),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5358 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),Z6012,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3500,Z6911,Z3500,Z3500⟩⟩,⟨⟨Z895,(R (R (R Z4816 u12 12) u76 76) u93 93),Z895,Z895⟩,⟨Z1726,(R Z5515 u93 93),Z1726,Z1726⟩,⟨(R Z2745 u61 61),(R Z6224 u111 111),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3737,Z7105,Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37584 ok37584)
