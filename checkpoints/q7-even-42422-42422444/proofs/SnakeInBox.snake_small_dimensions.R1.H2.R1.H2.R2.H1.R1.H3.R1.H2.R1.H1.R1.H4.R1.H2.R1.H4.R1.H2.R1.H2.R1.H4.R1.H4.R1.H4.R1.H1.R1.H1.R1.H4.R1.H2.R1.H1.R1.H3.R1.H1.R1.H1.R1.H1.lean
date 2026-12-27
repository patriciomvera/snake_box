import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37846 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 1071984267951456326) (lf 90117)) (node (lf 55528357404707) (lf 128653330300956) (lf 55528357404707) (lf 55528357404707)) (node (lf 6778691653) (lf 9372026965513663807564) (lf 6778691653) (lf 6778691653)) (node (lf 135805726941351) (lf 891797393312530452) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 1044936280432230536) (lf 981879283209945132) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436465223) (lf 9150666050922397696102) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 118757322686486) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812127763) (lf 786443) (lf 1812127763) (lf 1812127763)) (node (lf 1369155862660497452) (lf 1080962874132398132) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14497259730) (lf 7010510420318724866056) (lf 14497259730) (lf 14497259730)) (node (lf 16711884985) (lf 828759099465662500) (lf 16711884985) (lf 16711884985))) (node (node (lf 120409073885339) (lf 112160387203096) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 693631310173995020) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 111063023042628) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 1116978477548699676) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575865442438) (lf 8855473099850629562452) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712016101) (lf 891809487940616212) (lf 16712016101) (lf 16712016101))) (node (node (lf 7526974222789667537028) (lf 954846692946640920) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 7822239241346715402292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 1044912088490803208) (lf 14966972615) (lf 14966972615)) (node (lf 16175145169) (lf 891813891624452122) (lf 16175145169) (lf 16175145169))) (node (node (lf 46732801187861) (lf 17046683659) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 117659958689846) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881943) (lf 792708305771692040) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310388927) (lf 936849888703545382) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521223397517) (lf 8486457120597125791768) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 128657222615126) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818512) (lf 6051207673089068548108) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 999913478834339920) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 100067101294636) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385788735498) (lf 9150639020528540401750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139946) (lf 118760543928340) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695889) (lf 1026915282100977708) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 126455917625396) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595533) (lf 675614715459846152) (lf 132505178595533) (lf 132505178595533)) (node (lf 135255098540210) (lf 7305676353091263610912) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 819738705199775878) (lf 128649974775819) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387137825643986964) (lf 9150548930943806783542) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762043033) (lf 7305766411889671651336) (lf 136903762043033) (lf 136903762043033)) (node (lf 3449251) (lf 7305703380186586021930) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 6641602571436743295004) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 17046683744) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 828755799320117260) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 972886383914434622) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 15637880999) (lf 11543511084) (lf 15637880999) (lf 15637880999)) (node (lf 44535388921925) (lf 1080990361923141728) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332299202606) (lf 828753600967917590) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436088337) (lf 12483387450) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 720650711733633032) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 891800691847757856) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007063) (lf 9371648634557661675544) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091763) (lf 126456320278586) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558295504352788506) (lf 8191246156226359771144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 127555698294832) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 8633886960198017777692) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298414) (lf 8412670172889455689804) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 61029808136231) (lf 7453340366678639755276) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 936859778536783940) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 127557845991498) (lf 286731)) (node (lf 55528894275589) (lf 918820092333621276) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 8634040113371674230868) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 118757993480212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 1105931) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 9150566939844758159404) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 9372063010803357253738) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 8191246163922941165590) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 15301640203) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 8855464075059188760628) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 7674593206973476683784) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826438225983) (lf 891813892295540772) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981886983818403978) (lf 10201333784) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12416639129) (lf 119860995244116) (lf 12416639129) (lf 12416639129)) (node (lf 105785658228184424395685918) (lf 765688905285664780) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178785) (lf 15570763844) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 6715425585324827770924) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436399625) (lf 9150639019429028773972) (lf 5436399625) (lf 5436399625)) (node (lf 61030076801099) (lf 108863999754260) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385041) (lf 1026904286984699928) (lf 385041) (lf 385041)) (node (lf 8633913991695749628042) (lf 8633895980591412068404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 747672307484491784) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 1044939577489866778) (lf 974947) (lf 974947))) (node (node (lf 30238247673875) (lf 1144026463994478603) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 126456051843126) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 972874285662470152) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089209) (lf 1071957877524906022) (lf 2089209) (lf 2089209))) (node (node (lf 10537353356) (lf 9371900836136794882072) (lf 10537353356) (lf 10537353356)) (node (lf 104466155454634) (lf 14630518874) (lf 104466155454634) (lf 104466155454634)) (node (lf 6913040483) (lf 7305586270103599759372) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 130856380727406) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 8633895976193365557292) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 1026940568519573594) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 999913472794427412) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 12080701492) (lf 1695879) (lf 1695879)) (node (lf 96768634470540) (lf 139650057355316) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080978823360118928) (lf 1044917586049024008) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147479) (lf 972874287273082912) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870385950048390) (lf 139646433230859) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12148162724) (lf 8634103147273783115830) (lf 12148162724) (lf 12148162724)) (node (lf 1117012018962530456) (lf 1044939576281907208) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3383707) (lf 127555698245674) (lf 3383707) (lf 3383707))) (node (node (lf 53328528744465) (lf 7895981168451274506268) (lf 53328528744465) (lf 53328528744465)) (node (lf 11732412989545260630046) (lf 136354743648356) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 195719848542276) (lf 8191120057635816423436) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244351) (lf 972891881472655422) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10268778629) (lf 3424633) (lf 10268778629) (lf 10268778629)) (node (lf 15637815461) (lf 131952938975276) (lf 15637815461) (lf 15637815461)) (node (lf 1495239061920104516) (lf 1144042956669141088) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090831) (lf 7305703369191469744150) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456909) (lf 14227767303) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 9371900851529957670964) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 972865489569316872) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 7674737335355692335136) (lf 16577781943) (lf 16577781943))) (node (node (lf 828750302635278472) (lf 8412490000317058220056) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015777091735) (lf 139650460008506) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489179290) (lf 1044946173351772168) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326223) (lf 1044939578966261808) (lf 3326223) (lf 3326223))) (node (node (lf 6644097059) (lf 100066027552796) (lf 6644097059) (lf 6644097059)) (node (lf 5033746499) (lf 8412679180088710447180) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 7674755338759085572108) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293515) (lf 15571025988) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 130857454731374) (lf 548899)) (node (lf 11611185315) (lf 8634031075386093895708) (lf 11611185315) (lf 11611185315)) (node (lf 6912925767) (lf 9150566961834990714964) (lf 6912925767) (lf 6912925767)) (node (lf 9076870067985174806694) (lf 101166075904020) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293082253) (lf 126452897726475) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 1144008871808598060) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 6493884492663606050824) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 999917874599149590) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 29138736029715) (lf 15436177510) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686381) (lf 9371981916323250487348) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248672278) (lf 8781397851398063046664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884026638398) (lf 7674737337554715590692) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143888236565) (lf 131951596797976) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 128657088397396) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612367) (lf 76970377510924) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293473) (lf 118760544862278) (lf 3293473) (lf 3293473)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 8043591158634331406380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 180325276221448) (lf 9372062998708729348180) (lf 180325276221448) (lf 180325276221448)) (node (lf 1630363545428901930) (lf 15570763796) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385031) (lf 837755301926486044) (lf 385031) (lf 385031)) (node (lf 26941055131661) (lf 9150422829054728552500) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 891787497707831304) (lf 6510223437) (lf 6510223437)) (node (lf 679987) (lf 8191291202118238208026) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 1035945571099918422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 139650191573046) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 891813890416492552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 127554489450534) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 9371909843336049639448) (lf 4228128799) (lf 4228128799)) (node (lf 855786745484361882) (lf 131956025983066) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181459523) (lf 7453178237092054122508) (lf 7181459523) (lf 7181459523)) (node (lf 3244337) (lf 891817184522174526) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 8633913990591875072044) (lf 11879637157) (lf 11879637157)) (node (lf 129207314800843) (lf 9150612001129799385178) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929839) (lf 828750302432985110) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 12214255627) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 918833286473154612) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7453178234893030866952) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 936849888300892192) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768329) (lf 6346382606463792283672) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680279) (lf 9150666024534118629430) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 936823494653018120) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 1044939578563608618) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164750401552) (lf 9371720694350722990108) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015911309487) (lf 136354877866086) (lf 105015911309487) (lf 105015911309487)) (node (lf 15571132642) (lf 101164465553420) (lf 15571132642) (lf 15571132642)) (node (lf 3211591) (lf 999917877283504190) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 918828888426643500) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082829) (lf 8634112179761805312100) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994831) (lf 936849887629803542) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940553) (lf 14362402902) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 9150548929844295155764) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 7010501413119470108680) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 8191291205416773091360) (lf 25233924214) (lf 25233924214))) (node (node (lf 972878685320454280) (lf 8486313005409049673752) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 105015642742935) (lf 9372062984415078187066) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 1044949471886704648) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 972886382974910512) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 8486340029205837201436) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1117004865827766348) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 8781650055176219508748) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440973) (lf 8781560015069509140550) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 963856088607408156) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 8855464092651374805076) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803303) (lf 936839987327189012) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112710479093893) (lf 10200743943) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 9371999926323713490988) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 7453115184498247565320) (lf 16040730831) (lf 16040730831)) (node (lf 132507192074417) (lf 7305631313796454940698) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46731190542357) (lf 16107044875) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 7453250292487068925960) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114718431) (lf 855785095410728998) (lf 17114718431) (lf 17114718431))) (node (node (lf 1946378261) (lf 918817893310365720) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (node (lf 139652943790286) (lf 118756651204620) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162407) (lf 936859785516154954) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8855247897879028072492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 1080981565830070358) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962027) (lf 114354578554900) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 10470121500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096337) (lf 127552475791368) (lf 7584096337) (lf 7584096337)) (node (lf 2023603) (lf 972867690203217952) (lf 2023603) (lf 2023603))) (node (node (lf 100615582834835) (lf 119853210615819) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 9150503894947532996662) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 999900281473581064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 999917875672891430) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 1143997876692320280) (lf 6375596059) (lf 6375596059)) (node (lf 434221) (lf 15435874400) (lf 434221) (lf 434221)) (node (lf 15369789603) (lf 972867688861040652) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 127556100063294) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (node (lf 12416589991) (lf 112161729380396) (lf 12416589991) (lf 12416589991)) (node (lf 8634058124478226456714) (lf 9372026973210245202010) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438291535) (lf 1044923084546768918) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 100064618610742) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 7896161325630509187124) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 6051252706886319079432) (lf 5839151171) (lf 5839151171)) (node (lf 17114800375) (lf 1071957877122252832) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929289) (lf 8486204919017992585240) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503578662) (lf 117660227125306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 1071931485487398920) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 101166881472560) (lf 3244301) (lf 3244301))) (node (node (lf 10805805208) (lf 8043591149838238384156) (lf 10805805208) (lf 10805805208)) (node (lf 105015844192430) (lf 139653681234026) (lf 105015844192430) (lf 105015844192430)) (node (lf 15571132580) (lf 118759604977676) (lf 15571132580) (lf 15571132580)) (node (lf 3342663) (lf 1071984267414585406) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 8043744281021662281772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758972044) (lf 9371999957110039068772) (lf 13758972044) (lf 13758972044)) (node (lf 140203773452495) (lf 1071957876451164182) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638256168252833928) (lf 14630469643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 8855419039062914973748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531270608053633044) (lf 972867688592605192) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130777) (lf 6272640672762163413028) (lf 16712130777) (lf 16712130777))) (node (node (lf 85232590831888008332066826) (lf 9371756720948718764056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 13690994764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001999) (lf 1071975467697684488) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 118760007991358) (lf 3293463) (lf 3293463))) (node (node (lf 12013887651) (lf 119857237147676) (lf 12013887651) (lf 12013887651)) (node (lf 6778560579) (lf 9150611993433217990732) (lf 6778560579) (lf 6778560579)) (node (lf 131407143526599) (lf 118757322309652) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 127557845958726) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 972891882277961802) (lf 155653)) (node (lf 55528894275619) (lf 131951865233436) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778560517) (lf 9372062994310682837068) (lf 6778560517) (lf 6778560517)) (node (lf 131407143297191) (lf 101165807435796) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936280432214152) (lf 8412697176895033917484) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6376005711) (lf 9372026979807314968678) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 127553415708694) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3422773267) (lf 1138784) (lf 3422773267) (lf 3422773267)) (node (lf 11216124826914795126800) (lf 1116991671688233012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1745106) (lf 747672309497905160) (lf 1745106) (lf 1745106)) (node (lf 136904835801273) (lf 7010555471708161441828) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073868947) (lf 116558433779736) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 136353133035596) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 720652908340871180) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 114361557975108) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 1144000075715575836) (lf 12148056197) (lf 12148056197)) (node (lf 8486466157489704943750) (lf 9150621005030519259220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 936845484885409812) (lf 16712081641) (lf 16712081641))) (node (node (lf 7527046280383705464964) (lf 963853892201398296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 7896026217641687826484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 8781280757807751200776) (lf 16040714439) (lf 16040714439)) (node (lf 132506789224625) (lf 909828290133966874) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801122309) (lf 981896874993221643) (lf 46732801122309) (lf 46732801122309)) (node (lf 92484965266054652776169490) (lf 119858981978166) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804250415303) (lf 7305703361494888349704) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310257855) (lf 118759605190694) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 87971467575436) (lf 8634031073187070640152) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276699) (lf 131955757547606) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818464) (lf 6272568601973985820684) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326247) (lf 127557308973136) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3506539) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 8043600165833586163756) (lf 12282290339) (lf 12282290339)) (node (lf 113813212455107) (lf 9150666042126304673878) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857655943338) (lf 127556636950548) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433739) (lf 819754091852234759) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 128654940913716) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 7305586267904576503816) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 828759099197227040) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 131950455947360) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740197) (lf 9150566945342316298294) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762026649) (lf 7453340364479616499720) (lf 136903762026649) (lf 136903762026649)) (node (lf 3482023) (lf 972874287944171562) (lf 3482023) (lf 3482023))) (node (node (lf 53328528793625) (lf 6715389547731715719196) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823216705591) (lf 126459138850916) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442787) (lf 7010528436916257636364) (lf 15772442787) (lf 15772442787)) (node (lf 3178813) (lf 1044943977952362558) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1677860873) (lf 3252619) (lf 1677860873) (lf 1677860873)) (node (lf 15637733513) (lf 125355869110316) (lf 15637733513) (lf 15637733513)) (node (lf 44535388921869) (lf 1144040757645852768) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361574202983892762670) (lf 7305658333195195957270) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436219409) (lf 13690830855) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 8634031088580233429044) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 7305631303900850290696) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 936836688792551456) (lf 17114783959) (lf 17114783959))) (node (node (lf 101715631349897) (lf 6641602569237720039448) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107957927) (lf 128655343566906) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 1044943974328483848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 1071957878195994672) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 8855247889082935050268) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 8855392030659290234956) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 7674737324360576057356) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195211) (lf 127556905418820) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 127557846040656) (lf 548875)) (node (lf 10773132750418740527108) (lf 8855355975473992138780) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839052867) (lf 9150548947436481200212) (lf 5839052867) (lf 5839052867)) (node (lf 8781695141208057757862) (lf 127554086502420) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017453136196747268) (lf 112159246352395) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 9371927868729675431980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 9372063014101892137072) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 1044943975268007958) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 15301959780) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 9371972909123995729972) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 972868788104249352) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640414) (lf 936849888569327652) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8043618171440365453450) (lf 125354526933016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 14227865684) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 792710503452540940) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211553) (lf 130854232637508) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436383241) (lf 9371999948313946046548) (lf 5436383241) (lf 5436383241)) (node (lf 61030076604459) (lf 114361557975060) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 1026904287253135384) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 9371765743541136310324) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 792708304429285384) (lf 6510223439) (lf 6510223439)) (node (lf 974931) (lf 891797393312874522) (lf 974931) (lf 974931))) (node (node (lf 30238650343447) (lf 1144030862041055243) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 128655075131446) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1044931879700398088) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089201) (lf 855775193229410342) (lf 2089201) (lf 2089201))) (node (node (lf 10738704524) (lf 8043744270026546003992) (lf 10738704524) (lf 10738704524)) (node (lf 104466155454618) (lf 125358956118106) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181475939) (lf 6272586616372495335436) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 127558248497246) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 8855256905078282829868) (lf 15503646887) (lf 15503646887)) (node (lf 129206375243971) (lf 1080983764853325914) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 1071971067906097172) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 12080021515) (lf 1695919) (lf 1695919)) (node (lf 95119165653132) (lf 7822338320538517733428) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080978823360118928) (lf 828747002958528520) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147447) (lf 8781442900588476366880) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 1035953267949748324) (lf 1253401) (lf 1253401)) (node (lf 12349513892) (lf 8855464076158700388406) (lf 12349513892) (lf 12349513892)) (node (lf 1117012018962530456) (lf 8781505937789120135176) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3178761) (lf 1071957877793341482) (lf 3178761) (lf 3178761))) (node (node (lf 10625473221738958618640) (lf 8633850931400998748188) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11732696719070832476190) (lf 139653278580836) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 195719848542244) (lf 8781415867995595816972) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277119) (lf 8191291221909447508030) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (node (lf 12416491657) (lf 136350985551916) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104460) (lf 1117024657037197408) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090799) (lf 855785094336987158) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940557) (lf 14227767307) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8043744285419708792884) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1044923083607244808) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 8191246169420499304480) (lf 16577650871) (lf 16577650871))) (node (node (lf 972865490711134344) (lf 98966247473176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 101717107859607) (lf 9150539925943575281722) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410617757850) (lf 8781559980984648679432) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178773) (lf 936845484885573680) (lf 3178773) (lf 3178773))) (node (node (lf 11208532131) (lf 9150404801462079504412) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 9150548943038434689100) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 8191264172823892541452) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342667) (lf 127558247759940) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 8855392004271011168284) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 9371927890719907987540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404901) (lf 936838887815544852) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 112710479126669) (lf 131950455947275) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 9150611975841031946284) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 828739306377019400) (lf 14027448523) (lf 14027448523)) (node (lf 202317723467824) (lf 127557845565462) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 46730922074131) (lf 15704342535) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030833297) (lf 9150639001836842729524) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419007622332438) (lf 828755799051681800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783983) (lf 127557845680164) (lf 17114783983) (lf 17114783983))) (node (node (lf 18143888236557) (lf 136349643374616) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614280857) (lf 131955623329876) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202699579599) (lf 891789696731086860) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195173) (lf 999907981276201030) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 810742497369554988) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8412697199984778100822) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 130854232637460) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385055) (lf 10469212167) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 9371783757939645825076) (lf 3020251173) (lf 3020251173)) (node (lf 7583965261) (lf 936823494652624904) (lf 7583965261) (lf 7583965261)) (node (lf 1666396739890462770) (lf 1044949473094664218) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546404981246148614) (lf 1053959967663112203) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 7896125297933001785398) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 909828288926007304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 7674737338654227218470) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 981868288093667352) (lf 6375612447) (lf 6375612447)) (node (lf 483381) (lf 136354072559706) (lf 483381) (lf 483381)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 909831583300091966) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 8855274919476792344620) (lf 12416508069) (lf 12416508069)) (node (lf 129207314768067) (lf 8855491117547673960538) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574823) (lf 7305631311597431685142) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 12214951990) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 8412634130898297126964) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 7674539163777948139528) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 118759605141536) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619751945) (lf 85772107743256) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 9372062982216054931510) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905995) (lf 118756383162376) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 8781505956480817807402) (lf 3293449) (lf 3293449))) (node (node (lf 88521223381137) (lf 6715425576528734748700) (lf 88521223381137) (lf 88521223381137)) (node (lf 140200551866551) (lf 139653412798566) (lf 140200551866551) (lf 140200551866551)) (node (lf 127558718603428) (lf 891813890684928012) (lf 127558718603428) (lf 127558718603428)) (node (lf 3227975) (lf 127557845893182) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 15637881009) (lf 8855355984270085161004) (lf 15637881009) (lf 15637881009)) (node (lf 13960323274) (lf 8855473108646722584676) (lf 13960323274) (lf 13960323274)) (node (lf 131407411994799) (lf 118759605059606) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879587985) (lf 14362001419) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 9371909858729212428340) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 7305649318299359805448) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924214) (lf 1044949473497317408) (lf 25233924214) (lf 25233924214))) (node (node (lf 1269787) (lf 8633886957998994522136) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 116561923440716) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034767) (lf 8781587002582412951560) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 1044943977012838448) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 112160655638556) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1144026463994642508) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 101165136265236) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 972891882009526342) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 8412679153700431380508) (lf 125906229436579) (lf 125906229436579)) (node (lf 963883583311200390) (lf 9150611997831264501844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145191) (lf 1071947978161569812) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835717) (lf 10201653272) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082649251) (lf 9372062976718496792620) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 7674476113383164837896) (lf 13893198023) (lf 13893198023)) (node (lf 16175194321) (lf 828753601236353050) (lf 16175194321) (lf 16175194321))) (node (node (lf 29138736029701) (lf 16107266160) (lf 29138736029701) (lf 29138736029701)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 7674611221371986198536) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114718399) (lf 101166210383910) (lf 17114718399) (lf 17114718399))) (node (node (lf 18143888187405) (lf 8412634115505134338072) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341803) (lf 14362083414) (lf 4228341803) (lf 4228341803)) (node (lf 139652943757518) (lf 999876089398591500) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211559) (lf 118760813297738) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 9150395803058917769260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1117010363385905238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 15569813524) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 11543830572) (lf 1187979) (lf 1187979)) (node (lf 3288702989) (lf 119858847760436) (lf 3288702989) (lf 3288702989)) (node (lf 6510223377) (lf 1071931485487005704) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 118207768879251) (lf 1053962166686400523) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187621) (lf 9150539923744552026166) (lf 3557187621) (lf 3557187621)) (node (lf 9076798001593970114710) (lf 127555697967112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 127557845696550) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 9150611964845915668504) (lf 4228112407) (lf 4228112407)) (node (lf 434205) (lf 15704342624) (lf 434205) (lf 434205)) (node (lf 15772475619) (lf 828753600296828940) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 1071961172301348926) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 11879637129) (lf 116559775957036) (lf 11879637129) (lf 11879637129)) (node (lf 8634058123378647646346) (lf 9372063002007264231514) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438291503) (lf 6272631657866327261206) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473609) (lf 1035927978913873974) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 8043735278220454035508) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 6125039683181291503624) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 7305766425083811184672) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715631349911) (lf 8633778871607937433624) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503578646) (lf 119859250413626) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 7453376393276635529224) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 891813893100847152) (lf 3260685) (lf 3260685))) (node (node (lf 10805805200) (lf 810733701276532764) (lf 10805805200) (lf 10805805200)) (node (lf 139650796044470) (lf 136355548954736) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892455) (lf 127555697999884) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 118760543928388) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 1044936280432230564) (lf 963864884700430380) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13960323212) (lf 9150666049822886068324) (lf 13960323212) (lf 13960323212)) (node (lf 140203773452463) (lf 7674701301061115166742) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 14630871130) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 9150566944242804670516) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 1044925282630533128) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775456473) (lf 828753601907441700) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85232590957989897410068490) (lf 100065759117336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 125358016593996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 1044957168468213768) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 127556101013566) (lf 3326231) (lf 3326231))) (node (node (lf 15235113123) (lf 10469769244) (lf 15235113123) (lf 15235113123)) (node (lf 5704884293) (lf 9371972922318135263308) (lf 5704884293) (lf 5704884293)) (node (lf 131407143526567) (lf 999881586956746772) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 1071975471858434118) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 8191291228506517274698) (lf 286725)) (node (lf 55528894341157) (lf 136349911810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 8043744303011894837332) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 891800691847462932) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 83571943604235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 8634058105779951190060) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 9372063008604333998182) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 7674737329858134196246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 15301640199) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 1144013269855109172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1769685) (lf 7305658325498614562824) (lf 1769685) (lf 1769685)) (node (lf 1121531562716496056) (lf 972874287541518372) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 837755303000948874) (lf 117657945423896) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 101717107974297) (lf 139651667968076) (lf 101717107974297) (lf 101717107974297)) (node (lf 105784551419033653416149022) (lf 738667307118788620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 14497022020) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 8634103132980131954716) (lf 15369412773) (lf 15369412773)) (node (lf 5436399685) (lf 9371981933915436531796) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621465828) (lf 104465953177620) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7527046286980775231620) (lf 981868290710913048) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 819754094670823476) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040845519) (lf 675614712372822024) (lf 16040845519) (lf 16040845519)) (node (lf 16174948529) (lf 118759605092378) (lf 16174948529) (lf 16174948529))) (node (node (lf 83417800140907063963435012) (lf 112156629106699) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 12214599734) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 7453277314084833198088) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203773386943) (lf 999900283486847014) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10738704538) (lf 8855392002071987912728) (lf 10738704538) (lf 10738704538)) (node (lf 105015911211163) (lf 136353804124246) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556703776) (lf 6493929530858903093260) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162411) (lf 122060287705182) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 819749696624312364) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 9372026971011221946454) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207784521898) (lf 1071965570347876372) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695883) (lf 819754091852234763) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 131953475846196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131955422773452) (lf 7674521149379438624776) (lf 131955422773452) (lf 131955422773452)) (node (lf 8523817079) (lf 7010555469509138186272) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026202252887867526) (lf 131948912312331) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101167217918116) (lf 1116992771199860790) (lf 101167217918116) (lf 101167217918116)) (node (lf 136354006221012) (lf 7674701293364533772296) (lf 136354006221012) (lf 136354006221012)) (node (lf 3514795) (lf 101166478819370) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777241) (lf 94568469331996) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216672815) (lf 128658162139236) (lf 69823216672815) (lf 69823216672815)) (node (lf 8634112179769926238370) (lf 7453250294686092181516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277117) (lf 8781541996272953114686) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 126455380754476) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 1080992560946430048) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 6494019608349008805910) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731940489) (lf 13691314252) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 8855392017465150701620) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 7453205256490795139080) (lf 14698602707) (lf 14698602707)) (node (lf 17114783927) (lf 127554086797344) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307817394313) (lf 94568200896536) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717107957911) (lf 131953878499386) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244874) (lf 8781541966586139164680) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260687) (lf 855780690787549232) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 9150395794262824747036) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 8191246158425383026700) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244363) (lf 118761215098948) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 1044957173300052048) (lf 286739)) (node (lf 10773348927599370608674) (lf 8412670146501176623132) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5839118407) (lf 9371909876321398472788) (lf 5839118407) (lf 5839118407)) (node (lf 9076843046387410583718) (lf 765702099425329172) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95117487743109) (lf 117656804573195) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 1035922479141093420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 630578715964833800) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713616) (lf 972891878788300822) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 8855473082258443518004) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907479) (lf 8191102041038283653128) (lf 65427317907479) (lf 65427317907479)) (node (lf 1720444884563640382) (lf 118759605174308) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 981886983751221386) (lf 126454038577176) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614297241) (lf 125358553464916) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245099727) (lf 101164465160204) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244321) (lf 909835988728627270) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 7822230229749414133804) (lf 125905692565637) (lf 125905692565637)) (node (lf 180325276237892) (lf 9150666041026793046100) (lf 180325276237892) (lf 180325276237892)) (node (lf 1630363545429098570) (lf 14497021972) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253963) (lf 1035911486239457304) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 102266661453876) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965263) (lf 101164196724744) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 127553684144154) (lf 974899) (lf 974899))) (node (node (lf 47832447000599) (lf 117656804655190) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 131953610063926) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 855785093397463048) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040049) (lf 891803990382641190) (lf 2040049) (lf 2040049))) (node (node (lf 2214846491) (lf 963853889584152600) (lf 2214846491) (lf 2214846491)) (node (lf 104466155389082) (lf 126458467762266) (lf 104466155389082) (lf 104466155389082)) (node (lf 6778806339) (lf 828747003226963980) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 1071978769453793374) (lf 3178801) (lf 3178801)))) (node (node (node (lf 90169349832837) (lf 3342703) (lf 90169349832837) (lf 90169349832837)) (node (lf 127005875298467) (lf 9371765739143089799212) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 1117012562409160794) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574827) (lf 15571025940) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 927837190414745734) (lf 12080734260) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 96768634421388) (lf 7896125296833490157620) (lf 96768634421388) (lf 96768634421388)) (node (lf 131955422773392) (lf 693629113969360904) (lf 131955422773392) (lf 131955422773392)) (node (lf 8523800679) (lf 101165807730720) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768341) (lf 1144039659006836836) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 9371972910223507357750) (lf 1499191) (lf 1499191)) (node (lf 136354006220952) (lf 891787497708224520) (lf 136354006220952) (lf 136354006220952)) (node (lf 3211529) (lf 855777392252665898) (lf 3211529) (lf 3211529))) (node (node (lf 87046200935750735069642768) (lf 8855211860285916020764) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11732696719070564040734) (lf 128658296356966) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1603336999258325028) (lf 828759097855049740) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 1044949475510583358) (lf 3309887) (lf 3309887)))) (node (node (node (lf 684626317392527492) (lf 3473785) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637880997) (lf 139649520484396) (lf 15637880997) (lf 15637880997)) (node (lf 1495237412451287052) (lf 1144046255204073568) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058031) (lf 101165136642070) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715081) (lf 14228217940) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 963869282746941492) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 1044943975939096608) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320454294) (lf 7527082313574408159256) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 105015642841239) (lf 8412679170193105797178) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 972891877848776712) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 127555160539184) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 102265050841116) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 981896875395989580) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 8781559983183671934988) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375437) (lf 130857453862980) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 9150539909450900865052) (lf 15369281699) (lf 15369281699)) (node (lf 118211393151171) (lf 1144030862041153620) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 101166210138132) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 702645106632753159) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 8855491092258906521644) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 630578719186059272) (lf 14027448519) (lf 14027448519)) (node (lf 16175194345) (lf 1044957169407737878) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801122323) (lf 15704342539) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328720) (lf 9371999930721760002100) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856248573974) (lf 765686708007419912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114783967) (lf 828755801064947750) (lf 17114783967) (lf 17114783967))) (node (node (lf 2214830107) (lf 139648178307096) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 136353669906516) (lf 16711622809) (lf 16711622809)) (node (lf 122610177982670) (lf 909804095509004300) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227941) (lf 127556637884486) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199971) (lf 8412526040109193527340) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979623499) (lf 8855419057754612645974) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 936853181466918932) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647199) (lf 10470088732) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 112162266251316) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 118756382769160) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 127557845598234) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 1144031962157006934) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824083) (lf 8486421108292781178934) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 936849886690279432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 972886382303821862) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 9371927857734559154200) (lf 2080595991) (lf 2080595991)) (node (lf 483373) (lf 139652607492186) (lf 483373) (lf 483373)) (node (lf 15772459235) (lf 7305631306099873546252) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 936853181466968126) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 9150422824656682041388) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 9150639022727563657306) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 7674566193072293806102) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473613) (lf 954863185621057590) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 8855355988668131672116) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 972862191034384392) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 999900283084193824) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261025489527685140) (lf 702645111196188696) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 34638307581975) (lf 112162668904506) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 999873890375729160) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 7453376411968333201450) (lf 3178765) (lf 3178765))) (node (node (lf 88521156264080) (lf 98966515908636) (lf 88521156264080) (lf 88521156264080)) (node (lf 140200551866543) (lf 131957099724906) (lf 140200551866543) (lf 140200551866543)) (node (lf 127558718603428) (lf 909828289194442764) (lf 127558718603428) (lf 127558718603428)) (node (lf 3260743) (lf 1071975471321563198) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 15637815433) (lf 9150503889449974857772) (lf 15637815433) (lf 15637815433)) (node (lf 114362968260748) (lf 9371981942711529554020) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773485263) (lf 999900282413105174) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027071633) (lf 14362435670) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 981883681256456244) (lf 16040452263) (lf 16040452263)) (node (lf 186922681647172) (lf 7453223270889304653832) (lf 186922681647172) (lf 186922681647172)) (node (lf 3080313) (lf 999917875270238240) (lf 3080313) (lf 3080313))) (node (node (lf 50031738740763) (lf 8855247886883911794712) (lf 50031738740763) (lf 50031738740763)) (node (lf 135801968320663) (lf 117661435084876) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 999917873659625480) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 104465953226814) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 116558702215196) (lf 12013854883) (lf 12013854883)) (node (lf 1017928978064261315) (lf 8634103159368411021388) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805324288199) (lf 891795194289242132) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490125) (lf 1044949476047454278) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 981870487116922908) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177349128326) (lf 9371972926716181774420) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016103) (lf 792726996127137812) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552966797) (lf 10201686040) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 6863008549512073887796) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 972854494452875272) (lf 14966972619) (lf 14966972619)) (node (lf 16175194289) (lf 828759098794573850) (lf 16175194289) (lf 16175194289))) (node (node (lf 46730922074117) (lf 16643981323) (lf 46730922074117) (lf 46730922074117)) (node (lf 3691405347) (lf 112162400469046) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 828759097586614280) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114587327) (lf 891813892429758502) (lf 17114587327) (lf 17114587327))) (node (node (lf 2214830101) (lf 8855355973274968883224) (lf 2214830101) (lf 2214830101)) (node (lf 34638576050203) (lf 125358687682646) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144036915530088654) (lf 127552744226828) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227943) (lf 127556906319946) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 9371756731943835041836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 8634103164865969160278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 909835981346619412) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187975) (lf 11543085067) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 12080382004) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 5903633718300100444168) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 7305658338692754096160) (lf 1859763) (lf 1859763))) (node (node (lf 118209782161559) (lf 1144034160575987723) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187605) (lf 8412679167994082541622) (lf 3557187605) (lf 3557187605)) (node (lf 136903762043093) (lf 1071957875511640072) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326211) (lf 1044957170481479718) (lf 3326211) (lf 3326211))) (node (node (lf 6375596055) (lf 9150620972045170425880) (lf 6375596055) (lf 6375596055)) (node (lf 368669) (lf 16107044960) (lf 368669) (lf 368669)) (node (lf 15504007363) (lf 7453232280287582666764) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 7453376422963449479230) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (node (lf 15637815463) (lf 117659287601196) (lf 15637815463) (lf 15637815463)) (node (lf 8634058124478159274122) (lf 1117018059967332448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332567834670) (lf 6493992586751244533782) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5435957257) (lf 12482723847) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 954862083492184116) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 828750301493461000) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 7674701306558673305632) (lf 16712130775) (lf 16712130775))) (node (node (lf 119307817394327) (lf 8855139800492854706200) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437512780695877238806) (lf 12483035194) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 7674737322161552801800) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 936849889374634032) (lf 3326221) (lf 3326221))) (node (node (lf 10805772432) (lf 8412526031313100505116) (lf 10805772432) (lf 10805772432)) (node (lf 139650796044462) (lf 139654083887216) (lf 139650796044462) (lf 139650796044462)) (node (lf 61029808365639) (lf 1071957875780075532) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 999907975236206660) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 1044931881714614408) (lf 8412679162496524402732) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1695823) (lf 9372026978707803340900) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 891795194289618966) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1543675923) (lf 786439) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 9371927873127721943092) (lf 62125695672337) (lf 62125695672337)) (node (lf 186922681532436) (lf 6494001586253917896712) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712016089) (lf 828755800930730020) (lf 16712016089) (lf 16712016089))) (node (node (lf 102814874558611) (lf 8855256894083166552088) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 126457528238156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001951) (lf 1071984263790706696) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490073) (lf 1071961177267748926) (lf 3490073) (lf 3490073))) (node (node (lf 8338730055520019054755) (lf 125354795368476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778626117) (lf 9150639015030982262860) (lf 6778626117) (lf 6778626117)) (node (lf 127008828350631) (lf 127553415331860) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 1044957172628963398) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 1044949476315889738) (lf 155659)) (node (lf 55528357404677) (lf 139648446742556) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530505150469) (lf 963886874932985940) (lf 55530505150469) (lf 55530505150469)) (node (lf 9076870068535266394310) (lf 936836688792256532) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000833945388945089052676) (lf 100064618266635) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827026571307) (lf 8855419034664868462636) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 9150666053121420951658) (lf 5302214727) (lf 5302214727)) (node (lf 9372022478413690945710) (lf 972886381230080022) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (node (lf 1369155862660497424) (lf 8486529193584326639668) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1761367) (lf 7453232278088559411208) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 101166076166180) (lf 2089087) (lf 2089087))) (node (node (lf 981870491076804746) (lf 119856968712216) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 136901614297269) (lf 117661971955796) (lf 136901614297269) (lf 136901614297269)) (node (lf 105785658228184424664121374) (lf 747674506507747340) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326235) (lf 122058139484228) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 9371972895929856196636) (lf 15369281669) (lf 15369281669)) (node (lf 4765294601) (lf 8855491114249139077204) (lf 4765294601) (lf 4765294601)) (node (lf 1925227) (lf 12348588052) (lf 1925227) (lf 1925227))) (node (node (lf 253969) (lf 83571944194072) (lf 253969) (lf 253969)) (node (lf 8633913990596238000266) (lf 8412535051706494795828) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 720650709317615624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367650955440) (lf 999900282681540634) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83418980732527781374738436) (lf 1053954470104891403) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 125356540198966) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 7674638242969750470664) (lf 135804250415255) (lf 135804250415255)) (node (lf 1148553160883421374) (lf 127555698212902) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 87971467575436) (lf 9150539907251877609496) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816351084699) (lf 139652339056726) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 828744804203675660) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 15571026104) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3260783) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 8412535047308448284716) (lf 12282355879) (lf 12282355879)) (node (lf 129206509478091) (lf 9372062999808240975958) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071985919098699946) (lf 118761215098900) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433735) (lf 12080021511) (lf 1433735) (lf 1433735)) (node (lf 96768634470564) (lf 136351522422836) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912791199888) (lf 972859992011096072) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147495) (lf 7305703374689027883040) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870386017198214) (lf 136348502524000) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12349513906) (lf 8486529194683838267446) (lf 12349513906) (lf 12349513906)) (node (lf 119311374647448) (lf 972881982243979272) (lf 119311374647448) (lf 119311374647448)) (node (lf 3547567) (lf 118759605223466) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777233) (lf 7822194192156302082076) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672799) (lf 131956697071716) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 972870987395973132) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 1044946176975650878) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9731907717) (lf 3408249) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 128654404042796) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 1117021358502264928) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 7010555464011580047382) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805715085) (lf 13690830859) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 9150539922645040398388) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 7674566185375712411656) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 7453376406470775062560) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428072601) (lf 7822194189957278826520) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015777091751) (lf 136351925076026) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 972888579313844232) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293455) (lf 7305766433879904206896) (lf 3293455) (lf 3293455))) (node (node (lf 3422871587) (lf 9371756723147742019612) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 963882476886474828) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 1044943974596919308) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260747) (lf 127557308121156) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 127558248759390) (lf 548883)) (node (lf 10773348923200854310916) (lf 8486457122796149047324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912860231) (lf 981901273442500692) (lf 6912860231) (lf 6912860231)) (node (lf 9076870068535266164902) (lf 792723697592205332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 9060483083) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 1116987273641721900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 6124949611188743929864) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713584) (lf 8191291199919214952470) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 945853788618670227) (lf 15435874315) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879686289) (lf 9150620987438333214772) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 1044926382142177288) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884563509310) (lf 1071957877390688292) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1286173) (lf 128653061865496) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 126458065109076) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 855760899175251980) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277089) (lf 936857586492899398) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 7896017206044386557996) (lf 125906229436549) (lf 125906229436549)) (node (lf 180324605132808) (lf 9372026969911710318676) (lf 180324605132808) (lf 180324605132808)) (node (lf 1630363545429098538) (lf 122058139484180) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385035) (lf 1080947482513244184) (lf 385035) (lf 385035)) (node (lf 3288703019) (lf 8855274923874838855732) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192783) (lf 74771354255368) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 7674737332057157451802) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 1026938372113596502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 101164197117960) (lf 135804116066455) (lf 135804116066455)) (node (lf 17047683312) (lf 936839987327434790) (lf 17047683312) (lf 17047683312))) (node (node (lf 2214846487) (lf 9150548914451132366872) (lf 2214846487) (lf 2214846487)) (node (lf 102816283967642) (lf 128657491050586) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181492323) (lf 7305604284502109274124) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 130857454469230) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 102266124582956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461699) (lf 8855464095949909688410) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929871) (lf 828747003898052630) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187857) (lf 12214255623) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 8043699249423435006004) (lf 1433647) (lf 1433647)) (node (lf 131955422757008) (lf 7305604282303086018568) (lf 131955422757008) (lf 131955422757008)) (node (lf 8523800663) (lf 891813892027105312) (lf 8523800663) (lf 8523800663))) (node (node (lf 13745439023113) (lf 1144046255204073483) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680295) (lf 9371981917422762115126) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354006204568) (lf 909801896486141960) (lf 136354006204568) (lf 136354006204568)) (node (lf 3227913) (lf 972881984525680682) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884619280) (lf 9150359765465805717532) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 96114251522628260181950494) (lf 131956831289446) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 195719848296484) (lf 972874285930905612) (lf 195719848296484) (lf 195719848296484)) (node (lf 3350935) (lf 8781587032269226901566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 15637717129) (lf 8043699245025388494892) (lf 15637717129) (lf 15637717129)) (node (lf 1495239061920055308) (lf 1144050653250650208) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773485287) (lf 891813891356016662) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879456905) (lf 14362001415) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 8412679166894570913844) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 828752500516749320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 25233924214) (lf 972891879459389472) (lf 25233924214) (lf 25233924214))) (node (node (lf 972878684850667656) (lf 8412526029114077249560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 100617327796375) (lf 9150611983537613340730) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 8191291192222633558024) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 7674737344151785357360) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 7822257242551085383708) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 9150566957436944203852) (lf 15235342531) (lf 15235342531)) (node (lf 135805726957799) (lf 127557845483532) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391821) (lf 1044946177512521798) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 9371900838335818137628) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 8634103163766457532500) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257893) (lf 891803990382395412) (lf 15638257893) (lf 15638257893))) (node (node (lf 95118293049477) (lf 819738704125280280) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 9150638997438796218412) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 7305541231908302716936) (lf 14966989007) (lf 14966989007)) (node (lf 132507192074449) (lf 828750302701420570) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139004497941) (lf 16107233392) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 9372062981116543303732) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 7305676339897124077576) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783935) (lf 828759099599880230) (lf 17114783935) (lf 17114783935))) (node (node (lf 15944730714125) (lf 7822338305145354944536) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116994424628740248) (lf 139652204838996) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 139652943790294) (lf 936825693675880460) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260709) (lf 1071965575314260038) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 8633886968994110799916) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 9150566962934502342742) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 108856349327380) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 10469212171) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 116560312827956) (lf 3288703013) (lf 3288703013)) (node (lf 53331750395921) (lf 999873890375335944) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 7305649331493499338784) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 1144031961552699403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 8855355989767643299894) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076770979996205891734) (lf 118759604944904) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 1044943976341749798) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 1080947480969609240) (lf 4228112411) (lf 4228112411)) (node (lf 483357) (lf 15301640288) (lf 483357) (lf 483357)) (node (lf 15369789635) (lf 1044923083875680268) (lf 15369789635) (lf 15369789635)) (node (lf 3309875) (lf 118760007041086) (lf 3309875) (lf 3309875)))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 15637733541) (lf 9371783753541599313964) (lf 15637733541) (lf 15637733541)) (node (lf 8634004080183119200394) (lf 9150666044325327929434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833839) (lf 972865490508840982) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957261) (lf 963870384875814966) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 9150503893848021368884) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1044919785072312328) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 127555698163744) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261021641035644936) (lf 8412417942723020161048) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437260579116744491030) (lf 116560715481146) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 127552476184584) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7674737340853250474026) (lf 3195149) (lf 3195149))) (node (node (lf 88521156264080) (lf 7896017197248293535772) (lf 88521156264080) (lf 88521156264080)) (node (lf 140200551833775) (lf 136355146301546) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369781412) (lf 936849886958714892) (lf 15369781412) (lf 15369781412)) (node (lf 3293511) (lf 1044957172092092478) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 15637880969) (lf 9150539918246993887276) (lf 15637880969) (lf 15637880969)) (node (lf 114362968260748) (lf 8855491123045232099428) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773485231) (lf 127555698081814) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14027202705) (lf 14630469639) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 8634058110177997701172) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647124) (lf 7674584199774221926408) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130793) (lf 127557845647392) (lf 16712130793) (lf 16712130793))) (node (node (lf 85231410240267290920763402) (lf 9150395792063801491480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7010591510958326464662) (lf 119860458373196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034719) (lf 127557845450760) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 891817192172601406) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 117658213859356) (lf 15235080355) (lf 15235080355)) (node (lf 5704818755) (lf 8855464088253328293964) (lf 5704818755) (lf 5704818755)) (node (lf 128108608413863) (lf 936831191234035732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 999917877820375110) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1080949679992864796) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575395639430) (lf 8634112170965712289876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145189) (lf 101166881308692) (lf 16175145189) (lf 16175145189))) (node (node (lf 6346382602072256233604) (lf 918817895927611416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 100067638165556) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 8190984947447971807240) (lf 16040714443) (lf 16040714443)) (node (lf 132507191877809) (lf 101165405077530) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801155093) (lf 16644137080) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (node (lf 135804653084887) (lf 7010555456314998652936) (lf 135804653084887) (lf 135804653084887)) (node (lf 140204310388959) (lf 909828290939273254) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1946329101) (lf 8412670144302153367576) (lf 1946329101) (lf 1946329101)) (node (lf 11584834533905444192282) (lf 126458199326806) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332689952801) (lf 1071933684510261260) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 118761215950928) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 6863008545114027376684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 9150611998930776129622) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857656139978) (lf 936857579513495572) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433745) (lf 11543863340) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 125356405981236) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 828744803935240200) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1728691) (lf 972868789714862112) (lf 1728691) (lf 1728691))) (node (node (lf 118209782145171) (lf 125353386082400) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557072917) (lf 8486466144289054965814) (lf 3557072917) (lf 3557072917)) (node (lf 119311441764505) (lf 855758700554993672) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 828759099868315690) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 9150666008041444212760) (lf 6375858207) (lf 6375858207)) (node (lf 1423169371576303644) (lf 16643981408) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 15504007331) (lf 8191102043237306908684) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 7674737351848366751806) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 119858310889516) (lf 12416508041) (lf 12416508041)) (node (lf 1679437) (lf 1053968763756265568) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 972867689532129302) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288604689) (lf 12482723851) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8412670159695316156468) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 7010483398720960593928) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 972881983854592032) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280507017) (lf 9150287705672744402968) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437512784544503480342) (lf 125356808634426) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224209946) (lf 972886380290555912) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 118759605272624) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 8486313007608072929308) (lf 1335331) (lf 1335331)) (node (lf 139650796011694) (lf 139654620758136) (lf 139650796011694) (lf 139650796011694)) (node (lf 61029808365607) (lf 855760899578249228) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 127556636950596) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 1044936279761125512) (lf 9371909854331165917228) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465227) (lf 9150639029324633423974) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762366017710) (lf 936831191234412566) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1812111379) (lf 1106016) (lf 1812111379) (lf 1812111379)) (node (lf 1369121227842879504) (lf 1053941275965521972) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14497259730) (lf 828753600028393480) (lf 14497259730) (lf 14497259730)) (node (lf 16712016057) (lf 972870989006585892) (lf 16712016057) (lf 16712016057))) (node (node (lf 120407060603027) (lf 102264782405656) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 128656551526476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701903) (lf 675616911396077580) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 108863999754308) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 126454307012636) (lf 1351717) (lf 1351717)) (node (lf 5167947781) (lf 9150666036628746534988) (lf 5167947781) (lf 5167947781)) (node (lf 135805726941383) (lf 101165404733460) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 8781650087062056714310) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p37846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ee07381dca1f30b5406f82fe8f4f43e43d350c9808e01648645179803e00b420e442380be108a8bbc0f5099945d63ba87c8a2e716642cd917189ca15aa3e6c8190f9945be0dd800294f315ec53c47eb8f9e1faa893c07101aa0ae401e80848f43004c89387a0a2db03f40a6812ea2d701ec8b051698272043a88bd117051d1eb61788686817302e434587aca2cf1284308423b80aa08ea8b2c3b513d901b602c806c8ecb1d9405c516381ee1254066516181ee457e24b80cca2bb441c044515b80ea44423e8c77f0fa145661c48378a2af01742fb8420a2ab0aac17f48358bc6216c41a514187d24502877d0ef0171433616c90cca2a703dc8a751518fa21f8e43a87e2a29f01f417280cc88b301fc22c514d86260332878c0b921e204c222ec07f08b9452e02e82e70199451e0db8073228d45261aa8002a28f04041aa9110a28b00cc04447a98e9e1ea23b4c76901710f3e38483cea28701440a88130a28318ac220475f8ebe02e23d6c7ad060d433e867823a90b721dc42d86b2a27f0f0c5ad513d80a200dc032513b82a203641698002a1bb014442a400380a2000c40c87a10472003400290dc800701443a98779000543be877823ca2731c241e647cb90921f2a89bc7750f01438e00980b921c61cca3d5c8190f5543a603e90e8a26b032c266513380b614840a147d98f9e1f62883d10701711d863b080b8a1cb0e7405c90e502ed44c688981caa25f1d3c3ac428b873a0a2a896c4d70ae21572895c2e907b944a603a828aa2030ecc5b147c190ee1f023aec7f90f9e1d72508c6c50aea1efa4d1c07901d20b0c880473f8e7e1fe24b9c9a312e62b8c08c89e09347268c08b811f1421268e4d1812112b5449e40c8738a183135486047458e8a200a892c4cf0b45448e43e880d90ee2032434c86b10d11d9e3b380b8a243202441388828ffb21dc3fe511f8d9e15ec387487990f621e485a511d8932033288dc4a50b31440e0729102a233016c1b48140a22f02e487187a68f4b21cc3d2511583ca178411f479d90c61e72889c78d0e9f218c3a7510d80aa4432888c053017243c409b510f81ea0772886c03500c91d5e43a8756a1b3172c35990d910514406025809e851b01d402a81e522020a343cd910b90ea1e9a877d0ef0f39442602a9100a20f1d7c4398754a20b035415c8302a20701e4023809e8e7f02e439f87688ec71d8c05c47d390c61f4a880c1e5047543fe1f4850b0825000e0328003025d1ed63da80b8a1fb021417f90fb8eae43e643a87aea1ef01fc87ac493019943ce87880b8a1db43b405c477590c61dd2878c77521df218c3b150ed8eca419c09747b58ece0c1439dc73b0f691dc64398770a1d7014c01b80d902a2215603280b910aa1d2a3c1c8490f0541be83782fe8f3321cc3cc477f90ea1dfa874c1ed0551439e05c90e58efe438e43a8760a1c3037c86fc1cb017221543c4418980f606223bbc77710921e7a86ec12f00ca436e3b888730e951db643a876ca05b40b443290d990f6216286bc0df2195416e03f905aa1ab1cec3d050d3a0e214ea868c87d107b21dc41e50cf8f4202e439d8766831b01ec0c650cd83ca08e20c6c1050319432e17f80b90f5b1eb442ac8730ebd1d0e3a18854a193039403650c7895211ca862c07b031940ae362902a8f7f12e483c47478e8e1efa861c1f503ee1b02860c4f7217f200c37987458e8a21ba3a4c74910f142f60e285a2a17704f41be50b9812611ea85bc6c70ddd42d6362870e8f7321dc3dc47498e92219437950b38da6104428750b1864a0d1a857c3dd215b032c2cd50ab8d8a1bca854c4dd0a7a1402853c6d10e1d1eee43d87baa14b0c9c1c9c393068d428e2d087fd10ee207a850c1d30349427e0e081a4a13b135c2ae509b89ba14fc2805099871e425e1938346a12b10447fd5093825a0d6a42ec85d0d651ffe43587fea123042c360477d8e8a1df2847c7fb101721ec40547bd901621ec43247418e821ef41ad508d8d66203c435885ca117143c3fd880590f62012844c3ab075a0ccc1515087805600b42e2508583f60bc415150838dae04b4288508185de0a8283fc2ed054541f62268472a0f71c2c346887910f6213a83cc6ef20ef1684267c86910d62082262c4c50182133a83ac4d309e907be0f781ed075d41ce1d583af00fa07b417782a28a5314ac294810ea0830fac820507180fe126c1f5845ca0df1e6443987aca0db03040eb506b80be1074373841aa0d31f54833c8490eed419620e90638bd617d43605061864e0d1282fc0c5019200c20f8c1ef03e21b02299c6e70a66017c24d841ca0bb017c24d841aa0b7127422e50598e06059c2a7504980b203d48245057894a033282ac6b50d7614d2829c4970b29414636d8704a09f31bc3718c3aa09b11fc25f504b81da0164824c16500d920564398814a08f125c266504581e60c52821c2eb0d09410603f849b08a914e629c86b70a6540fe11285d8a07b1254266503b80b203c40365039892a106a81bc22f043600c281ac1f3054140ce37885cb2063219c415c877105540be21a8560a05b16ac359502b8de21c34432902990f621e2813c6c90de540960868186a0471b2c379502194060edc5b2501f877a29a280ec4e109c600c280dc1f305da093a80cc571202f135c2ad50138962404a80ac4b309722fc2809c4110859) (ReplayFast.packedGroup 6 0xf6294dc3a521014a66317929787820a141d44ab39026220c408883b0c9a18b4354870a8df302740d546f7872a1bdc37c8fa694af2acc1dc8a56a52b16a42e5529389a613da946c4d3251943662d490d8a52315ec88f85a3251f2094441528da23e13dc3ff887ea5170e441a35289843a0d12943c38f068d4a162728566a5071934386528185de0f7a93fc4a50d0949f61f5841ca4f720b441f527988e2131293bc0eb014549d635e85d6a4e715d42d1527189be1402937c327075d49b63fe882b0b921abc27a526b89be140a934c22b0691499e1938348a4cb027491b5263813a49860c081a8a4bb1b142da844d0aca497431f525f8c921c2a926d24d24a54976324856f0e15496e41d8632a4b31aec2e85257842a00c292ac299075d494e3268630a4a316d431f524f889a1592926c8330fd9492e3fe857b2493207c2d052478302159a922c5750abd490e43786f2a4830bbc1ee523f90ce1bca91ec21d069148ee2dc85b7006148e625485a0a46f06ac23d81c10952169291ac4df0ac94536185914ca46708941a2523185321902917c5b50ba548b614c83a8a4571fcc4085229864e0ea2913c2f1244b07b4151522380ee01c490c522180ee01d4907521f8c664876377921b90d220fa90cc4b508d5485e39183aaa42b44b4909c80f242321a4379520f8b5618ca906c4d50ac1482e3718726a41301543eb87d321aa481e3b180090475481603b848b0ebd480e03c80e7019946a60e591a90109480607a915ea0d3014c285885f20d204da8ffc03b00a6034c8fd885d23fb1dc43aa51fb833602128fcc2d5079147de2dd863ea3eb0b543b387cd079147ce02380a0a3e316348f7c4e50ac947b60828184a3d7030405f916d23d316ec34141f18d8207c401885b70461479e0dd8355025d47960a081490a4205c20c4c185031204342b251e3813a069a8bec5c322f947862fc85ff0d81477e1f783ed0d81439603a82db21c9445e03a82db073a445a8eec4950839476e26e84fea3b32104407855aa3af13542ad51d5867e04928e9c161226547461928344a39f128421151cd89061d7a8e5c5b50ba1457616c81e500ea01548ae51c980b603328e3c0d1006601928e2c0cb098d470e2a8817aa3830e740db8176a37f0f748dec3df065a0eba3c5c77f0f16072a8ddc2e922c146e6077806ca36f16ec32251b58cd203328d9c7430f8546c602d9182a35f176c20e51ad828600b420d51ab839a021c8d4c7570f154676252919ca34f0dcc1b686c0a0af0bdc82b51a58b6a19128d1c5bb0c19468635084cca227444c0e6519f8942106a8cec72522d9466e05f81dca333119c0435197a19a46561a683d8a32704c48338736a31f1a848c75191892a131a8c7c0e7099946362b5859ca3171d2c88651898a1604da8b6c2f70d0945763b390d50f5645728b1c131226e05e28aec239051e0d3489d4049809201b28a3c2f70e360f728a2c72505ee0f7a8a1c02b020e0d1c118514190121aca89dc39907b144c60d6819102a600d48985115a1b6019287fc1b90ebd43f617b871b07bd43be41285a0a1d7035401e82b920c9433e07a84c686ff052c0ee437786ee1ae41bf506580e243f280fc07122b921ee02a90ce90ef0154877487580be4192439c1af21d514ce2998534851701d4145486b80ee4502431c2df228d218602b911490bf122487f485d835e45b242cc05f22c5215e0d79142909b06bc89d484b80e24512146c2d905190196028806482ef01cc0bb423980aa08e2044c0710111022e038808a82f301cc0bc417b80e605ea042c071010910f603b843c8827015c209423f80aa08fa11ec055047904de02981368263014c098413380a604ca09ac053026904be029812e887701dc21d443f80ee10fa043c071010d212625a8468851f01d4147444180ee1102422d01f14052106435885c906f21ac41b480790d6201a416c86b10591fbe43b87ee8e6b218c39a479590c61e523b7c8630edd1d7e439875e8e6321cc398482790e621123f0c8730fc1209641388249027209c4094809904e2022401c82710051fd641387f48fbf209c3ef483b90ae210241cc85710711fce42b87f28fbb215c3ee482f90ae20ba3dbc87b0f6d20ce43d883a903721ec41947cf8f9e213240cc7cf10351fe63e787f88647206419148179032212a39ec8490e791f1642488168f1f21243c7473390ea1cca3c9c8750f251ace43086b28f87217c35947b790b21aca1dfc7c3077d1cf63e283be86471edc19140138e7a004a39cc73900251cde39b80128e6b1cd400947338e66004a398c731002544c606c80512261461e1ce81b705b60f22866c055219945fe0d6917ea2af12548ab508580fa421283fc07d20fd420603e9080a073017c81c503d81e240f28c2c0f5208d115603f8454814b01e405240a380f2028a22bc07f08ad116e03f845a849f017412742a980fa0aa2150c07d05410a8e03e82a2854b01f4152503580fa40d2153c07d054d107602f841c8283016c0a0414780b6051a0a4c05b0291028603c80a0813f01e404f414580b605120a1c05b0285409603d9024830f01ec0c3418580f606120c5c07b0315107e02f841e8843017c210441b80be106a82ec3eb20b9406e02e901aa3070bdc88e518180b6056c0a05131a26201928bfc07301fe06440bb517d8b8200c2886c0db2219)) (q (ReplayFast.packedGroup 6 0x43ce02e80591a16013c6bc889b05c24ca2443c04f06aa0b7c44390f2a77f0d548764931817a052c0ee8930a77b03249dbc72b0b352236878888d0a7e22129d9d3ad1a614b3647f84b9122d225e96686fd112e4ecc05e814b03ba4edc9da93b9029a4eee02c8cb8a773016c02c8cc8a76f017c02d84291d16054477653b580b233aa9d9c89727524b3406487290e5a166c2a088aea76316a42e44caf80be32bc214842b1c6d32be02f805919621094657493180b6016449853ad885210ac7bf53a980be01647fe939d885235ea966c897275247a602f80591aea10a47fb48af914e12e44574f3da27a1d2c11b875e9d231b7c1c3939c9137017c02c8d790bc2357a44bc8971d22226c3948f398192017c02d859b23d2166277ac05f00b6137429b4e9181921b7479e48979136017479c805b1d224ebc9d680c7017a4ec40ee8ef502a20e2c44b8355259a3f429d8c39527594ebe02c8d74a75b226c7d293a98192017c02d87290b36166436e91e989ca14da79ec6d90b3524c64968931195a016c02c8935829a32fa498c05b125a016466e492d925a05440a98df2925b380c0a78e50921b08fc3bb813691b733140a68cb291af02f406491a09137226c380814b019202f439681dd099a235a46acd391cea053c717489b8dfa226c1ca85410a861ca49d48931121a235446d490d8e5224c406485410b364eb448686d5082224b2498c0c9018e017c02e86db0c1a183c39691e8925b03242cd805d126a24b449885a1103a40a438585e11e794eb602f8f92a7571c3c877d0ef11054ea6063805d00b60ddc36f837d274f0cb41ee53a5830206926fec15102a637f29d1c15102a637da9d0c05d00b60f4c1968380a73f017c02d80591cde34c40a88ecea4eb49d41a2539d80ba016c192837c91af016c02c8e711a6a054476848d591b2235c9cb88d4a7374d6c92453998da64504859539789a642cc2d0880510394cde06480bd266d4e5608f9292a72718ec31e8606a3f306c48fc539185a621ea9c7c32d07554e36292815f02854e2e0f0938985c208ea9c3d05f08394e16251841c8c8f16ec32353838ce216ec3035381818202fc3928686a6ff0b5c06a8762a6fb10f432f88170fd14dee2ab817a879f06fc17183cea6f306d40808136a6ef039c0d0809ea6eb139c9b9c3f30d814dc616c823ea6df06ec09b536d888a47c28b1c1b5020206440a69162851b178403b862b03ca21ec11d828d0f460bf43e7865e941b127c31b83f308ad267e41d881092df25bc4cf8957023e28324cfc1170242267a4b7c96f13ba046456f536b80b6050c01280cca6d3219c41585c8a6cf1bac360536588024d8e2d585c8870b0e14858536189ca159493e853aa6bf0ff42e4535d8aea4d7435786ab0c5a4344385535d8aea2acc9a8535b880249b29acc6af09e617329abc7f510614d562238476a6a70cac1a453518aea156a9a7c64b0b5e18b29a6c09d059146de03f807d236d4d2e17d868ea6933e2c69e84271f2d4d1e67f8f1b084e3c729a2cf151e3e18ac7945343905a214a9a0c07900fa08ac165533f843a0d2a99ec2b91b814cee259868ca67301fc03d8568a66f1a5c2665335a0521c32999c07f00f211e2998c6b3265f200c27a532d8dc616526ffce031bfe064c6c6532b80f201f416453298cc2205c3b35327878640aa992c5ab0b954c8e21a862c9df3396c1aa8ef8a64310d42ad531f89aa13da98ec07f00f64c62849c6d721254c6e21a8632a633137c2b5531780f201f416553158bd21b02989c21d05951d1e36593128e831d0443f435b8e8e0d6a989c35b10e31bcc3a3c74710e14c46437902291c3133423b48b9a61623841db88b8a61f15d42ae517180fe01ec8b8530d80f201ec0d3530b80f201ec0d45309908221fa983d0db025d07e60fc81fb0d814c1619993038d8207ec1d75301901a207c2d152ff894a1c943425151890e0fa4209915108811cc602a81e10e614bf608090f0a5f74a1422e52f980ee12243af52f785be06fc3b1420b83c2082a97ac0e9057e028a979c3a503094bc631382a2a5df1b3438652ed81e60332975cf8508563e7a974c4a308414b9e0f682a0a5cb376c01d8e3090f321e443252e389aa1572970c5cf25bf40c437852dd89ca491a96dc5ab0b994b6695e80cd00f60eba96bc26d06914b5634792d38e8621b2968c7ff107d1ab6891855c86bf03d40738d9686af0d5c356835e9c370b4c16b8e1aa59f155c21d52cd8e520f7a963c603049d4ae61a692b903ba02fc1ec8327258d4b2e3c1875b010d4b260da810102ed4b1e1a680bf07be4b163948396a58344bc04252bd80fa0bbc06652bb81b6019295cc6bf02ce1ae40ad8535257214dc960834d258a4aec199833507424b148a2805f09421af403c920307aa190495e52c1869a4b02962c10b074643142c783daa58703f40808d80a5831c741ed52bf8216431295ed17300be12841f58457006202640ed52bb8352076a95cc6bf02ce1ae40ad8535069a02fc38e83dea1e3014c87852b7836a05dc89b81308f531ea489452b585624ace0f29128a56316f4957c6e90d814ab606080bf0e4a1a0a955c09505911e9e16882ff0f4e44a2954d0fb06054a9e3458306a54b1494951c10502914a8628e929f8942108293ec49b24f937ee6fc8dfb0a3a37d2879c1af21e604d294ec3a505de) (q (ReplayFast.packedGroup 6 0x27a679c45f0eda1d5c02c805f00b6330c671814d01fa017468280c7009e0054010818f0df2385c64b84711a9a356c02183e7024a38dc03b87370672345c0f082a319e608c435091ca9c6f01d40f287329c2f00ec709c0d3010d32be02f80591aaa357a4a3c03b032e049a49fc76f0f0122960cd91aa8027032405e8013099a1a8402c805f1ac514362e885098d76140a217c5030d761a842e8401380b2017c0078d31114a0e5402c805f1aba003c69888a500b6330c6af816719c632bc2cf888f0906142428680e1035e141c07e805d1a0a15144a3842f0086349c377886503ce004c28186bb278618942ed82732722348a009c88f009e1a24009861f127d004e1fe83f9097e1fe40094caf80be01646af85070192358444b88ae885f1bbc77a842e914b141c02f80591abe153444b854700b6330c6aa8ce3029a229c2b8926b1149003e0078caf11ae4eea657c00f195d37d602f805919c2339c2128ce29a4f017c02c8d631aae10946b84d09884a342264dcc9b084a3252660cd21084a349a659c05b00b233042128cc4995f01646578cb2994b4b4c346400f9c7e38e4720805f001e37d446b8ca49beb017c88a400f819238fc05e84cd0d1238dc01c8e39001e017c0e08df51e724e7c99b86a31d323e5a6fac1b301b2032405e84c700be016c0278df51c86054470b93371c8a1244032874b25f21d7c71e80711c2538fe71b842b1c72017c71f53cb86aa21329e4c1512227444c03240898572022271bce3900be38da9e3c5b30ba13dae43686f49c73109c2148e389c7709cc7b54e399c72235c71d53c5869a21da9e1c26d0bad1cfe39f84be9c43078411c4e1780ba017c70b82d304e638829dec6530bc51d163a286f4a773017c02d86bb0d6a14ea9daccad1c5210a47154e41a76a3902478c50b11e14ed646b8e4c9c83017c9da8e410852391a9dac05919693dc62148f9e9dc73b8c7b84cb785f609cc7b88ee3196d3dc602c8d769dc710a48054e1b83ca21ea65dc2d9221132de02f8ff904e63dc243cc879215532c618187af8f261eba655c181271d32a676884291d9d329e77084291dc532966aa8eec83d3436c42b400f801e23fa0f3c1e903ce1eda307c6ef0f6e2192007c0c900b2147c3078897195a32dc65a93a902ce329c457814b00b232cc2838cb900b6016465281af019202f4266805d1952017c658804f0d464cdc6558cbb1c36037c24785e1276a104c005800f21e14ed63ea87d320ce1d8c0038130a753153c97ec9170a994b362d985d2a2c71aec35a85369deb1f7c4374e4b8fc61e6a711c2df229138663738ef49bef109c7f4460f9bee183c2138e3a8c1f37dc02f8e428c17183c35a860a9bef147c06480bd00be37dc71f84cd00be1a8471f4e1388e2364a6fbd1630a3e235c6fb826d1c2537de7118e471c92017470c82d301b6078402d8df71aaa381c9d181af109a44f48a4834d0e9638d43cc9145047617847254d55817a3552711c2731c45458e28f80c9017a38ac26686a11c61445646b8f399f12109c7ca4e9980be017421380391e3a3b3c7ad82e101b201943a9873b060d39f67c78d59884e3e0a28fcd5900be147c02c93b29ab3147c34c842b00be3f746ac80c90b361cac9664daf9b5e3a640cb8db49b5f066c0c88dae9bf71bd43a290749ab335640a586990a3e02f402d8dfb03ba35926fdc15302a237ea6b2c05f00b6394c0a78e049ab3141c34c842b0a3e12ec02f805b1ab23f6c6578e7d02ce00d407e8ee1222a215a6acc42b0a3e225c02f89170a9e3f6a48bc4dd0a05224e362870a911b113431f46998972147c02c805f1ac2223425584bb112e03246af86990296059c6588ce31126141c457c54524d61652449c05900be016c66181af01fa017468280c9018e43c417082d905be359468b8d410e4a16641ee8551074a458c667488d80b2017c064807700e6224c6ad8ccf0ac6356234cc05f0a3e016405e869903ba338a34cc05f0a3e01646b180590a3e017c02d8cc3035e225c6af854d0a0e153c02e8d05095612ec4578cb101fa053444682e105a6359434c8d22915f017c28f805900b6330c457814d1961239604e847a8a3f12e428f8916910f07849c8451f885212ac25888970192016428f93a91a7635dc9de850711ca153c0a588871ab31cac2cc48e5885201646bb8cb927524ef428393b9019202f429f872b03ba16649da814d110f10a402c8d7719724ee49d480bd110e35549da4887835e154407e91630262335c3b985630fc64e846b4451f88521094395888711ca147a6aac16703b923962128429096212a402c8d550ac611cc472451f897212ec2558429084a1cac34a88870aa212c444b80c9017a017402d80591aaa166c2838f391a5e340c6608d59199a147c170853f03ba4bf279cc0c90b36141c063805d00b601646638d0b1e723354375886307be351a97ec0c700b2013c0398101036a218c97e876122221dfc1a6817907be071466f53c180e606d416b92fc910f032402c85991aa9147e02c842500b610a46608d530a9e151482c814b0a0e147c6708caf035e03f409887730ef21f8c40b88870aa2458c66685631a9e4e861f4843a910f016402d8cc1035e017468180c9003e166438393c1199a43149d088871a7e45146ac82e10bc219829e0c07310c64bf469f82e10e4a3562994c1b525f9) (ReplayFast.packedGroup 6 0x36407e910d05a61d2c3a787710f32215c208840d240d222e27885448d33109c02f8ca6881f032405e8699099a1a840098df7081d1a6620780130852109c7f2440f801e03f4009805b00b2222c34c8ce902d606bc44d8481081e10342438d6d115a228c0988d671c321dcc45087571aa60fec021889f1c2611c464e489b91160164007805b0d3205ac4428ce9002a004c453889b1aed229e02c805b02d633a46b6851f114d226e0d7805d00b2342c07e80c9017a09cc69482d301be43c4283850b275e133499b859b0d121c1c8794699802a004c44d8ee31262003c07e888b00b235b424080c9018e02f402781db031e23c465b8d47195e1a641a683d9073223643b290f10f06141c28593af259216540c08cd491b30164007801501fa222c009889b1dc635b42408cb71a8e031c34c834d07be06f438e91e88d330054009889b1dc601646b6800f01fa222c2408caf017a076c47881dd1262013c87681bd0d320e2446c493180ba016468582d3126132be02c8cae996f016405e81db11e20174685804f05be0d540dd90ed195f038c498c2731a5123c60388073193a068466a489b819202f4007888b098e117c266805d00b2342c07e801503b6063c4988c9d007623c42838caf0ee61de43ab90d5010e0354694869f1af2226c132938b19f132be02c805d1a16031c8f381331a8e0d3439583de91e3016405e80c9099a23c49db8d7491e323c4009493180b203248c78d7691170164007814d19d2052c05e81dc802b24c40098059002a222c69a8c97884a34ba445c059002a235c69d4235807601c407e81af1c26034c3ac87550eea1cd43af8235025d005602f8f39002a036406d80d1002610a464b8f5d1b9a222c7614c97819202f464b86a30999325e02f8013085239f200ac00f006a019402f80151e71209e28588a2860706f42858130802b004c213805d1e3610a47c187530e761d2c41387990192031c05e805f00b2008426693370d121a8c9a48f59091e178416b83032212197c15592f11e89004e06480bd00be004c00a93ad1e7246847c749a38e9a0192447c6a12309222e064918e83a306f40974015802a017c0e88d551ff1074600a801300be235c0e8870302ce4bf482c47a9a5ae0e5a398cfdf08563fd20e8cfdb08563fca00ac05f03a23b3c00a8ec704e63bb200ac00f00be016c0e88e5301fa017475e8ecf0026359400f910d05a61d2c3d2877123ce3b6c398818f002a36d46d792f3030a3b041cc92b4802b003c00981d100be3b3c398818f1aca017475e910d0ea61cec16980db017a00548aa809e8e63017c02d8e5301fa359402e8ebd221a1d2c3a6876d0eae036c01a81270f523ba477083fb07ee3bb40438db504da3adc3988077111611c477347a980be12a42158ca683a3003c009805f00ba016c06c8153195e1ea444789a3035e398c7428e690a3e44343a8878f03a1268e009800f02a600d402f805d00b6268c7c78f331d0a3dbc07e910d0e961d343b8876d10ae049c28384f1192e3fca4d1c013001e054c06c80350a3e444a447c7a900260364007803500be016c447851f1346333c73749a3911e147c00987a9001e036401a8ccf00be016c1398e8a911f1ea46578013001e017c7c7805b00be3a1407e815301b200d465b80650e961d343b8876d10ae049c28384f1192d1ea66578013001e054c06c80bd00be017402d801f002a063c0cd8191111e3ccc7428de31d5e06bc04f818505560e6467189a3057e3c447ab913d03c20b643d44ce3803e06141cc805b00be3a1402e8f331ede341488691490e963efc3d292f325663d5a447c00f0336063c009815301b2017c05e805d00b600542158ce3111e39bc7318da91d16027c15582731cd2341488689438ea61cec17f488f802610ac02f805d1e5a003c0c780130856338c009805f001e223c9d6842b00be09cc7ef488f835e007c0c2815301b2017c682888f1a2e250c679847f1fdd223e682801f030e10ac02f85631fba167c241888f19e5250e682801f035e06140a980d900be345c67984ab090a11fc2568ff10d2a250a68bc07500ee3d541d291491f79341602f801f05a60b7c16c8f6725e63d02679c1af02a6036401a804f10a9338e0c8805f1d55333e0d793c89987143c4049242995f32bc0d7805b00be032405e84cd0d423a2a657c013001e032405e84c7099a32bc661845f00be1a843528153006a379c7b98e13225e4432661c0c9017a1334263847100be1a84352869b20020b840a980d900be013c7f78f73240a462a657c0c9017a133402f805d0d423cda64bc7010a89004e02c805f00b6330c0078d31002632bc67181af01fa053409887750f1a1de439d90670ee633cc6ae80e10a3e07340c7819b199e325a28fc59f0a3d333e070805900be016c66181af01fa053409887790e76419c02e8d05017a013c00a809f0556333c68b8e3d057e12e42568d23111e0b4c3b24ccf81c2016402f805b198606bc07e814d02621dd43c6877322160174682801f00ea0b640f290f1225212ac1cc81cd030a06446674cf380b2017c67180c9017a131c266868919e6356c0218d4c9ab7117c3ab805900be016c66180fd00ba34140278e13192e35342388e3d1ab6345c1f38e369c7b02f400a809f0556017402f80591a0a0afc69182d301be0c0a709c19b1c2538e605e80150582)))) (q (q (ReplayFast.packedGroup 6 0x6044574cd1865a0de2667c82d0b9533369099018998b1af43064cc18d264b4c37a4cbd8d7e0df265bc327075532ce15690f8995f127c178863b0d01329e25287250b31328e0f2937099431b8c272858f0a61327e2c79284993b0ecc4b54c9b96ae0edc4fa4c999f3a3ebc3158f48992b101496d4c9189a6144a647c3bb077a28ea161c0e905860c52398c4290e6124c61d782bd20e5222e019888a91ff1ddc09a48f182be432246bc0e523e522be26f8566915316fc018478d8d8a1e32452c3e708c210ea451c3af07c1226e2f89384912307cc83f488b81a24b040324885893a158c2cc48278b82112c31f4791806a4aea33fc1eb049d19f633e80cb0cfd1a7e14c82c68a3f44dc0bd41cb8f261e6a027c073020206d487140158d8e16a49b486f0802717849c4400f80b6004c0078015009e109c740404f80b60164663401580b6016400780150026013c0e58d551979072e02d80c9017a072c214805b1aaa39520e5c4cd1aaa1a8472c404f801e004c0e5842700b6032405e804f099a1a8474141cb80b2003c02d81cb198a147c47f440f836221e20e5c05900b6032405e84cd0d423322027c05b1966109c2148e7e801f103c00a8013104e109c214804f1fce1c0c007814f039622443c8404f881e00546aa81cb001e209c0a788850026109c20780fd002a032405e805d009e1e442668507122e153c38188971dca3cc40de848d01b2226c8788f6d05c21a7c7f64827801e005420781cb1116053441348a183420282413c82711421532413c703104d22863808891922e153a445c1cb081e00540098791122e153c44b888b0ade4ee2445c0590e0614f445085d1115210046ab47918f221532444c4d509e9209e02c8d5519d51e4641388968f1b1d243854699833a073228bc03b114910363cd823886c31c942cd4305a5aa1bba11ad0d50475073e2a8859483971a64207801502ce052c00780fd0026032405e805d00b2013c44881cb039e0d843c681af098e117c23882351a06348464a82d301be066c70b8757060908d606480bd098e11c422f81af01fa016402783e5008610342b78897046a02dc055848f060a1d5c7098ca1266e328a11ac0c9017a131c2388059046a235c6504235819202f4263845f035e017402c804f0336034c11a85171a1e33f416b93371a21103602183e500ba016402787910a16103464f82351a191e460d780fd00ba016409887730eae384c6478c91193e0b4c24685e88f1b016446b8cea86c3004c20786990396073c448801502ce052c00780fd00ba016402783610f1a121c1f487911a0633846908d3f05a606bc06f93be8f2303f402e8059009e010c3c88cdb19d6337c8f387730e6607841368cd88f23010c07e805d00b2013c3c88d1f19fa34ac8f387730e6607841368cec8f23010c07e80c900ba01643c88d0f1a021c0c16a85e90a0e142c4578d0c8f23037c0d780fd00b2013c169876321da1cd41aa81e11a9209b4678478d80ba01640278ce51a0e34946a181af01be0b4c1aa8d6921da123c99b8d6a86c3004c20786990396073c448801502ce052c00780fd018e017402c804f00420d846728d071a9e34940d783e50086037c16983050efe1d5c3998e3703c2346467a878d25360a84668839903224b223c6c2ab058247ec64c45e9835e037c87843618026005420786990396073c44881670296003c07e80c9017a016426685e9035e1e341b080df0d4234aa3c6c6a100ba016469582d31a1d17a602c86a119d50d8606480bd098e117c26683e9090e016402790f1060a141c28587e3087615442ca86a11af5073e0e78077019202f402c836108e213343508d6886c3032405e84c6839f01c406480bd00b2468465041cb80261a64451805911223304169840f002a059c6fa80df035e052c00780fd009e0d8434481cf1aa20f94021888912620c140e58e370e66063c0cd8d1b03c2326c71c8cf6860b1dcc4788760839f004c34c88a300b22244660840f002a059c6fa814b001e03f4212851f05a6037c0d78059009e00840e7878d0f2224c43ba873b00ea01cc8f383051a2a333469f82ab25350d860098699114601644488cc105a6103c00a81671bea037c0d7814b001e03f402783610a3e073c444893086c3228c16981671bea037c0d7814b01fa016400f836123ce0d543bc87750f9a1e348fc81cb0732063c0c8818519a50d8602c8d5100860f9469381671bea228c0a58d45035e03f402c804f111224c40e585e906c2346c71b87608ed70d3494e45e980b2007c0c7819125e6334a28bc0fd21e21d7c283876b11150d8602c80c9018e123c2468d731ade4bfc8a287250bde17a41b0859b0a2e1b02498c78d0f121dd43af88f1881a04c2448c699002a004c007889104e6349a46cc0d32351228e02e80591a12340a448c05904e6228c34f8d7d00ba017c305805901fa017402782651a1e355c67d85e107ca010c0f088910f424e2a451c0c9017a133234cc40f002a059c00984270d32228c46b8ee491471a640098427001e052c06480bd009e228c44d84cd0d4a032405e84cd0d423db2451c6990026109c45148ad80e201dc6de48a785ae1d7a451c0c9017a133402e86a11e61222e44581268d33004c007840f002a059c0a58699114610a4213805d1e5d228e2138429009e226c71d8429113f109c7f3489b835e) (q (ReplayFast.packedGroup 6 0x40648004631850a10cc32489dd0c611ac635884f683333dcc56388c920e20a142198ac5033227644ed90350dc61b944eb89d320321ef48115035a0e20a1421990590e4e0f4c4e9902310ce20f49a78633206a277a82cc2850866192424f8caf0c6211742d9883f07e221a43609023065a274a0cccabb03324d3c31886331582192481ac5a72069066626a883f10861ffc4098198a06b1b84816c6170c0d400608f8d0c9d57185c2e847139eda359c6a4828508661c4c7b98f671d563f9c7ffceb71e913f9e1dd8a049d57232456492530c9a20fc41d8881158e1b1438683c1157e2aec75585ab09aa05cc7f34f679ece2b12613cc2715d13ade92986c524390666906819909ed1c4e14284330e26356c1dd8a0513fa16ac31989dd907e21a437a47c390ce1bd2389c43311922b0c38987c313ca27742d58633107e21a437790230d86274c1e987268f872afc55d8eb70b5613540cc863325a213da389c4330c92127c389863108ba20ec1f883f30d820c5c1968ac7157e2aec54f85ab09aa1b2c3e14ff19e922b227f7c3c102e60eaa30ac6150b663dba7f6c615278d3f9e420831707553f7e41e8fdd90a21a327dec4b90d193d5e2c18f569f3b1b34329870a984f2b9468b8adc983f307c6134f6d9a921ca46b384331eda3dce6ad8ac29edb3db455e8ac9158a345c55d4f6f8db6181a7b6cd731e920eec4fc8d1714053d9e1dd8a029eaf10447ff4f559c661a2c7154c1f8ca6307a7a4c3bb140d3d16326865518c130863268655184130162ba857b18092586090811f12c139fe1f8802d0dba14ec9ba832d02812c3632686551619359e6a48e7f1acd3d065dd8bd717222f647988bae9e6f13549a84f3395762adc55e8ac715923cc626a93510d8a484a797c4f50a1e10942d04f2d80620cd4788c4e90d8139fe24f8443098203241888e7e9deb14ec298813b0a9d3ba626a8ee924193bb626a93511dd3423c27a4e7f8e5a0a5403f84330d4e1cac23d809b0062187c19a82850c3639fc1d583c11a9e356c1dd8a05140e27fc32a902a9cff0a140b98e7f1a9d3b9e85b8ee588023b8e93688669db7048408f89529acf0c446b34ec38d4211ea6b3cd4908ba008c03f8ec305823b6c6b34ee18aea21e276dc4c308f53b0e6a4845d00460a4403f82cd012a0332760c3bb13d13af69758d36903b202c40e4eb79d562ada73fcd5b077635cc4fc8a0713fa39fc9224eaf90164832755cabb157e483473fc5ab24b620426a4ce7f1a913a6685f84fc9cff02740d49263088a11240bf809d1cfe3a641664e7f80fe39fa74cce99061e453a74cc021018e0aa273fc1ed043e39fa745c09d0351133e26786f4984b192c6124d518822178a6a4cd511a9118d62d786550c693a16326878c9d0715ec2d14e3f83da175a6b2d0ab0dde1b245794d499c7e359471f8d489d03100483a4e7f855239f606380309cd340a46da4e538c2e174a71fc56709da1afc35d84d1250a0eac7298e3e9cc719348154e53852a0a147298e630776280421989fb0782281c50189f7223e43449294e63889201fc39483d3077622d45028a0113ee27a401886c9063238f4379902d13f9394e1e0872b0e5a0eec50289fb140e27dc722c6c51c831d2488f4e3f8ace1afc1d5829509da1aec9428285089239041e08e3e9c8720ec440870c9c8301fc2198729158622d40188e3d1c8135362d58d4d2045390655f8ac7157216ac364921e9c7f23245648abd13aa2ae4946819d252138f611685d69c77389471987091c5d386643490aa9b6b194c9774d75957a35ce1dd89fa92ab047c09089549aa3354470c8d73088a35d46da847a9c7308842eb4e378d8a19542d7921d0c6938666b984451aea11ec14284cd0e561cb42198d651a9d385e43390aa9b6b13343528db49c27486c85b4df7844217626fad27b0b9535ce14a818308f61114224807f1bea133405e8d729beb111403f84c3116a359a6b9cd730061379e36290329bc7100496d4dbd8442174a6dac221059936a66b28d489afb07144c548c9956e0eec4fa48b5916a23226bcc1f305da0aa26bac0bf055200ac0c24d7381ee087c1664d6b861e0b326a8c4450892026c04a8d509acf0a4406649ef87660eec4f74d519aa201fc6b28291019a22d61dd88b49acb0eec6aec3b313d9356e1dd8a009aab0bc43414d519aa2060c6a44aab8d8a1b2c5554d5180fe232401882951a91353e5638ac3157e2b2485585ab1a9b486c3194d4993aa0edc5564d4389164df2146c2d1051934ae0db90e49a5306dc88b4d2781aa419228bc0d30a2d349636693bc9a4701c49bf4d2181c64a9a68dc05525ed32460de9068928f1b24648473189521cc2044c0ff128d00f601e80889a3337dc7fc4d178c9a4d7268ac1b926f5082e01b820a9a23035c8cc4d0f85d24bb2686c101256d342e01d91fa85170b6c145486b890e21aa430c2dd10c1217e02b885e914b11fc4524d098076384a683c1052719341617a92c690bb014c42e484b81a2212a681c639210933ce176903499c7338c67980a29a03012c1184cfd8c36107267dd26b08b133de13882770d4d33d60ae906c99e7006c00e82a30196115a678c1810ad133b60c08ce58ace1afc1d74ce3817e0304151802f08ad33862528cdf85e2033266dc4b50b4133661d988de99ab0ee445e493380ee24cc80c893a99a7) (ReplayFast.packedGroup 6 0x4bde56492d7877229b2816c19f27b20664219902d177e2f245d98f37101e2044416883b241e0a1496b8b82a05b40b45d484d5176e4f545bc502d8d8a40b45d585ab16ee101497b53d9833e4f640ccc8b503324f5a9ecc43317962ed45c284d527a94f5e188934ca7ab101427a8801105e1fcc41d8c9508da483c0ff8081050a0b2a9e8c28527a14f4e15183a892f304644bc53d182e64f3e18b83aea37b061c8de83aca5e74bcc41853cd8af61c2a9e3c411278e1bca9e4c81b10c94f1e43688390bc5067e395819ea5fb16a436390329e5f0c6436a87b699c720f49b4419fa78e067c67193c325fa4dd2404c8251012200c36784d30af63cba9e3c19f19c64f0c97e89d4a78706042b386bb0d7e41cc2eb53bf8d7a41ca9dec32d27771ba41be53afa4fa14c2671cce3033e4e7e3968d4f94d60ee45634ce39a9e4bf46718445033e4dd40c08ced0ace1afc1d582ef054600849bf92bca7230ee45314d4fa5fa10cc37689d519da0a146a75389a5b24dfe04981a8a6fb2c5c32a8b0ea5a34b44564537b849645629bac3b913894d5e23693570b99029602580a4939f0ee44e74ce3833e338c67692fd13aa0ee467689c4a6e70fc49b953718c264aec30582510d4d4da62d786550c594d761dc8a5aa66f1ba466852ff877a28da671d2fd033e338c99b92fea6930ee45335337877249844e252ffa4c2275297ec19f0776490e1de8a2a9c6f012c050419f8e5a067c9218e3699cb0c44163419f8e56067c67292eb862248da968c655158133969218ce51ee6490c6728e19033e490c672843325a20eec4fe89f3080a4baa97bc5c9206242aa979c80309f94bc63648ba6a5d70c4416382c903fe020464a935708d94b5e64a831103fe0b1a968cac9157e2ad490fc40524da385a0cfc72b0e5a067a71bcce51191067e921819f19ca3dca46bc8d70599067e0cf9243243e38da963c3f32583187c2e8521f850a339421992b7077628144ff85af0d8e487a95dc5b30c26174a71bc19f050a2b245638e37256e2b0271bc4331c6d4ade2d986130ba14ad627681830acd4ace04082cc833f490c67288c9033e0a149218ce508663dcc1dd89fd13e6483c202883f108620b43fa8c9508da07fc0409116833f10cc9218ce5050a232455a8abf13aa2b0c202920f107e210c3ff87f509fa067c23652a78dce181a946c32d256149961f5849b08ad33960c0856719ca13b41f8829508ae417c92dc0970351490e0cc8ced116948de11082c6a37b061c8de521d89aa134c6194f4989aa2eaa799c4d51ed922d639688b50e5623242198f331ae610cc79983bb1e92281479889f8a40f11c435282c8916b01fc0cc8449088a33940c188b5240d484e04d82c8a40f453416382c90136084401851f987e2043482f845ca21b066493591ab221a431474591f8a40b1b8c36051f9a3f206628fdc493099947e68d58da8a3e7160c2ad51e9a03a14028d5c29500fe49ac011918f003a026c8d4c45d092611ea8d0c3110d4d35f66be89fca333007404d845d098211ea8c7d01d0a05462e2bd8c329a9320fc416936293bb133447241999a92066404e89dd221a453e86281a8a22b1bb4397510d805600b415480cb08b943ce4069248a1cb02748aa508f956e3ffe1d98b569d6f0ecc5ae4d4d87662d9a657c3b316b531a685b8b1093bb06646a48285086631a47ff908f13ba32bc5c98eb7172d32be4ee908f1ffe0a142198caf1ace44545c68d4d163d27768478fff013a0a14219911513ba439431986a921e527764ee920f1755423e7ff8433211e44345c98b89172e345c5c5510da11e44263948b94a11f44547ff82850866423c88490e52316494c9078bc6a2132ec48868bb4a11f0a1421987291766439431985ab179141fe18c83409fff3ffc04e91551775008e011907e9fff423c5d78b9108662eec7ff8bd8a11f1ca45eb4c699a920664142843320da1cac6349109229e463c8cc8b8d013a0a142d586331086204c5c5908f24894666362809d086643ca860c11f2181463e5cb843321ca462e31985ab1795453e3968bdf172a10cc872920f0e5a10cc7ff8c5ca21341b48848bb50d8a0a142198bab0b56487a884c72d176531a66a481990e562ebc5c8809d0866453c884809d18d2455683286f4a29f1354396843318ce32242ba9351101a452640f91378b46070437c511786220b3288ac8e50926444e22e83f31c71439604e843321c94436929883d10a2193434684a911c932be04e849f195e117437083f107e606a41d386c0a1cb210c40990e4a2131b14879c6f310ce2034872d20d211f05cc0d450858d521bba83fc0c908b941b604e88e51d86124c2e883f308b9359e1e98d66a0d305f40d4506590de209491b505981ea069a800c81311061c2a7ffcf37101a207c9324199833236a27b6c5af0d8e183a6b3c6e50e4d356e40188308e271b8430841999a920a142198d671eda1c4c0cc8d5a984f2b6c6138ae29ab73d9c70c90011ffe356a81ac6c7243a4d3a816d2131e6d400670c8ac31d6e2b2270ccfe7158d276e7ce8e1910fd276635d86b50a61274e2d9902c8f7b194c8154631820a061a0ccc4331ee606641dd8d73119228144fc84d50c621ef4393920b0d861b9437089f713d227fc80c83190b5e42323dec4d507320f041e989e906321b2c3a386f310ce1ff440684f7241a))) (q (ReplayFast.packedGroup 6 0x2648ac4e3f865a0f4c37283a91cfa0a8c71f81f89cfb0f4c19683a92862032c1788d671cfa165429084fea60b0b941514e7d89ba50ba38ac18108921c5438e93051cfa4222a18c32d07a61b949218380a85f1afc1d4859501963d02681c32d1ace0f4c37283a91a061b0271fc6bf0d760f4c71f83a8a4af01ec28186bb0bae138c270845d09264da492b4823a4d6208aa16c64d1125508e19985b90d81208e41189170b2d504e21a8d169047208c96b50ef8ae243cc80c50058d9e43bc3854a958b5e195494c92ee9047208c9ea4a8784d2175a411ca8727ba504c2ba8a9507724d2441190051a2e505621a8a58904711cc8d584a910461d0c53492398c9a1a328d5d23908e52a5639693de950f504c9ee94230d8a46ac54a83b9150a2a1c537864d096a5052a14c57b21de224a54ac6c50aea2a543df83b9200b29cc21a8a730aea13142589004a357504c9ee942308e612a4a1391ab285250ae1dc8a86a8531b143269414a84f1b142ba9078a84710bc95b934928464f52a12c57b1731508e2ba83b914b2299421a93ec885f10bc239537b8dd24dea9dfc5d1277e1762a10c4d109fd214e9088852a5ab4b54855541f87823f9a755c5b31d555076329868ca837183430494198946106aa09d413282f12742cc5413867250441dc8a6d07724f746699349049a504c5448fbd150d505665286f29f7b1934855886d0e863ef2a09c4331a2e29a2a08c5090ba21bf4282540f8af61e32a06c1730ac147ce26b91f29fcf1b7c19683a9075622440be8fe6a817150c28254018a82414630e9050a7ef05cc9f9c32d07a60eaa9f8c28527cb0cb41e983a8a7c7188438253d78af642f29cec4111a494bfe4078807210546ae1dc8a84a333143c54cc807101d2a561dc8a948ae707242b982d721952a5654a8a111531456610a901c9c2722448ac424d849a4fdc70949e1828214ea126c205158646ac4f0819927ee093404e9199004601fc80e829504220b2a4f0c2052691272e4e592ff13c146ae7b982058e5a08128c5c57523153f9e1c08cd1071a050a102d3f71c260814563819927ee008c03f8fe7273a466412691ab20394e7610293de9fcf08147f353758b0615d461d5371877a279a7fec6e70a9908169fb82051c27116c1f8824d8a060662102c72b27ee3ff4015802f08ba032c102829527ae46f2102d3f71ffa06641028333159200bc22e849f019641c470985030d6e1aec1268ac0a48722441d4424d8c220934448819e9c2710cc709424d8d761adc1264ffd833201fc9fb80231ffa46648c74ffd83324fdc011807f1ffa490c8c79369813211ea975c3af07560bbc1515243892611748d0c3f10a053ff692182058e560812671c6f310ce0ee44068a6114be406452e4205a7ee081422d83f307e2116424f80cb20e210cc67185ab1ffa1b14709923f0b5620f4907828527ca20ac9af8b7c9ffb3ff436186cb0d820cb45984ffd8de6219c415940099c74fdc102845b08b2127c24990710866338c1f984331ffa1b14379886710de21a441e882526d20fcc21991a117562f0c9f18feea3434dc45be8bad0aea443625885a09ffb4b045e54ce397822edc9b88ce2840b1cac886819927ee0eec8d092eb26ea3ff410253758d8a4b5a7fec5ab20e210cc96b8e1327aa15d49f98649240e1bc4437861b104a182c7d58ffd0b42097c9ce5207877229928d5c29527ad08162d58bc114c21b141029032a34316ac0cc843326ea46ac90389fb140e27e4709857513fe4fcc324861b23414436395819907764fdc88692eb272210cc95b92d727aa4f742ba83b927da2992886d10d13f94bae8d593d6a21b4fc488692ea849b093430854098d7a0ea29f8d3f1258e11ec22e80cb01823d0404f80192379501e64789e4a80b16e410a85d2a8071b9c3605401a6be2e129ffc32d07a20ea29fec49f0d4d4fee06f8886a7f30eec4fe53f7a4d606627f7c575101e21fc92286359fde42d20ccc63503322e42868c65526d2434497741998e5a06629fac32d0dbe1b027a0cf4105454fbe56d8ae915ba4fbc57041998e5606629f8c493258e11729f7c57527d9067e1ef83a8833318d49f7819f03324fc283bd07721554fce31690d11125066631a83b90332296a1d8c32d07614b7e96f9362a7e341c4219845908b6127c1f98b89172e2e545c586c50aea4fb45c793d10dce33345c34e139c264da29f7c635156d4fb69b490d120d918d63958634a7d71004997d365265e20c29f4c4d3186d4f9e9ba92429cff0fc473f537587764dd2921d24313a9272e1dc83bb13954f9694683df07524f8e35c93d18c36181a31ac72d0c6939fe73f85410a6140b608f84f69e8316e471f4635833e18d42198f40916b100427a46358e5a067c81688b520e24b1c22e849f08b613049b892f7086618d45d993e3177d18d621993e527ce2ea41dc86c5151a385c2d784d5101a20f442d920d27a218d29f3cf3127a94f9655d8abd1e6e15d47988813161e220c83653e39e6e15d4409888317a241b632a86cd0e15338e855886719c62ee245ad02d033e22d4963845a916b22d40cf906ca7c30c6430753db880a49b299bc24b266d4f662d590ab10ce20ac41e85cb0566483a816d02d033e10cc97b93d927b54f7e1dc8a6aa7bb0ee453053db95762b1c7988abca7b34f541dc8a611e6229aa9eac3b914bd) (q (ReplayFast.packedGroup 6 0x4efa0f8c851109e20f4814870b0e221aa494c40bd95522b1c3098181017a07c45548ae315f6327c9f9937d278615bc5198ab495f7184c0f8872e95c72aa455e4add8c9a1b443854aa995524f7a56dc3df21112b5e24e84569553184c0c080bd1552327c39593dd077229645348a5d096a1b249088821213e1692568c3fb20e92aa630993c30ade4f740f892d70d8a0ee4552c7bf14d107c60c081f125812a5e2b792dc951f507496990b6951305cc84f4a49871242ea521c285279d184e05e8a43085e184c5448a4915ae2b9c57d8a6f1625292652180bd085e184c5448a8f15762ad426a83fb1492222421a880326222aa2411c4d507f612c45248889086a1ff44119248951f290c2178ab695132b445528b0315ba2b6c57a4a438c2602f40c7942f151e0ee45218a89152e29d4537c4d5160129261fd84b115c5290e1dc8a4914de290c36583fb09621bcc433886f0fde1ff4412846f09fa16842d2803b023e06cc46c4a498772296456d84d514922c061fd84b1086a2b8e27a84690fe62002547c3b9151e29c45228a8115b70fec36590bf11112b2e1fd88888c2702f49dc842f0c264fcc9f281730e563d042b78acb157a2aec26a91f9103e168425c8ac495972b2c56d8ae316022b72309d3b9065a02f43098abd1576309c4078ac915862ad421a8f36984f1ffc44483fb1569184e2178acb15d22b6c5718add086a15d42588c2727de184c40e53b9a7724f7a7a0cd6705e23d02a26c1a50352039c051461382e6184ca21544b89aa40baa24c4b524714ee605e93b927e605cca1783b92692296452f843507f63ba2a23c3fb16ed510e0f890730ba54abe2d992aea77302f4a1792d707724f749a48a5914be10d4798530f89aa4c3a8b7c61f044e1762799c5b90b6e50f20ccc58f25b902f68b78ac7033202f49dc8c9f03e210bc2eb94471e6641ca8b7d3df2886066405e93b922de511e30b93bea2df327c0f885d720e60c5c8b74f33862e3ccaa22c00f2869510e2178ab7285f10bc9ae53b983023b0c0cc872b11c202f4217802321e650f42db84e7240a0c5c2e886171a9e3cce7cd916f15862aec7998ac0a2df4d241dc8a5f1e6629927cdd35d156d3b0e00e8099235139f632a862e962315d483d471582fa060403d85b90b6e417c7ab943c833302f40cc872e83e31af42dc92ea833306649df8ec30d4201e404c8473258e39f41d786bd25810666217818103321664442849708e506660be807b033211e423980990d4217442ec86bb0d7a1ad49dc81f0817b02f40c093c316221c741d583ad0d7e0cd403e856b0e2a359604c81a8962302f49e181810b3611142b580c50d7e0ebc35b84a1094a1aec448861109a2032c84483c10ade3e6c5638d6510f221945888af3100a42ca7cdd3df10f24b5a71fc497088a11ca634c49d0b35238603c807f017603144704b4fa86a0ea214dc02103fa0a6c066428d98d250f20b7c07b004e4baa064c0f5217102f6064872b085e15140118b4f02de00b42db9439028a17442eb839704ae09a413780bd1ce63c8c69b8f5f1c5a3de416f8355029e036c8b740bda87200b40a285b7085e151439583d50e2e1c7438d8f4122f60e8c36091df07e211e42398093099a11f47d28fa91ce63e447918f5f1e8e3e6c0de828c804702f4011416f885e50bc5a7802d0b6e17442eb826d04de05240b74b4fa3522d3c03c80990d721c5c73e83a8969f46a471f80790132508ca1e4b158d8a1b2c3638b4e8193165c58a872e8047032401184cd08e543ce2dc82150bad39f67a080c7053650f271fc6bb0d7e13bc2eb817d20e52c56217819908f211cc03c80990d422bde2e885b90b6e003ca1e4823962a15d457b442f885e1ca44114cc1a25a15c48794b01886a12c440e482390462bfe19382250691208e935882294671bbc43788250b4212d45624823885e1cac4118e3f1cfa28cc5638ac5153e1b2c55d86ef10ce21b456187ef0e862ad425a84350d2611ac15d8a2a94672bd45688aff14662c0c5808aa5086a1b2c2598cc10ddd50462d7864b0c5d4df636586c9154520762d0881d0abd39f62818e7d085f49ac2174afd8c1a181c1248682885f50442174aeb95d62bf42b88af295d715ec2ba8aea9983219c3f78cc1057611aa652c4b3194910be48b842e9eaf16649dc4acd959e15c45664c69818e0a8a58bc17320e510be397842f0a9a13fc35d92c0885f165c21792b710461414281930b09a21aec35f84e109c617442eb9073083e1a540b98b17045e425c81b8167017a028c0d54b1798d22c4c57d8b1715e24df47ab8b0e98d331a48fc886698d342ac63451f9901a2b0c55a902f157510be2178509049a175c193821b045e41cc8fc8502a8830eac1d6807d286950fe03d807d07594c3605d81dd261950f6a1a8031287705f49755439a7e605f40a19430a86f03042ca4edf9dbe3f242cf8fd0a86b0ccc19a8030a867074c0d580e502d550be1968e1387a61b9470983a8904749ac41154158de6338e36586c91641208e28188230e524f7c4118e3f0e561374a178ce327b945ee0d2917b0351338ea1986cb07724d24671941514bd50ce5918b1d16422cb459584b9086a43baa17c8231cfb1afc35d85d71cfa41ca92bc54d0a0946a68d484789cfb13843958e7d08ba11cc23c915981d6133273ec07b0d76175c064925708f2) (ReplayFast.packedGroup 6 0xc9c943918b1dd207c4a1c917b02e60c9c54c8b2f16463a445904a9995321b2c90a86f310ce0d2441587fd03fe4d6445a4a999766264c5d2857109aa1b5c54c4aa995522eca90ac6f310ce1ff494984f709aa2e628c5c327250e50e4774917b02e648528bfc31501d203cc0d350c7a18e4b6a54cc12d15311ace36b83190d652a6654c855ca14b48ac234509f8dae3cda841d335109d1ab6196924319a112be36784d70b061ab438741f183e212bc6b24fe7805650ea5f3c58317cd3d1604c81aa9acb4f7455e4b17830211246b24ae39e8a2b8c636478ba2fe06b4070878a90630c6436b88408fbf1f7c4184af9a8562be251ad09f2521225e0ff834889df1cb45d841f1804607c425792c0850f4e4451a41f18e5a07c4850872d050e42a4394889703e22f745d8857517260c9c200839115522c5c1a241f189de008c14388971fce429484d9299278642948c585750c9a0ee46fa884f03e240a41968add153d3f9e2778287112e12bc7f3896514be28ac8548a5b023e4c7c3fd880b25153f9e257918b050e13bc2578fe721054a2e987817322f5462e1dc8ac2a10742a47cd4df58b561a3c15782b71bea510a7f3c64d277d1c461ca870489df1ca497b84af864e4a2a143c72d00460a1c5e382870046225c39484ef02e62f2c25790a52316298c8418baa895f2f2c8c58b9d095e2eaa143c4ef02e61cb444b8287214a1c447f390a1a79e2b127f3d4252142297452f8fe714cd4286a128c3521070ee455c8ac31fcf1b3c896864d200130d61dc8aba8e235154143c4ef02e61cb444b8711050e290c52e8a69095e297a143c71109de05cc44b828691ef15d42bd8c34850f1cb47f3942507720a1c47b84af15713f9ea128ba31762264426b912d101e204c40388832106447ca0f8b2c91ef0c9ca128287095e2e8447b8a79870e0d1a47bd42516422b7443e880d261e157490a88a589a2140a257c6cf09ae44b44078813100e220c88f870b078219347f38b2b2106263a143d42511ee2e645d7898711f21b3c2d5864d0e1621f4441882b107a2094a21862d0b46168415982870386072425792db0ec21f8c452471189de05cc39488970e5a2ed45d38bdd09723302277c4ef22f6429497f44efa2f61cb48508729112e45eca2d84ef0e5a1c441e083ab062e50941dc8a4114ba29a452f8a670da2517a388c729112e45eca2d84ef0e5a1c42521c57514f11c469e79349284a16ac326871110fa21fc41e9443050a0ebc18b83b91482297452f86d109ae2102277ca43065a1b7ca0584ee94874294575872d14860f041d5831728ba2aec5618a9f158a2ae4a2fc5ab15ba135c9844a43a14a2bac3968a431585517636786d11545290e2d58abb153e2b1455c86d1214e193426b887d107a216c5219442a8b745eca2ad0a528a9428619686df071a3f9c1d7907307a22244850831506fa06940ac8278a8b30c9c96049ab8aea15ec4d554258aea5092a2bc5030a8d515639492f69c87390ca21c5ab0c5d225e3948181112e510c96e84e50b1a3d042b554438302514435f92eb0036513244bc18128861b748b892dd09ca15bc2b5889708924c0c6b2cd6528694c0e98192eaa8871ca4a2194539c7e166aa21c1810e52510c35f92eb26fe0eac1d780210ad2111495e54518302491ca27cc690ad5510e0c0856b248e50be222859aa7df100444453cf877229a29e1ca672786296a9cdc4b927354f0e52f932f14c54efe25c935b1fb94ee65618abb157e2adc997c40109aa4cba90ad21517114c662c884450ad12a6654c8510a623127c9b9845c933f267c3164aa995524b8a97fc02325814b4e0c09318a5834e4455f5299a7aa2aea940d3491585492e0c0917aa49315c42d15215963e260c5c391f989ae47e2277d2eb075e00ac27751f98ae24bfc89650c7901620a2277c02f09de07e285ac405265d428e2598468a1131b4c79bc4d3266128ce0c08c08817b03042cd40238046060479b8a3301793d0622b801d28993cde0118ee983020c9c6044e918d924852604d0730691008e0118aff0e5202f257bc109028922ee273920490472a6480c481d8866431a309c49d08b1175611285d4851b193496a402380461cbc309861f05191c562ba86c52422203c43f930f216a05cc1e08cb6885f10cc239428d864e3cdc0b78af680471884146872d11c2008a146c71516f21c545bb871511762ad438a842f214a0a342cb8547170a15d48074715917610bc4118327288605cc38a8b8b17520fec774843517751c5621788bb10460a34193944302e6428c84484b1103a330421a8c08851b0c9c79b944302fa05bc38a8f4123f20084748828c903b20746608c05181947e681b85d49e83139c7a0428d864e05bc018828d018e42fe1ef9228a14710bc5c4908988be10bc45d8823064e3cdca2190a507f612c43969259098a3d042a38fe49e831b7438a86c09e6f08bc1a44f33a49641d2411cabd1576208c55b48bb867222ea761c3fb09622c4e85188889553203c3ff8888917702f439488ba917f135c2b8908291772aa445d8181277d22ee55493dd017a0ee496b934914be22ec52c84351a2e1cb453448bb917622fc7618b128d2312d43484c2787161c12011cec300462c4e79985d0960715ec8364b01875e4a041d54afb82ce069240dc81b109d2b8e3258c629553188405e4a338c42))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2214dc103064e0cb453e8ee905364df42d58317186a2ae426b860e8e934a641dc87489dd3040c0638e418d7e140a70bc64d097241ea709d09b249529f60f893df02060c9c53e48c18dce1b04454c5bd11511c8e66987230b1e137c0c0872326061bac7a04103820623045dd4adb83020eaa544c5830645230646081031aca16ac1a48a3583fe378a460c10323150a1e890851082070a1c9a48102850f040c51a8a89050e15d436283b90de621bc43488251fde16842198435095211cc52c4287850e4bdc4608e13213613740818a3515120a1c7f381f1240a2b6c1cb83b9028229041dc85ab03e2008c36584bd0de6219c41e8e17154b1cac5524e178dc613742d585510ade154c29d862d241e41c432482850e5632642f586249c27040c51a8a89050e385c2d583b90e92384c97b4e17820628d454482870b560ee43a4943925ed1d2652e84d7097a290231ac64d1be912be26a832390ce219440690290c6a1572081c2871586040c48b8322886f2a7c3658e4086472a2414388c11c2e4dfc55b4103946a2a241438749086e0d342d5855115d64bdc3628ab92066135c0c78399095e447c0b9887d10fe4bac42d880703be040c28883230f0a4b223a4ca3515120a1c9be8ee915721d2488f903387820eac0b98e909dd32b249be8ab90ae2390639587bf1589378e7b585ca98130b5407190ca95b7426c56d4a35946a378c14392990302139496e83ab25d615ac2c683d1004200bc9c48456946b3ba451a93d5151206041d583c107721b147208a5c946b30241438abb050e06041d583c1146a2ae26f1cde30e0e0a1c94c8f4183022c026f1cde31dd2340c9ea4ee991820a1c39192989bc70a1c6048abb1a0706040cc8b0098132304143872315752a260f8828727be29f60f88ac68e4706041d584df19a651443919302850f302414388c1151229f2604c34902de2aa60078aa8962f13842814adba86250e426e91db0a42340a554c2230426463a54cc213044600c2544ca330e2a2ebc3628a83a7721bba53ecb9114660a1c46086c5171215d452d86ef27b221bc2198435104a46ac5b948c1850e013c97b8a7d17b24efc4604a7d97b216ac59886cb206529261ef8a4785ee0bcc3054287804607c41438bc8920f0c643688840818f060402786bf065a5144923856b22e2163456d80c7162e3d02143c1f1050e353a356c6eb14910a1e0f88bbf1532013c14381f10d5a241c5ef4a3789ce4ac2483c1f1176615d4483817308022aa2483c32720e623061c190608d5b0e14925428783e2013c54c8b2f17ae3ba41938287196e05cc5ef8bb3261e203c416834903fe378a143cee9064e0f04933907302e62f7c5d98575261e448c853404f809e0a1c354c023176d0a1e51b804f00462e34483828700461ab41938a472046219c4068ee915061aa453e86e3068e0d24839817325c615bc604856f11822a22483ca370046013c5c6890707722afa483c0230d5a0c9c59386cb1dd22eac908880f24ce41cc0b9912d25c62e742b786e3120e302691492270e4d241e1938b270d964844407926720e605cc971856f225a2e74483834715130e3c1938fe702de44641098223287a139c8ef853a8d5b0f4c37286ac946f013c518c02303e22f22354c327225a05cc604404f8d5235945449215009e1aa45189229050a32dc0b981990dc62eec5d484d526b128c61e98bbb216a2c92354c04f03322a24354921525fe507c3718a310dc6299c52f941509aa50ea518ca31146e1354a158a2928774fcc9f28173050a4d669ac87c2a85716ac365902310ce216c18b83ab075205cc1429358a83f0f4c9f0941594ce297c52085ab09aa12f29f0ca3714524f0e81193b990ce4dfe4159364950b192454252ff87722a2402781990d52008c9dc5215809e48545444a858ade482a354d21525fe4dfc0cc86a927862a129e7c7e10ea94dfe90a92ff279e0664354937ea79f1aa40cc93cf175d1aa665b81732452499c0ff81ed05460bc4905856f25c6203c41692110d52172a9e7cdf50c92482c9cdc56f27354f0e93393bf83fe40c27b5c82f1ed54dfe3958bb0a5ff0f4c0cc92ff07a62cac3658ee50ddd4bfe997832716461b2c97f521583e22f5c0cc932f17652a265448f9a9beb37d4428882b107a4c9415994429a933524a214a899532013c3718a89242940c681886f4a6b3203441e855d28864cd62b786490e4d4c66071868b05ae1ed290acb1f172242d63658897a4860c9c44b4a9983e22e52544c3d30d5b0e0c35644bd8d964f82027ca99009e359214dca31145228bc811857110ce21bc4068825225a2a242d1404f85364c6499a8a990e56013a21cc8672829013e027843787a61b94a1c83890d59013e02783b914ba299c3649215067e490a027ca2b118e2b0c562937d15722aec2698571199a490c377843708720acc1038201056e219c4368865101a20f43a188050aba510c34985110ca212f4027429ba6324cd454c818127e60a6c1dc8a5d14ce290436484d30b564f8214dc18127e62b0c9be8ab90b56134c37790b510ce2ad442d831705354cd654c81f11a9d4c6654c8f9a8537060498c816f20e60ebc975889103f64dfc14d52438dde40c6818932495330c9c54c9335248540ce44b9032a66b2eec5cd86c925ff1bbc433928b9056225c99252439532462e0f88bbe9533) (q (ReplayFast.packedGroup 6 0x3c22b916f0c3e50142e886bb0d7a16dc09d942f0062417c386c07b00fe45cc99c413b8c3e17442db86bd0d764f74a02947508ae45bc8d48079012600c43ae810f027204ec2a292f70b2e0f6c30f85d10b6e46a403c85d9256e5014153937f162a42ac4329029117211cc26080cd061a371c324878d0e1a507a6e3d3e904a60be245cc61f0ba21ad435e85d91b8e4c4413293e88ebb187c2e885b7235217648b78105034222e42a2875c917316dc35a86bb256e51f423984c123ba166445c542fa06605fc087856b027650baa3ed07120b614eaa3dc13906f951e635b86b9021d51de186866b0d4d51d630f91ca9d87003ca1a803102fa13a476144578c3e37dc22b541b8dd2092ca0d547381ca028aa38c5b70ba151be82581aaa3d3003c8f444578c3e501422b930b001e45bc8c753558d7a1ad41bd5259848607f222bc61f27ba472c92c90f322de17442db84568ebb1d740b649358efe1d3222bc00f126a4f8422b935520be166a300c6010d8151b686781aaa8d7448c0d553fda3e2033249ac93525ed4f7630f91cb00454dd60079435203a4f740184c4d8b7208642e94c05a6ea30146265355a2e24f84018533d89824d52963c03102fa5102863c4e707e93b0e09d810e980f0cb46034935a18e0ecc5ae8b5b0aea3b0a496c92d19ba24d46564f438cca1902788c6e71e213cfe6798e849e0b4d240ee4eff80f601f41d74d4d9a9a2b1a77ecf3f267a3bf277acf471ebe0ac46ec4dcf9eea3e1c3848f8a917316e445c8ef49b8f4b1c22d845d09824ff26dccdb91e86373c15a8f049b7336e415682b91b8d36e66dc82b11dfd51a624b859a9d0b182c742905ca06705fc819546785ca0a929b3c4e526cd519617282eb0c81518e7868dd905723d7a688c03f1a2107b60f682a6a8c304140a0545f90164912a2cc45b0b6e175a704c3b5076628f26fccc3128b231ba663c5b50bad32d66638e09196a05446fc545b81fa04c2663d45b198e054c72b545b829a053c67454599912300c5378c5aa8ab0bbc154543d87e21152a1dc14306f950e617b868696e3128420e4a9b96e22a6a7abc50b26513bd635a86bb1dea3d5aa18c44908e550ae2299250a6ff4dfc535541f964615d45924ca9995233727abd05f1eae00c2a0ad1dd270a1a9a9f4cf791f4a1c247d453e189da05fc22b8ad70ad5115e2b2856708ae05fc82f53df818e4fa460853dda3d205f408781a502ba45ea1adc6c506b642aa9ecc3b516d14efe9588346a7731ba495386c0a7132da41448bd8a6ff0ed45b3537d86fa4d6608486c0a69302fc1ee4b7199120a245b853038dd63c4297fc5d30d7a0d12968c6450cd60a82964c5d30d7a0d22958c329065600c2953c32f254d0d961b286c09523149c28d86c0951702fc060868694ff2a44545857114fd4a9e1988030a44f3e4c7d084291a7148565b383c3165d484625885a4980b15ec61b49ad980a26b2606c5711819476e5b483b3159146ae9a98349065200c2869d2d1158542ee0d0810502d1303e26b858321651c36386870b078644624d9c9b3177d301e37590ba936b027423b49b3a2fe434a4d6cc070b06303a4d5c9ab1366160c4d649b1936a15c44d8518b96ae0f0c58f517f976615d45df4c0189623002848d091035105be362816ea24703040ee512183a60332761cb5b16aa3b0c5ab5119a84a2d72869cb8317663b0c5ca4d2983ca34a27eec4b11fb9431e55e8abb156a2adc2ba8ec2a16b02440d5503389da159a7f3ca9f07862ab256ac4b115a93f761fd8fe49dd308841654ee58b6a38e2751d24719e213ac22b4e9d8c9a41ea354c6a925053a1637386089c27050429b4df59656263c0968ba09aa316ac9af4c99884e055a319c2850c6530d60c0856a8e7f1a2c39f4aa9a18e40ba319c4330c652a9605f83de94fb090c1be4a338b5618b2518c281009209ea3aec26b02d51d260968e728e470ba41ef46a9a52e510a31acee52155183e3258d50886f1d7425f429b90563f720b7c6cf0da22d02081c0c10b39031e26a84d71815013e3258df48047031c35480c7004651640278917018e008c960829b009f013c08180c7004610dc0b792c0886f008c0638a3325810a6e3918103018e008c1a4907302e60a6a0b7cb8d17961c545d5404f809e008c0639458809f008c0639391018e008c55f816f009e2aa41a4429b97563a445ce41039462031e08180c727b9040e0638103064e2af2063c0c72692040c0638327158507c632890d6818f0a6c53e8103065a0c9c35e86b903e2031c307909b072e10dc31a93d50772290436586f325ae21942ba90291d0a41b43858a690e92299231ac32d077229049ea83b9213616ac36584bd0de6219c41e8aa5065a0cd435c86bf0ade15542a9862d0c92482c1d1814121a63a8a21bc32d064e1af435c843714562aec56486c50aea18d45628a9f20462194814906d0e162b043a4c6490c364a9c30490711122326221bc32714560c9c55d832d064e2a7c2d5832d064e0c5c365902310ce20f442d84370b5615bc2aa85530c5a483c32482af24160f541d1872b22fe3a72307c1030536031c53e832d0c1e1d24a0a8a5a8e930ee4307c10314fa0cb4193860f27c228b2307c1030536031c193804f14fa0c5c61a85ab25ee1b1455b84d508024cc2063ce13018d0a6e14d8ee914fa16ac081832d064e) (ReplayFast.packedGroup 6 0xe8438380c105de0af449883150c4e19d4344865d1b3d386e03a8e1aa5d7362494dd29d1b01457e24384811b2a365c03f915ea1030b4c02a887b0ece1ed40ef81e5102e0aac6c4865f2536420431383a125d555361358d8caa9717c46ce554984a63632aa3c2611b195516aa081472a8714846cc5541aa723632a9fc2f70e4a54dca1c553d8902123c6cb8d9f20ae1c9450684c323d554eea9d8d832302056c082917b03b154ee0d68d8128c254e60b08d98aa57004c6c954b184ee363298ac5251b3148562f083e5091e104a67eccfd099917be2f793149aa748546a984291fc9485621284271ad9397618895109bff32741da8aac9b5b36b46ff4da59b4a2f2ca73801517bd369690a94e7002a368659383c316bd148e29185190d812d365208a4f078629b233fc67f050528b690a8bde938f408c5a649c1964a0f0c5ae49a98b52179a15ac9a9056a0ab46d249a99b420ac472e496792c226a24b1c52f0d8125464a88963138e047c4e04963822e0464516495192ce25440908962933f135c4cf4c9d87720ecc5274a0f993a25fa4f3c15102690b6e03a82da93bf54ac16549798cca52c24acc959141e047c4ef496192c225e44f355378d7a18e445155358d820e8432255338b321c340664d57885210946ab540389ba500aa98c24b050148ce1929232aa5f12d42d2552d870642c2989c07900fa4c4a95dc225257554ae00b8027062208c24cfc435133e156a386c0c50e193ba6061807d00f63bfc77442db85b643b2707c2b50562383a323c07f00fa191aa94c6b90d7a181a712c14f1c493ba61ef83ac984f1b7c6134db380f201f47744daf9b5e36ca662c6b91989549e05d801700d90ec603e807b07a60ec277fc32d1dfd549603f807d0c8907360c981cca4df01f403d926e8fa3217c3e88d14a9f31b842dd94f8aa4749f48ee8476aa4309ec13e83892a3f4324166462d89ae10d4418883f0c59547636492deaa3700b42758185830a15aaa8cc2e90199545ea208295169d510601881832881545603e807f2349028614c869f059603a405055138b7208642eb511391ca4f7424992632225544610e82c6aa1f2d649d28b98aa1b10149b1512f893e45b2425d12f1095542e0768048aa131844312550781fa06f4098545b8ac61652099c0fd02652c3e41585ce95e316a47974a158376516a4f2c0f3059926f650a811f13c926be578811f135d26e64de811f161d26c607481aa935726ac4d889b88173038c05c55058dd20e02a81c5bb0c8154062dd866f0c8153fe17d947ea9fb147482e523fa4da48faa7dc295075d53e63378606a9ef113467854f5894a12748fb54f38dc219bc304543d89ca50f2875ca65179a0a245b0402185aa43aa00dc02f004e008400d8b4e9287250c89e48938aea224aa78c6c90ae241e2143c4d30d9e447c2bd8286a8e7011ca39508ba0ea134c84554e989ae4c827a1c64d0c5d3a5e2dd8f429b5b53a474b8daca9df0e0c8e854ed8ca61b3483d54eb8cca47daa74c19b1b59539e5e98b6107862ca2a72c2f10551468e24a84209c0b187c9174db39b66364a700c68323461a126d9ce05032638026d6cdb3032236b274bc1971d2d214e42986928203040409854e383f20a82a70c3a50311537e0fc9080a9bb03dc26454db85be1d7aa6cc1090291535e03a80731b5502e616b80b88f4f078c15687a6a9ab05346c654d3820a050aa68c0ed03b9533e00c806ca99b126c1f584228017002ca65c01110f553262bd8985038a27daa63cbc1132a071450354c5892212142d04e538b66394aa61c4910cc55306029805506b952fe8648278a97b11342b554bb8ffa4e52a5cc2fb0d254bfe1c8822525fd1c2e36386550e1552de35d85670ad60fcc56b5309a6121c3aa5ac6bf0d7214d2993c653264d52ce25983fd26871a349a185c894f30c9453c54b18b761822604c483037e3022a57c839110152b6259941ca957114c2b254a9837e0f14a53c0e30906432aa3fc5ab105e20eca3f85ca9fbf3f7c31654a58b1e47ba02dc05b2882041401854a38bc23e52a50c82b0ffa173c19f84faa93f0a741488022a1eb01ec07a90f4a2bf03c402c915ea93b01f417680cc854b03fc0d6817883f70a9415081fb0c7d46260de9188a93718ec6aa54998b6a1902a4bc6670c8152563fe87daa9273c8c1aa8f78a92316ec91847418d9e1d0488f52178d721adc0c09217248d523e1c48376846f08dc2f2548d9efa17847bb548b886618faa44c4d30a1d521e2ba84ae99d7053c0a68ceaa90b1af435a837ca90733fc2f08d30a9030c5c3db4871863221c41ae547fa88607fc14282c6a8fb199c92854538a12175aa17d23105325022690c2d71a414ca60a69328a7bb027423c403d81aa00f2685c0d31a153cf602a8f3ca1db014c87651f5836247d2994c1af28b54c463cf875100ca001411d516f80e64ca21c9d2b10725429e7168d37029e39ca6e3c575214d143605f80c10d05115e3208cf30c2104ee30f903f08ae04ec04e8221222d04ee30f850d001e04ec22b916f0c3e501495b85d10d7616dc6e3931127ba50bc0189453206550be03d807f0ad54f762a7917122c600c409f875ca623115c95b861f0ba216dc6e385b5027646a42a790c91a3334646bb4dc7a4fa47742394537827e14dc5b88534917304fc1be475d872e3e9a09dc61f0a1a))) (q (ReplayFast.packedGroup 6 0x33d60e387e7020a360403980af036e02cc6c38055005a041c0848025003e03343cf87690fd60c1c3c183c101f600ac6cd8cf51b2a155c68a839d1b1217f431c86270d8211041f48d930a5e563267acd81108e258e2b3845c908f0154313863b0f6734a46c4479f8f3e366c24684891b263654ac692fb12c51e7e23f8d930902365c3cf84871b291e7e68784c315ae283433386c10a5a166a23fc52b2b190c1e0e387e7020a36040db80b31b0e01540398109020e02bc016876519ea366c183848108fe364c6ca852b23c25332183c02d020e04240e381051b0206dc03980af0166361c02a87e70eca009400f847d19ea366c3d9879f078200ac6cb91611b160c1c34488471b26121c6ca8d0f0bb632ec6c4863b0bf9343e34086850c6e1c7c3604cf5891a364c423d1e127091f9e00f8025019e037406684991b2d071e0828d81036e0f040598d87020e02bc07d801f004a00ac6cf8d0f019e03740668d97092a125c2498d931b3636542f087090aae36640e388470fce530c43585878c4e17f46c441c781ba365c24b8d9b092636542ab80ab0f061f140bc8587031e071c67a8d829a1f367c0828d81036e02cc6c3805500e602bc8a992ad0ec61f4c6878507262a364c2f091cfa996104a687c1051b0201cc05781b70166361c02a92ad0ece205c01691cf1b36343c2f0841f1b25343e38480af2986189c68751cfa55a00b48e78d931b1a4c0ca9c8146a60702cc6c385e1020a360403980af036e4f12956c107020a1244247848b1b36364c6ca85292999454e6cf80b31b0e0154082802d0bb6454c37386e11a1e4ab4242848f1b2e40e46c952ad8c4e176c6cf8d81036e01cc0578767102e198c3848d9b29ea166a687c1051b0206dc1e080b31b0e041c057802b1a1d454e2ed8d9f020a36040db83c10166361c0848107015e00ac36085bb1a1f17f46c48e1b0c0b041c082802d092212142478d9b1b2e364c29490388bfb0eac15440b3aaa60424083802b049e02cc6c985fb8bfa181436040b38212041c015824f020a360405785fb2b023234ac180b30372366c24b95728c0311042f6c3992a9902ce0599581191a367c247805700e617b430045fbab2e009400f80cd019e0424083802b049e02cc6cf848f00ae04146c08073015e17b42fd8601ab1621522fdc025003e03340d68d8308520d7a2f6c14b028e1b9c36085ed1b3902be16785fb1b3e00ac05786012aea093a300c0af2b22362c16a959a8bf7565405742d99a2a3652059c5fb0c0102be05482cf01f600b400c801f004a00ac6c382e105be0b4c16c8d9f1b1e362c6c491531b2e02bc68780cd00b2360c6469303073250d41d28d8101660a8c498914d1b0a4ab43408d9b283204242768d7f08ba05446ca913d126a3452a0cd1e12b2502ce6c382d91b120b7c6c79303074a00b4012801f003250d405782e11b3e00ac31c80b31b3616142748f2d0a5a043a2c2c7252ada13b42ce40b39b0e0b646c482e11b3e18ec6ca862705be363c98183a51b020e641698d8b004a02bc00f8d0f1b06454c6cb80b7016603ec016859f0aae34543c387eb103211042c283e90a0e50646c953039b0e0b4c6c58025059e02bc02c8c8d05be363c00f91531b2e0b646c482e11b3e00b401582a90c720f649208331260619bcac695938852364a057cd8705be363c16795b107ba0b846cf849f1b2a128c6c983e9094a366c00f82d91b120b4c6c582df1b1e02dc05880af01f600b400c8025073250d41d28d810aae34543c087870fd6110431389311b0a0784ac955b185c2367c24f8d950946364c1f484a51b360b646c482d31b160b7c6c780b1015e0b3c07d802b0cea0a8c15482bd07320e946c28d8103c234543c095938e6a00dcace515385c2367c24c9152a5f7127c31b92faa6f30b8428585e126f15626242848f0916365c6c98d9500fe21623e4c7071b0606bc1a680cf017601840a880f91b1a0d9c6c79589079a1f243a782532b25552eaa592a0a23b0bac88e55af82ba443aad6d0d5194556ae2158d90ab53007403640dd81ba5672ad3d5551b2d56962468d93092212246cf8d9507d6226aad1c1f9055156862dd863b0c11470e154845d0732470aacfc0db2b3b52c4646559baaa2363aaccc48f0922122c6c98d9b29fa3652acbd5811919560e06d9582aa8f551c6ce559585ae560aac9d13d1b09564612c8d8cab1f562c86e558d8946108aac5c0372ad5562616a82e31b16367c07b84992295561e07991c8ab0b11fc1f3843cab07367412e8d8aab03097c6c6557f84e6363211fc39d02f500360dd805306aa24343b191110f3a003411f490d800e0024486557d859e0b9c1748d871b1e07941aa9379847e1ddc9bc557b9b3e123c2488d932af3366cabbc51d1b3155d62f98d9ca6b3041c9ac55738852365aab8c14b02a255be0a08d7ea2530b44156913b225155b6392863b231955ae6c682531b09553631382a88faf55346c247d58faa1f5c83390d5026255a6006823a80b3016407780cca2a70b4c16c8d8b22a63622ab3c35f2acb120423f84851b2636546cf954b2999558e1f59038a96352c46ce556182be3662aafc2ad1b115576aaa835ea2bf12348af8d9aaab7003411c555987320f82aabd2150bc21f5c86a938aaaab10946c8555386d63632aa8c3671b19553e02a876910f61fac00884408cbb) (q (ReplayFast.packedGroup 6 0x940668059019e03cc6468d8302a206bc87680731b020a2e085810d051508fe3c0879d03ca06de1aa8238816702cc0db8d9f05e236241758d8b1b3a0bdc6c78d8d020a36041ce959f04da1e9c6c241b7816606dc6c582e505ce36246c3823f0f360dcc2ed8cba86e708fc3cd80b3036e362c1738d8705ca36240f2952b0166032c8bc423f820a360405981b71b160ba46c782e51b120e741738d8703ca08fc06580af01f600b4885877f051e05ec313862b0aa211746ca41b7836e361c0828d8101660bcc6c782ed1b120e74acf87a72ad506deacf823f0166032c0828d8100e600b40db8d9b09220dcc646847f1b2646bcacf842288ff567c2f08423910e1f5a1b9c23f00aa04146c08073015e1d8c3e9876721aa0dcc6c985e1002621dc0088005069a104c42a85070296051a1b9c0b301960424083802d051721d46ce41b7805a06dc242848f1b2e14a46c941b7ab3e08fc0828d8100e602bc05980cb005a06dc6c985e10bf908fe05980cb017e04146c08109020e00b40dc8d9b2962323411f8d930852365c26686a11b3908fe2958d9d20c6108a059c1051b0200b411f847f1b2602cc0dc8d9b036f14ac20d40b3804a007c11f80cd06e6360c1af828b1b3e561c6c5868b090a033c0db8d8f0166361c0828d8100e614b484043738516367c30283728a5314ac81c4373820a36040d6852d06e636541458d9f004a007c11f80cd019e02cc6c3805500e602bc07d802d00561d943b38783102e14a470d86631b12189c8e1452d88fe364c11f802d235d14a60828d81035a08fc23f8d93005a1c1c8d780b31b0e01540828d8100e602bc012801f047e033406787650f0611fc6c983731b2a06dc6c78109020e03ec01688771c360d346c483e1073205ec2a8845d0c7a1b042978d9d0bea108a23fc3731b2a0a2c6cf8025003e08fc06680cf036e363c0598d8700aa04146c08073021202bc07d802d0bc2123caae8d83035a1d943b3860110ee482443d8783102e366c4b1834d0022189c20986630b061c1caac817a86e70a2c6cf8025003e08fc06680cf0166361c02a81051b0201cc05780fb0056122c1b9870708fe364c2f0955d1b0606b43b287670c02386c3c188171b36362468a85ed0cc511fe11f802d08360dcc383828b1b3e122c012801f047e033406780b31b0e01540828d8100e6041c05785070a52366c0dc85570eca1f142c543738516367c2458025003e08fc06680cf036e363c0598d8700aa04146c08073020e02bc07d83731b2611fc09f852907c2366c1cc81b921ce345223fc3731b260a2c6cf848b0866009400f823f019a033c0db8d8f0166361c0828d81021202bc07d802d0846176c2c3918d1b350dce1458d9f0166361c2f087aa8517009400f823f019a033c0db8d8f0166361c02a81051b0201cc0848107015e00b429685ef0c4e0a2c6ca87b306e61e7c36086392a6e36241a6813f03ca43343cd879d22161f8c3b1828f02ea11fa1b9c52d036e363c1b983de8f6704140838109036e363c2f7828b1b2a14b42ed91e10f56364a145c6370c760a2c36045ef8a5a08fc0db8d8f0212041ca1c85ef1b391eae012801f047e033406781b71b1e02cc6c381051b0202bc07d84870b0e366c30081ad0e4355746c1460180e617f643b834d2a89161e02a8073037221dc3b2834d0f060f841cc8d148a5b009400f823f019a033c0db8d8f0166361c02a81051b0201cc0848107015e03ec016802b0e0e1c8439286c11b3606e41838d950912155c3b287670ed21e0c3e290d50fd634542c583990a0e11fc15491971b1111fe31385bb088256341f48d92860f18dc4b1428b8e420dcc451423f8166361c183823f1b1211f40db8d8f020a36041458d930942126c2518d9b1b2a367c0dc862b22b90a2e23f8d9700320a2a23fc307047e362423e80c1036e363c0598d87020a36040578025092a46c424b8d931b3e366c2f081b91c350c1e06e8d972962323406c8d832b5e366211fc1b71b1e08fc6c683692a7508fe00c823f0936124c6c98d97051703042148c8d2ac201b211fc1051b0201cc057847d0166361c02a87650f061da43f581c7018203ec00c802b1b2a08fc15483991a2a366c25084971b26365c2148c8d2a8a04e4036423f9b2a367c23e8073015e01543b487eb0ece205c313823f0aae366c25084971b26365c2f083e90cbe12cc21e423f88fa11041f38d90838f11f407d802b0946129424f8d931b3636542ab8d1507d218020dbc0b31b0e01540828d8100e6041c05780fb00560f040db81c70fce0c1c3c1823f08fa128c252849f0ed2364c6cd8d950fd6155c68a83e9073a161c220423f860e1e0c0e387e7020a36040db83c10166361c0398109020e02bc015823f0bb647846c9847f1b1217f414586270c76366c6ca848d0aae553a23fc1b7015e03ec01681e5073a386c65d817b090e1e6c2a88d9522161174313828e851717f431c863b0d8215ac296423f804a007c06683070f06071c3f381051b0206dc1e080b31b0e042408380fb005a00ac3cf8cf50516365442385fd20b636242a8823e851700b40e38cf508fe364c3f381051b0201cc05781b70166361c02a81070212009400f80cd0f3e1da43f587670f560f0407d802b07d21ecc2fe8d8903ca34ac1de828a8f67015431384410aa214b436086390f6514b638f852d0b39) (ReplayFast.packedGroup 6 0x2cc6bf80af037a36340988d930a1600446c0810b01f643c4888814b1b320d3438187a8801748240058412802304c46c980b31afe014c0578073036a551c6c380591b160a2cacf85db0022366c285848d0ed21f648e7401182ee363c01280591b1608fc00f82d9019a0a2c0088d9f2a8e361c059817328f204c46c98d7f005a006439283cd090e12048af8d951b2e0d7c646953d1b0618344268697069a526c1b043cd8022367c0bb8d8f0e4a009402c8d8b047e007cacf82d9019a02cc6bf81b500e605cc02980af01f600b400c87610efe0f341a683e1073250d40bd810f0aa213a408143cd80e6551c6c380b31afe06d402c8d8b2b3e0a2c2ed80af10ed05de02c8d8b2a8e361c0598d7f06aa05da02cc0111b3e551c6c380b31afe06d403981311b2602bc07d801f004a0bac3f382d9019a016407980f7191a360c6cb815109023d5c8768d9b069a0d541ced1451b1d0b660088d9f02620b646c9428b8022367c0988d9305160b6624c95a68517362c0598d7f2a8e361c14583551b1e0d3411f8173005a006400f802505b20d84008871b1b3d0b660988d93016635fc0b994790022367c6c5823f05160d34aa38d8706aa363c1e68d9b0a16009400f80cd2b3e06d4057807300a60e743b488190ec21dfc07d802d05b21c1c2c585510aae365431d845c85b32a2c1f0863b07320b621e6c025003e0334016801900561c949c0953f07c250d47968585075d0e760598d7f2a8e361c14583551b1e0d346c5823f0022367c0b981311b2600b400c801f004a11f42468487019a366c6ca8725270218ec1b0c3e1286a228a145cd8b047e551c6c381311b2602cc6bf801f004a0a2c23e848122be03341af8c8d109a360a145cd8b02ee363cacf80111b3e02cc6bf81b500e604c46c980af01f64444283850b1b36071e252836082ef08fcacf80111b3e551c6c380b31afe06d403981311b26014c057801f004a00ac1ce87610ece218c14581770efe1f8c3e685070a1636241cc8d9b038e0aa406686270c7636541f484410aa2040c38383cc873b04c46c980b31afe007c012847d090203346cb80f106be32349e58d82847f567c0088d9f2a8e361c0598d7f036a04c46c980af01f600b406582f705e2363c6c48355073a08fc145817b091a121c2a88d9b1b2a117433b911a8023551c6c380b31afe06d40988d93015e1784247801108fe362cacf85eb06aa161c6c7447f8022032c0988d932a8e361c2f080b31afe06d407d82e505d236246c781e52afa0e741aa93790a0e21846cd879b0efe073c0bd40118262364caa38d870bc202cc6bf80fb003e00942978011019e037429480cd1b2e0d5424b84931b1e366c6ca913b0fa100460988d93091e551c6c385e1016635fc0da807300a602bc3b3876921aa1f642f585f71b1611fc0098c8d00220014209812d10a917de0598d7f2a8e361c6c681311b26123c0da80af00e6014c3b390d50bc209949c58d848bd704c46c9848f016635fc0da80af00e6551c6c385e110ed14be0988d93091e551c6c385e1016635fc0da8073015e0d3443b85298262364c0598d7f01f6007c01280cf01ba03346cb84970926366c6488d9482ef02cc6bf8073036a03ec05790ed0296014c3b0877f23ea05dc6c18373831e0762145c0b31afe01cc0da80fb015e43b40a580530ec21dfc8e0839d031e47d40ec8d82826314a429780b31afe00b409881bd036a366c6c084a1051504c60168025003e00640598d7f06e60d546c780af0a52176c0988587069a17ac6c583d9286a21646cb80dd07be014c70d8d89253a3604087807309d221ec3b381e1102e361432e841a8bd714a42f585f90bfe128c05781310bb602cc6bf837306aa363c2c3834d005a006400f802500560f64796841a8bd702bcacf81310a52176c70d8d89016635fc1b983551b1e161c1a68d9f1b3a17ac8408073253517ae29485f50bd6367c1b9834d005a006400f802500561a2c6cb90391e5a0f622c3c2e905de362c6c4959f1c3504c6ace847d0a520dcc1a680b31afe00b400c801f004a00ac0988d9902a256646c18d9f1a0a17fc2fc8d8706aa363c17b80cd07b23cb4ab34131815602d423e85290bb602cc6bf80af01f600b420d85070b0e04c22f7cd8f257a36222f6c0b31afe007c01285ec8a5300b4294841c8bdb46ec07b8d8f22960d546c34529816635fc05780fb0032030423e84a1093612546cd8d951b2e06f403b80dd0a5243c40a5806d03ba32340a88d828a5300b4283841e86e702cc6bf80af01f600b41b9847d0942126c24a8d9b1b2a365c0de807701ba4444283841f06e612846cd80b31afe11f40de84951b2e0374057849b1b2a01dc029876721aa176c6ce85f7047a361a1b9d59d06e6362c2948d97005a106c2748507083a02cc6bf80fb0bda14746cd81bd026e419c2f785fd829605448878d828bdf567c2ed80b31afe02bc9888d870bf6180c0858d9f1b0212448b745ed805a106c274906b016655dc29a4587a0ce4c44297cd870a5b17dc6ce43738a52365c016841b003e00941b980f7223a55ea294c02d083655e406e802d083a176c20d84e90a0e02cc6bf80af01f606f4241911100e624346c08d87021617ea1b9c0b31afe03ec016837305ce0ba41728d871b1e362420d841d0a0e176c9b784238eee328a1b9c0b31afe02bc07d802d003e)))) (q (q (ReplayFast.packedGroup 6 0x71c6c9849505b2017c05595471b0e0b4cacf81031c3600142f741038156551c6c382d32b3e0b946ca80772962323402882d9038e364c2ed91a31b22366401c852510aa17f46bf400585b202acaa38d8705a652c4646959f00a2003443d8877000a0d341aa8855020635fa1b0cd8f092a06ec0df81b11afe366c6c1852b276e4612172cd9d038e364c1f5849519f90b666cc847d038e364c02f95991b3e0b646cd84830912365c6ca90f724fa19b426642d9ab32367c0e3954b1b2508feaa08142847b0d34006814b025655ba0f4c15d028505ee2f0817a838f52c416c8c8c82f703746cf40ab8156362a0bbc8170cc104c6ab88d828207052c0a040fba542366206ecd9d0156362c6c680dd04c2361c1368d9901e232346c280bf016e360c34b84990e0603ec08681031b2504362f8889b0c4a0fbc2eb41038e060b4cacf800d0206176c20886810c4a16d40868d7f02a221cc89e800703d104360b081430282146c293836482070784169959f001a08ec3cc874b227a052c0a895711afe0da40a18d8f0a0e06c400540fb801a56946cd801123a635fa06ec0b31b3902de07a80b38d2e02be24c84cc815755fc6ce40a7a18a360202cc1b325f1007e07b911c8023360c6468151015602d405b801100ba361c00f8d8f228a0d34001401f815602d402e8e231b0d004600f801105d6458200fc00d004e005c014807f1b2a36742438d930be24e1a008cd83191a362c008847d019a01646c3801f1b1e02bc3e4834d1b06323400880b508fa166c2cc80a70a0e1bac2a884e5258636044f390c30ee61de43bf87cd02f6461c1cc8d89055218e49b383631b1902be6468151015602dcaa48d9d1b0a17cc4a1901b2abd029e23e80a70b35007e6c18c8d00b2361c23e87250b36007c053c8851b2a121cabb8d92803f1c9400892c31b02007c1cc955107c1016642693cb069a0e7200fc725016a11f42cd8ca70a0e154428f885680230bd417b8d872796363a006c02d0262364c0088d8102160434006847d091e12342438d9f1b3636542b1845d0c6e1b0438f8884801b00446c080b31afe02bc07d801f004a01646cd8103001a029c6cf8177094a033406e8d9706be45ac0788d831b1632340a885e881bb04c4aaa8d92814f04c46c983611b0e178402c8d9b001a08fc08180b31afe02bc00f8025001606bc6c194b1240255cc646400d82060d846c381311b2602cc6bf80af014e071c6cf85e1001a363c1778d8919761e8c3ec92151b21029e065810306c2361c02c8d9b0262364c0598d7f01f6029c06e959f1b2e362c2f682eb05ca04dc6cf8d890ef21784ad641c782060d846c380b31afe02bc07d82f705e2363c6c481bb06aa456a081c3611b0e01646cd81311b26141c08180dd2b3e08fc6cb8d8b019617b417582e50b2a367c6c485e11946392c21141038262364c0598d7f0a0e01646cd80111b02007c0128103035e360ca588c8d038e4804ab941c7817e032c2ca817f03b5040e081834d047a363c0988d9308220d846c380111b0202bc70d929d1b11040e11e8d8f0a0e01646cd8103038e367a11ec1311b2602cc6bf850706c2361c1aa823d0206367c0bb8411015e0d8443b8d86820708f41b08d870262364c05785e110ee04c46c983611b0e178432480591b3600446c0802d003e009403a8077121e36246ca849d0ac6117406681030c7a1c4a11ec3611b0e01646cd80111b0204c46c9802d019608f403a80771b123654178856308ba367c2ce863d0bc21c4c487423d86c2361c0598d7f00a602bc3b1879d047a367c17890cd1b1108f60988d93015e178411e436180b2366c1b082ed1b120bd46cf8075015e0b9c6c5959f016635fc02982f31b1e06ec3b487eb08461d8c3ba80cb01f60dfc6c1844121e2215ca6a825f191911062838594884700446c081311b2615442b1886b1b290dfe1b082ed1b1201d405782e71b16567c0598d7f00a60bcc6c781bb0ed21fac17a8d9f019601646cd80111b0204c46c9837f0a0e0f3c2ca8d950aa221aa1bfc36105ce362cacf80b31afe0bcc6c781bb05da362403a80bf015e03ec1bf90f086c3565c0988d9308520d821e7c49d28b50d8602c8d9b003e00946cb8497019a03c41b08c8c879b437401c8d9086c304c46c982d9884e364211fc01f004a033c06e80cd092e365a02cc05903ab551c6c3405980b2360c11f8d8b0262364c1b08d9f0bc202cc6bf80af1b1a075406c82d883ab06f4285800a80b308fc6c581311b260d846cf85e1079a02cc6bf81d500b214a41a6835507b2363a1e6c1311b2602cc6bf80fb05ca0ba46c48d8f06aa108c8c441d586c2367c11f8d8b002236040988d93016635fc07d839902fa07541748d8f06aa0f3c8ba918883ab08fc6c580f30262364c1b08d9f0bc202cc6bf81bd0a1600446c080af003e016406e8d9721ea365442f81d502961f521b0c23f1b1602cc6bf81bd0262364c28580111b0202bc07d82eb0fce05dc878911106c2052c1a683551b06363c07983d902fa07520bbc0111b0200b4015807500ee36240bb8d9486c308fc6c582eb0fce02cc6bf81bd0262364c28580af01f643c40a894d505b309c4646428b8c76539211fd59f00b302cc6bf81bd0262364c28580111b0202bc016802b001617846cf8d9d00b201d403b8d891b2a0bc40bbc49f0c760aa40c1845c80b3) (q (ReplayFast.packedGroup 6 0x24361719138810b0354954808491471adc65e428f9aa60a3c7ed4887a7663e3a43ac6b50d7a162a439c98f038a2802435c405247d133e26790bc90c7443440f8821105621a4842935e90c30934678455b8b4220742ad485f9dc61bd242cc2fb09521a4a3efc7df2025215e38086ff202121562bd93aa909b04b40aa4847874e484ca1a47e7a24a409a3ebc6d10aea4eaa3ead35b0f850656896819524911f4e77987031da11c4631087108fa30c5c42d47cf8636424a3e2c7c51d011ece21287b28f93004494047c59ab617223d9c5a90bc50a3e1478ff28f571c9480d83a88f531ea46408655190d1ea6326865318fd1e9e6428c8b0c9632223d2c2b901aa41ba3d1c5af0caa1792207c1b3081d1e7e22686450c861aec38c85648f334ff422880cc8f0719bc8fb477f8b523e74a578d248537193414d93628eef191431f876b85e21a123b4d0830d1917de32981e4856b17dc15a8da281e703cc0ee475f8ca636d4a5785e48e9f0a7c0fe472585e6093a1c3c38723a11c8673488288d0307fc97e466d87662952331c31b10b519862c7865f89ca493a32ec0390c1118f68be86448c6f1484a69460588020ff45f146038a42051a300c117023e27d2255c4ab0afe41da2fed165138917e61de8a608bef020415a8e5b057239922f9d1df083517be4ac85ef023204844b845ef9342045c57045ed89124b3a2f5c04b035116763d694390751165691d822b0bad162e8ef841e8b13531c0ec8ed28b0f15d4980855c8b0b3014637452f805e0a8415382f1104d064e01f80d303264b2c0bc452d871e0d2a295c299059514a625a868c8a4f0fcc22d451f845e499a264c21f222d122e26e84e1283511fea758e9720824e4a22ec6652921110633591b4887f10142e441558dea05543be886e884716f420c860687c31aac27b43d9843a53ba1e6c22924cd0e765ad83b713f10dfe1bf8119023e278a1bfca13022e2b921b2c07f093a03321b0ce711c56053c69a435f8ae23112172cc4b11ee316216cc6b70d7e0dea147cd530856357a11fc5bb0b6a189211ec4351566157a0f2c5a92685075621a90a529d1071e395813a82f70cac93441318c961a32097c4d7151103ee229863e81f31ad42e840dd88664f7205ac3c3063604b41ad40ad85321912055c44d0c89027e239847901d6027a02fc09908f100e635e86b506f100461108e52801b120c0df875e801725ec4ca83c312fd002607091cc800f19f4342849f0c89001603c8099258d000e22391f6800307546c6800105a6362c1398d9c8003001400080091b26000c1af9565090655e2001c0012962004400280f9000636546c180091b26002c6bf8c8d000e361c006874b0ee21e6482e927d0a0e176cab488568007002c6bf94b109161224001400d80720032003d56b001635fca588c8d02a200446c58039000a033c05f913d0e961d4c3d2873b00be362465980071b1d017e01c80010012364c296901a802300e400080b5001635fc00280cf017e52c464680f701e656246cb8d831b3e120c00881511b36361c8a28e231b1d00e6000834d0072361c02f84831b3600246c995772ac9017e0058d7f000a52c46468d9706be03dc6c1884d1b1500e61a680091b2602d40058d7f000a033ca588c8d2a9236140088d9706be360c0a8913d0e961dc409a850722ae3672008c0091b26120c2428d9b1b3e180c07d4009801635fc00294b10902123c2468d9706be000e6cf80111b3500060018d8701ba001405f8001029636341b38253154a0f6493392c48003017c000400783c644a2000c0dd0006361c0008005019e52c4ac78c8c8003002c6bf8005019e02fca588c8d00ea01cc0568001000e36246c08065074a1d2c3b89195025d000ea588c8d026236140f08005019e02fc06e80ab0e961e6411c834d00121e9401c8d8b2252362411d800b1afe000c94e8f3d036a3602004c1311b0a0784055874b0f3208e406e8005019e52c46468051047a00243af40ab82623614a588c8d006e002c6bf8005019e02ac03241319b1a09b46ce400980ea01cc0048d891b021dac11c405f800a002c6bf81af1b06017c1af4003801635fc00280cf2962323403a8073015a36246c0876b000500e606e800b1afe001406794b1191a03cc6c181af00060d3401c807500e64baa01cc00b1afe00140798d83035e033ca5883cd191900366c894b1191a00e400280cf29623234006842b00ca0d7c09840dd81ba07520bac12f21b644f206ec00b1afe363c0dd8005019e52c46468e23001635fc00294b1191a02ae0a88d832b560d7a053c59f0b11002e002800b01ee365c05594b1191a36642929592801702ac0538d8b02ea361c05585070016550c6cd400b85a60014246800b03661c82005c005019e52c464680dd001505d600695412aa6050206ec17b2ae502ae006823e814f4c546c94005800a365c02fd4b12b563232002c0dd038e364c24a805f2962323405595471b0e567c0028361257a36246c88039014e1f943a7879d00ca08f486640a7838e364c24a80a70bb610741f182e51b2a367c02f800506c24af46c4862b05b210f4081c45f2321029e1728d951b3e071c6c9849500be00141b092bd1b1218acaa38d8703ca0b6405582d3001a32ec3cd87a322161f8c3e7828f0cbe0e6434484c908be10fc2a88175014d00161728d9500ee) (ReplayFast.packedGroup 6 0x9f28b2c6e10cde1c9a8b1cf951f4610947c451618b2603326ebcdd71f073e0c23184611ba13e0e7c084671ba9375e6eb8f9908ca3e0a67dd30b079a499c10b9152913f0604969889f1ae233ea8afc1c92195216642c88e4a2bb09fc8dc827aa2b7534c8bd5157a8c245ea245c6bb0915338686481aa801f003c6704aed801e2bb26ffc00f1bfd37de0078df69b0f003c6c349bd801e26f26c5c00f1b15250e00789428f33003c3cc4c89801e3222423c00f108d1656007859486cb003c1b248a9801e22a2460c00f118111060078440800b003c00250f7801e43da00fc00f003d454e007918ea29b003ca8c514b801e545a8a2c00f2771450e0079440a27b003c91d513b801e54ca796c00f1e592d3e0078b4ea1eb003c87a4393801e0e4a89cc00f277d44a600792c6a243003c8905125801e4ac288ec00f2355446e00792a69533003c54c5117801e4bb2885c00f2579441600792d8a1ff003c8a650fb801e480a82bc00f20ad43e60079160a06f003c81b40cd801e0332018c00f00614076007901ca1db118483c505583fe41527f5d32503fe3faa873c18127e522ee2e088baa1bb534c1bd50db864e0e3c94450cd9fb648c265dc5710fcd327e3718cbb193d430e0ff9324a163003c04e86f911ca4f7487a81a8a14b0a1417d934c887f1abc21f5085886653aa841c09d27ba06a4219940c88af16ec22b5081813a0b2a83ac74329fe1a3a7f5c8e527ba399407b91fa9fc74f6c3e14eada9f241043c1463d9fd63f8c2ab8eac811f003ca5e8183249e11341d2863d0c86415c261808f08ed41ae14c94090159418635f8c34a0ab0e3c8305013a0260e94a5e5027894a45ca809c44d0156190c2dd919ca023493ca7b86bb089a02aca7085689ff3003c6fb94ab00613fd63608fdb801e45f27c7c53f24e13d5e33794909ea302446cc4f3da50a51849b04f01852a027478083f108f13c0600792c7074a06a2676c00f19da491c14a8df682eb036c0ba4ca5994a1bba77ed3590285183e2d7860e95f705cc57d4ef384560b32771cf911e4617847d44ed189a6198a763ce4106913a0601d88d89cff337469c859f1a6904ae09581bf0e8d1f1620085a90f8939a610e92669caf04b472b43058d8e192c1824e65813a0b3272dd4931ce539661938ada9c97140c35f83469c5712a44294e25911a1aec9274e23853e0eba6b8c29924aa0eb435e832d21fa48c26b1c4df204927364e683bb1471227e2c888ae8e631cc46b8889f1fe9355e12b950885e318fc32282f129c5329e1778ca68e631cc46ab8d628e23150436e87108c9f193c256868c94470464949462b9fb23f1c3158f5083d716e40f585d2943b287450c858314452bd66bc82c695db01ec0664aeb95d62bb457a40b9890a02e26e6ce231bae038c6e64e2381aa035c7ae4e1b893650f482e4e0f9fd23fe4212900a9833038c60c4db180e201dc6d84c4f8752431260cc0e11d8d0b6e07e82da97ef31dc6278c1928962fda705c3c316c937fe3608df789da13ac01842db83760b6a1f0c7fd07c10ab63788867107a0c14156862e9b5f02b424f92309b4720ac94a4da1812a366266fccdf1569367e2088dae8ea71d4c39d90f8926b0a9449a8d889b3b170c14b86409b3738946964d9985320b22632cae318c923fe0c184ed021d06de0dd835511fe06da670c07d19c12c1603990fe95db2c142c18aec9b2f42dc90d941096e32dc482a4d958c4a3e9a6c9cfaf29463c9a6c8d09721620f6a6c7d05d0c2125d61bf895d024225d24e4c3bb13913636707800085673bf415782b31e01362e1ed94351601362601a80d902a601923d4c0f70999004e7d48f0d1f3e3e440098f228f4f1ea43d34d878d7e13842718a990691361620292f3087d360e35c86bd0c11360604e91a89aff41d4a4a842c9abf16a49af4d5b852e170c92c4d5389ae15c49cc4d2b82b60762694c4b50d2522d601e90fb22091d163a288b4942f127c22a496785ee0f724b0c96112ce285c08b8ae89a430a4c3214b7196e2458a573c2d905e6228a4bbc97713d926f6108821f006125de50383c313d1257e4af89bd0232045c573495f934e257c09089769a2b40a49774d0f9c1633ac72c4cfd838a280a67acb8f0caa2e4264fc4e50b1e327c37191ed0a69337e1dd89f299870b4c0f087a5036d21ce4398bba85eb406c12782f5293132f630f8df699774d8429091ed250932ce6d08bca994f1ae435f95a283171af435c86bf03f235e4a7286088217042c0c5450f89ae160c2874ca38af64432648c16f0dae2d4a646c4d7233253a2645c6c909ae15c466141d58ae212c40ea4c5b980a316a5f6c4b909662fb20e6c1ad0399322607a9182921b06fc48647a38d9a1e8a0dbc2df036d321636793cc99031124a8d49a98d8e26a24b8c02b12e131fe24393a098df1184ac24c59872a5002211c6e70845312e1558dfe97c70e3c99f4ae58b7653ca570c15929a10a960c882a480bb0174a4e4ab380e2535a544c62125fd2956198937c9427121498c49e787d639fa4d0c6c9278d25c600c93e092c700648a142058c4e08124acc495219d250e31f86450946337a33fc67f0501228607388a0839b034c0e64101836a04023d8c02d02810dd6016814106de0dd48ef479d8eea1e74aad91e680270784009879d0f62250c6908f5e928710a469b82751f4d))) (q (ReplayFast.packedGroup 6 0x55408d88a503ce04420aac3190e8e0b7c11986f510de1df4436874310ce1ee483f815502ae07fc10181b100c2018c43d8279095a52e2088c6f510ca1eec6718df5131e2cac48a89130e8e0d74088873905be08d21fcc3f90b5a1722296c13f24ae1bb41cb854b1f4e38b430b896f12e61bd4433882b26ca23221abc9d512d6071455e413f827e0d5c3558a67254e0e14296918d259607fc36592428d57426409f435797c604fa0f8ca830d564faa09fd52d03e204fc01192cb0d9607c409f802314ce0c7c9618a8327c10c7e985831e827f07c444b85fd276e04fc1ab91b50d964f2c541923f23550d5e2fe83272806169c2d991ab146a499a09fd26f027e53ba0f8ce6907b2087400887c3176e0044593902310de209443687430d962f14482890905560d5c5e384b90c9e1efc34686930b4a06cc0f847c395ea3b44734821d06ae1f0c415935b172235447f58b729da339a44bf93a10022473c1ec821d27f64ff481186cb10ce21b4437883d104a488472f83572041397e3a182ab0972193c3df90750d2616940d9865101be071445990ca912f397c44b8ed095ff4a2c9e548979cbe008c44b8afea36b27a41de8a40912f397c01193b7236a338c44b45f98bf227ea9b7ca5d077a27da72fc3d91cd2338c10e80110bb61bb4377886710ca1ff492b854928024dbc5ce898b164e242448292a9178a2e345af812d023a044c18d84d922ae397a9b7c5db07b239a492b8ce30dde219c41e882b10ca5024a069363264a48842d5928b008a2d5c58f898311d24dbaa06cce30dde219c9ad8b90a8130f6467186ef10ce4d6c5c3528b8b564a2aa00c01107b239a492b8ce30dde219c8e7935b1935495e3769256a7fb2c641db89e892ff254c1db897ea7f727ec1db8b5c9da3299ca968ed127c348fc8c64ed199c61bbc43288672596490c2d581ff1d8e3b441da8b5725162d62768ca5b14ba3b44527528b89a652049454a6794ce0ed45b153cd82fa2a6291fc617247d4f2e52d93c5877a27d28dac3270dd2092c1c191b519a12bfe57f91aaa77f338c96fc3fd25bd4ee64f983bd14b14ede53383bd14014ece5aa83b713e54e865b183b714014e66377886710564d6c9c5cd5116e50d5e30d83569ad702546b54e2b85f638aa9c4c3f50d6e1832308c6e70d7a184489242a9859a0aa41655383a1023994154c3090551361e20083fd132d2bd610e8ec686af0c44a8f8af4863f361c281431d81be4c949b19221008a4fec1fc835906ae0c7418f805321c54af695e8a58a7030264026518ba3162e5a9bed46704f5184620c8610827f0c94374838304960df409f8a371531430e861852ca6f3088c1a5536f8636198c9acc4db09b14d0e1ea9104a62b110c57e5207a40e2b02122c245262933b69d292610382025c2d1856f19d9473e8e78b5ea5532e749498b8c8b63008c8c644d98f7604b4849835d03c20b7c11d879b0e6616c426c87b6845f3b1c281822f25514c860d4912315d94c662de90c6a62b0a540fe4c8d8ae23232988c64d285131d63268c74a6072b041dd89fea603126434152ffa0f235d297dd229293e0332264c09709912bd657a827ca5f300b400c8b4f05220332976c24d0ad12cfe3638b3ea5d7135499051c3a38627fa47fc33511fd4b661938a949c130ed45ae4a579c12295a51fca3f076a0ecc51452d3a71229b289cc34b044644e2967c4e520662782966c6bf0656384a965cb19076a2902963c023189732746258a2aa58b281c1de8a6ca587296c1da8b56a57b0ed45aa52b186520d224e1c3b9138549a635e9268a55b397410e831120360b3413e827b071e432259fc6c90d962cfa4f8c3bb076627c2954c21b20394a9e112852ca537432413e52598de6219c3dc907f164d4926011924794d20ed45b2523f844a4b3274cc33f1d3128fe54e83b9147d48ee1669233a1920e5c141521b817e09245184bfb87f62fea90ac8a90c11484e0608314a413012c0d54aafa24206aa529c5031473138427186b093c70cb454a49cd939a28e44f18023076a2aba4f1c3bd13c527361dc83b3139a008c52946b1844e085401843418de6219c3fe87b90d620d02286c50d015d480e52f83bd13f148061c192328a6f1bac29b4ad795ae09328facd371c5a054c7694c638ae2318a5b8c96908f5266e2db8b7092d3130c26080cc92af03040ed408392ae266c0418968a3cf2b048f0c3b316c1474e53283b516c14746188869ea39f0edc4fe51cd86220a649a651c3877a29920fdc1fb0c8546d68da837c943b03042cc4117822e28728e0c4092a5146ee14a82c68bfb17f41de83b7149d46e61e880cca36b0c941b48346a1bb0cb486e83aaa35f149466251ab93fa0ef4531495d877625728c4cb6507662b1232ed18913f90ba637482e905d619728cbc33128f5465619683ab29a60e028c7c3c11c8919ee33d8679019946368c68b5e94ab29545af518d876a298a8c4c3bb157d29561d98abe91832954a1d44e789ce2302299d28509ca14cc8f75187a616461a299c54f28c214e4299841924f91d060968740a30f361c280418d831a06928c1c6710ce603328bec6712706126c8fb4d8f9b1e47da0fcc1f9054d18c631883808f971f2c1e5517984da499a578c4d715e145d63128ef6a2e7140c76384e309c208a410b8030993f163c64f516f86120c3c066516b80da) (q (ReplayFast.packedGroup 6 0x1bb4377886710561ff42a58113163e25ec5908a2326ca27a459381cb027e185c3ae41cb9642338c377886d10721bb459481b1038e2cb2089c0630dda338c37788670a9620ac089813f072e3e9c30b81cb0a2607e65c393651739072e4c193651315044e03186ed19c61bbc433854b10da1d0c41c882b02262e1c5cf93650b5e2e740fc8339044a08245d181310c96072c2f18f0d1e2610a413b8cf88413089430f92c883f3338c377886710564d945ce86ed072e081c55c8fa70c3e0ee44398a5c8227018c67186ef10ca201443688390226260c4c684d3023b16bc7b684110bce0d4c4a3411380c6338c377886510ce0824376854b10de1df440287bb10da20e43fe812d0a260bfc139826104da0ab43d784d31446251c02b8411121e27fc5688b7d1cca13e4089811d24ce0d245b090eb0d7e0c5c35c832b0f9e13640fc81451df113e664c84f88f5f2e3c0d88b92855b187c15642ff828e3a4a156c12d0dde2194402886710560ab44a3841126ca2f0a156cb8d171e16ac9e38655041b1cac5cb42098dda152c1cb8513130626344b584d30411072e2d781cb1b2e192c182813103c60ab407182ff0f5e08323a4c86510ce2e4c9458bc68a27051c3a4432192d60ee44b2423990ca219c5c78bc325162e7a11bc02314cd08262d78f2e840f2ae4100c3bb13ed072e2d78657046d018e10481cb00c62cfc377886d10721bb42898397135228d41008b2103621044596861f28e2107c7ca4201967e1bbc4b881110b5e21b441c886710562a8c46288c3154e28a420889a1264a008c1fc8201040e179c32b8a9d04721e6c39984db0642216a4b8c5af167e1bbc43687431072219c41e882b12e225cc9e386550e562cc24b9c83d10562cf49928d5103fe05545994971967e25cc99293631aa207fc0aa8970946b082459549a98412018c59445158442514a289c31f0395082610481cb063e4b1a1aeca5d07722ae2104c1cb00c62cfc377886710561bb428989fb072e0d7418881c7041216bc28a93c71352195439589948a2b2e749928d5103fe39945ba4209967e1bbc560820917850d763768063167e1bbc0e5851313f60e5c432880510da20e41ab831906ba3db426888730362104426b8991176204b428a856f0aca40cc82e81431cdd21ce5d1887b10e50d760318b3f0dde21b441c81cb0a261bb44fd835706320e5c43287bb0e8626345cf8bcf025a0d741198209178608848f0911316fa12cc34982fb297e0b324fdd30b22e5144e59f86ef10ca20143768df517422f3420885130a2a134426b856f175e1594819905d0286153474349a98dda15348ab874890f7365c852830490e716bc377886d0e8620e4325813113ce178c65281ff044210949708be8899f0b1c166901b297d0d5e55c8ac103622b120e5c1cb236a1bb42a681cb00c62cfc3778865100a133c93883bd14ba299452f835714c1133e4fd89f712a622fc93889f886af104464541cb80c61bb443d83110396088430f82cd255a48ca0e5c6ed03960e5c0ec854d1da621cc48283570b563b04a1084bc839721ec18882ab00c62cfc3778867107a1bb419c821d1cba0a1480d82cd219226a40ec854d099e2ca40e5872b1469072e75c8ec91d7e33a4169820b0396388259bc433166b1a8423944cf90f6087418886ed0a9a0ce40318e5d203626a49a98145050a2cfc3778867107a133c2d7862f0caa1cac0ec8a35132a395c5d34a358b5e39f4a6344cf8e562194814886d13fe2e7c5e18bb9131a2f4ca3f84cf0e12447a4d4c2cd21921a2415581d90a9a21cc75c8ec91d7e33a4169820b01b632c243dc6ed13520e5c43d8063167e3dcc7b382210dde21b441c8a25a606279e2d78d970c960c1414285e505f60b1411994be935321ec4cdc2211d8d21ee0318b3f0dde21b441c8af5133621ec51283bb1585266e37680630c4a2bd41cb8b3f0dde21b441c886710563dcc99281ff13364c0c5d1841113523e54119841f003a45724cdc6ef10ce20ac9b1886d0e8620e43d9930292e72d2c5a38b4903622cf24b8cb370f662cd2482cd7d176d227e5de8cfd132113fe20f83ed09fd21ee5e18bc703622e723d9c64b0f6604c2438c4210936468c239484da58e4f9a3e4c02525f11f0e2d9899a85d30b9c17447b98d923242287c6cf0a1d029e24180a6860f1aec183422fa61608ba3d2c02d12e11d1e0398db08e730e8465346ab85a61e92319c079229900260d98008814f06cc053430787e60c1a307d43f2285016ea1f805a8b931b744f34595a6821652296d43f229508d6a1f8b4e83631b4c307411b9722263ca5d8ba080c7018c376813f072e186c2a68fa682230ee452040639d56044409f86f510ca1eec436874310ce20343f7852d0bb608d41dc8ce304124e4452a898b173a2c9c5e3812d0c9e018c08d831921260d7416f81b124c62eac26b90828363063c5bd84b3194a1a4c3268d27179611ac44f8157886a2eaa031c12d12121bd4437877d10ca1eec92c833b109a424c438815703620b7c0f0806310f508266718867107a20ac43285ab264a35449108209258e07fc19d815510b62c744c08b7511c64d6211acabf0dea219c41e882b0b564c946a881ff258e2ad40aad0810c664f72088c13f0f9204fc56186f510ca1eec433882b0dda0e5c2ed8ce317aa37d45e2898f165624541fc831906ba) (ReplayFast.packedGroup 6 0x2edc43584d30b564c945bc866303fe2d740aa80228f9f1bbc432886721ca008c42685b125864a2c5ac83b514b91ece55b929315711e5e36586ef10ce20ac861455b8ae2156a3aec1ff1d8d180628280630d961bb43ae8b9b0c021ecc0e38b790f2e2ef4652864d17811ece58b822f24d636046b247978dde1cac5de8b1710ce20345bc84c5096649ac5d4845b09ae10d48178afb1f3118063008bb68ebb018c376875d0f2e1ebe09d872e8f2f018c3ae86cb0dde21bc41287970c022e742d88bcb0af644da3cbc6cb0dde21bc4128601173a2f2c6518b7a8ebb1d7458b872b0f2e08bc9358d8110991e5e36586ef10de2094436874310ce1fbc0c7814b0f2e239c5ba88e317021df632784b90f7e1a3434985a50afa1df23cbc6cb242212c40e081ab010211ac21a8503045e49ac55d84d1176212f43148ca48efb1944870475d8c022e743958bc7097253c49358baa8c031b2c3778867105616ac9218d5103fe140c763926b09a2138496384bd1b022ad22f3c3b912d5178e1dc8a5c8ae70c642f145138b4a41e40d990de89f3153c70942afa0b6093211bcedb0c02260a08dc17d1b15018e031811b1655083e42c8e648237018c107811b2369083e0318237041e04fc10e8b29165a42dc3258d9710da0a143a1934b058d08de1078063023604fc26c8b29164e42dc28993fc841f018c08d817b9d822a7a08dc06302ae0abc1078063023604fc10e817b165a2ca43638d97046e0a1484042af80c6055c1078063023604fc10e84d906221cac7328b1527322c9a11bcb1f164e21ac58e420f863e046a0abc0232595046e031811b0223044454f411b80c62a7c4bd811b02ad0836326828d1cc650b4604868c82af1bd4437882510da1d0c433882b164a2cb446888cf05560ecc2f38b19163a444c7f58b2682371bb41068b270b561bb46f181ff023613e2031c15700c64edc0ab8063055d04ae843920480c7055c11b820f02ae2f543658063025605ec5e2412b843a0c7c5c8886b16fe399471588e480c7055c561820f02ae263c031910106322eec1558bd5122a244c36586ef10de209443687430dda1cbc0cc87bf09722ebc09586930b4a15cc34645e799b612d4294952f03661a4ca6282d722bd083e1078157276e055c11b820f82ae083c157ca0107762b0c10e92672741083e0ab898f00c61bb4107813f0c360e5c56189171722047c718420f82ae1bb41068bc506221b2c3778867179a083c10e8e6516fe4f6c18f8b90841f1bb434084f882af055c10782af044a179c93385fc8d5f12e453845e782ae0abc2cac22524d2175a1bfcb73086a2e22182c97506fe2692157c20f27ce083c0ab86ed0442004427c86cb0dde21b441c8397144a3d9a107c6cb0bce1bbc436874310ce055c031820f027e0894117817b0b2a499c92391d31b2e0c1496982af264e293a2cac0230d96491c96191d30b5e192c81a8d970d1e10cc15794a5149e297c26a866282f70894964817b04e649d20bdc17b1de6025c2ca44cf897204c2107c84d0dda0e5c36585e70dde2194814886d1072219c41e87fd02ae171c03182210022133c17d87af0eba083c3be8ac5179e2f741d986af20da2a5c5b2477d93ce0a345e946af932243045d8420f8d961d7415586ed0a9e3c347d3827504ba34dc791803703c2083c3cb877d07320664155818f0e7a0cfc74c931f09ee511c35781548f5f14540ab477da312279c8f3475d9726279c5c745e782ae187c81f86ed02ae0834963434f96ae0a2452d420d8c3e088400892c909f1055e0ab834f02ae08342f38a63178e4b1c09f8bc31b2e0abc18245e386362ab2106c157041a0d3e2f391aa841b055c365820d027e1cac2f386ef10ce219441e902917862f2c96c918c841b4b1c0abc20d0d96018c2f3898b0dde219c436886510de1ff441c90290efa1d7409f8bc30b5e055c4fe811909fa0d3c5e586550f464bbc2f1835519310d3e10686cb0bce1bbc43387fd00c61d740ab89fd1316046427e821d027e13c437683fb16f635ac0ed89050a9e1cac8ba4157827e2f0c36586ef10ca40a4436883902ae2f2c32a87a325de0f04659834f1cb23d247b64157827e2f0c0ab872b178d055e81a887b08662deca5281568ebb1b2c37788670ffa262c55f865d023e4c7c52a924b1755179e9e1820c89f30e5c089420d8bce083452d92c300464f12106c5e709f204fc3658b8d171e1bbc433886d105620e43a19363041a1ecc5c9420d862251fc67a820c8bcf13e42f3813f063e46ac36586ef10ce20ac41e886d10721d0c432902926c617f48e187b3064e2a54422872b2589179e365813f0bce1b2c377831f178621bc41288652052219c41e8bb7120a169425c8bc71c821cac5e58a95239d144e39585128bcf1bbc433882b063e20f4910886f104a21b409f8e6927f625fc6a893b31cbe408472e92ad050a2cdc9074513864e219c415883d027e39749568285241e10cc6a88b3510ca40a4433883d170a2a545be44f9909a13e436586ef10ce20f44158b8d156e16ac99283bb03fe27d40aa938a89f3245c031411b8622186c91d41138622133a031c1131742046c44b8b3f02261bbc432880500c62e4444b8df5179a10444a3411b82261bd44338ac300c6046a26cc61f2559047626986cb02390d4e92185ab055b07fc0aa41cb85ce093a089cce300c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eec36586ef10da1d0c0a5818f122624544378825033a0c7625a85292a5e336c34994c505ae06cc87042038ffa2b420fcd52f096a336c29481b30d2615e416b90e0833304743658bbb0dde06640cecb7f013a41920ccc6cb023a1bb4031819921362e4443581c71789066608e8ba1023a2eec0cc8b7f0d961bbc43788250e561be45ec81c11d05066608e8bbb122a244c0c78063029606643958bd883331b2c377886f104a2194814857b223e321483b85a3078e0f14a6284b721bd04fe26a9082823b04fc422811c827f04fc0cc85fd033204fc8d586cb00c604743788867105641549924199827e018c0fc811c827f018c5f1811d909a047409f831d00c6052c101909b03321b2c46486ed0de2219c41e87fd1aea3d9c6d483ff06ae4c7c378886f104a21b43a184b90c9e214c34685a501be0b5c0ce88b71166144a1ffc4e522e21cbc371858f294a508c95a843308924d3c01893030b6638f20ccc3ff00c6047409f831d0406426c008819887ff04fc031811d063a0ffc201c1d321690ffe9b689dc87f300445c742ad8b560ab499241998d961bc4432819910f643945dc431d909a080c031811d0d96426c37681c71aea2324377886710ca40a46d4831d0e563fc41ab8f3109aa224ca4386290fa10d5e55d8353877627e218ec4e50e563fc418e878d0ade08142b2431d8caa00449814203840604fc18e86cb0cba2a0c464431d8d961bc4433831d21ca2eda18ec83d06a508e603e807913be0b220cccb93158a2ec40cc8bce8437499c9d941998b5e1354797413f80c608e4953884d00c608e409f86cb0dde21bc412886d0e86219c3fe87ef03320aac11c811d00c6052c66f8d75063a23241fd821b09f90c7666f8d750962018c29f8f8f0022088465e930328b213140989003086a2ec210dd10d09624844237819d06ad066611c85950d961bbc437882510ce1fbc4328239023a018c376831d033215cc10d833709aa1edc2d7801123cd0f361d98b54866f32bc55d421ba2e213943d281c70e5e1b8c2c794a524ca14ec650815d0356025c89e85d7240a086419b41998dda047411c81990d961bbc03188670fde21bc412831d0ffa086c5bc8acb1751086e36586ef10ce1fbc4378825063a086c55a8b77063213547b688c484371b2c377886f104a219c3fe87ef031e0aac0a5821a86af06cc740419983321eba18ed09b031e0aac0a58b8b156e23b45b983b316ae33b45c4837f221a12c4908857708d211ac1ff88d88473018c11c831d0f2e16c48d5431d895608e642686cb00c6080c11c865d119221ac66f423982961b2c377886f104a219c3fe87ef1056063c155885915062edc5bd821b8962484488683fb08de06cc74084fc8407018c84d811c83f31e5c2d8411ba252046c01841f1a666140c51c9452832b1bb40e3413f871e08ac1a5411d8406180436586ef10ce21b4432886f101a20e4402813f032a07c49b793cb0bfa17e493783271012047496291c324ce147c37085b3043641cc6ff8173225a480a0f8c13f0b2a080a0cac99b101a4dbc4cd85fd0bf249bc193926720e605cc896920303062c5c81b413f8d961bbc433882b080607e4300886504060d5c365820308061bbc433882b03f221b441c81950e9206c409f8238832b180420182030d960c7437788670ffa07c40ca8bb7255206741fc87e6832b1bbc437882510ca40a4433880d25162e2c64d8195079a2e243958b97223e15ec1e090790a5a12a4a184403840618042558403235512ae5f18062880716ac3ae8de286af2bfc8d5431d8de2219443389f713fa4a2c4fa42038c02018c0a58203063a1b2c377886d1072100c4ea8357077a004451544038d961bbc43287bb06325304377886f104a21b43a183bb1ae627dc45b877d14050c76300820308061b2c377886f104a21943dd886d0e8620e4433883d1056275455e8ab91196231c55f8ac5076e12e43df81b10c9e214c34685a5262215f406f86510eca1f2c18e44038d961bbc43287bb06325304377886f104a21b43a193e7077635cc1dc865d13ee22dc501907509721efc327865110a616942be90d68407080c36586ef08062af455c886520521cac7f88c85256e434a201c6cb0dde219481483bb1ae627dc39592b71fe22c0c98142038d961bbc43382030f66216c55f8a83156d080e36586ef10de2094433880d0406275455e8ab9032a49ac55d43f98af61cac5e542038d961bbc43287bb06325304814886710560eec6b9865d13ee22dc39585ab07f24d8c99282031fe212f4201911f0af612ac26d83c7078a4bfc25d90e290b7230c9fc47b38ffa19742d587b306320eec42d88c909a627da461c82b067e4c9244bc02f062226f48dd4859a7162e323e7c0111f35180630086cb00c61bbc43387fd101a1f3c42c8b8b17362b445bc84d30dda071c44b86f9210623949ee81d31752111426648598f9e230c872885900c5230e03187cf254e1b2c30086ef00c6052c436874310de20943e788c3109a238c5ba8ab9242229bc1d981c12a1d238e36586ef10ca2014436883910ce1ff4568811d118b00445be48c3831e1bb45c388eb11d2071c3be8b92912f008c439ce0914c12166953884c908b4a9c03147cf8d96180442287cf0dde219c0f8c7fd03e22e345ce8ad116f507c641581f12715211636586ef10ce20f44158b8b1736) (ReplayFast.packedGroup 6 0x5c40178d051306128c3d882f10cfa355434185f120a20bac90d82812a222a9a178c3ef0516128c3bb8e4b07da0fbc14584190bfe41442a38be305e11ec60b88e4b07da0a2c1ed87b100c619f4516841907270e4c53147b18f6225ce1128cc68f631ec45f1817105160fbc1f683470f971ae417847b193fa05c40178d05003a1ec410e915c8f6327f40b88e4b005e341400e84a30a9e457454994730f621f2c4b949fd82e217c4312428b80fe0fac89c417182e20a2c4fe8a398d3611ca4fec28b02e2260c39788c30cfa187436d867d266611cc89c84990b7a2bf2461d33327ba18a689c85c10a5e244a145c1710c521cb403f9139005e0a2c0b886291cba112c0318e4b07b628b446192a713fa293c34a894788023ee2461c17100fe44e422580631c9628b431483db0a9e3edc7e084250d2a1a6c7e6462980fe44e422584490cfa1cbc30e86db147105c6461872d02e10e4e2b284a50b3505c64618171130618a49bc83470d7e1af41fa930b072518a6461817113062bfc9869139005e00b400e894720a21c1431c8628928f392c4a393190a8d2bfe461861d02e2251a4f0c0bf01821a124a3c67d13c20d1a31cc67d1fb618e4061894693c31afc35e89e09187230c1a386bd17c605c4194872f1332018c51683db068e1af45f183291332018c95386951c9628d47dc4aa3898a2a8a553d47302ca06aa4f0c3f52a4a44e2461c9e1154e2bfc4614b2b8b822662581c5bd2711230e68c88c31c1d2bfe34b8aa306952a9e55389e1098a383a553c9e114531314506c28f04de0d2a4f0ce4b0a9d05c64c189e1068e05c43968be300fe44e400e802d093e2834514944d15fe2a9c33e4aff8d7200b457e8aa788a64312514c17113c2260c5f1872d00fe44e400e802d093e1874342867d017e114c443c0a3229d05c64f0834b093e221c55184c7219e01ac0b848879c9615144c189e1069607fc1a386b917c64a9c03f91391c960fc400e849f07b6221c5148aa715a21d7457dd27728d92b46a39816502be068c442853a954f32cc516918b08022c549704a298c361a6c5144887898a2a9c312873102be221a553c4c5145209bc25d4a2994521cc24f0d33f13c20d1a54eca9d174d2a8e147826f1c1d278603f91390d7227849668147005e2a9c24f83db15461314263869701e23462553c63b054d2a8e1478e0f219209d4131826f1cb636e452049e193c2260c442917a93c3392c4f08546953b2c841e18b5893c31ae403f913907e200b44f04a97985e30946154a938efa53741404a778d420a3a538cd4b1f7610ac7e74a638a8a165c2c28fd0946b28cc51a8c1a949f018c4594a398b7a41c498a41cb8506072c13f4a3587f610045fc4a3387fa10045f249fd93fa29da514c255198928962128fb894472d440968c4293fb0ed45b549e99fc64eca4f3cfc91a8e10a47e048c381e2230a4efc6db1ff9277630e872e936f032c9094983a67e260a4d4c8c3219203bc16649a58e5a153a4b8c327224a14bc4b849a1883a4e1493e80cb03f5267630d8e970b7653ac3328f3e92e7153c84b8d91133a002c4b9499d868e1ae435f9097125a230c1338255017e396ca718ef51481266e4c3857513112666968863e9307425c2fe4975830e2c024b9c4c50a9e19447e449718d7a244c8924965837a3a9a469c59711a5251e2e0857920be1a12489c44b0c8923de24e864291c7192c63a48d9a89e159a469c5851f49231622891f08b0b30142c28c5b0ae2311a461c049069522ce54983b516dd221e00e86bd0d721afc863853b110a1664224944c90f7153c6ca485b9b3639aa42ccc1707f62fd2273d1b709cd2116312835e906b3b1c2a748098aae35a23f3cdfd1a1d1d763f3875d084e10ac7df47e79f6a34fc2148fb089cf16ec27347d1898a1df2273cf1109ce00c2296c6d10a591f2ea85834a8f67131482e849508f2024c266479788023cca3becfe9201610ac6bb476999d633223aecd41084a3512327c4b30972193c5f946518ca226dc25989988e93417497492508b2b165467f4693829e39ba328c4b109722672327c2e517da12e45f346298d6e0fd2300d05d25d221d431f45f9a02a2ffc6168fdd18d516c67c88f711a6d165678e84291e410bfe17f8d76800f001c320457d8af2410c00385c120bd15e6320864300fe3f6a17fce4d029e0bfa2bbc5af0c9620d22b9cfa31a7614fe2158f888a5b19343b444bb910e12ec6ac8d348a3f131414745138a163e5a1afcd3b1f4610a47ca42e586be0b9226dc6bd07e912ae2558f8485130a2453b44bd89622ffa172cc3918da160c172435f91ee0d7c17244bba75a325a255cd37084e3e42235d2f3276110fe259842f87f610446bf41f9a7921bc20ccc83d085e28ca0abc32d1902446a08ecb79080a2e2a031c11d1656066408e806317c6055c8da4199833204744268b25153e0eec87289e8833307e4422819883f30474592817b023a21340fc86f510de20944698b1d153e2c7c1d98b1919da29bc59141f9833204740fc91b5133605ea0fcc11d00c6052c376818f2136071c37a886d10de233c4688b25163a2c845968743104a07e20ccc11d00c62c745938fe3163e426c9df411d823a06649db8199004604745338199823a10fc0cc806321b64e8221fc11d03323dca1ffc181296d067621f94a0833304740cc8bd500c6)) (q (ReplayFast.packedGroup 6 0x20405c8bcb170a2da459883b72046281c43387ef02f20054236908517a505e6202831f172d02e62ff8209062208741668e5d05264cac04188791c8a02e49fe8b2109b6507a05cc04f071e020c10485ff06224cac72e8293043a0b3443c8e450b3a42ac437882510ca1eec43387c10aea16042b786c520560e441ce828505560f6c34483390172063c04882b106360d6c1cf835902520b840bc87810f0a1e5439d83011e06082c7b482771a3d0ac65ac879916b502e60ec91cf01720edc18d89f9073e05cc45782b0817327b446f88dd038a3b1405c85a48b3b25fc4c2899b09b702443cc439d813a4ff481188652052221c43c902b1b8e15bc3248e250739108e4e08bc0841317fc0418423133a136c18f82088847020c2fe42b18a9e0fcc7db42098106013c1c883db0bfe0e3c211854f056209dc35089e6810739a42ff82090106008c041831f0b3a013c1c8838f0a9e2e545e4840124ce09b47f4459d810622cc58a86f310ce21cc2ce866b0d062c5437988670ffa2e345d5871517f62222341c82b26b62e3c6af8b728cd70c9c33585fe8b3b020c2ff804f0b3a499c111826d04ca216435385c115f6124c31f459da4de013c1c7882724ce118e9e6917a810722cc2ff87310b3a118c041459d864e167406586830f624ac2041c083009e02961c8875c8107020c46188b3162a1bcc433882b128d020e461804f071e076419387b3120a499c135826d014a17e40418db6918717fc39883270cd719ac0cf863b14711cc602783911186013c39885ff12e222cc027838f064e1ecc937839124ce084c111826511fe454c4ba48ff844649bc47f8a991fb603ea4bac54f12ea00b4a0a8d1892e345e40274947a386357c9dc48b39cd2251c4598022928f39a4459804f0722230e031875c9167013c2ff861b0cca53ac2dd8e8504a6499a443cb69076e281a439c3271e811c565c68bab0e2a2eda42cd267064e49bc54c817d16011f9e37888672356368c8e147b3a8c22c023d8d225033d1e9e5b383b714091da604d804c8ebb28141de8a6a8e6309ac93346878196093a341c0cb01464f4a31ccc9b13d2473a315ca23137d18264dd8401134d17fe02783910e5d17e63f38769197117562fc8a351fc916f6a0281ca89b749f44d0802f1655118e1128e048847462c65984011b490a262e18288882f519418a43f387fa10045b94393963a0f0c5aa42f192ae45da175d1fb08f10ac62a78fd2854f25dc54e8d9f29cd0a267ed863900fa15e2117c14902d1062e99c8df70acd044e10e832b12e24314a26404fa12e013a051c0cb07bd013e4c182b10226013c0518983045e0a249448e5d03164ab2144c983009e028c089822f005e0a9c03183db1c9640fc3968a2d11660e4c1448423128e0fca144c5451f6e0a247a7422f8b820bac31f9289255a0faca944113809e0bc44c1802f0226028c17582a700c608bc30f86230c360f6c72588b307260fcc20086a108e60fac7d8875d23a617841318f2a87e730a4611865518610e4e7dd8f530513100414442f1805e260c027811301460bac153822f0c3e188c30d806307b6392c4598a331f763d3454d91d30caa299a175c01d005a00bc4138b2b0af2114c17541138c36044a175c2a1017e221a117c61f0c46186c51694e71966392c773918a82e3448c2cd404f814605c44138983005e0924117804f07b617fc7be428998520a245b5428b952e308460f404f9306028c0b8882700c628b4544802f049208bc0274249843a4e0a027ccb329ce2d34924804f14cd08be05189dd084605c44c1882700c60f6c1178a2d1c9615147e9422f8b7a0bc414587b308e505c6124817107de08bc2ea8e4b05160fb401780a305d60fcc1c983db054e3ee47ec862b10b2100460f8a9687e74cfc26d42eb82e20fbc14580a30c7d09260b883ef045e260c725828b01460f6c20c84c50c7e018c124854505d5092620b84191c960fbc00e80290db64144304854704922f8c1a59121289a09549528168845f4cfc05181710516392c1f9846307da0f6c4c180a3045e2a2472584db098a0d2c137868289b7462c65984db0aca491c9cd88728d0729c42ffd24714ce192c8e944db969a4f641da924710e6299c95e941316b5118e1f7863e87e70fbc1ed84190c3a13142a2863f00c60bae51685f91f9105c60b882eb068d0d1635b86b507e90bae35f84da845f018c1ed8a2d0c4a1e9c11792a70a9e3f520b8c0a307e605c41788983003a00bc1758345072708745f189a903950d1626287311c1e51cca3742eb898a283437e817187e60bac0518063145a0f6c26281710f4e3f147e784251f750bae05185c10c7e13141758e4b08a610cc3988345043a2f8c4d44345898a25cc1ed83451f8628947e643459966462c5a68401076a4f644398eed16b50bae51486fd05d50bc630e8f6e85d725cc1f880a313060bac72584c50c4a1cc4707854f0a8a0d1c5f186b915a10bae2e081719c960bac0b8860685d7392c30b81711aae0d2a0b8c6b90dce0d142a28aa28147260c0b8828b0146230c51c850d08e5028e4c180a305634c2c89c40a3930605c4145802f07de392c17885ff0e5a00bca728e5d00c628b401794e507da007425183db027628d47d98f4d0726106454586872322028c1758fb51bbe3d9423182b114e917fea758999022708745f1811285e3) (q (ReplayFast.packedGroup 6 0x2d619380b506910d2e19582b19cd20ac2195c347014a0c7e105810b843a2f8c085431ba6e611e2052c0a5212e029418d804faa5a013a18dc0a5267e1ca41054301898a153c2ea42ff84aa0dda13ecc0b0822308a112d0410975051625c84b314110296052821d24ce08941c1800b028a1b8c1c7827d0b1e0bfca529265259d0bfe13e81450706327c005427d806e0e44052821d07060efc1a592c9063e0c02112c0a5043a499c11280a5262605141df8383071e23148b78358844b029410e8145077e0e0c005838f072200dc1a486bf0d7a0cac11287a7073a0d62112c391025700dc18f87a6814b09f41938145070604ac68180a4825704ac13e926704d60e0c00583bf071e0e4439582fe825709f49338225064e05141c1800b0636008c839812b030d0c6e1c1839104fa00dc93380b50eb90c065e48b2f17a22e0c5ca8b67176610142d486d506361354998412b89d204aa17fc54f0fa105161c1800b0e5600dc1c18391071e0efc17f821d06920cac0a2840685ff0c041df8383071e0e4401b82ff044a09f401180b507b1115e1c783910a9a461a211d3a311b5101e2a684070c563a4a203c4c50a9a405480543d98a960f62180c0a5043a499c1c1838f06920cac0a283bf03b20c0413888d687b328d47f443c3880a2aa21dfc38300161cac136839106921af41cfc5d70c490e4e2a78cb486970e441a3c0370f4d0bfe933827c856300dc3ae40a5806e029213ec391041700dc9bf40838c82190c2e08454806f020c99f808307b2018c00580370cde4c4c10e820b104e09f45728259059a026c88e427d8416020c1ec8063001600dc3378d9d0b761b84989821d04e609846c782cd01361844273420b81060f64031800b006e1e0c33795030dc24c4c10e80b915ca53e48be83eb011b023412c82cc811b19bca81911d011a017205cc7830b761b8433782611b1e1c4c8208e1b0b1e459494e8566806f020c99f834b01720e3c10580368173020c1ec80b88417020c10e810b9ad602747328309264206aa01bc2b101060f64031800b06961bb41c7821d1ad64c4c0ec80370dc61984763820b04e20c248b0926706921afc195810b0a9e13e477b8d771c9a3ad4807927d126a155c804420b810608741ec827d069500de04183d9071e076415886ed043a0aac19c83470a920e4c13882591e263bdc79d8d77006e082c06c82ff0f26268a1c9c08307b20d2c1c782b1043a09f66b59511203609f4166809b00d90d6610e82cd2a22406c94d434b81064cfc041821d24ce020c1ec800b0e560e4c1c78359063e020c1ec800b00c64c4c10e86ed06921afc35e832b06960c241878799073b1b8c8a782bf0c8a410427c434b810608741ec834a87271bb41ac838f063e15241c9827104e61f421c9c08307b20e3c10e835906970b34a888091012e406c8b582b185620d2a1adc44f0cea18fa1acc3470106087493382b10c710d2e3768624868f2bd404143018bf225fa158c08307b20ac2041c0832402020c158c97300c5084e6c68e0c82f3110432040fb8af201f47ed80fb0061020e041832502f20d1a0ccc131103a40d2094c5a90bc9044e34684a90331020e0bc80630dda020c109811302524c2c314423b99e65402089c0630dda020c0bc823b04260d2c985834726f2044a11dc4df263a018c376808302f244e41a385c108a61f2a109c0630dda020c2fe4179870605e403186ed010505e60bc831f0bf90826370866f23ee417422b41798706018c3768083231a1f549614129a31a4b0c7f192bc81731cac0054083a12e020c93380b500160034136826b24ce088c0ff8327250e02e497e8b8f131a2ee437a8fe316fa41948bd915726ee17e205cc327250e499c925926f00162eac5db8b271316408c4328805117e2e7445d8462816b088c1098327250e49bc005918726ea22ec2a64083a12e002c8da86cb24ce07fc3f3800d84da094c572400b809e0e442ff808300160894702806326fe002c2ff92bb09b1002e00580830bfe013c1c8806326fe39746bc828506224cac10e8bd7071e264c5168bc9165e2f7c5b38bbf0da20c6c1db8e430e8228143248655174a13245e886110691002e02785ff01060e44104821d06220b3405a8a2d19661bd443387ef0102002c5b483b712ee39945c28179002a11b484294e68017013c1c785ff01060e44104821d06224cac1668e5d016a28b4659842305260ce400583c327fa3994048839310c6108c2bd941f0f322a72005ca2d0846002c37a886f104a04a41558b1911be237405c83c5078e063c732873d077e0e4c3b281c9001904a6a62857f0f1900362d285a3096e003205ccb19078e0f1446e88df145a1b14659842300161bd4437882503b225dc0e293d7217a16949398a9d0ade1c24a538b5b1d96139431d924f246a0e4c435918a816b013c1c880b9177e02e42ff82090622087472e828505264cac0278083071e0b340408bb717822d74592890111fa26249fd80b51cca02445cd8b790f322ea418d86c510f240ac855835b10ce219409487c10fde1eec1cf83590aaa155c170866303ce11b42d485ad0476101c3d040b98bfe0824188821d1cba0a4c995804f0722020c1c780b913260b345978bdf16ce0c6c1db8741140a2e94732809117061e645d9917f165e371c4418825221902e604182090bfe0c4410e82cd073a) (ReplayFast.packedGroup 6 0x1cba104c0690e79042e33b86bb0ce90236031817b0dda171c39f909b0412027404681a90f060f3c085420982f6018c39f88e1162e426c93586630dc219bca8087830412088c1c882ed088e44847a246638e7e426c59f86f510ce20ac6b290a1240e12e44298663056e4a52331c66314551cfe031817b0dda171c39d809d011a54043c18293088e1602046c625011a01a439e8d9504d609c4732473da0961be2046c09d0556052c22f818f011a1cc41a3473b8dea219c9ad8f9a8e63059c37c47159e8a1b9c34143479a760d1c6ed4713830200da2a5d0330a951a062dd868083f7032c22386ad03f51b9e0be81a48d5b111c24c8472815f2784057469d8a9a36520dcc1b912ca393a0dcc1b5037239d2341c8270c820a7c0184681a306087233bc44d186918c65218630843b190431f949f043919d6226888d29ee0604813463990de2094436874310ce1fbc911831c8c5318e489445cfa8c2050419a83aa82f7002c0bd4353853203a4314859d0ce905ee03185cf02f64f9c6d48f5706a61a049814675866a26f21a9c2990a56026c04a859d00f2511411a9343017206b6223864282f7173c03183531b5206b40bd40e985321a7c295859d013608d405180e8835b3fc436586f110da1d0c9f38f6705321674236902b0d1e0f0417d922d035a0eb2236d3e70c92194ca48930286a71cac9f386750b9e11b46d48d7300c619dc1e08ff110f215d41a9467785321674a17922d075a1a740d6446d95561bc443290291b523fc455e8063157611b454f46758b9e018c9f386331b5119ce226870d09ca4db4927867308ee025489d84411a4119ce34d8d2112d119ae14c819e8cc7290452f8a6514ba198618c863b8b52354a31cc29f046918ce386808e8c632a345228a7b15e22a02315c6492921136e44984db26a1023e22680ad20d61aec047462985325244339819e8c23205ca6145cf8016173a193c32724aa14cc01681868bff4a5468a88288b9f337c10381ff07fa3dac2e745fd87fa173a10dc33306a9081e00581390cba081c0058cde840f002c10d82071b524f9c1fe951d1bf63dcc05088c8843735d49f38da904363f8c46480a11ee617f41e993e5050a0ff44318a851a9117f67b98ff10d8a4b7a27dc40509f517e6372866f0496088a2eac5bb2289086e2ea821b19bd1756005806327ce36a434f829901420bec4648405002a4c0ca80950308ba3fc432492d51ecd16fe17781788b7316a49ce45ad945e0ef44eb43558b861d3a013c027112d09162df824485bf0d5416f435b8b820d6a2d1c5070f710c1e24f83068b3b1704489459380162b122c0d30b155d091619982448aff01f4780454ba6723fe2047c08f202640422a4c6cf10a90b7e16f879c835b01ec4234193835a064a29bd0e728a103a6074863286b30d641dc937086b30d644e840a18142006400e926b0a661af40c392548a6702b46d78454833b20ac0ce44f9853248c48c1800688db371c44983c10c9250ba203cd5f221a12c41fe8d510aea15ec234915108590676202819c86870b5c39f41399ca604e20b6c59322dd04e6a29846d0afe13e4663854b06861bb42eb85d921e61aec35e85b7080e152415485330272153c2a2838922d21ab413190ba8273131429b841f027243241474139871204e48b481a102d9101e2eb85b721e617641e983b12252025c20382cc8aff331c2aac00b1099152e1c7846c8a93009c03c82a88a67175c2dc913d012e0aa2203c273080d13e60ca846c89cf4cec85184db8c92522a26cc00b1fe112de00588c888db0d0c00584b7198e3dcc6d493030dea219c432883d205211b49f282851b2e3d9a25bccbd065111b67b98ff11b52278c981446381960f7222bc019229d101e2eb85d904ba00e21ecc64d1f5d04f609e816c877f19447cf439d850a365a088c00b02210e4e0058c4a87230a7c9ba438f8dda1eba192c86d0e86219c3f7832487070eec4e14359877628f21a5c4b114150d1e42591c68687331c031432b8dce3cb2192c8490a5210cc192432980164f9a192c64924a10c7e31883aa8603024482c42b187f6422a0fec1fd0d810a769998fda83fb07f480e42498cde526211dd27d270a190a111c5bb1b1d087622380cc84172e0c5eb8435176504ae14e80cc8217540494e9164817319dc33a80cc801b1b5c00640a58c9610d47ef408d9aee222c6f7404f886a4d5a01bc44d297a15a435d8719111900368a088be801754b40058729014a002c3708037064e49bc84b9267043a0034136825320e6013c0be8a9923be4dcc581404f856200de02780a501720c940468383146e00dc48f9138817308ec01b80b9011a002c085858f0a66042c938820b043a20d2085c0a500161cac01b812b04160874008834906520d1c08582490601042e00580a50216088a046c08d009f0e44394804e847700dc5f1937e811b023401b80b9a67e4dfa046c347063e0d1c1c180a5006e02e418b834308ae2e545c1820b002202345e48bd7080a16ac597909f174902e691e820a811b02941c1800b0dc219bc8db9503044647dc05c95a108a2114c04642238cde3ab405c9502816b08ec57240a5814a29e4052872900150296a96832b1cd20cac1a5802306560294005834b064e4a1c8ab80b5006e499c111926f212e45ec135817d1fb62a64489835b074a4bec06483931325)))) (q (q (ReplayFast.packedGroup 6 0x26e420889ae80cf092c34e80670e52179c08b8457098a15ca08bc45704961a74131825d022e05d42a381b51ebd05d68ad81750dfa49c20bac4c50b2e222c1b088d50c9e0b9208bc25704ba098c12581d9098a045c2a391f5077d045e0ec8117299a4a7c20f8375246a24b4445411783b2045c34a8174822f131408b445788ae179e12d84c384aa547a22bc24b0d3a115c6138547048619d412582430d3a309c2a394570ed2407222bc25d04ae39940ec82630556092c11984570a8e16247698e2d23ea3c3469b8f5f120a17bc182804101b601942d487530ebd115e12b826304860bb444141178b2e076465493b5298e489c57589ab2992045a033c24b0d3a115c03384c3184e151c34e86df098a140c35f858b22c5130e2f3845784961ca434e40678bce019a141d4d10355019e14190c904961a7461385470486454c23d806705d50a0e125869d184e151c14186df184e092c12384c308ae140c011917b21ba1aec1d280068bcf098c12e88970a8e3d7c2f381b59c5a456c43d8e730f2206d40d781bb1d4a3b4c7bc81811e09179e0ec91f51c5a179c4a84283962e0764141926b0b2e21ac49689ab1f550a0e125841f048e0a0c18a80f706bd1abe3578a7282eb13149da834d195224b43288d351eba3c2c73880fd035e05d244bc24b0c4a1b7c12b82630486140c35f901d0b164f9c9c08893898a12ea445c597098a19444d58fa0910f126434241ed83da4df2441c04d22a51aae3558e2090f7165c7d289ab15d6047c4d68c13181a30523cac6b70f291e467398d37069a429c716879101fa4c1a252c4a522cd21ce01580190461123678e848d1e4921ae4b1814290c70c144b086530bdd043e0878ff490b312e49cb4855989a00c411685d890a71aec71e901c82d72b9c0b547a18dd61e82425cdf724b91d7e366875e908f15c49cb40af815e402a41ac4110561207613785d68ddf4a7ca66841f07da15921acc02306b10666377886d0e8606620c2c44d0309205e4b484768fcf185c2d9947128351f7e2bd87ca8fa321d42e847cb8b424a3c7ce47c98ca641ea22bc6df0a7a49ac04282311a02115a3dcca270f722c2a3e0c65318f11ee60908c1c8afb51942be47b1991e273a2c3c4d50b0d037606e8fde85d70bac26247a78002363415c8e1c8b83146c8d34179865a0c446cc9255053202442e0817889f30cb4916873d24aa0f442e084f9061e3d422e0c5c102fa3f6c4de80970a551e8619888b88f3f4dcc22d477d8dd20214125854d0efa47a2389c32f0e251e76a6988d88f331b7c3cac6bb0d7e23023c9d15b0f251a56a6986948f27092c9de93bb06ee1e164b38d828e431c849d8478389ae47623c0c3fd0fbe357a3bfc4df0a6d1df600c85010d7e50ea336c66d14760ed4558466d877219b23aec32d245916c6374824b0b6106c60d884ce8e9f15ec3bf4741a0ba11e20d8c81b03611cfe60184051861042e372810a897b405425e8c6a8e7b0cb41e9922c8e2b46e43e44027804e00c2389c2111ab5003e927888d015602f4007469b8a86414234ac4df11b118c612593ba8b7f1b1497845b18c3625e2264cb0d1585130e13f8283048e0c5482289b088971a9423b439191ca1a6c4134355852e152a176c09b22a50a7604b8456831b13146c386511fc9044e326811282d70f7416c410b87a63342042c02b065e090ca1d403786223662019c17b0216027415580370d12018c0c786ed00160c44264934d1b320a4c39583db02d6130426186a10b020e5c0368d3b1ec2376c7bd82d5006602120b5c10b11ca05ea085c2ed0726002c01b816b0dda042c1cb86a127523e9a085c03702d61a6c0bd8063006e05ac77486a1053a042c37a886509861304413841d06aa087435d83910a0606321c8c10b0d761ad42e194171d86276429d815d1e89063637685970a8a063480743558c7e190ca4f91210dce3d147ed42ed8e5600da14ec5bb1d2e1994a758715293e111c890416b82f6018c0b5835526d2002c01b82ed0e5651dc14e8c4a86ab112c23942ed80c600dc395817b02d64da41c98ee90d2a0bb214ecee9288a0e440cf418d95d60ee43188a7e82d705ac23d90c902d61bb42a7800b072e3af20b5c16b006e05ec39581d300164c2c9b48063006e1104413817b08f611cc0d084471896362c09583ac82d706340318037053a05ec0b58fa70efa01ac67b930b088105ae0318037053a186c0b5827704de098c34a88270b7d05ae0bd8f4500c60a74005933320fa11cc0b5844b20ba312c01885b1288a09b413083548b7f107c009418d806e1cac005933303190a760bd930b006e1bb42a2872b001606360bd8f45006e018c23990b90896312c3738629288a3b0c14f829d0b7e067a0b5c6e7031a05aa331c293269903ee35b8502811b05f41d74037801600da02fc44b006100de046817b0cc61bb403185c70e7a1c4c226805f246a1cbc01b879f0e3205fc14b80fa8e7b02340bd8663261a027403186ed0b8e1c4c397873d0b761e0c7ab866f0dc2112c22b8d9d00624074848473d8b8e1bb40bd8063011a198c3898397122e1a72389c09d072e21ec3978783088e06ac8bb88e48cef084433ac21f22a5198e39d808d00c605ec37a886d10de1d0c4128d651896428498684b90b4a1a340e086491e8a0bb6413839126ea00ac2bc42238e26042a046c6ed011a) (q (ReplayFast.packedGroup 6 0x3bc75d81258c6e131a077c95908e236ec0688cff02ca443a01dcf211c2a00ec0108f1b0856344467f87590ede3c8c79380ef04de049419f8efa81df385407e80ff1cc203bc74d425f9c2a008428385252a0e39820e6d4fd1e45064e70a80fd033600ec01093290ee6419c3b6825f0249022622f8e15001210cc23886371e3636ec3ac875b0eae01c4069876f0eea1e3c26680891d36148468395631cc2141c99440899c2a12a401080ff039a064c04484f121de0404730815f1349148670a87ad0ac6414c28385210f634ca473047ad9e3a015c0048f25091a06cc3b082cf21ed1a2e2498009098d18de70a845f08e234246dd45c18a0e142c15d94d31cc110de004849922150aee28582bb1e450c1e2158cfe8483057c8d64153a9fa3c920a1cf2905ae3c5a067c6a11e4d00f6396848e8043008475d814b00120772010c021007a3982010c15319fe033c0108f211e463c6c077cd0701d7109478e40219e4e033c03d815319fe052c004826f219209d477d8e151b763c5c03880d3033600848938f231e321d54683863723623c74792848d1e52015c0d988a6819f054c67f814b0012033c79140e58012033ea6791331e4a38540048f1b00863a6c0c8804921923bec6dd80d304823c7c79382751e2e00848938f190eaa05040a1938d0b823c74246830700ae2c1416b8f28807b053470a40099e463c9c42e80eb1e42030406785e70be23c6c28385250a3a1ec493e8e611e4a03bc07280ed1e3e3e0c45680531e2e36ec75d803d0eaa1f8440a800918de029c16886270e0e1eb478a40cf9e523c6c4358f2501d63c8424280cf085633fc07780e501da3c5c6dd8ebb0d16119c01e859f086d21ae0758f21090a217406780c129fa147478d8f1f083610ac03b8461005a007467f904b01de03949c68ebb1e2e36ec730803d05ae014c0d7910690bb03ac42acf211e3a20e62128f1a8f571a2482642bb82be398201ec03d04de3bea075c0eb01e236ec67f87ab238e03d475d80eb1b7603dc78b8e150e9a1d5c15d8d0a8f5703c407a87aa8f6b362470a47b199fe3c842158f1a8f573aec67f815382a6385206ec5ab013a11ec25480dc8f4f07fc70247a38cfa3eba3ccc1811ae113b6110813882ff05fc27694bc8cb7088c0114355859a0b1c04b8354872f0e5c4c642a98df23b9447287990cb602741108621262e313415488548cb7196c0e381d3013a0baa3ccc5b71c710aa683482a88cb71bbc24788e48cb3138427189bc8a6302444f290b48a27137c0c2450185220b22274c6d10aea3a721b5cfad0a2639e21b3c5310a7213a48c043638daa1b345a942618af6401212fc75b0772342a120c3e708ca17b49e780868467125c06641f5848207d40cf412980162b24362800b04b2097c129826104661bc4436886f107220943cc838906ce0d8c123836b0f3a1e8c561922f119625ac55f88c7119a04a4324865b0ca6196456286a709522af4a138abb0f4e2ab41da85a520ee07040d981c90e121ed428047a795b625a4103479d80162b023cccac100c648bc55f806304661b14378886d1072406c09486490c820b1c35e85c30f56312a109c7a704251e4e2a885968f2300c488d8a7c8efb1ec4a0347698a82182209ec54102791d7e0ec8e028bff19542ff469b80c64fc46cb467787164cda332c32d26f64652303c3950d3508b614c91bc843308b410c803083a303f40e8448b80ae01dc243876288ff0b4c710439793fe07145dc40fb8a06186c07d848b00c503ee2d885bb2a4a1994a75861b01f6267418886a709260e5c33b8e64872f131c86790b481f7002c2dd861b29d619943768033072e426c82e80fb0c0d0e5ea758e97072e3e9c4ef854d08fe4e4c28e92dc8ea734cc3a5cd390aae332a377c72d038d1aae1dd89ea815b495435e80ac8d3b0ecc58d46958d4a1ea2327c3bb1441136e4338865101a40a426d46098dba1c122f3c5f125d116261d192be8ae727840ee45019d8a399c0a88d1e81e703cc0d544c3a6e61152247d12322ed115e05f91c4881f50dc82343bf9c0e339c0a78e5486eb108420f80c12b510d8602880571a610636248848f1f2505d67aa8e1e80cf019c08b86ed0a9a3c8c1b0817502161cac0c691f5141d063689191771d7905d608b86ed0a9a019c79183610f2a0dd4376854d1c5a140443d8537031a05d21bac1170dda15340338f2306c207640ba43619f4e0d34864827504de37647af8f0d05a61aaa0c6c79d1e0a0dda0bace2d1da60d3469b8d890e961dc442e81751ce5045e03381170216063439587290a9a36a43be81b51f0a12ac75e8609092a45dc8fa418d822e1ca4395869c822f0d840c68116836b4324141418da0a2234c9388e2d12be063430d8792831b4144397411786c2019c0c688d3022e1bbc7c8418d8e5a1e6461385011c5a0634864827504de0a0ca3182cd12a106362808e2d10f606348ad81b50a6e0ddc8958f5e831b34dc716887b0aa20764431896f1da647d47d48935031a19f4752800f29a652121b0c54d00ce1e64a2b40678496019c376869d0e56019c376854d1f4e098c12e83611ebe14140da43618dda15347d3825d04c607642c48ed3081e3b4c7af8d371c5a1e440bad4d322623a92033c0670e56019c0ba831109861cb42a683111ebe234c9388e2d036a257a0bad39f00cd045e9388e2d04fa) (ReplayFast.packedGroup 6 0xa5401840d1816e1124222856300fe00ac00c83350c1e0ebc8858291012a2dc205bd339016e4ad499c856509d6033c04d8026819f11dc225850112d102de047800b049902c683083ae814f193406e408995ee140a043d1832921016629e860880af0aa4276404789aa136a021d35502520e02020c583175500f636381f90bc900ee04b82c8806b520c69e40218d8e0d8a004c03b19fe00d40438f1f00ee385401080091e3600f428380411e4a12242158f271e463c8429284951cc2133407e81bd01d61a8c87880db1e2d010601e80350a3a3c8a01ec0411e4200d401e841b07da10840048f271e461334281812480833c6c01d8306807b3c6c01d8cff006a12542158f2080773c8c01e80431d76021c70a802102ca43246dd8dd708ea002c01d896d031e065c0908e9b01de265a01ec03500863aec7918165207a269448b803c806b21540218ebb006a56bc791403580863aec00480350082141c791816503ae063c86480431d7636ec01e803a8083398402387730eda00d470a80fd00423c9c1378efb0082015c0c791d480af010c75d800903b501461d29454808f021c78f8f1d1cc2011c1f48487006a385407e805700ee00840998303020228541a68f251d363c64793826f1df60104028843d0fca1cd40f1929d1e290146004807b20ae021c94e9344806b014470a8cff006a011c73080fd010e3c7c78e83e9090e015c0218ebb00ee00842ca8f27016e3ca402c8f25037a0c0c8c987730ef6077c3f187d9087a104c31393450cae43c406d80d11e2e36ec15f930480b3010c4478eba80a3011c73080871e3e3c7424380431d76141c2858f250b2a10448c2905328d23c9c34485510e0e02dc0758c7f1e5205dc3f44047810e3c7c0288f211e3611946dd934700863aec02390491e4501460438f1f08c23c6a021cf1b008603546dd80a71e42167c07080871e3e12240d9807708c210ac67f90c9084a3c8c7938f1d02be09d41378e611e2e014c1a18f290bce097c2a0877b0ff21eac08640439e4602c478d80a70366021c78f8e150042040c0218dbb01a6119468481cd0eb21d543ab85710eea016407f932900a23c747308cff092a097c120404381ca3c8c05880a70366021c78f8e1500863c740a9848b0eea064c9a34043819e13c479180b1010e3c7c78d83e71c2a010c0538489036601dc0108009092a0224283852504be39843b9906700a603f43f187650e6e17a406c8f1719fe050c18684cc8207033c2788f23010e3c7c78d83e7014e12240818f1d01fe1f8c1fd843a8207021c78f84890012022412f87730fc6040c21d4089892a022426640ff8162021c78f80a7091206cc03b805702a61d82072c0cf010e3c7c78d83e7014e385474d8557054a1e1c3f583fb0bd9033e70a8f1b0086029c0438f1f0042033c74d80ff0322155c0728126839b119428b40cf9e4602c40438f1f1c2a029c24481b300ee002406784c5099a117c24a8f1d00ae054c3b187610eea1d5c68493471b76064e47885c10f61054e06c80df0f59049630c854481df358c28140e5927e0a92058c0ef19fe02c4004850701ca3c7481c82cf092a00a406640e5814e170428582bb01ca3c8a077c0610162141c04393471e4e125421085f10bea3ca48fb85f305c60b7478c87391e2902c60588e6101de3c8c9a382cf00121254292903900524722077c0b11cc21e3c00482d505a20b5c78c8f151e5201f48d840b181620b3c0438f1f1e360f9c70a8043014e12240d98077004203f499491930ee61f8c0778cff032636ec0a181251e2d050e02381df010e3c7c1338efb03c63c5415f92f50546117c313843c824b0b5416882d71e323c5421b8f2881df419c3a887b481d71a8c34b8142814f3c8c79280a71e3a131c79284970012033c26640d59c2a066c01d40a78a3a128405387290b35029e28e84a108360fb4281854481131cb42a240879e46021c06a8152810f029c6dd80871d7638540cd803b09263c8c3458089268d03560438ebb014e36ec70a819b0076124c791800920ba097c3b987570249029e06a84711e42021c75d81cd1e4a167c24180eb1e3a038422f8f1b1e4607a428380ef04be1fdc3bd842b097e206467f8689014e432438385410e5d07a60758636839b03ac0e68f1c81d7148406ac68b1e423c6c79180d503d2147407541e98d161dba06ac0871d761a2c79080e11c2a008479281b30b3e1a643c480ef01a903960728e6081ab1d6c78d4087810e36ec06a849308e2433a06acf211e363c8c2158cff02ca0352077cf1b1e461dc42128f1d0a3a097c79240d5810e43246dd40879e363c8c06a81e9010e3c7407784251e4103be0b2849322ee245c4d2408781aa3c8c28e8f25010e035c0778f20810f07a4791816506e6021a0f4c0d50a0e01c47918e150042002467f80d103d2065c74d934709360fac28e852515da3c9473082cf01fa06f487884911e52226c79341e999fe03449a380878076035470a8f1b00863c8c4ac851d08be3c9404391fd04bd03567918e1501aa3a6c0cb803b007a41749a3403d82ca00f42a640d580e23c8c70a802103d2398407e83cf1e4a06f43b790f5059e417478e848d0a1643c406880d50f5b33fc3c7cf1704ea3c9a3b7cf1b1e421d6e2128637a0ba3c720f4c10503d1148623884c790723c82077c49b0012417412f87730eae))) (q (ReplayFast.packedGroup 6 0x1cc03b817b0de2219c40684490f3223e4906856111d6135c48b88f2832b01441b381950f4e242408881c3117a002c0cb88b700de05e42244195922a0b94433883d244206521b3c367122a0ef40cac90900a2065c0ca88b6877b4c9493d922086cf24040cb88b700a20d9c4848111038622f400588cb0766237c196872b0f3248b449088f907823b821b3c43f1dca3352172c6f500a10a5e2b8901909ae1b4c208919880a310fc1dd8051116d08f645b8197877610fa05fc62b121d0146028891c80e3047c5c5405180a222f400583b91195014622280510e5a01c405f838080e342c4028c42300ee01c4209819700a20e346ea4051884601c403b819700ea371414c846500a215bc39687290b3208f424b88e71bd212d448c4051832e01dc03884231bd601d46e2829505321d1c02887291bc2104c232872d08d20a5c36e8541124206ac3848ded09460d9c6ea429788ca0b9414b83bd1201065e232841b0532065a20dc41308ca108c559846f0836121c0cbc7290c26116c2e481968837162420d8729014511be0388075071a370220dc4590986366436f86d90e45104e394846f08ca108c209841b1566162423884590986366436f872288e3108ca35441b874a0a640d1912308b1104e211846508de11c482080710002121c293845b08b2106c1f8849f224624849fa85c9034612241d3879f0db6243c80d8413135626b408f800b15d5122603880751b9637243848dc2890f01bc6cc942f093e45ba238c07300e201d43098885053236aa237c4230e5251ac211807100ee1d1c03a8dc5074a378414c84650e5a11a6038807700ea37146aa85991bda37ac3848297129d065e232872d1202065c473446588464984222444b81e60b22224ccd91195108e3948422886f495419a80fe88471cb404e8423086d0a5e0398077129224f44948297244642a43f68eaf12550ef603b83bd1246345c49344239202246404e8423088b237c1d9843f8016232a211c7990846239a21bc07700e2240421b87ed12324864473443791f2202c0398077248a24821dec07300ee01c490c83bd0fda517c49d423d80e624944a08945129208f449c429780e601dc038894f127a24dc90c922b2259065e490891900ee01c490c83bd0fda202c49940878122025c04e879902fa0a6434f8087052e065c2be4423922a0ef4490441b8a0649ac270845a882736fc6f885e11bc90fce08c896a877b01dc0388075249a4862088c17b00c600cc00a83f3077a104c08886cb02f60ff425886f110ce21bc3f7882508de484404081c10355104e0e1803314b205ec00a803300c60fce985811d0a050a7614c906b21fa190a08ec6bb09c6137c27082970a660a7401840158066018c08e83f316e62c7c1fe86cb096200543798b8f10ce21b43f7815308d242145c943f380660fcc42f411d8066047442f8b8a876b1e645bb8e91076a4062205cb5907d30ecc1e7c00b15710ef60058d64876b05cc21980ac85a3002c84742b78f322ddc2ba80470d7a12ba0e6d0ab10de20942bd910d10ca2014a07887905c61b1428781cd181e1efc2058d428387002c15b81c305564bda15bc2b7076a0ee40058aac856f0adc48b800b03860adc93583b915d621e41e082d11c820eaa168c2b707722af4935817315723a4455d42b783860aac00592f70c6a3e6a0e1c3b9079e0b4437a886f104a21b43a1800b0e0e0ef4155884d1196231c31383e9156a1cac2c98529063a336c694952f05ae53140e181c9056e1d9c97e861087d3002c1558c4b0dea21bc412886d0e8600cc372872b07a64f949f98593053e05f41f384a900bd0f9e34693350b41017e239847b0132017a1e7c00b05564f9a168c00b05a107b644881ec877f16bc8d984ce870f2c245778adf087e2b4a1c0c09d05d623921b9c423077d0d8e70c817b0cb90a5e01785c3052d0c0e03e8302852f0a5c181431f80625114a7d42cf859e00c2186c92d04810c1e88b81a685ff09ac17f405f80fe017a181c641142e191216eceb715790b461dc8abc82df05bc2d18c46859f061c0f742bb817e44d2157c05529b50a9653b8d188547107c210802f0d0d099613682650d4d03ae2d683b9139100368fc80eb0ab20032144c0c511521292058c1810161097e9928ac2848b2b8c62f423582fa16747ed823521fa190208bc6ed184e0e2c31081168483002c507422b8716002c29e8066842304cc6da41f984560e1a0f4c4111fe5077e25c87de83af200c35940e581ca2b5a09ec38d027907363648ccc8333084412240038ce2000a0cbc5bb0511064e31091ca83231b1c0cc41778b5e4c8a0a9c7430fe620bc9af83fd0b4e139a0a1d1b90eb904fe406813e826716a4329887d10fe220441588370e864ec469284250d1904a639487a2824f0c2c2804125a76220ac42888292052194c6da85f71f3a52a4347410d8ca64b52081c23713a90406326826081ff02e486640eb904622fa072c0b7055d037600583bb12d5036632985b910361a3206ac4111881034e02485d881a317642e885b70d61033e196831e816f002c05b865b27cd02de00580d301a21cac38680cf016e0354319872d013a0254395913b27fe018c70c40d59c7e02da069c0d10e561c34067809b01a6060c14a8291006225a4a1840d38ad61afca7d8df681a30c44068844900fe26f416682c70136) (q (ReplayFast.packedGroup 6 0xdfe18c8d5285fb1b643708bd10dc60bf41bf85450e921cac6218c5718d6049620886b50ae20a5c21981251fed0dfe17e86d90dc60c9c3708bd10dca0dfc6358b51188631ec3308c5686ff0dfc36c86e327be0c9c3708bd10dca1b0c35a8667292e151431f901b086653341db8411073a3cd47fd8b45073631721dbcb4106ce30fa1cec411052e425479a8c5116860e6e2ef840106324cc21bfc3270db21b845e886e50dc62e2c6058b3b1822198460d42fd8db21b8c19386e117a21b9417e8b8b18162cec608831906fe18ec60d437f9716302c60885710d12151413e874909723fdc2078ff285fb0bf437186d917490d9e18c85a91e5e43643fd833f09ed0bf617e86d90dc22f4419387c506ce3174154864e86cf1b643708bd10f8a0d9c7728c5086cf1b643708bd10ae221621a7c6b50d6e223438f924e864f002c36c8ac685fb1b640058d4e85ab32ec74888bf0f1653c2114c81d2395085e54391ca8423312409f8b8a82a3358474481511dd507e6062859a81cb02dc072824d26e6110c996941683db21948148867107a4c0c7f88a951ee506fe01e8b8f06ce0044099c355172604cc5b984bf021a2e5437a886d0e86219c41e8367007a2e3c5c681ed171614a4324800b156e0ecc5ab81bf29222e5c5c893e521ce0a141bf920e83db04cc25f810d172a1bd4433882b06ce00f45c786e911da27d410381ff076e4c942e58b5711922e442d3832d0452085c6ff8326837f0d9c01e8b8f06aa2e4c324864d073504ce005836702662e3401e83f882672adc1d98b5711920d545c9810d172a1bd4436874310ce20ac1b3803d171e239410784a903fe1a34992849a821b00f45c784bf06aa2e4c476800b0c3a1ca41c58c2704962e5c5c584b91f46423c33b832d277a0f042a48b87084614948d8860a807b0d9c1aa8b93007a194c5cb800b156e192c5c884c3097d00f60df803d171a12fc0868b95026607e48474133837e04345ca8355026600f45c685db097e084433e834f0c420e2c0f68f4a842304345ca803d03262e320dfc36702662e5c1aa803d171a2e4c0df92ef10fa220441e87431dca2e4434782fb007a2e341aa8b9328220a1491b41bf897e0cb41e0922d07522e4414285af0c5e20f4428821105aa06fa108c3550d1e2e4a0dfc4bf069a0e641aa8b9302662e5c19683c1245a2e442d783a9050a18bc41d88811f3a06fc1e487cd107a2144474813101c6120c22d410d82662e5c25f834d06aa2e4c47486f5205621b41e0874305a20e64196810d14b648b41d4839d172104364ed81bf021a507416a82fd090610341e441338e522e541aa8b930dea21b43a1868d06aa2e4c25c8b8a807b12fc1a68355172616a40058ab704222e5437a92fd077221b43a18133007a1a3c34680e308fe0b4c837413382662e5c0058ab706aa2e4c25f83b914b6192c5c884c38e7a3ffa108c4db02670d545c9813304223e741e084bf00162e2c2ba88c9211e32ac5c444bf86aa2e4c0a98b95163e12fc5c786d5171612e416884c3170e131c2b787c909b5130e1aa8b93171612e42618b8d02a62e5425f8b8f01b2136a263c4b706aa2e4c5c584b902a62e5425f8b8f25ba2e2426384db8e522e5a263c57529d9130e1b38153172a2c7c25f8b8f0daa0d545c984c3172e3b945c88b8b036212e43e48b8709d215bc38886dd1e7a2e22261d10902a7018c1b381531dca2e320a9c35502a62e4a25fc355172612fc5c684c3172a054e58f86cb00662dcc378886d02a6018a261c72900160d545c98b8b097212fc5c68b1f172e1b442618b9106aa2e4c55b83b914b60ecc5ab88c929221e643248b111711130e58f86d106aa2e4c25c85ab1c2e19342748fdf0ade15ec5c4843323de2e1a25fc00b0f9d126e324839ba9222e421aac72b06ce0d540ff84bf04422e321aacb8b172e130c2bd8b870aea2e242b7872d172a126c47683550736018c5c686eb027202dc94286ef23da4d821cdc49b172e33d45c8872d172a2e3c08890b710ce219441e9029288640ac1cd89e316ad0d56339820706aa231487f44c38e5a002c55b8b9509362e5c43c878d0782192467a942f1ffd12fe25f872d172912fe24d92fd171d126e005872b156e126c5c8908f08ba4d7224dcf9b0c4e2e5c0088b8d0b561cb45ca849b00c607fc30d824b0622548224dcde717290d3e1a78b90892f092c9bd94d32a0912362a2851e89170044426435986b2295a244c3fb064910363e6845a855f11a4206405180a20aba1a1c05106850836028820c863b014418e448780a2529a238c051142511be0288d1a88d30144399446580a21d8222dc0510ecd11260288876888b0144888443f80a2432a0b4c92d02d2264a211ca910a4a47ac305404180822f2a20dc4b915a9104e7058bdc877b171c11c436780163e6a172c729176908f608f8340832f146c57b419582c25182092c71f0c7d02fe36c800b0cda485c3be4077a3ba03c4ad4407580a20492039c13f229101be22386ad0c7d014621f8cd5047a065c0ca891900a201dc03a82e510ce219441e902900de24849298915088a1d741e0902b1b6a02fa037c2e510ce20f44068197032a2464028806f00e601dc0058449065a1cf49f290e7122a1a6c14a88f92442243c906890911d6214c9574197887e335419c805100c6065c7728908832f014446886cb00c6) (ReplayFast.packedGroup 6 0x2af202fc64d00bd03fe82e89430b7621d206ac30b0cc5017e41f887f0d5100c60de850b08890056395801500163d9c018805f002a02d60058f731b521a6c98140318dda005405a8030817309ac13b85d2816b00540058ee527cd017e05f805f0b6602e43378647049249444e983eb20ba02d414f832b0193089c2eb40b580be02e4064861701690326008805e8173017c005848a80bf0054005865d002a002c3ea88c88063002c1b180d527cd005608580630e561bb400a81530b6a174c7298030809b0ccc7114031847e0e7a00ac0150216018c018872b03d207bc0d2804d005a0d6c8bb805e809b00540f4803103de042c39580ff001617ac11880630b6a238437680bf22525114796871b0d821514a6c821d286645ea00ac10b03d203fc00a803102a6089ca264015821600540f480ff001604e49604031806201340a982270271013601881e90216018c05c804d1e8902e604c817d030201ec9b4920908f2032487a80b9293e0f5410e86bd189d00c60f4817d00f6042c03180bf1fb6080c34180b9012600c2101c2030216018c03d81e902fa3f6c0c0872b02a61ac426291cb045209b411a83a7044a469211ac72b0216018c37680bf1176477c2464153821600540f480ff02a5080e0f4810b002a03fc031800b04064b02018c17d00f608d414f83a7063600c2101c07b02fa3f6c2eb40ff80c602b614c820305963664187821f01fe02b403f843681ff0a6410182cb043e3664187807b01fd080e03c8091012e10dc07fc17d01fd07a61c9805702160054092c00b14a9042e39581e904060f4c39e90e70dea21bc412886d0e8602fc005810b17520a5c57c410b83d2080c39e93f302e6042c16083b10dea219c00582b10ade35946b3812522a90b060058f9b2582070c7f18a58856320342ae84d51f3501360d0804d00d25342085c1e927ca527c15881392396095c136810a856316d41d8806f019a024c06481aa8407080c00582dd21ca312a101c00b04060b4400582b105ba07a405f8fe314aa1bd4437882510da1d0c0059189096a54bc29483e7038219241eb949925ce0b040d542b1801604e413e42118016080a0f4c1e9041f015c2aa41e98aaa1bd4437882510da1d0c433880d017e002c39581e927ca0f4c9f990e7050a05cc108820f17ee2edc1f384b516f5083e0df820f0dea219c41e880d00162af45618fe3159e510c97186490ade482c566420f8dea219c3fe819d041e2dfc98f833f2061084600585550e5607a487383d30dea21bc412886d0e86219c10882b117261ff441593ef26ca314a158c0bf26b60a5c5c542118016155439581e921ce0f4c37a886f104a21b43a18867017e08445e3829789720f9a0f4c1e9231109f652a908f1fc6080a107d35b175507a637a886d0e86423c52a8fe303d207fc1078203879a2ad20f4c6f510ce20ac12f9325220106c60058aba82a7002c9604125812602e206ac73d1b5102fe05f86e502a61b9405f80150dc21b8c00580d503621a240f48125070e2c1a092c0bf0dca00540f48bb7017e1b9400a80d503d21b0c3798867101a1ff43718203024a2222101c0bf0dca00540f483bb07661b8c1018c3316da485c50d4203817e1b9400a81e90d861bcc43380d504062dea0f4c00b0d8602fc0d886f301aa1b940f48abd00c6122455a41e981aa02fc36181b10de621943dd8867101a1ff437280630dc607a427b902d024209f41d983b9067a0ac414b94c10c723b9453042b196f227cc5aa83b514b10a5e4678639164909f65cd8b7511de18e20f4c13903fe134c1a084f317360c945ba41b18dc607a40d884d30e562e8a0f4c72b0b2506c605f86e5002a03540d886e50dc610e43fe84f702421cac5d88a030766485c5b241b18dca1b8c36181b10e5604e42c981ff0de60d041dd8865100a0ecc5de8ba305aa2cb20d8c4d50dc61b0c37988670ffa203427a8bb7024b2dec5ce857121da406206ac6e5017e018c1a780150dc61b0c06a86f310ce21bc4068825024a48740d8855b173906c637280bf002a2eaa092c6b50bae1b9405f806323961b8437186d90d6a15143a4822904da12aa06ac0bf0dca049400586b501a9049600a8bb681ab38e46b240bf81aa049436c86b5017e38e45e44125824a06c419386d90dc22f4437186c306ce134c5d241b181aa0c9c36c86e50d56485c34e41258db22e5206ac6d90dc61ad438393df036203548278c0b186e2fac1fd8a6f09ea3104400872b0fe61d0c2738c4281ab06c436c86e117a21b9436180d516762d145a18b390ae220d206ac1b10db21b845e881e901aa04943c08bee824b1b643708bd101aa16a40f4837f064d03560f481b10db21b8c9ef80d51822306c5f285710db21b845e886e30d8609f414b90b3191a10cc4038c2928fa208466d8c2c81ab07a40d886d90dc22f4406a8bef096210ba06ac6d917921b6419381e90ae20c640d886e30dc22f4436181251aa616bc5fe80d5056104960f486d90dc22f4437185450e9204920f4c32703621b6437193df0dc22f443618b8b17e20bf42d485af18ba319c39585450e92131425e81e885fb0c641fd933083630bf436c86e3064e1b845e886e50d8606c4395839a83634f7c0d88c3b168a319c20883190aed06c69ef81b11682310418c83be836312e40d88c29108e31521cdcc8718d62d446218c570b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x70e26b909d0da642320d8d3a500b102be5e385151725029613985d881133e1c7c085571d3d020e044872d05a2020c5d08089038602945ce85ab174602bc0d88b7483871ca45d340839746070c0578b7511ea2e6c25a83e916b20a643cc80ad09f22e9c5908083284a1b4435e86410c9241ea052c1c31dca0b4420580af16ea2e8c5cd84b5174202247f68b9f0b5e133c32580a510a23f7c02c883d086618bc14280b0815f02bc0e1ca5d07720f3a057c0af173a0aa416840af815e2e9c04488f500162ae41d983b907762d6452e89f70e5a2e8c09880a7174104c604e82990a56366427c859d043e0c24a22866a815f1ca4044c00b157208040058ab9026202245ce82a90bc502260448131015e219c41e882b00162ae41dc8a5d07660ab45ac8ba1239a1cba044c13100162ae45d28089130a0ee452e84030e560e02098c0af10da1d0c433800b15722e9447a8b750386072416a8ba705ba2e7409c8b170fce1cac5cf8ba3076612cc5ac813107a62e84113862885bb20ac6af8d51173e17e45d042d5815e21bc412886d0fba219c3f7882b05aa2e742038b9a85ab1c1c5d281c3039202bc436874302761f9c5d194ad173d070e0058ab9174a06fc00a8ba7243e0ee40e18b9c815f1bd45d2408985a20b545ce8089037e00542df840b0dea219c9ed8b750ffa2a0c9f780af1741022616a808917390b56168800b15720ee40e1c05714b9022637683cf174a0b440a588f50386044452e808917420ecc5ac829902a6112a044cba502221bd4437882510ca40a4436874310ce20f441581c314ba2e6c16888ef0b564c940ff83e902aa2d645ba8089174603ec3958b9f13c62e9a044ccdb0a5234a424882d701110b464fb800b07762ae210ec32d0046027439786e521ce0872160ceff0eba0a640a1905711ed0ade08f83e106810ac6110818684471d0424a915883d7042c1dd8145828a0d2c50f41c9830e0364031951514a5061e0318cc701b1043603180d90c3e472c06c40eb897216d4a8a90ab20ee2a3c4368a3f0ade15d42bd874300b21a342a5864901d650ac195920681b3044406c810d122e2e72086cb270d962edc3798865100a219c40680d900c60434099d26b00b104362b884d7203242cc3df8433178653ac5e340d980161bb400a8063171a0d8c9608a550f32036402c8867027e1ff45658b7a81b342ac4e340af84460162044ccdb2a5e07240d9843e810f07ac17a4059810e01643968bb101122eb405787290e021bf45da8653239604a2057c08700b21cb45d88089175a2ea425c8729176a194c0ef8b990dba4f8c39486ff015e215a044c0590016004494c405980b204cc5d884b91751016602c8133176101665d581871732021c3948bb500b2502c08687971751016606c8bad010e1ca4158810d00b22c8c5cc8987025a2ed404380890c3a2ea42cb94251d29061e5d58087030e0434158c087080203645d6861d1f121c047f44187a152021a06cc0870e522ed406c8187056e2e6202cc2b11732021c3968bb100b22eb45d481df05c90ac6043872d176201645d68ba909720ac461386211756061c15bd0a902190ac6043838b0e5a2ec45d484b900b22eb40058abb0a8214f44c3810d023e061c5d586211c61061e04382e501d310042fb4059810e01647f68baa80b3021c2778ba9010e171c00580e909720ac45cc8187021a181c02c42b18b8e002c55d808701d20e2c62c898700b20434200811f1c4d075e0a98d98833f134c0eb939481070a641d4819f01460bdc04141b18c9a52ca099c72d010d016630e838b261a0164033408782662ed439580868267021c0748707026604ec5d541339766044409983b9036104ce0058337010e297c65e8132833302740938eff102d04ce1968bb30dea21948148867107a066454a8bad175606645d986f510ce20f4415808701d203ec15681332a1a2dda0ccc0e903322ecc38380870276297c0e18baa853f027406a933d0b024ea4282419983322ecc0748917175e2e645d48e4513f60f0455d875d195d06660cc8bb30dea021c074829f17562ebc5ad81bf175247347f182b6853f0ecc0d841999766015c0744087976603a40cc805703322ecc04386f510ce20f441580e917562ebc6a882ad16ed0a5e12586e90cc906669ea81b0810f2ec414b8bb303320a7c15890ab10ce06c41dc8a5f058200cc5bb8087033a40ac3de8879026619245d6891729220ecc88c4087964623ec3838bb30782021c89f42c181d206c41dc8a5f11f613e465742b180162aec0748bb50772297c0568cae853f0a5c5d5419983fe0a7c5d98297036223ec5d592fd07722eb46578a5f033219d214fcbb3002a2ed43628297001603a447d8bab157606fc97083b925fa101452f8caf175a2ddc27c8352852f002c5d980e900ae4a62146d0ab10ca40a443687430d8a4a0c146923915ba0f1c1e2848682570cb48dc812b0751061e3cb82e481d3002c1ab40ab8eba0a6429983d1005a46f2026c5c300560a7c02680ab030d021e0318299075a03a42958087040d072607181c90b490a4e0538022849303c4823423f9716255455e40b381e202ca118c2310caa192c63e423598e2238c63942318f8231da112c29328ca0b22039c57500e5087618d8d80840720fc0f4c4d5120d054e04880970eba0cb48dc92551b5e05f47ed410b8836) (q (ReplayFast.packedGroup 6 0x10408883b3008e001c5af890b01b201960bc84f8808304441d980150016001c5af8bcb178a018c19686c521560e244338865107a40a454a8bc304964cdc60383c1173a21e4941856f008221845e34047828601941a6811106321b2c00a800b07720ecc37988650f7653040238359023a0a3408689cc808f0194365811106321bcc43287bb29820d340c381ff047a011c1dc83bb0016359452c810d0c724282023c0650d961bcc088834d0276005496b85b510ca40a40c38227042a002c0548059008e3592054d515109501962aa813b198e04440758143027e1b1409d81ff0682048c08a86f510ce0adc2da88650dda472c114821704da095c00480651f0a153c2a28c071939019602a84f307ee079c23482af0e9a02a416980651a39050e9ae811081d704ec0c38227042a0054088800b0dda050c1dc8a3f149a291401181c701d6292a0a1c383022104fe00a92d70223044400580070cba04440058da90286088437a88652052219c41e82b1002204fc0058cc7065a2b0c54a8ac082870444194413f802a1364088c015022204fc005805725ed044609f800b0222164c55e8a1100b2050c2b781551f7a2b0a0aac5b5019243cc2a541438016164c55e86c50f7d04960038124827f002c0038abe8223002c00a800702222afa09dc00b000e4b0208ecac313960ee40118a5082231bb409d40fb90d2001c2ba812f1fde12bc07d891717d210d461e40fb982e10d45f040ef800e02dc03180590dea0cb40cc886710d210cc072813f1fde33ec60e40d5800e2eda047c0150e7a072202fc65f00b1001e003805f0dea219c415808f040e07fc2fe408f8402050c0ff931701aa080404780ef0d6e1afc08886bb0596025c80e824303f903be100808f01aa1afc142811d0692050c02f81110dea023c06a84df00b2080400380fb10ce20f443284dd0d7e13440aa85ab0b522b0c1d99101010603bc09783d317b1055698d8ac30676020c36487b682871bd4433882b0bfa017a08ec07d0cb103ee26f84e10d760c0c08e40ef979a0a5c5b140d58a06023a02fc0d5000e023c100891701de03ec03186f5065a219c4368869105620340a1932500be07fc1038b8527e6439c0b9805920ea19246b3856f213a2dd20a1c00716fe03ee07782010d121bb4088873d0e5d03be04780070402050c0aa80ef02f6081c37a891703fe219c4159325170a2dd45bf8b79231e1d72077c0071702023c48b81550286001c07d8b7901062e145be940f01de19540bf41558286023c0038155122e055c07d8b8516ea2df4855886520522de42bd870b24d605fe5bc81cd00b1055e0038b8082ab05ec003808f02861bd44378825122e2e145aa89f316ea0ecc55a838513024f5c5bc4143800e1cac5c040ef89be514206ac0070421017e362805e812b492c02c4007800e023e37a886726b606fa019c0951cc9001e10080070066023c067809d01a9023e0038201011e4d3414890b0811f080400380331dfe023c0778b1724d6140c8d484e301360b3a077c201000e0b34163809b052a044a06ac32d019e0afc07783ae819f11e423d84930d29025647280f70d4a0e02003c0070dea219c41e882b0402025406785ab264a07fc0aa8d5c819f023c8808006812b0eec003408f806608040478311012a368405a4095840200cc37a8867000e02540ff808f019e16c441580d482274ccc8a940d5a52a27c2067c0d52161023e04a8201043e00cc38986f510ce07fc415808f0b96169c067809d044a42c2067c6f510ce001c587840107660eec4f788b122a5023e01986f510ce001c04a81ff161e100419c82011dfe0cb4047925509f2409428188c8812b00cc10080cf012a044c77f804d05da14aa089c007067236a404ac201012a001c19c809d0a560b448c440cf812a003a05aceff08ba0a640a182c10b3a08ec22386690982129a04ac007067208041888e6523a236a2021cda9262e0cb404781ec801f005488a400780661bd4433882b0016001c12f81ff107a2b0c10085ab02aa003c02c80431b520cb47f881ed0dd2092c06783c11dc22af2021c6f510ce20ac005825f03fe20f456182010b5605546d48015122e0cb439593f307a6164c24b80b4801f003c9358014801f1bd4433800b000e2b0c4368743001e02dc2c981131591003e00586f510ce20ac003825f03fe20f456182010b5605546d44007801600cc37a886f104a0804389817f000e16c4116872b012a023c2268673157a003c00c809b0a26061423b84d109521d142d08ae90af62b62007c44d02ae37dca5e8565001e47b485786b500850256019800704020c44005817f045a1cac14f829927fe36648de80950e2a11040d6429f801605fc6d4422d877a0802003c17f001600cc0038eff1b51001e005817f006636a42c986f510da1d0c433882b04020a6419693ff075e023c39e859d045a409400c85d5000e169c2e581ff058e0bec347846d1fe105fe100800b0dea219c2e386ed05a2164c11c829f05aa05fc02c813f06a90b561888e65072226f2168c201013a00cc22f82ab0b8e1bb434482d1002a245c2fc85050a9a1894398820902960d1a168c68922290ab62b2805884e722bc02c420180161cec48b811100164f9c625835d04021dfc02c4201801635940888c4b04024fdc7484201a5ee312c0888d650dea0cb42ba88a50645) (ReplayFast.packedGroup 6 0x159c02c40e78ad20162072c56b00b1034e2b68058818f113402c40b78b22016205ac58d00b102c60c08058815713ac02c40a189ca0162040c0e30101015e0f98056813701ec1194081890a0d0a02bc24303e9013e3958186809b3d0c94b9282809703c4069403d8016044201bc58f00b100c68f28168804f1cac018802700160642013c031122e039c3958e9702f200dc77f832d075e3b940b980070b52009c6cc852b062643fc0ff84410c8610cc2288059024a157c667880e804f039c018872b007a00dc19683af1dfe054c050804d009602f402792350306114c013404f80621cac073803d006e3bfc0a98509015500de07380310e5600f40518aa5006e01343cc829d23421152026ce37014100f6395803d016a47340268127217e0432026c04d0136044a01ec313255500c60738ce50e56002c05b80e7078200c4a3a80651d2e05e400385a903fe1b34064803d080a173408688290f3240a408e870e806307fc00580b701ce00c41e080a9197a001c086804f02f2015c0b98181018e016202bc0a900ae019409d90d080af16ac0588433034e4344040805702864d5a027c0b700160434073804f030202c41d79265065a186c524404f816e07fc0548cbd000e01640278173018f04fc06484d50785013e005810d01ce00c41d7804f012e068a046c3350119013e02c80a9001632f400385ab047207fc05b80e707820c5c19694450622186c1648081009e031c20c8a48818f016409280c702de4c22027c5ab00ae050c02740b7801602dc0738031021a478c9a685890d4a0392073c00b021a039c02c800b02360e940188123034d039e14c80e70236002c08685510e0e061c08a411b874a00c408d40e780620e94073811ba3c60362073c00b01ce0e94018811b021a048e14c83a1052a0e94177807d07fe1cac3d28091012e4bb418f8dff2276127425083448237069c08640e78016043414c800b0e56061c0914031862200c4073872b1e09039e06c811b05920e948bd803180620e24073411b81ce0f441e9803101b2002c9958cbd012243ec0a981a1012e07740548187237e058c0b382950236001c14784a1031604fc99780588237125415240e78062036439583df01460bdc177934d058e433c13240318062036e0058156806300c406cc00b021900c69958031078203641ea82f705de0f4409386a7058e00ec65e81a103fe07bc003811b0c3600b40bc8579015217fc03240d98062036c0ee912301ce1cac6cc82c907422a940058cbd030e039406c8a1d017a0ffc9b340d98152093475180d881b74cac890872b0146075c018932b212e074c3958cbd2242028c19680e501b602a40c38155033233c406cc059000e04bc7c08f870aa610d49f580d88333128425d415586ca081206dd32b0062534484b91210e56028c19680db01cb473407289b481b7534465e81650a0a04bc7c2403181ea07740ed932b03321cac0188ae102ca036c4b4823321ee4644678853902a9036e177934d08ad00c601882f30d420a02018c0f503b606643959097197a4cac6448969046643dc06683df08fa0d3401881870532190a018c0f5232204bc7ac8f7f1f163e1c2558d2f05ae56bc06d8e6d1c4e03f4018419981ea076c395924108c64d348674191821a061e48b818702ae02dc2cb824d27b9061e48b8cbd000e03240778083030b02a41fe81d5026505fe669805882f700440bc4007800e2f220b4c00702d105be003816e82f3001c5e84157800e35320aac00711a5050e003873e827f001c5ca413b800e082a09cc007097904be0038a34824b001c2c24123800e37e2063c007018d0476003917e822b001c4d94111800e353a086c0071c3103ee0038c3a81df001c5df40eb800e2f6a06cc00717c903560038bea8193001c5c140af800e2b1a054c00717ad023e0038b2e80cb001c5ef4057800e300a00ac3a52481003e7548fd70aae3f1a003c015001e13c400580070cba4f9c1108011197a3b9409c9303015e06447b94047a0660162021c2310469010626f8058802b003c0e4800b002a0104372804300ae514ca8a85b50192085480e80a88087010400a800b000e04ec0478a54808301041c781248083005400781c91dd2019402084e309c204ec35894528083140c0074015841e003c00a84df0392002c0038a55122e14da00ac0590082005400781c90016015c77f8c4a8083003c0e4800b0082015ca298215044e407402180470153312c031c32d0d81011e0208057001e072437a88652052219c41e800b0d721b94374920718964bdc54a928080871424007404180b20056003800f03921bd40058a55122e0cb45ce812f002a05cc9f98bca802b003c0038917173a3a445db400f801e011c02b84b7008e003c02082210dea219c3fe813900ae0ac40088111002a002c08f931f00860162020c047001e1bd4432902910da1d0c02b80410556044400a80630776136444a820d008e003c02b804102220eec772895a80c7003c0238057197a01044ae8110801f0104003898b0016001c031800f0cb9018e00a80071795003e023800702221b1400781250f3201648608b8c801f42ac433800b001e09f403180412156035419680fb0129003e02080470222005404e800f06224d3473281ab03fe466c15b90e901de2e2a020c047002a1bb40208cbd0e5d010600580070cba))) (q (ReplayFast.packedGroup 6 0x42c3e98eee81d70e2c0034091860a024206dc72d000d017e02f84c4808f011c07340d9880211aa06ac6cd0d9e2e7a064c621000d02fe218926d0fb502de02f84c8816b15d405040af89721f2a056c0070dba15bc2ba853b24fa0ab2038c071157902ae2c18575143102a60158873039502263948006803f046c31e842b003d011e0238088812f02c41d5409183b2227c701408f85e208ba023c753084e011a037c61d000d01963118006807b10442c18150800f00f400380da80bf15bc2ba805e809f10a43498e28809b1d4c21480479f263a842ab8f8c80770e3469d8f390e5a0e343b4803b0a7e3e8a01dc223098900de5cf858318c500c6428884f107a40a40264007800e0362013c7b3020e0502010cf75084e3dda00fceb3201a155c803401b82e6330405840119fb601ba003c0210e56006c01393e5052a0a149f980b11dfe013c0088007003e19246b3856f00ca00c404b91528063004400380210e56013c00d93f301624f941428027003e19246b3856f00ca0a5477f8031003a454a018c01b1dfe00841e993e5052a44a49f9817d137a006c01093f3004e4f94142801f0c92359c0588011000e1cac027856f00ca245c0e784a105223bfc1e982cd21f203cc14b838900d22112013c0210036013c313872b0439006e010801b0062027438b803700f605f41d283a3004d00de74580318042006c38e8021009e002c057872b002200c401b80b100b2049c02380ab00fe496c18f4037800e032421a80eb01de06fc26a840510921fc441687ff192a0cfc27d40318022001c027800b015e245c0bf808f01de15c4041401ba87e0044003804f00421cac00d8291006e0af415f8033007600c42b780a90122019405840918042006c01b943f05220afc15e8033007600c42b78011000e013c00580af012205b404740a98ade013c010800b015e00440038917011e02c4048c0b7060d00ee00d8285006e0af401980210e5600440278627001602bc35c86e10dc60eac0bc80b1003e05bc0484031803600dc15e8033004200c43934037803600ec01b409b813a0a54a1f91e324120e9c18d91288077008404d803b11c9026e7328021013a0a54a1f91e324120e9c894857f0636140c05f403b8e5603d41c0403780360a44a1f804f0042002c0578011000e00c401d8037012202c41d586bf00b202dc0b140918e56024439386e102aa05e2048c0070ade023e2d5808f0192020c18c84350dae1e0a01bc72b122e482c2b7803700cb03240df8405022100ee00d82850022001c02785ab0042002c057862f1086204c032920b0ade00ec01b40658022001c02785ab00360a14317883f0c4e002c057808f0192020c41884d301de06140df403b811e032431692eb02cd00c60088007009e16ac00d82850c9218bc41e885100421cac07780eb0a52032200fc011000e013c2d5862f1086204c0b980b101de0324896944b02cd006ea1f8011000e013c2d58021011a0eb41d4801b02e602c418b86b9003e4d34163803b059207fc04888a100621c9c324867b02f201948a9812e80cb4b6c414883302ee0322018c72b0ade1c6401882f9019a458414481790386054c06a403184a60954018401f87521ae41d6801b011a50fc010801f04b20b9c128825b22de093c84082cb0cf2025c45080310e4d007e010872b05f60ea435e86b9062e0eb4058943f0022001c02785ab061245bc18780650e4e19ec24f801f02f226d409c406582e61cac2b7809b093a12948b089b502f2055c0e180d4809f008405680a8804f420418d89bc804302d40088007009e02a401080b100ca1cbc01383ad271e0eac14286bf0d721af40728059086649942b793ed241e05e441d808f27a22204368925e809f00840588299075a009c3974021804203ec0278299075a009c075404f816a00840328011000e02a40928027196e013c0b48cb7015e0eb4142938f0b56483c0478203037d049607580fb8d121cba010c72f02e60494064802700ca004400380ef004202a42d580fb101e204441d931b050a48a41d480af009e0cb409f81e9011d00862ba802708ba41aca17875d02f210cc32480212002491207dc435248a47cca2580fb122e2e2a052c0a1014a016209dc299011a1a34694864905f600ec86640b5824a1cba008c0110f5d029605a913a802332f41548ee5027602946d9822100224f946b3828502de05e4298867a82df192405485af0c5e03ac07788430192055c3fa843505f64acc90c40119dca002c65e80a9015e004409d4169886a0322008c2a9019200440bc85af01d603bc047864b14de18b40b3c1bf0287245c041413982ae0322088c43501d604fc8eb881101de1fcc42440a59dca02a465e8143014a031406580c102a605ea052cee50152050c21a95130552044465e80a500f2025c04884cb02723f841fd9153027d02960a18ee50552044465e8167044202941664167898a375a09dc0b1027602dc38e943f075a0a440b1c0cd012206a209dc0b1024e011c02c807f0d760fc409d415782aa05dc41e885101d61a4407741538ade45840a981558c9603aa0a9c5af133e020a0a1c2a9019104ee10c85d6824f02c40734125813a1cac0938ee912d22392091c19700b1047605082ac82231274088411b9af6202466b4115954a028c26641138aa21662088c55108b104362a890c480b3) (q (ReplayFast.packedGroup 6 0x4c61c407580ea14140df407580ae020c00281110286468c06d80f9098a2384044800b1f221044021405781b603e40a180050222131447080890016245c02b8075008606fa03ac0570286036c5e74057922e036c00280f9028606fc046805700ea2f1a046c1bf01f202245e5807588023e1202bc917037e015c0748bb680af048c3e5856f0aea02849d7811c80872f4c5e184010536481c8f3930302622f32011cf9701f63dfa009c4111f21001607c814301b6022400580130046245c023800517822af45c58bbd11fa2edc5928401077201d2002c08901b612e45ee8023097212c404480db0286004c0218047122e001407c800b0d9a2e045968bc7158a06fc20983190b520ee420083bb266229a450184d50162478a021c14301b6011c0118123002603e40a180db011202347bc83db014645b402b927d083a0fbc1f6953500863ea202bc08901b6050c00980a322da015c771408d8046022448b808d002612a40a180db1ef2028c02b916d1dc649f423986051f09023625c8bc101ca2e2a02bc3db00ae1c92023cbcf09722ee201dd0ad24fd008e0098005028602247c28ed3084a3e44210929f0946028c7d293e90b3e2f02009c0230286004c0ad806b01f2036c0448f85084a3e44077842124fa128c43a80c5128603ec7d440238026002c08b952702b5004e002813d01b612a4005815b2192338423d81ea800b044c06d8013000a022406580230076255c060815b070204448c28493092a0bac04c9377008d00ee04481130026032c002802301b6131475e4023824a098c570816e800b004c0a180db0112001433e86ad007500167c2801312ae0224051850501f2050c06d808d092613149ee8023098a124c9ee80c10c7e209c0fd82eb0b860012011c0fb0046055c7ea408d9f0a004c044850501f2050c06d8111007611cc93e844702c100ee2828f8501f200ea017c3fb09622e2a009c0db22ee0544017814b0226050c06d80890222056c076806902b209d4137826300123d7c7868e731c5a038c0f0801308421074283812323be06dca5a8f79233a0232009ce730222050c06d808900263e448b6876b09023de472d82db1e8d02361ed910b03b6023416381698af2008a0a8c1130286036c044800b22ee04440ad80ed15c209d4137826306ee5214885916d0c820b1c426402f8226036c0a8812322ee0444017816904c6056a0b4d19b011205a40b7c37d274e0dda0b4cae102b734dc2158f84805f036c0a891770222466c0ec80890286245c017824f22ae05a2017c02f083a056a0b4c08902da396c0b48989097225f20a8c14308420544a68828e82db2a940ee4169a9a2429a0a8c0db22ed04fea4680088227036c089912322ee044c8918151028610847074113827e044a0b3d05d253e0ab207cc0c901f2044a0b1cfe71591056e1478e0f04de43cc13b826302c6086c1ed815b02ae3e120b1c28f1c1e09dc13180650cfa004a0b0c67d084a03ec7fd415b9f823f242128fb6818f031c4ea4093812606aa0abd18b080232ca01dc1bf08020fec5bd40078076001a094c129000d045e08b800682ab064c00341538456001a09ec13d000d05463048006829f181c0034143a0a2001a0a0d3f5000d04fe37b800682731504003412f8dfe001a093c6fb000d049636f800682471b7400341198db6001a089c705000d02e63808006812b150c0034059872a001a013c00b0226009c0df812300b2207c3fe80070222025455f815112d61c040888e8d1c8e1f0c0a780b91ad902560038fe7080213f4444839512d6046404a89d480b3001c09186dd024e002c08980271fce16942d081c10ade15d405081b10a6a150402c4123800e049c0058027037e517454f80830af6098426985a10c92207c41087fd100e13d4a44851108120d4442085dd158218542008abe804f001c08980270016044471a8e7b025e052c0a7814d1a8a534476e4113804e002c088811302b6173c7f381251f91044e08980270016049c091813f1fce04e40a585ce827f04447e58fc902c2180a091c1110ade15d40d88fe702463b7a089c007022234ac1ca805980162adc093814112d5009e003811100b21c1c1b483db072a009a02cc007024e002c02c8143022604441c583c10e0e0f6c55087d70161044e0038111072a1c1c4b5813f22463c1408980b0827f25ac383801502220dcc09f90c904d609c41628a2b0426053415a413f800e05cc38381110b4a207c406930f016204fa0a1c00b024e2adc0a8814280b301640a8c007072a044202cc00b00b22adc093814392d607640a0c9d5038a0464703405980b245ea09fc38b07b5044e383857502263924747814d029e3bc4a688d6e80b3001c0c783c10016049c383811102960e341ed80a3073201642ba81131d1e3ac42a48d0c80b3001c383838d07b6069458086bf00b24ae454f4139800e0444097c39512d5049e0058abc8247001c1c58395032a180c0914125800e04443818fcc81cb1004390405980b231a4072411b800e1b6c3058a471c0104460038f9f0dfa3e8a07dc04308020a2a07ac6fd000d03ce25c8c0081df245c27f40c7800e1ca47f880ef157a050c06d857b158a12e405782610b4204045608649103e2b0c8fb880d0866405c06340ef800e03bc2a1872d072a13140858f9e81df001c3968007157a25ac0e281d9098a) (ReplayFast.packedGroup 6 0x1bc0028001008e05749518037034a00848f2808f06be007e82e801f01cd00860008005008e019408c8089012a00dc0158019005a041c084805b0bf61b042d98f8902ae0082032c00102920a8c01b802b049e0aec25d4057801603244398278808f051c00040378002001401b804b000200140af9461122e2b8486481a3008d012e07a8004808f0004002815f00e5010e82e802d020e04248cf80d320c6007a020c005027240e4016808e8077088401d403f883e00b40a4403b9ca603242de400d801a108201bc15f028d003606080fe800300047558001006e089c00680c901b6001401f814b0082099c12a904b00ae010c15d81110096002401d8483008d015e28387d080a32a9c0f54043807e01040358005000200dc113904b04aa099c0a58221001a03240048043022200ec241804b008f011c2088f7b1cde306416f846e808f036c023404b806e010412a800101b6032404480a322da014201dc001006e010412a800d0a0e032404480db009600ec028cd93008d012e00080c91f55010e06d8089001643dc44392511099010600080c900860d7c00080370442032406d8040807f000401b82210192036c01f804306be010615d80408087000401b8221001a141c06480db054610844db8280807f003428380050a8e00dc00080c901b6542c02490c901e211ec04b808c801b00dc00080c90106001409c80db044200fc00681110576012c020c0910cfd003601f8083000a04e404480db008e010400684b917810106000822101b6002c850403f9d56000201bc001003703242ec400d8002032404480db0ca63ebc09489e11dca16d404384171461000600280370272020c00680db0002006c002803702720354020803f008e1e5c5e1403f8af6077c208803f178d01065dc87c5176d00fe200908a800300040df4037800206fc01b80db001a006c4c689891316264425c80e8806f000400d800b037e00dc5dc8bb700e2036201bc001037e003401b80db003600fc08f809900a2010c5e78bc7077216a45348d8500822e02021c0db0e0e002c25c80af0222244402184c480a300cc0ec80af009f0e5c701403f80162b0455f808b158a02bc20080b70972079201bc0010a8e0012000c0db0002001404a8917001a006c01b8083131a26444c484110e9d00de0028095131600060028095001a1c1c00d800102da00dc0888917000a0254891842103b2063c3838171009e036c2b9803f2192015c0288dce807f235442d87091a7900de0028095221d000648b800d0e0e04cc3c980011daa160c0414001922e001404a892d001a1c1c0998793219200046d38df31cea066c0d580aa8003245c0068707000a0254496803f02661e4c00d8375029a38c4717806504c602cc0008037022a04fa01fc03f012f39dc76b814d1c6100fe08889170036001404a892d06ea4324131827504de00246e6803f1cda3b340a68e26807f01542128e6f1d9e374c7ad8f09035e119c01f82d3057222d4256901e81272f0426280f30221010604e809708f5003600d800d010601040448bd28083245c0df80050272002c020808915922f2c08f80d8808302244ca400d80360014005800d008202245e98ac91796265418c85a9012a06fc200908880832ca44bd8b27012a1f140df400d801a0224598400d80360224005812d0a0e2f4c5e08ac917960c642d4800d033e06fc020841102ce39ba048c0f7062901ce00580751c6100ce002800b122e04e4048401b8142022406d800b0066022c05288e10972006c9f38da91fe219741a98f73053610040638ab6803701bc06d80a1014a12e408881190066022c470800b012601bc04480db0142029425c8111022a00cc005801b23b63f9c7bd401b800a036c04581111d16022400580b10036029c0a7813915b201cc57940a781b6025a052c0db0066164a045c00b098a106c08840338142046404480db000a002c0458f672312428459683190066026e2628b8109620442019cbdd165a1b445e3891b026202745ea85ab08f6027415d8115006610040398f370162020c18080a48117028404480db000a002c25c8111098a2384045865d258229545e58131178a04040418139012f123c37c408b81b601bc05084b902221314470845f0112045415d83b307720eec0058097140e29b48ed809d02624c0473b8f7b1bb63ebc0dd82e307961f1c3ab92e50115025e06d806f014212e408884c511c20aec1dc83bb0112002c04b89c51b520d4c98083d91401025e06d811900de028425c8111098a238400580970127312c426917d0d0245dc049409781b6046403784b9022213140448115000a029c04b910122fa45dc37c4097898a027447082bb00de04640989301012e00ce0df80950066033c247809b2699025e200926d00e61f6c04b91c10859028604480db00162af45e08d7307662edc6b28bbd16ba02842628b7909660442050cbbd1206029c0988bba813302d4056408d800a025426286510221004e0098bc080034324000826f04ea098c7088e1f1986002203ac23702060fcc0df4051884a39bc6e98f931f2a06ec06b8d110906098c3aa80510011015e7ba84251eed00860108d2c802709143298c64800b01d404480050222036c02b94690286468c0098f911f4a02346418411188902362bd8ba2802701d400281110286015c8d180db18c2)))) (q (q (ReplayFast.packedGroup 6 0x432400582cd05064f9a00bc017001a036c002851d0a4a04e448b800107de52140fb841d23ba4e1406280c12246044400d90c900da098ca91801901a20a0c2e2802b0475006e002800d07de477408880010a4a107409c9123270a521428e8011122e32fc69c8e7f1a7a014c0de8d2f005e020469d825d1a39005e002800d0a32004400081410a460cbc00b801b003a33ba00bc00d01b6001428e85250272245c00080cb092a1054251912308c60ddc00f90c904b60b3415082b32a46005a00fc0111a7239fc69e8d2d0e122f0200ec005001a1464000814124fa147429280db0022141c1a6841d07c6006c6978cbf1a7232b40228053037a03f409b877308d207840f180091a261ddc6bc401b800a003420e801d001604e493e851d01b6245c864806d00ee11d44f0934902221944049810b1c76005608f81be8023036c000812500220014006801523ba477c19681390a4a0184247830c802b0014088842b002900460028011084e005607a8f888023001407a8f94801f001409c910e801b0004002800f001a0184010400d800200140078021001a003c00280db0022127405e904702221e4c0058165002a42bc0d8847303d50056002800f001a4a840af806900020494008849d03f20b641bd935507ea446a008c0bd03f242b4066400d81b600344f092e90022005426684ba802b126425d40118002049406d800f000a057c0088263290a228c1bb806308c645b2008c00f000a057c008800101b619f4005801b048e096c44386850222127c00a869f08e6014200ac005001e000409280db02be004400d82470d0a127c0b2800b228e05ac1bd82ad0662043400a401b8002049400d827a8023000409280db0cfa0bfc12a916d225e5214451953508c50036000812501b60014007834d001a00440af826f05fe09540b2806b290a228c004806308c610842668d9302222e7c1b5802d031a0b840708449036606bc73a4011801a000400780071a7234f4064825704d23474008800100120b4c02a8125232e34f469c8491000a0d340ae8cdd01be06cc23284490fc600d482e841f0b16468c6998d2f07c60cb40888461087604343a5400d80020014007800d003e008607a8006803f00040928005001e057c12d801ba90a228c1bb8063225500560d28da8801b0004002800f02960d340068d3d1ec63eb4787815f1cf238cc0e8877921aa11fc00482631f5d003600d8005001e0004092834d001a34e413c8d1d09220b5c008815d06de0dc466e858b1a5a037c0d9836108b61f34486401181b600140078095029632fc69780fb0c4e18040008d2f037a014c248834d097634c426283e50a16117c09a87730eea1f8c691843d192649e4699400d8036000409280db000a003c04a814b02be059400f801100420034196869f0b160dec1be80fb031a008c00a82631cee3b5c7b08e9f1f0e142c06f93c0801b0aac03c800f00d60014034815f0002049406d8025001a00a401b8111098a49e4104882702d6062488d810e806f12a40128001024a490402e837b094e113c88d402980020024a42837700aa18fc00a9279037204442388f59084a3d6a012c001024a35e41be873906ed008600f82c7002301e4007806b000a0594034815f28e6440c008800f000a0594034800b18961b9c0b440118002008467988910dce0044095402180020494a4288a306ee018ca6f401f801e01ac002816500d2036c04a801f05560acc0108111006e01f40358069000a057c00081250049008606d84c50356008200fc00f003e0b340144037835600ae005810b012605140df8dad0242005471d402980fa01ac002816500d2057c000812501b6025400b81ab004200960128cf30a5e465c3c8402580020494196837b06fa11d41e89105088e2242010c0db057643dc04f401f801e00140b281ab003d005e2628017022200bc357401f80160b149f3401780020d347368e271ba247fc766401383b2002c2f7804e801f036c0098111001e171c00081250016021400f8067004201ec00b8025005201fca9393870099004e00785c70002002c26288e100cd003e002800f01b6004c2a3802b097204440f884c4805b3b3c76a850b1ca100ae06d8bdd0106036c0158411179d00ae04180130af600142a380db013621c47c987930265004e0078155001e036c00980c90251003e00788ab0002002c033400f8002002c007894d00cd003e0078001024a002c042801f0042019c00b8025005202ec06180c52a4e24bc9c3936b03ba00f2010c0050a8e0004005827300f6019a00fc001001607e4033400f8002002c4a580668003036c00280f500020014007813928c2245c8bd8072801f001400781270002011c00f803702ba4a8c00580c9004200ac37c802d011e536408386c1210e49546d4402d8002007c01f8037097500ae000801f007e00dc44940218056003c0008021006e015c0a4402b8002007c01f8037136e1ea425d400f804200dc01582bb001e0a0401d8090801f000400280470056052408394d9098a022408a94690576007c01f802102ba4a8c01b800b050209fc05480f7058642c458090f7054e003c069402b8002007c01f803706bd007e0108037023201bc044801f0c1618342dd850d06bd007e0008005008e01bc951815d034a00dc020804323ca007a010c02105e602241ef402180ca) (q (ReplayFast.packedGroup 4 0x494002837706f200e48d78efc801b000400287950a36228a003c06f000d000e0048005000606d40af8001049601bc318948f277a1e12001c00901b63aac006903d049203c426282f1099a031424c80030022005c0098019001e241200cc0050016380c76c896f0f72193409c815f005a30f2009c00901b63aac00684a901e21334062801700c2002c00988c8802f0004002800b122e02540334013880202fa008c00d0012036c01980f1099a03147558001000a00445c9809502a5004606d80f1099a1264062800509e2003c2a3400d81b600340058f66801b0444005800c801f0004092824b00de01a48cb9214801b12e46ba4009800a002c00689170272036c004800f21920124a85826701e2278408881ab006612e411f8174801f0044007400980220024007c04b1a750026002800d02724324a93800100321e8400480d10506004a004c005001a04e400c800904ea032400b80db0026006c7ad8f59084a044400784c51e8a40ea00dc18f000a04e4864801b1e123c1c2128111001e06aa00dc2d3000a04e4864850700020d34710879b0eae449c6e98dd1084a555c08880b31bb9004e002800d0272245c009801d0ebe389c00d8904803b003406d8033000a04e448b800b12de08fc43184b903ca006e20081be8033096c002800d0272) (ReplayFast.packedGroup 3 0x2403a84b91592001c013848f0349005e00780890026000c008814b001201d40b181c103622b2455e8575158a12e40578b130f3a10047558abe8027005c0048089001e2af41a681bf158a2b2400984b90da2020c29680272756017c561401780062a7a009c287029a4a42008c00f037d00260048e4c801f0024282400d800625ea000c12f0001002605c8000800f05cc2c380b0800b0164000400381d6000604480010012000c003800300120004125806f2a620ba40028377277a0f72002c0010012092c006806f000609fca9880db000a003c89591a706da3bfc94685bb1262534c0828525137a26dc08d400f8002))) (q (ReplayFast.packedGroup 2 0x1e001800b0642000c12080090006262c0078007113a02244ca81310526263a007c00b0006001c004818f12d6262c4c08989001e06fc44c819d103e214418e4011913a12d4a24813b131d00260018990800f000c4a980dd0007002c0078003002a0022001cac5001e005c55e80890026000c00881630296) (q (ReplayFast.packedGroup 1 0x400280070112000c005896b132a26440048241001a1b446de8ee50776169c35e898f12a600c4154898900222602006c00300190026001800b0641) (ReplayFast.packedGroup 0 0x1b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37846 : (runProg 6 (evenMask 217) (s37846,get4 s37846 0) p37846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h79 h84 h96 h98 h100 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s37846 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R Z7832 u52 52),(R u1 Z4 1)⟩,⟨Z871,(R (R Z4987 u32 32) u96 96),Z871,Z871⟩,⟨(R u36 Z1726 36),Z5751,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2657,(R Z7061 u74 74),Z2657,Z2657⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u84 Z1021 84),(R Z5285 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1984 7),Z5866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2874,(R (R Z7268 u44 44) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5400 u112 112),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6809,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u128 Z3116 128),(R Z7512 u28 28),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z635,(R (R Z4827 u32 32) u96 96),Z635,Z635⟩,⟨Z1393,(R (R Z5605 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2411,(R Z6885 u74 74),Z2411,Z2411⟩,⟨Z3445,(R (R Z7742 u28 28) u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R Z5040 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1816 u100 100),Z5780,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u84 Z2707 84),(R Z7121 u74 74),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z295,Z4010,Z295,Z295⟩,⟨Z1070,Z5317,Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z6729 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 Z2921 128),(R Z7355 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z459,(R (R Z4467 u32 32) u96 96),Z459,Z459⟩,⟨(R u57 Z1254 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2222,(R Z6831 u98 98),Z2222,Z2222⟩,⟨Z3255,(R Z7592 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z680,Z4863,Z680,Z680⟩,⟨Z1484,(R (R Z5621 u32 32) u96 96),Z1484,Z1484⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6903,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3505,(R Z7760 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),(R (R Z5209 u32 32) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1897,Z5812,Z1897,Z1897⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7154 u44 44) u74 74),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4230,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R Z5347 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2059,(R Z6756 u98 98),Z2059,Z2059⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7427,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4659 u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5479,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2278,Z6849,Z2278,Z2278⟩,⟨Z3333,Z7636,Z3333,Z3333⟩⟩,⟨⟨Z758,Z4921,Z758,Z758⟩,⟨Z1553,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1553,Z1553⟩,⟨(R u121 Z2550 121),(R Z6972 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R Z7778 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨(R u84 Z1005 84),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1925,(R Z5844 u112 112),Z1925,Z1925⟩,⟨Z2850,(R Z7217 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4372 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z6785 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),(R Z7461 u98 98),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z582,Z4750,Z582,Z582⟩,⟨Z1368,(R (R Z5516 u32 32) u96 96),Z1368,Z1368⟩,⟨(R (R Z2320 u46 46) u61 61),Z6866,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,(R (R Z7695 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),Z4948,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1605 u79 79),Z5711,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2632,Z7003,Z2632,Z2632⟩,⟨Z3661,(R Z7803 u98 98),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R (R Z7838 u44 44) u52 52),(R u1 Z13 1)⟩,⟨Z884,(R Z5005 u112 112),Z884,Z884⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨Z2661,(R (R Z7078 u44 44) u74 74),Z2661,Z2661⟩⟩,⟨⟨Z270,(R (R Z3923 u32 32) u96 96),Z270,Z270⟩,⟨Z1032,Z5290,Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5871,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z7275,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4447 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z5405,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2202,Z6813,Z2202,Z2202⟩,⟨Z3231,(R Z7524 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z4831 u32 32) u96 96) u112 112),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u84 Z1428 84),(R (R Z5609 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2426,(R Z6889 u74 74),Z2426,Z2426⟩,⟨Z3469,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,Z5193,Z907,Z907⟩,⟨(R u36 Z1825 36),Z5784,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2731,(R (R Z7130 u28 28) u74 74),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z305 7),Z4026,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1075,Z5323,Z1075,Z1075⟩,⟨Z2030,(R Z6735 u74 74),Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R Z7368 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z496,Z4551,Z496,Z496⟩,⟨(R u121 Z1270 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,(R Z6835 u44 44),Z2226,Z2226⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7596 u28 28),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4867,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z6910,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R (R Z7765 u28 28) u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z5218,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,(R Z5817 u112 112),Z1902,Z1902⟩,⟨Z2825,(R Z7164 u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4262 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5351 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2079 u100 100),(R Z6762 u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3021 57),(R Z7440 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4671 u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5495,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R Z2291 u112 112),(R Z6854 u52 52),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3341,(R (R Z7650 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨Z776,Z4928,Z776,Z776⟩,⟨(R Z1574 u32 32),(R (R Z5641 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6979,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3609,(R Z7787 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3860,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1009 84),(R (R Z5244 u32 32) u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5849 u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2854,Z7241,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4429 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z5381,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),(R Z6789 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z7469,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z593 u74 74),Z4778,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1373,(R (R Z5520 u32 32) u96 96),Z1373,Z1373⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6872 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3390,(R Z7703 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4953 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1672 1),Z5719,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z7022,Z2640,Z2640⟩,⟨Z3668,(R (R (R Z7813 u44 44) u52 52) u98 98),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R (R Z7851 u44 44) u52 52),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z5017,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1773 36),Z5766,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2665,(R (R Z7085 u28 28) u74 74),Z2665,Z2665⟩⟩,⟨⟨Z287,Z3955,Z287,Z287⟩,⟨Z1051,(R Z5297 u112 112),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z6720,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7287 u44 44),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z443,(R (R Z4452 u32 32) u96 96),Z443,Z443⟩,⟨(R u84 Z1221 84),Z5411,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2212 u44 44),Z6817,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7547,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4835 u32 32) u96 96),Z653,Z653⟩,⟨(R u84 Z1435 84),(R (R Z5613 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2441,(R (R Z6893 u74 74) u98 98),Z2441,Z2441⟩,⟨Z3473,(R (R Z7750 u28 28) u44 44),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,Z5200,Z915,Z915⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5788,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z7135 u28 28) u52 52) u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4068,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1079,Z5338,Z1079,Z1079⟩,⟨(R u36 Z2041 36),(R Z6741 u74 74),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2947 57),Z7389,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,Z4602,Z515,Z515⟩,⟨(R u121 Z1277 121),(R (R Z5442 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,(R Z6841 u28 28),Z2236,Z2236⟩,⟨Z3317,(R (R Z7610 u52 52) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),Z4875,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),(R (R Z5629 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2524 57),Z6926,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3547,(R Z7769 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5231,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1911,Z5826,Z1911,Z1911⟩,⟨Z2829,(R Z7192 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4319 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5366 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R Z7448 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z551,Z4734,Z551,Z551⟩,⟨Z1353,Z5506,Z1353,Z1353⟩,⟨Z2295,(R Z6858 u98 98),Z2295,Z2295⟩,⟨Z3355,(R Z7658 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R Z784 u32 32),Z4936,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1590,(R (R Z5645 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z6993 u28 28) u98 98),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3644,(R Z7791 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5261 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1954,Z5853,Z1954,Z1954⟩,⟨Z2863,(R Z7252 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4434 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5388,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6797,Z2136,Z2136⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7480,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z598 u74 74),Z4794,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1384,Z5586,Z1384,Z1384⟩,⟨Z2402,(R Z6876 u52 52),Z2402,Z2402⟩,⟨Z3422,(R Z7714 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),Z4974,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5736 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,Z7035,Z2645,Z2645⟩,⟨Z3674,Z7822,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z5022 u112 112),Z897,Z897⟩,⟨Z1805,Z5776,Z1805,Z1805⟩,⟨Z2697,(R Z7102 u74 74),Z2697,Z2697⟩⟩,⟨⟨Z291,(R (R Z3997 u32 32) u96 96),Z291,Z291⟩,⟨Z1058,Z5309,Z1058,Z1058⟩,⟨(R u71 Z2013 71),Z6725,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2911,Z7300,Z2911,Z2911⟩⟩,⟨⟨Z453,(R (R Z4459 u32 32) u96 96),Z453,Z453⟩,⟨(R u57 Z1239 57),(R (R Z5418 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6823,Z2217,Z2217⟩,⟨(R u128 Z3245 128),(R Z7588 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4852 u112 112),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1447,(R (R Z5617 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2451 u79 79) u112 112),(R (R Z6897 u44 44) u74 74),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3498,(R Z7754 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5205,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R Z5799 u112 112),Z1888,Z1888⟩,⟨Z2758,(R (R Z7147 u74 74) u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4072 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R (R Z5343 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u36 Z2047 36),(R (R Z6746 u52 52) u74 74),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2957 121),(R Z7407 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z522,(R Z4623 u112 112),Z522,Z522⟩,⟨Z1288,Z5462,Z1288,Z1288⟩,⟨Z2240,(R Z6845 u28 28),Z2240,Z2240⟩,⟨Z3325,(R Z7627 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),(R Z4888 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2542 121),(R Z6955 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R (R Z7774 u52 52) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5236 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1921,Z5836,Z1921,Z1921⟩,⟨Z2842,(R Z7200 u52 52),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),(R Z4342 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5373,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z6779,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3045 121),(R Z7452 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z577,Z4746,Z577,Z577⟩,⟨(R Z1363 u28 28),(R (R Z5512 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,(R Z6862 u98 98),Z2313,Z2313⟩,⟨Z3375,(R (R Z7689 u28 28) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z807 u79 79) u96 96) u112 112),Z4944,(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5649 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z6997 u28 28) u44 44),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3651,(R Z7796 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),Z5277,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5859,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2868,(R Z7256 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z386,(R (R Z4439 u32 32) u96 96),Z386,Z386⟩,⟨Z1177,Z5394,Z1177,Z1177⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6802 u44 44),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u128 Z3103 128),Z7489,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z621,Z4798,Z621,Z621⟩,⟨Z1389,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1389,Z1389⟩,⟨Z2406,(R Z6880 u44 44),Z2406,Z2406⟩,⟨Z3428,(R (R Z7737 u28 28) u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4983 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1715 36),Z5741,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2651,(R (R Z7049 u44 44) u74 74),Z2651,Z2651⟩,⟨Z3696,(R (R Z7828 u44 44) u52 52),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R Z7833 u44 44),(R u1 Z5 1)⟩,⟨Z873,(R (R Z4988 u32 32) u96 96),Z873,Z873⟩,⟨(R u36 Z1728 36),Z5752,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2658,(R (R Z7072 u28 28) u74 74),Z2658,Z2658⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u84 Z1022 84),Z5286,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1986 7),Z5867,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2875,(R (R Z7270 u52 52) u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1205 u20 20),(R Z5401 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R Z6810 u98 98),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122)⟩,⟨Z3117,Z7513,Z3117,Z3117⟩⟩,⟨⟨Z644,(R (R Z4828 u32 32) u96 96),Z644,Z644⟩,⟨(R u84 Z1422 84),(R (R Z5606 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2413,(R Z6886 u74 74),Z2413,Z2413⟩,⟨Z3446,(R (R Z7743 u28 28) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R Z5041 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1817,Z5781,Z1817,Z1817⟩,⟨(R u84 Z2710 84),(R Z7123 u74 74),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z296,Z4014,Z296,Z296⟩,⟨Z1072,Z5318,Z1072,Z1072⟩,⟨(R u71 Z2022 71),Z6730,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2923,(R Z7356 u28 28),Z2923,Z2923⟩⟩,⟨⟨Z460,Z4523,Z460,Z460⟩,⟨Z1256,(R (R Z5435 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2223,Z6832,Z2223,Z2223⟩,⟨Z3256,(R (R Z7593 u28 28) u44 44),Z3256,Z3256⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4864,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1485,(R (R Z5622 u32 32) u96 96),Z1485,Z1485⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6905,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3506,(R (R Z7761 u28 28) u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3808,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),Z5214,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1898,Z5814,Z1898,Z1898⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7156 u52 52) u74 74),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4253,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R (R Z5348 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2072,Z6757,Z2072,Z2072⟩,⟨Z3018,(R Z7434 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z541 u79 79),(R Z4662 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1316,Z5486,Z1316,Z1316⟩,⟨Z2284,Z6850,Z2284,Z2284⟩,⟨Z3335,(R Z7639 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z765,Z4922,Z765,Z765⟩,⟨Z1566,(R (R Z5638 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u121 Z2551 121),Z6973,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3598,(R Z7780 u52 52),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3854,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1006 84),(R (R Z5241 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1928,(R Z5846 u112 112),Z1928,Z1928⟩,⟨Z2851,Z7220,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4425 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5378,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3056 121),(R Z7463 u98 98),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z589,Z4768,Z589,Z589⟩,⟨Z1369,(R (R Z5517 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2336,(R Z6867 u52 52),Z2336,Z2336⟩,⟨Z3385,(R Z7696 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4949,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5714,Z1659,Z1659⟩,⟨(R Z2634 u52 52),Z7017,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3663,(R (R Z7806 u52 52) u98 98),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R (R Z7844 u44 44) u52 52),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),Z5009,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1767 36),Z5759,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2662,(R (R Z7080 u52 52) u74 74),Z2662,Z2662⟩⟩,⟨⟨Z272,Z3931,Z272,Z272⟩,⟨Z1044,Z5291,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5872,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R Z7276 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4448 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,Z5407,Z1212,Z1212⟩,⟨Z2207,(R Z6814 u44 44),Z2207,Z2207⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7526 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z650,(R (R Z4832 u32 32) u96 96),Z650,Z650⟩,⟨(R u84 Z1429 84),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2427,(R Z6890 u74 74),Z2427,Z2427⟩,⟨Z3470,(R (R Z7747 u28 28) u98 98),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R Z5195 u32 32) u96 96),Z908,Z908⟩,⟨(R u36 Z1831 36),Z5785,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2735,(R (R Z7132 u28 28) u74 74),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),Z4028,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,Z5326,Z1076,Z1076⟩,⟨(R u36 Z2035 36),(R Z6737 u74 74),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2940 57),(R Z7370 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z499,Z4587,Z499,Z499⟩,⟨(R u121 Z1271 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R Z6837 u52 52),Z2233,Z2233⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7597 u98 98),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4868,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5626 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z6920,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R (R Z7766 u28 28) u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z5219,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1903,(R Z5820 u112 112),Z1903,Z1903⟩,⟨Z2826,(R Z7166 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4263 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5363,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2080 u112 112),(R Z6769 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3022 57),Z7443,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z546,Z4676,Z546,Z546⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5496,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R Z2292 u100 100),Z6855,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3351,(R Z7651 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z779 u32 32),Z4933,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1577 u32 32),(R (R Z5642 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6981,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3610,Z7788,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3861,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1010 84),(R (R Z5245 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5850 u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2855,(R Z7248 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4431 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5382,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z6791 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),Z7471,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z594 u74 74),(R (R Z4786 u32 32) u96 96),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1375,Z5549,Z1375,Z1375⟩,⟨(R (R Z2346 u110 110) u125 125),Z6873,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3412,(R Z7707 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z840 65),Z4964,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5723,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z7024,Z2642,Z2642⟩,⟨Z3670,(R (R Z7815 u52 52) u98 98),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),Z5018,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1791,Z5767,Z1791,Z1791⟩,⟨Z2693,(R Z7090 u74 74),Z2693,Z2693⟩⟩,⟨⟨Z288,Z3963,Z288,Z288⟩,⟨Z1053,Z5301,Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R Z6721 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7288 u44 44) u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z444,(R (R Z4453 u32 32) u96 96),Z444,Z444⟩,⟨Z1224,Z5413,Z1224,Z1224⟩,⟨(R Z2213 u44 44),(R Z6819 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u128 Z3242 128),(R (R Z7562 u44 44) u52 52),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z654,(R (R Z4836 u32 32) u96 96),Z654,Z654⟩,⟨Z1436,(R (R Z5614 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2444,(R Z6894 u74 74),Z2444,Z2444⟩,⟨Z3489,(R Z7751 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5201 u112 112),Z917,Z917⟩,⟨Z1871,Z5790,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7136 u28 28) u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4069 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1081 30),Z5339,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u36 Z2042 36),(R Z6743 u74 74),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7390 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z517,Z4607,Z517,Z517⟩,⟨(R u121 Z1279 121),Z5455,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R Z6842 u28 28),Z2237,Z2237⟩,⟨Z3319,Z7613,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),(R Z4876 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5630 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z7770 u98 98),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5232,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1914,Z5832,Z1914,Z1914⟩,⟨Z2830,Z7195,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4320 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5367,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6774,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R (R Z7449 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z557,(R (R Z4738 u32 32) u96 96),Z557,Z557⟩,⟨Z1355,Z5508,Z1355,Z1355⟩,⟨Z2306,(R (R Z6859 u44 44) u98 98),Z2306,Z2306⟩,⟨Z3357,Z7659,Z3357,Z3357⟩⟩,⟨⟨Z795,Z4937,Z795,Z795⟩,⟨Z1592,(R (R Z5646 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6994 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3645,(R (R Z7792 u44 44) u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1014 84),Z5265,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5854,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2864,(R (R Z7253 u28 28) u44 44),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4435 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z5389,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,Z6799,Z2145,Z2145⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7481 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4795,Z599,Z599⟩,⟨Z1386,(R (R Z5598 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2403,Z6877,Z2403,Z2403⟩,⟨Z3424,(R Z7716 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4980 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5737 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R (R Z7043 u28 28) u74 74),Z2646,Z2646⟩,⟨Z3675,(R Z7823 u44 44),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z5023,Z899,Z899⟩,⟨(R Z1813 u100 100),Z5777,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2699 84),(R Z7106 u74 74),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z292,(R (R Z3998 u32 32) u96 96),Z292,Z292⟩,⟨Z1060,Z5312,Z1060,Z1060⟩,⟨(R u71 Z2016 71),Z6726,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 Z2912 128),(R Z7322 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z454,(R (R Z4460 u32 32) u96 96),Z454,Z454⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z6824,Z2219,Z2219⟩,⟨(R u128 Z3246 128),(R (R Z7589 u28 28) u98 98),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z663,Z4853,Z663,Z663⟩,⟨(R u30 Z1449 30),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6898 u74 74),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3500,(R (R Z7755 u28 28) u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5206,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R Z5800 u112 112),Z1893,Z1893⟩,⟨Z2761,(R (R (R Z7150 u52 52) u74 74) u98 98),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4202 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1090 30),(R (R Z5344 u32 32) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u36 Z2048 36),(R Z6747 u74 74),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z523,Z4635,Z523,Z523⟩,⟨(R u30 Z1293 30),Z5471,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2241,(R (R Z6846 u28 28) u52 52),Z2241,Z2241⟩,⟨Z3326,(R (R Z7628 u44 44) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4892,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2544 121),(R Z6961 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,(R Z7775 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z5237 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1922,Z5837,Z1922,Z1922⟩,⟨Z2843,Z7203,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z340 7),Z4350,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5374,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),Z6780,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),Z7454,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z578,Z4747,Z578,Z578⟩,⟨(R Z1364 u28 28),(R (R Z5513 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6863,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,(R Z7690 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z4945 u112 112),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5650 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2613,(R (R Z6999 u28 28) u52 52),Z2613,Z2613⟩,⟨Z3653,(R (R Z7799 u44 44) u98 98),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1018 84),(R Z5278 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5860,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2869,Z7260,Z2869,Z2869⟩⟩,⟨⟨Z387,(R (R Z4440 u32 32) u96 96),Z387,Z387⟩,⟨Z1182,Z5395,Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6804 u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3105,(R Z7491 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z625,(R (R Z4800 u32 32) u96 96),Z625,Z625⟩,⟨Z1390,(R (R Z5602 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2407,(R Z6881 u52 52),Z2407,Z2407⟩,⟨Z3430,(R (R Z7739 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1723 36),Z5742,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2652,(R Z7050 u74 74),Z2652,Z2652⟩,⟨Z3707,(R Z7829 u44 44),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z7834,(R u1 Z6 1)⟩,⟨Z882,(R (R Z4989 u32 32) u96 96),Z882,Z882⟩,⟨Z1729,Z5753,Z1729,Z1729⟩,⟨Z2659,(R Z7075 u74 74),Z2659,Z2659⟩⟩,⟨⟨Z268,Z3895,Z268,Z268⟩,⟨Z1023,Z5288,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5868,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2876,Z7273,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4445 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1206 u32 32),(R Z5402 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),Z6811,(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122)⟩,⟨(R Z3121 u122 122),(R Z7518 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4829 u32 32) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1423,(R (R Z5607 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2423,(R Z6887 u74 74),Z2423,Z2423⟩,⟨Z3447,(R (R (R Z7744 u28 28) u44 44) u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),Z5043,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1819 36),Z5782,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2713 u100 100),(R (R Z7128 u28 28) u74 74),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z298,Z4018,Z298,Z298⟩,⟨Z1073,(R Z5320 u112 112),Z1073,Z1073⟩,⟨(R u71 Z2023 71),(R Z6731 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 Z2924 128),(R (R Z7358 u28 28) u44 44),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z461,(R Z4527 u112 112),Z461,Z461⟩,⟨(R u121 Z1265 121),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z6833,Z2224,Z2224⟩,⟨Z3257,(R Z7594 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4865,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1487,(R (R Z5623 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6906,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3517,(R (R Z7763 u28 28) u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z5215 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,Z5815,Z1899,Z1899⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7157 u74 74),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4255,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),(R (R Z5349 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6759,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u57 Z3019 57),Z7435,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z543,(R Z4663 u112 112),Z543,Z543⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5492 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6851,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3337,(R (R Z7644 u28 28) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z771,(R (R Z4924 u32 32) u96 96),Z771,Z771⟩,⟨Z1571,(R (R Z5639 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2556,Z6976,Z2556,Z2556⟩,⟨Z3602,Z7781,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z5242 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,(R Z5847 u112 112),Z1931,Z1931⟩,⟨Z2852,Z7227,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4426 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5379,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z6787,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3057 121),(R (R Z7466 u52 52) u98 98),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z590,(R (R Z4771 u32 32) u96 96),Z590,Z590⟩,⟨Z1370,(R (R Z5518 u32 32) u96 96),Z1370,Z1370⟩,⟨(R (R Z2342 u110 110) u125 125),Z6868,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3386,(R Z7697 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),Z4950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z7019,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3665,(R (R Z7808 u44 44) u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7846 u52 52),(R u1 Z15 1)⟩,⟨(R Z886 u20 20),Z5015,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z1770 36),Z5760,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2663,(R Z7083 u74 74),Z2663,Z2663⟩⟩,⟨⟨Z285,Z3939,Z285,Z285⟩,⟨Z1046,(R Z5293 u112 112),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z6713 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7283 u44 44),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4450 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),Z5409,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2208,Z6815,Z2208,Z2208⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7527 u28 28) u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4833 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1430,(R (R Z5611 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2438,(R (R Z6891 u28 28) u74 74),Z2438,Z2438⟩,⟨Z3471,(R Z7748 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z5198,Z909,Z909⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5786,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7133 u28 28) u44 44) u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4030,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,(R (R Z5327 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u36 Z2036 36),(R (R Z6738 u28 28) u74 74),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2941 57),(R (R Z7375 u52 52) u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z503,(R Z4594 u112 112),Z503,Z503⟩,⟨(R u121 Z1274 121),(R (R Z5440 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,(R Z6839 u28 28),Z2234,Z2234⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7605 u98 98),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4869 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5627 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2515 57),(R Z6922 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,(R Z7767 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3825,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z958,Z5221,Z958,Z958⟩,⟨Z1905,(R Z5821 u112 112),Z1905,Z1905⟩,⟨Z2827,(R (R (R Z7168 u44 44) u52 52) u74 74),Z2827,Z2827⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4264 u32 32) u96 96),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5364,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6771 u98 98),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u57 Z3029 57),(R (R Z7445 u28 28) u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z547,Z4692,Z547,Z547⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6856 u98 98),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3352,(R Z7652 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z780,Z4934,Z780,Z780⟩,⟨(R Z1578 u32 32),(R (R Z5643 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6982 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,(R Z7789 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3862,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1011 84),(R (R Z5246 u32 32) u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5851 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2858,(R (R Z7249 u28 28) u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4432 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z5383 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z7472 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R Z595 u74 74),Z4788,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1379,Z5553,Z1379,Z1379⟩,⟨(R Z2347 u125 125),(R Z6874 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,(R (R Z7710 u52 52) u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4966 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5725 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,Z7026,Z2643,Z2643⟩,⟨Z3671,(R (R Z7817 u52 52) u98 98),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),Z5019,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1802,(R Z5773 u112 112),Z1802,Z1802⟩,⟨Z2694,(R (R Z7097 u28 28) u74 74),Z2694,Z2694⟩⟩,⟨⟨Z289,Z3973,Z289,Z289⟩,⟨Z1054,Z5307,Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z6723 u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 Z2909 128),(R Z7290 u52 52),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z450,(R (R Z4455 u32 32) u96 96),Z450,Z450⟩,⟨(R Z1232 u96 96),Z5414,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2214 u44 44),(R Z6821 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 Z3243 128),(R Z7568 u28 28),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4837 u32 32) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u84 Z1440 84),(R (R Z5615 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6895 u74 74),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3491,(R (R Z7752 u28 28) u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,Z5202,Z928,Z928⟩,⟨Z1879,Z5793,Z1879,Z1879⟩,⟨(R Z2745 u61 61),(R Z7140 u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4070 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R (R Z5341 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2044,(R (R Z6744 u44 44) u74 74),Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R (R Z7393 u44 44) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z518,Z4618,Z518,Z518⟩,⟨(R u121 Z1280 121),Z5459,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R Z6843 u28 28),Z2238,Z2238⟩,⟨Z3321,(R Z7614 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4882,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5631 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2538 121),Z6939,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,(R Z7771 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z5233,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,Z5833,Z1919,Z1919⟩,⟨Z2836,Z7197,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z337 7),Z4330,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5370,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z6775 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z7450 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4744 u112 112),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1358,(R (R Z5510 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2308,(R Z6860 u98 98),Z2308,Z2308⟩,⟨Z3372,Z7667,Z3372,Z3372⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z4939 u32 32) u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1594,(R (R Z5647 u32 32) u96 96),Z1594,Z1594⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6995 u28 28),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3647,(R Z7793 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1015 84),Z5266,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5856,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2865,(R Z7254 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4436 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5390 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6800,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7483 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z615,Z4796,Z615,Z615⟩,⟨Z1387,(R (R Z5599 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2404,(R Z6878 u44 44),Z2404,Z2404⟩,⟨Z3425,(R (R Z7733 u28 28) u98 98),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4981 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1706 u98 98),Z5739,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2647,(R Z7046 u74 74),Z2647,Z2647⟩,⟨Z3677,(R Z7825 u52 52),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5029 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1814 u100 100),Z5778,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2701 84),(R Z7107 u74 74),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z293,(R (R Z4000 u32 32) u96 96),Z293,Z293⟩,⟨Z1064,Z5313,Z1064,Z1064⟩,⟨(R u71 Z2018 71),(R Z6727 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 Z2913 128),(R Z7343 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z455,(R (R Z4463 u32 32) u96 96),Z455,Z455⟩,⟨(R u57 Z1250 57),(R (R Z5432 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,(R Z6829 u28 28),Z2220,Z2220⟩,⟨(R u128 Z3247 128),(R Z7590 u28 28),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u30 Z664 30),Z4856,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1461,(R (R Z5619 u32 32) u96 96),Z1461,Z1461⟩,⟨(R Z2453 u79 79),(R (R Z6899 u52 52) u74 74),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3501,(R (R Z7757 u28 28) u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z5207,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1894,Z5803,Z1894,Z1894⟩,⟨Z2764,(R Z7152 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4203 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1103,Z1103⟩,⟨Z2050,Z6749,Z2050,Z2050⟩,⟨(R u121 Z2962 121),Z7416,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z529,Z4647,Z529,Z529⟩,⟨(R u30 Z1294 30),Z5475,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2271,(R Z6847 u28 28),Z2271,Z2271⟩,⟨Z3327,(R Z7630 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z723 7),Z4896,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2547 121),Z6965,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7776,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1003 84),(R (R Z5238 u32 32) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1923,(R Z5841 u112 112),Z1923,Z1923⟩,⟨Z2847,Z7204,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4369 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5375 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z6783 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z7456,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z579,Z4748,Z579,Z579⟩,⟨(R Z1365 u28 28),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6864,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,(R Z7692 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4946,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5651 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2625,(R Z7000 u28 28),Z2625,Z2625⟩,⟨Z3656,(R Z7800 u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1019 84),Z5279,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1977,Z5861,Z1977,Z1977⟩,⟨Z2872,(R Z7265 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,Z5396,Z1198,Z1198⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6807,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3114 128),(R Z7502 u28 28),(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z631,Z4810,Z631,Z631⟩,⟨Z1391,(R (R Z5603 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2408,(R Z6883 u52 52),Z2408,Z2408⟩,⟨Z3437,(R Z7740 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z859,(R (R Z4985 u32 32) u96 96),Z859,Z859⟩,⟨(R u36 Z1724 36),Z5748,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2655,(R (R Z7051 u52 52) u74 74),Z2655,Z2655⟩,⟨Z3708,(R Z7830 u52 52),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7835 u52 52),(R u1 Z12 1)⟩,⟨Z883,(R (R Z4990 u32 32) u96 96),Z883,Z883⟩,⟨Z1731,(R Z5754 u112 112),Z1731,Z1731⟩,⟨Z2660,(R Z7077 u74 74),Z2660,Z2660⟩⟩,⟨⟨Z269,Z3915,Z269,Z269⟩,⟨Z1027,Z5289,Z1027,Z1027⟩,⟨(R u7 Z1990 7),Z5869,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2877,(R Z7274 u44 44),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4446 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5403,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2189,Z6812,Z2189,Z2189⟩,⟨Z3211,(R (R Z7523 u28 28) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4830 u32 32) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1424,(R (R Z5608 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2425,(R Z6888 u74 74),Z2425,Z2425⟩,⟨Z3449,(R (R Z7745 u28 28) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),Z5046,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1822 36),Z5783,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2719,(R (R (R Z7129 u28 28) u74 74) u98 98),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z304 7),(R Z4022 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1074,Z5321,Z1074,Z1074⟩,⟨Z2024,(R Z6733 u74 74),Z2024,Z2024⟩,⟨(R Z2927 u118 118),(R Z7359 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z462,Z4539,Z462,Z462⟩,⟨(R u121 Z1268 121),(R (R Z5437 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z6834,Z2225,Z2225⟩,⟨(R Z3263 u125 125),(R (R Z7595 u28 28) u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4866,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1490,(R (R Z5624 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2507,(R Z6907 u28 28),Z2507,Z2507⟩,⟨Z3519,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3822,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z5216,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1900,Z5816,Z1900,Z1900⟩,⟨(R Z2771 u125 125),(R (R Z7163 u44 44) u74 74),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4261 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5350 u32 32) u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6760 u44 44),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z3020 57),Z7437,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4666 u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z5494,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z6852 u44 44),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3339,(R (R Z7648 u28 28) u44 44),Z3339,Z3339⟩⟩,⟨⟨Z773,Z4927,Z773,Z773⟩,⟨Z1572,(R (R Z5640 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2560,(R Z6978 u44 44),Z2560,Z2560⟩,⟨Z3608,(R Z7785 u52 52),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3859,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),(R (R Z5243 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,(R Z5848 u112 112),Z1937,Z1937⟩,⟨Z2853,Z7239,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4427 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z5380,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z6788,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z7468,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z591,Z4774,Z591,Z591⟩,⟨Z1372,(R (R Z5519 u32 32) u96 96),Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6870 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3388,Z7698,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z825 1),Z4951,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),(R Z5718 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u52 52),(R Z7020 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3666,(R (R Z7810 u52 52) u98 98),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R (R Z7849 u44 44) u52 52),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),Z5016,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1771 36),(R Z5761 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2664,(R Z7084 u74 74),Z2664,Z2664⟩⟩,⟨⟨Z286,(R Z3947 u112 112),Z286,Z286⟩,⟨Z1049,(R Z5296 u112 112),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7284,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4451 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z1220 84),Z5410,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2210 u44 44),(R Z6816 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7530 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4834 u32 32) u96 96),Z652,Z652⟩,⟨(R u84 Z1434 84),(R (R Z5612 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2439,(R Z6892 u74 74),Z2439,Z2439⟩,⟨Z3472,(R Z7749 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,Z5199,Z910,Z910⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z5787,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7134 u28 28) u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4038,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1078 30),Z5337,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2038,(R (R Z6740 u74 74) u98 98),Z2038,Z2038⟩,⟨(R u57 Z2945 57),Z7378,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,Z4600,Z514,Z514⟩,⟨(R u121 Z1276 121),(R (R Z5441 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,(R (R Z6840 u28 28) u98 98),Z2235,Z2235⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),(R Z7607 u98 98),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4874,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5628 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z6925,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,(R (R Z7768 u28 28) u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨Z969,(R (R Z5222 u32 32) u96 96),Z969,Z969⟩,⟨Z1909,Z5825,Z1909,Z1909⟩,⟨Z2828,(R Z7178 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z334,(R (R Z4317 u32 32) u96 96),Z334,Z334⟩,⟨Z1129,Z5365,Z1129,Z1129⟩,⟨(R (R Z2082 u100 100) u112 112),Z6772,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u57 Z3030 57),(R Z7446 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z548,Z4727,Z548,Z548⟩,⟨Z1352,Z5502,Z1352,Z1352⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z6857 u98 98),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3353,(R Z7656 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R Z783 u32 32),Z4935,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1579,(R (R Z5644 u32 32) u96 96),Z1579,Z1579⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6988 u44 44),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3613,Z7790,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,⟨(R u84 Z1012 84),Z5260,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5852 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2862,(R Z7250 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4433 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z5384,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,(R Z6796 u28 28),Z2131,Z2131⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7479 u44 44),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z596 u74 74),Z4793,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1381,Z5575,Z1381,Z1381⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,⟨Z3415,Z7713,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),Z4969,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z5730,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2644,(R (R Z7032 u44 44) u52 52),Z2644,Z2644⟩,⟨Z3672,(R Z7821 u52 52),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,Z5020,Z895,Z895⟩,⟨Z1803,Z5775,Z1803,Z1803⟩,⟨(R u84 Z2696 84),(R Z7100 u74 74),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z290,Z3990,Z290,Z290⟩,⟨Z1056,Z5308,Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z6724,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2910,(R Z7297 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z452,(R (R Z4458 u32 32) u96 96),Z452,Z452⟩,⟨Z1235,Z5417,Z1235,Z1235⟩,⟨Z2216,Z6822,Z2216,Z2216⟩,⟨(R u128 Z3244 128),(R Z7578 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z657,Z4849,Z657,Z657⟩,⟨(R Z1443 u96 96),(R (R Z5616 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6896 u74 74),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3493,(R Z7753 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z5204,Z935,Z935⟩,⟨Z1885,Z5794,Z1885,Z1885⟩,⟨Z2757,(R (R Z7145 u74 74) u98 98),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4071 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1087 30),(R (R Z5342 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2045,(R Z6745 u74 74),Z2045,Z2045⟩,⟨(R u121 Z2956 121),Z7404,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,Z4619,Z519,Z519⟩,⟨Z1282,Z5461,Z1282,Z1282⟩,⟨Z2239,(R (R Z6844 u28 28) u44 44),Z2239,Z2239⟩,⟨Z3323,(R Z7616 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),(R Z4886 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2541 121),(R Z6944 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3560,(R (R Z7772 u44 44) u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1000 84),Z5234,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1920,Z5835,Z1920,Z1920⟩,⟨Z2838,(R Z7198 u44 44),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z338 7),Z4334,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5371,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z6777 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4745,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1362 u28 28),(R (R Z5511 u32 32) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,(R (R Z6861 u52 52) u98 98),Z2310,Z2310⟩,⟨Z3373,Z7668,Z3373,Z3373⟩⟩,⟨⟨(R (R Z806 u79 79) u112 112),Z4943,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1597,(R (R Z5648 u32 32) u96 96),Z1597,Z1597⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6996 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3649,(R Z7794 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1016 84),Z5275,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5857,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2866,(R (R Z7255 u28 28) u52 52),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4437 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z5393,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6801,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3102 128),(R (R Z7484 u44 44) u52 52),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z620,Z4797,Z620,Z620⟩,⟨Z1388,(R (R Z5600 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2405,(R (R Z6879 u44 44) u52 52),Z2405,Z2405⟩,⟨Z3427,(R Z7734 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4982 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1714 36),Z5740,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2649,(R Z7048 u74 74),Z2649,Z2649⟩,⟨Z3689,(R Z7827 u44 44),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z5039 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1815 u100 100),Z5779,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2705 84),(R (R Z7118 u28 28) u74 74),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z294,Z4006,Z294,Z294⟩,⟨Z1067,(R (R Z5314 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u71 Z2019 71),Z6728,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2914,(R (R Z7354 u28 28) u98 98),Z2914,Z2914⟩⟩,⟨⟨Z456,(R (R Z4464 u32 32) u96 96),Z456,Z456⟩,⟨(R u57 Z1251 57),(R (R Z5433 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2221,Z6830,Z2221,Z2221⟩,⟨Z3254,(R Z7591 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u30 Z669 30),Z4862,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1473 u61 61),(R (R Z5620 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2463,(R Z6900 u74 74),Z2463,Z2463⟩,⟨Z3503,(R (R Z7759 u28 28) u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5208,Z943,Z943⟩,⟨Z1895,Z5805,Z1895,Z1895⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7153 u74 74),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4204 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R (R Z5346 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2054,(R Z6754 u28 28),Z2054,Z2054⟩,⟨(R u121 Z2963 121),(R Z7419 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z535,(R Z4650 u112 112),Z535,Z535⟩,⟨(R u30 Z1305 30),Z5476,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2272,(R Z6848 u98 98),Z2272,Z2272⟩,⟨Z3328,(R Z7633 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z725 7),Z4901,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R (R Z5636 u32 32) u96 96) u112 112),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u121 Z2548 121),Z6968,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7777,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z5239 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1924,(R Z5843 u112 112),Z1924,Z1924⟩,⟨Z2848,(R Z7211 u44 44),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4371 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5376,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6784,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R Z7457 u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z581,Z4749,Z581,Z581⟩,⟨(R Z1366 u28 28),(R (R Z5515 u32 32) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6865 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,(R (R Z7693 u28 28) u44 44),Z3382,Z3382⟩⟩,⟨⟨Z811,Z4947,Z811,Z811⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5652 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2626,(R Z7001 u98 98),Z2626,Z2626⟩,⟨Z3658,(R (R Z7801 u52 52) u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1020 84),Z5284,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1981 7),Z5864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2873,(R Z7267 u98 98),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5399 u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z6808 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨(R u128 Z3115 128),(R Z7508 u44 44),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z632,(R (R Z4813 u32 32) u96 96),Z632,Z632⟩,⟨Z1392,(R (R Z5604 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2409,(R Z6884 u74 74),Z2409,Z2409⟩,⟨Z3443,(R (R Z7741 u28 28) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z864,(R (R Z4986 u32 32) u96 96),Z864,Z864⟩,⟨(R u36 Z1725 36),Z5750,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2656,(R (R Z7058 u28 28) u74 74),Z2656,Z2656⟩,⟨Z3710,Z7831,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37846 ok37846)
