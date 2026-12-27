import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s39828 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 1103509463195516966) (lf 90117)) (node (lf 2886000675) (lf 954848888547246108) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 8043699249423435006004) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 1035940071595622476) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155211) (lf 100064887242806) (lf 1103509465611436106) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 864793394311331898) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080987069697327248) (lf 100062672257078) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 974947) (lf 119853881786458) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 7822194189957278826520) (lf 8560199065293870940192) (lf 46732801122323)) (node (lf 6863008549520194945170) (lf 810742495758942252) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 981886981401952314) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 1103492968507588616) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 963853891194765336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866551) (lf 8486484153190006341676) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245099727) (lf 1144019866924957760) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162431) (lf 1130507970409906202) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597579) (lf 3408255) (lf 134703328297008) (lf 1597579)) (node (lf 99517413499043) (lf 8486484144393913319452) (lf 99517413499043) (lf 99517413499043)) (node (lf 99739700883462732043010058) (lf 8486466143189543338036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960523) (lf 1008922871877861460) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552966797) (lf 131950724382792) (lf 7969849198544423469064) (lf 112711552966797)) (node (lf 3020251173) (lf 112161460944968) (lf 3020251173) (lf 3020251173)) (node (lf 8043744303020015894674) (lf 981884781439172662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 1144037459110953056) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 810731502924365848) (lf 8781623064364780814404) (lf 117108525703317)) (node (lf 16577454263) (lf 8486322023603420708908) (lf 16577454263) (lf 16577454263)) (node (lf 123159866671256) (lf 1080966173204283450) (lf 123159866671256) (lf 123159866671256)) (node (lf 3162383) (lf 1103472078054785036) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 1080947480969691160) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953567392) (lf 9371981911925203976236) (lf 12953567392) (lf 12953567392)) (node (lf 15101321377) (lf 981902372551442504) (lf 15101321377) (lf 15101321377)) (node (lf 3195211) (lf 134700912214048) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 119858042855514) (lf 1103490773108179006) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1144000075715657756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 98964100382772) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 1080980466855444564) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 8053882891) (lf 7305577262904345001996) (lf 1187979)) (node (lf 7449468971) (lf 963886879764824148) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1080963974181027894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 131949449314404) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905049) (lf 7896071238244798824472) (lf 14429905049) (lf 14429905049)) (node (lf 34638576050203) (lf 864785693569187884) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 918839883811356736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 1130525561656688652) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 774704902646890524) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1144037459110920264) (lf 6778560549) (lf 6778560549)) (node (lf 3359067) (lf 1103473179177041956) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 864790088797028363) (lf 1103509465208782916) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 98967321608244) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893198023) (lf 864791188845625398) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735759) (lf 1144031961552814166) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187981) (lf 810740302104395800) (lf 8560262104693537964044) (lf 1187981)) (node (lf 11216124826914795126800) (lf 1144034163394855002) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577650887) (lf 1080966172667084858) (lf 16577650887) (lf 16577650887)) (node (lf 2089087) (lf 1130488177992351752) (lf 2089087) (lf 2089087))) (node (node (lf 10805780629) (lf 1143997876692123672) (lf 10805780629) (lf 10805780629)) (node (lf 69823350956063) (lf 918828889097732140) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701911) (lf 981890278594658368) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 1103490770289606676) (lf 3211569) (lf 3211569))) (node (node (lf 106113677893785) (lf 819740901202378780) (lf 106113677893785) (lf 106113677893785)) (node (lf 56630687899719) (lf 8855301945472603127860) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 954875277900152908) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375461) (lf 1130534359360454692) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 138000118186026) (lf 286731)) (node (lf 15235063971) (lf 85769021095964) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 8855355988668131672116) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 1080976068808933452) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 102261695397895) (lf 1103503968992739416) (lf 1155085)) (node (lf 102815948431523) (lf 102265856540730) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 918834386253217846) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 1035947768177016922) (lf 2023669) (lf 2023669))) (node (node (lf 46731190509573) (lf 774702705905336344) (lf 8560262118987189125158) (lf 46731190509573)) (node (lf 3557072917) (lf 8264952087519248678956) (lf 3557072917) (lf 3557072917)) (node (lf 53332287234073) (lf 9371954898024021098554) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 1103503963624030216) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 981868288764755992) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287689398) (lf 1008900881242652716) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1008928926708973774) (lf 1008918473160097864) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3350935) (lf 1130512368456482842) (lf 3350935) (lf 3350935)))) (node (node (node (lf 873787397950750852) (lf 702645114081869848) (lf 134703730999344) (lf 873787397950750852)) (node (lf 99517413499013) (lf 1008892085552283676) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 8265123228703135580212) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 1035944469373681748) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980976582794) (lf 116555346771979) (lf 7969885227341442498568) (lf 7527046286980976582794)) (node (lf 95119165653132) (lf 123156577386568) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972254741) (lf 1008906379203444790) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 123153356243040) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626117) (lf 7084369463003828371480) (lf 8781695132953935151192) (lf 99516339626117)) (node (lf 3691421721) (lf 837764093523214380) (lf 3691421721) (lf 3691421721)) (node (lf 1558297154224275482) (lf 954868679756546112) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 1130496974353940492) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 1143997876692516888) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1080958476622889004) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764448) (lf 117655797940296) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342667) (lf 1130511269347491872) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 139649252048907) (lf 1130525565012131902) (lf 11074117765)) (node (lf 127005338443943) (lf 94569275097132) (lf 127005338443943) (lf 127005338443943)) (node (lf 990904631520952460) (lf 1035926878395613236) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574823) (lf 8855419057754612645974) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695883) (lf 131948912394247) (lf 8559955859918876213260) (lf 1695883)) (node (lf 11745452199) (lf 116559507816532) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 7896071256936496496698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 126451891126374) (lf 16577781975) (lf 16577781975))) (node (node (lf 14362787992) (lf 8855301930079440338968) (lf 14362787992) (lf 14362787992)) (node (lf 1414162721943142426) (lf 963864884029227052) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 7896161332227578953792) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 1130534357749841932) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 8043555121041219354652) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8043618184630142189620) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 8053882952) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 137999715532836) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92918464454789) (lf 98962757812235) (lf 1103492972668338246) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 1144013272673927220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714439) (lf 8265006136212335362102) (lf 16040714439) (lf 16040714439)) (node (lf 1144046262788341966) (lf 9371981935014948159574) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1204243) (lf 918826693161484312) (lf 7969741118750436147220) (lf 1204243)) (node (lf 3691421747) (lf 126455112319076) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 7896125300132025040954) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563509310) (lf 1103473177297993736) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14563942553) (lf 918817894920978456) (lf 14563942553) (lf 14563942553)) (node (lf 96114251527134608856891438) (lf 954857685714108460) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 69825364451359) (lf 1008911876358930496) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375413) (lf 1103509461987557396) (lf 3375413) (lf 3375413))) (node (node (lf 106113677861009) (lf 7527109337371195686940) (lf 106113677861009) (lf 106113677861009)) (node (lf 98531217821732469624815622) (lf 954862082686779444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941351) (lf 963882477154910284) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178857) (lf 1103486373450989606) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 1130512369530224682) (lf 548899)) (node (lf 12013887651) (lf 918820092602056732) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 8265096207105371308084) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 8486466160781729382484) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017446539126980612) (lf 918839886428602432) (lf 1103512765085892696) (lf 81000834017446539126980612)) (node (lf 837765199746654346) (lf 963875884648546368) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698586323) (lf 954863183272247350) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 119854821359706) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657363) (lf 810731500642664472) (lf 891817184522125360) (lf 86321931657363)) (node (lf 134152566751380) (lf 8855247897879028072492) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622509781) (lf 102262635266106) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 1103512759717183496) (lf 3211529) (lf 3211529))) (node (node (lf 981870491076804746) (lf 1008889887468552216) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 1035922479141126188) (lf 1581121) (lf 1581121)) (node (lf 1144036915530088654) (lf 112158239719496) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162439) (lf 1130531060154433562) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 864776894657298439) (lf 134705073340464) (lf 2483101701)) (node (lf 810742502000967812) (lf 85769960849436) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 927853687049044106) (lf 9371927873127721943092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876621) (lf 1144030862041186388) (lf 876621) (lf 876621))) (node (node (lf 647185) (lf 119853881704455) (lf 5682263784414951669772) (lf 647185)) (node (lf 11611177100) (lf 131952670539848) (lf 11611177100) (lf 11611177100)) (node (lf 1531272257522401300) (lf 1080963973644058678) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147495) (lf 1144037459111116896) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 819738701776470040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120623129) (lf 8486340038001930223660) (lf 8120623129) (lf 8120623129)) (node (lf 121510733373595) (lf 105559827742784) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 1130507969470382092) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682645) (lf 92369446305820) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 7527091336166825705524) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 119853881704520) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 1130514567882424352) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 981879282806915079) (lf 1103490773510832196) (lf 13221798021)) (node (lf 127005875364007) (lf 819754099502661684) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 1144013269855191092) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 1008923971389489238) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1140957193) (lf 139646433312779) (lf 8191048000041778364428) (lf 1140957193)) (node (lf 16040452263) (lf 117659019280470) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 864793390150582330) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032793) (lf 1144040757646000230) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214797333) (lf 954846689523990552) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078618) (lf 1035922479140896812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 954868682172563520) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 1103472078591655956) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777241) (lf 774704904928591900) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 7527136372163099492404) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 126451891093576) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244383) (lf 1103490771363348516) (lf 3244383) (lf 3244383)))) (node (node (node (lf 83572548509828) (lf 98965375500340) (lf 1130525565549002822) (lf 83572548509828)) (node (lf 1400875) (lf 963870387090407478) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 8855301946572114755638) (lf 16175079631) (lf 16175079631)) (node (lf 9372026984762097385646) (lf 1080981566367072342) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013707411) (lf 92369178099736) (lf 8560262109091584475156) (lf 12013707411)) (node (lf 12550840499) (lf 139649252048996) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 8265096210403906191418) (lf 66526963769431) (lf 66526963769431)) (node (lf 1148555360443678942) (lf 134699301601288) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 119307817394313) (lf 954846690597830680) (lf 119307817394313) (lf 119307817394313)) (node (lf 96114251522628260181950494) (lf 8043744281021662281772) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424395685918) (lf 105560230625344) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227961) (lf 1103469879971020826) (lf 3227961) (lf 3227961))) (node (node (lf 864779649611399312) (lf 9371783744745506291740) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 127008023044291) (lf 98962757976116) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 1008918473428697164) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 1103490771497566246) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1103509463463952426) (lf 1335429)) (node (lf 55528894341157) (lf 8855392004271011168284) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 954862085102796852) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957033582760) (lf 981901274113589332) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 112711552868493) (lf 105562445267008) (lf 1130534363252768862) (lf 112711552868493)) (node (lf 26941055131685) (lf 105564391424064) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 963870382527004726) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1035951066443448416) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 8043591147639215128600) (lf 7969885260326791331908) (lf 117108525670547)) (node (lf 4228309031) (lf 7527091331768779194412) (lf 4228309031) (lf 4228309031)) (node (lf 123159866687700) (lf 9371981919621785370682) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326217) (lf 1103466580496564236) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 1080947480969642008) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362477601) (lf 1144008871808630828) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457315872) (lf 116555346772040) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 1103473178908606496) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 85771236081692) (lf 134706147213360) (lf 4630618117)) (node (lf 56628540203047) (lf 1035913684256079900) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 9371954894725486215220) (lf 1679437) (lf 1679437)) (node (lf 925741) (lf 9371981933915436531796) (lf 925741) (lf 925741))) (node (node (lf 385055) (lf 126450683117579) (lf 6272559594774731063308) (lf 385055)) (node (lf 4228259887) (lf 112161461141580) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 1035927977907241014) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 1144040757645852772) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 837753100688637976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705049) (lf 8043645201829859950636) (lf 8120705049) (lf 8120705049)) (node (lf 9224371956933029675210) (lf 105561169920064) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 1103492968776024076) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489084556) (lf 92369446699036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 8264961099116549947444) (lf 15235342531) (lf 15235342531)) (node (lf 7047258211) (lf 123152013983816) (lf 7047258211) (lf 7047258211)) (node (lf 3408215) (lf 1103509462792863776) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 94567328989228) (lf 1103500669115629636) (lf 581639)) (node (lf 1035927981531660455) (lf 954862088324022324) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1695947) (lf 8043618185729653817398) (lf 1695947) (lf 1695947)) (node (lf 110621361574202983892762670) (lf 1035945568885309526) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473609) (lf 702645111464624152) (lf 7453250294686092181516) (lf 3288473609)) (node (lf 62125695672337) (lf 119858042536026) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134471) (lf 981886979388538938) (lf 14430134471) (lf 14430134471)) (node (lf 2056379) (lf 1144046255204139120) (lf 2056379) (lf 2056379))) (node (node (lf 2214797321) (lf 1035911484024619032) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 1144008871808401452) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8486466149786613104704) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 134700106907668) (lf 3244331) (lf 3244331))) (node (node (lf 87045020344130017658339344) (lf 810733701947621404) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 116561454579844) (lf 8265006135112823734324) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407277777063) (lf 139646433312840) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 1103500666968145956) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106507) (lf 864791193341919286) (lf 1130534361642156102) (lf 106507)) (node (lf 58827831894059) (lf 100066833285174) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079569) (lf 963870381587365942) (lf 16175079569) (lf 16175079569)) (node (lf 7584210993) (lf 1008926170412744794) (lf 7584210993) (lf 7584210993))) (node (node (lf 1728659) (lf 1144006674530418712) (lf 7305766425083811184672) (lf 1728659)) (node (lf 12282388643) (lf 139649252049002) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 963872581550260282) (lf 66526426882073) (lf 66526426882073)) (node (lf 9408965512754617893054) (lf 1103489669972656136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 50031738724379) (lf 8043744270026546003992) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 963864885371519020) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862875) (lf 1035933474525855808) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440955) (lf 1130494776270176282) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453030032) (lf 864776897073512476) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 126458200121538) (lf 98964100153396) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870067985174806694) (lf 112157300392012) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 1103500667102363686) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 1130531060959739942) (lf 155653)) (node (lf 11208532131) (lf 981870486714122268) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 9371981929517390020684) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1269899) (lf 864793387331960839) (lf 1130531063375659082) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 102265856262202) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429406352) (lf 1080963973643829302) (lf 131956429406352) (lf 131956429406352)) (node (lf 811091) (lf 1080983764853358682) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 8043555118842196099096) (lf 8560262115688654241824) (lf 29139004497941)) (node (lf 1482805) (lf 7527082324569524437036) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 9371927876426256826426) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 1130514566271811592) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 9371909843336049639448) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551866543) (lf 981879283881033772) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612375) (lf 1080969471739166784) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244351) (lf 1103489671180615706) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3441023) (lf 138001863180336) (lf 1335443)) (node (lf 99517413531813) (lf 981870487788011548) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291179273090748661770) (lf 963869283418030132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 8855446078252865290324) (lf 7449960491) (lf 7449960491))) (node (node (lf 6346382602072256233604) (lf 1035940073810214988) (lf 7305793433487435923464) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 116559507521608) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 981884782378696758) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 8855473106447699329120) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190661) (lf 8855247886883911794712) (lf 8191327255104513048646) (lf 99516071190661)) (node (lf 16577388711) (lf 819749697295401004) (lf 16577388711) (lf 16577388711)) (node (lf 1794139) (lf 9372026955618059157562) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 1130493675819008012) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 83570937643032) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581216) (lf 1080958476085968940) (lf 1581216) (lf 1581216)) (node (lf 15101305049) (lf 1008923970718318664) (lf 15101305049) (lf 15101305049)) (node (lf 3244363) (lf 137999447097376) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 11275427940) (lf 1130512370872401982) (lf 11074084997)) (node (lf 100616656707747) (lf 1080949680529866780) (lf 100616656707747) (lf 100616656707747)) (node (lf 112713566560397) (lf 1144013269855141940) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 9372026969911710318676) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 9329115236) (lf 7453151215494289850380) (lf 1433745)) (node (lf 4228243495) (lf 1008922876038611028) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 1144014369366933558) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783975) (lf 1144046255204073572) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429905043) (lf 864774698050256920) (lf 14429905043) (lf 14429905043)) (node (lf 1414164371814629418) (lf 864785694508711980) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305051) (lf 918839884214009920) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 1103509461450686476) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 7527046286976412385308) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 819754096281436212) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134550210374361710628) (lf 126450683117640) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391835) (lf 1130494776941264932) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 918833289358835764) (lf 1130531062973005892) (lf 9740205138888510980100)) (node (lf 128104447385737) (lf 98967321657396) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972619) (lf 7527136373262611120182) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735727) (lf 1035945569153761366) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805715081) (lf 819747501359153176) (lf 7010456383720266088468) (lf 10805715081)) (node (lf 91882494649641645491191824) (lf 123156577419360) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571270) (lf 102262635036730) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826438225983) (lf 1103469878763061256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268876937) (lf 8265060162915189489688) (lf 10268876937) (lf 10268876937)) (node (lf 34638576148511) (lf 8855355984270085161004) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701855) (lf 981890278997311552) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244337) (lf 1130514567077117972) (lf 3244337) (lf 3244337))) (node (node (lf 123705863938201) (lf 819740902141902876) (lf 123705863938201) (lf 123705863938201)) (node (lf 56630687948871) (lf 864790092555223092) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526567) (lf 8855392030659290234956) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 1130496976098770982) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 1130507971483648042) (lf 548875)) (node (lf 11476983971) (lf 1080949679992668188) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 918833288083767348) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454227529) (lf 9372026965513663807564) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 102261695397899) (lf 1130525566756962392) (lf 42334217805837)) (node (lf 102816082649251) (lf 1144016571208810554) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 918834386655871030) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 8855473103149164445786) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 774702706844860440) (lf 1044928579018031146) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 810742497637990444) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769369) (lf 1035930175722520634) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 1130525561388253192) (lf 3514795) (lf 3514795))) (node (node (lf 120409073885339) (lf 9371927857734559154200) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019871287689390) (lf 8486511174787770613804) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144037465621479638) (lf 112156897542216) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3547567) (lf 1130514567479771162) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 810731505138958360) (lf 138002265882672) (lf 1089541)) (node (lf 810742502202319010) (lf 1035913683048103964) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 120410282221763) (lf 981883681524891700) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 116555346903124) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046286980775231620) (lf 116557561659476) (lf 8560181037701221892104) (lf 7527046286980775231620)) (node (lf 11611226276) (lf 11275108424) (lf 11611226276) (lf 11611226276)) (node (lf 1531272257522516036) (lf 1008906380142968886) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007221) (lf 1144037459111002208) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670533) (lf 819738699897421848) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623157) (lf 8043618180232095678508) (lf 8120623157) (lf 8120623157)) (node (lf 1558297154224209946) (lf 963875879145504832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 134699570036748) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682651) (lf 774711505353801756) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 9372026947921477763116) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1144031961552699464) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 1103490771094913056) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 837764092583575559) (lf 1103509464806129726) (lf 13221601413)) (node (lf 127005875314855) (lf 1035922483570327596) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 9371981916323250487348) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 981902374564741206) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695919) (lf 131950724382826) (lf 8781316788803793485836) (lf 1695919)) (node (lf 12819226795) (lf 1144030864859971668) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856315822162) (lf 8043645209526441345082) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577781943) (lf 1144040757645885542) (lf 16577781943) (lf 16577781943))) (node (node (lf 14362787986) (lf 864774699392434200) (lf 14362787986) (lf 14362787986)) (node (lf 105015911276715) (lf 981879282807144492) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 8265096213702441074752) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 1130488178797658132) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 8264916049926136627228) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 837768493448773684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 139646433263688) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 1103486373316771876) (lf 3539291) (lf 3539291)))) (node (node (node (lf 92919001325701) (lf 98965375451188) (lf 1130514570432561222) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 864791195288076342) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040845519) (lf 864791190724673590) (lf 16040845519) (lf 16040845519)) (node (lf 1144046262788341934) (lf 1080981565830152278) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1812111379) (lf 954855490180513816) (lf 8781397857995132813332) (lf 1812111379)) (node (lf 3959857203) (lf 11275157604) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 8043699252721969889338) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388959) (lf 1130494775062216712) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14563877001) (lf 9371864807339775852568) (lf 14563877001) (lf 14563877001)) (node (lf 96114251527134608856891422) (lf 954857686116761644) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 69825364418591) (lf 1008911876761583680) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391797) (lf 1130531059751780372) (lf 3391797) (lf 3391797))) (node (node (lf 123705863905425) (lf 8043618171436002656284) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217821735768226848774) (lf 963869282075738164) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 9371909871923351961676) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309929) (lf 1130507971215212582) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 1130514568553513002) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 918820093944234012) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098123534404) (lf 954862083760619572) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282196226605860044872) (lf 963886875604074580) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 81000834017453136398098442) (lf 963875882702389312) (lf 1130534362850115672) (lf 81000834017453136398098442)) (node (lf 837764100167843978) (lf 981890283158061120) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 954863183674900534) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 1144034160576118874) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190675) (lf 7527082313574408159256) (lf 972881979022753840) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 810742498980167724) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764505) (lf 1144016568390025274) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 1130534357481406472) (lf 3227913) (lf 3227913))) (node (node (lf 981886983818403978) (lf 9371954879332323426328) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4362592305) (lf 94565114347564) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 963886874261880904) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 1103512760925143066) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 954848892238331932) (lf 138003608223792) (lf 4630585349)) (node (lf 810742502202318980) (lf 1144000075715608604) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 981897982156300426) (lf 1008905279289163828) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 876589) (lf 1035944469642133588) (lf 876589) (lf 876589))) (node (node (lf 253963) (lf 119856096428122) (lf 5903624713299868942348) (lf 253963)) (node (lf 1433647) (lf 11275272264) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 100063612010550) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 126450951569508) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822122132367603810436) (lf 819738702179123224) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362510361) (lf 837764095804915756) (lf 4362510361) (lf 4362510361)) (node (lf 122610245066955) (lf 1035933474257174592) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 1103489670241091596) (lf 3293467) (lf 3293467))) (node (node (lf 121506572181645) (lf 954855490448949276) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 7822239241346715402292) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1080983764853276744) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 1103500666699710496) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7231862348606289805445) (lf 981879286095626284) (lf 1130512371275055172) (lf 7231862348606289805445)) (node (lf 819750800968704162) (lf 864790095776448564) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 6375989319) (lf 1080962874669400116) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 8855446079352376918102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 139646433427467) (lf 8781343810401557757964) (lf 2214731789)) (node (lf 16040583343) (lf 117659019329622) (lf 16040583343) (lf 16040583343)) (node (lf 14967054551) (lf 864793391090106426) (lf 14967054551) (lf 14967054551)) (node (lf 1693419988264484952) (lf 131949449314410) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1677893641) (lf 963853888912949272) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998013082) (lf 94565114118188) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 9371900858127027437632) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 1103473178103300116) (lf 3326247) (lf 3326247))) (node (node (lf 53328528777233) (lf 810733699665920028) (lf 53328528777233) (lf 53328528777233)) (node (lf 116561924366530) (lf 7822284277342989189172) (lf 116561924366530) (lf 116561924366530)) (node (lf 128108608643271) (lf 1144040757645852744) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277151) (lf 1130512369127571492) (lf 3277151) (lf 3277151)))) (node (node (node (lf 92368641532036) (lf 98965375615028) (lf 1103509465343000646) (lf 92368641532036)) (node (lf 32438747504683) (lf 981884785599922230) (lf 32438747504683) (lf 32438747504683)) (node (lf 16175079629) (lf 864791192066850870) (lf 16175079629) (lf 16175079629)) (node (lf 1144045712428351662) (lf 9372026971011221946454) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161191059) (lf 92369178148888) (lf 7010483408616565243930) (lf 14161191059)) (node (lf 12148170915) (lf 1080990365681320038) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348761) (lf 954865382295502906) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555360443678910) (lf 137997836484616) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 972865490711117960) (lf 954846691000483864) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691405495) (lf 8265105209906579554348) (lf 106115691405495) (lf 106115691405495)) (node (lf 105785658223678075989245982) (lf 1080969471202197568) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277113) (lf 1130491477735243802) (lf 3277113) (lf 3277113))) (node (node (lf 1008894837687255184) (lf 864776895194464284) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127008023109831) (lf 1035926877187407924) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 8855446073854818779212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162479) (lf 1130512369261789222) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1130531061228175402) (lf 1597573)) (node (lf 10773132750418740527108) (lf 8265105201110486532124) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 8043744285419708792884) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638249640) (lf 981901275053113428) (lf 15638249640) (lf 15638249640))) (node (node (lf 95118293049477) (lf 1080969471201902599) (lf 1103512766159634536) (lf 95118293049477)) (node (lf 26941055131661) (lf 1080969474960392256) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 963870382929657910) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 123152416669792) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 8264952076524132401176) (lf 8560181070686570725444) (lf 117110136283283)) (node (lf 12819292339) (lf 8043600165833586163756) (lf 12819292339) (lf 12819292339)) (node (lf 1008925627905638552) (lf 1080966172667363386) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178765) (lf 1130488178260787212) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 83570937593880) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567392) (lf 1035922479409578028) (lf 12953567392) (lf 12953567392)) (node (lf 193520556769312) (lf 1080980466318344264) (lf 193520556769312) (lf 193520556769312)) (node (lf 3342663) (lf 1130494776672829472) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 100066832859147) (lf 138004682096688) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 9371981903129110954012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 1035926877187637300) (lf 42336231399437) (lf 42336231399437)) (node (lf 827469) (lf 1080980466318524500) (lf 827469) (lf 827469))) (node (node (lf 647199) (lf 9329000548) (lf 666609713886167052) (lf 647199)) (node (lf 7449485359) (lf 112161461190732) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 1080963973644107830) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 131948912394340) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957885309060) (lf 864774696171208728) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405158271735988248) (lf 8265006130714777223212) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 9224371956933029675162) (lf 1144019866924679232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 1130514566540247052) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 6641602571436743295004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 819754094939258932) (lf 14161633475) (lf 14161633475)) (node (lf 6778806341) (lf 123152416637000) (lf 6778806341) (lf 6778806341)) (node (lf 3424599) (lf 1130531060557086752) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 94567329103916) (lf 1130522266879852612) (lf 1122313)) (node (lf 1035927981531652258) (lf 963869287578779700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695943) (lf 837769592960401462) (lf 1695943) (lf 1695943)) (node (lf 140203907735783) (lf 117654858530902) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288604689) (lf 702645111867277336) (lf 8560054939110678544396) (lf 3288604689)) (node (lf 62126769446929) (lf 1035947772337766490) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804653068487) (lf 1008908577555415098) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056413) (lf 1103458883646619656) (lf 2056413) (lf 2056413))) (node (node (lf 48930482233353) (lf 83569997840408) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244535) (lf 7822338316140471222316) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 963875880487796800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 137998641790996) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919820304) (lf 8855247889082935050268) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 116561924366468) (lf 864790091213045812) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805324288199) (lf 131949449314376) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440993) (lf 1130525563267301412) (lf 3440993) (lf 3440993)))) (node (node (node (lf 221195) (lf 100062269456395) (lf 1103500669518282826) (lf 221195)) (node (lf 58827831861283) (lf 1080963977402253366) (lf 58827831861283) (lf 58827831861283)) (node (lf 131956429406412) (lf 1008906378532159542) (lf 131956429406412) (lf 131956429406412)) (node (lf 62129856913457) (lf 8855446081551400173658) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 6641602569237720039448) (lf 7969849211738563002400) (lf 12013756563)) (node (lf 12282388627) (lf 131952670605424) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 9371909862027747311674) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 1130511267736879112) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 8265105198911463276568) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117047) (lf 9371909854331165917228) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025162959) (lf 1035933475465379904) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473723) (lf 1130496975293464602) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 864776897476165660) (lf 1335331) (lf 1335331)) (node (lf 126458200178887) (lf 1144013269854912564) (lf 126458200178887) (lf 126458200178887)) (node (lf 1908841) (lf 1080976068271964236) (lf 1908841) (lf 1908841)) (node (lf 3309935) (lf 1130522264866586662) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 1103512761730449446) (lf 286725)) (node (lf 11476967587) (lf 1008892084880998428) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 918833286741590068) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243913) (lf 1080976068272013388) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1400971) (lf 864793392365174842) (lf 1103512764146368586) (lf 1400971)) (node (lf 96218878664867) (lf 981886984623177786) (lf 96218878664867) (lf 96218878664867)) (node (lf 131956429389968) (lf 100063611781174) (lf 131956429389968) (lf 131956429389968)) (node (lf 679987) (lf 119854821310554) (lf 679987) (lf 679987))) (node (node (lf 46731190542357) (lf 774702705502683160) (lf 8560054952304818077732) (lf 46731190542357)) (node (lf 3557187621) (lf 7822230229749414133804) (lf 3557187621) (lf 3557187621)) (node (lf 66526426865689) (lf 1008908577824047162) (lf 66526426865689) (lf 66526426865689)) (node (lf 3285391) (lf 1103500665089097736) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 8265123213309972791320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833775) (lf 981879284820557868) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612367) (lf 1144019866925072448) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277119) (lf 1130511268944838682) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3473791) (lf 134703462531120) (lf 1597587)) (node (lf 95119098552453) (lf 981870488727535644) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291233317385855918090) (lf 963869284357554228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7181459499) (lf 1008922872817385556) (lf 7181459499) (lf 7181459499))) (node (node (lf 7526974222789667537028) (lf 112159515148364) (lf 7969876220142187741192) (lf 7526974222789667537028)) (node (lf 3288703013) (lf 117659019165768) (lf 3288703013) (lf 3288703013)) (node (lf 48933972369429) (lf 9371927874227233570870) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 1035951067651424352) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235077) (lf 810731503863889944) (lf 8560262136579375169606) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 819749698234925100) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 1144016568390189114) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1103473177566429196) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305586188) (lf 1143997876692402200) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 94566053920812) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 117654455763016) (lf 15101304993) (lf 15101304993)) (node (lf 3260747) (lf 1130507970812559392) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221568645) (lf 126455112318987) (lf 1130514569895690302) (lf 13221568645)) (node (lf 127004935774371) (lf 94569274867756) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758931085) (lf 1035926877456089140) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574827) (lf 1144030862041350228) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 126450951569415) (lf 7969660049559096819724) (lf 1695889)) (node (lf 7449468967) (lf 116559507652692) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 864793387868880954) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 139646433427556) (lf 17114783959) (lf 17114783959))) (node (node (lf 12215058578) (lf 8486367048604578218008) (lf 12215058578) (lf 12215058578)) (node (lf 1414164371814629402) (lf 918828887084433452) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 8855355995265201438784) (lf 14832853205) (lf 14832853205)) (node (lf 3293473) (lf 1130531059214909452) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 7822194192156302082076) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 9371765743541136310324) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 7114358856) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 1130496975964553252) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143286557491204) (lf 954862086377865268) (lf 1103512763743715396) (lf 9740205143286557491204)) (node (lf 92919873962120) (lf 1080962877890625588) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040714443) (lf 7822284278442500816950) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 8855473100950141190230) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187977) (lf 864783497632940056) (lf 7010483405318030360596) (lf 1187977)) (node (lf 11216124835161333678096) (lf 123156577468512) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777753) (lf 1144016568389795898) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 1130491476527284232) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14563877013) (lf 918817893578801176) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705591) (lf 9371864818334892130348) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 981890279936835648) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 1103500665894404116) (lf 3260721) (lf 3260721))) (node (node (lf 106113677893777) (lf 7084387479601361141788) (lf 106113677893777) (lf 106113677893777)) (node (lf 98530627489893313900199942) (lf 9371810779537410097204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 954875279242330188) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 134701314867238) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 1103489672254357546) (lf 286739)) (node (lf 12013854883) (lf 85769960620060) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 9371864822732938641460) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 8265105231896812109908) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 102263910383674) (lf 1103509466550960216) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 105564391145536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 918834387595395126) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 9371981937213971415130) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122309) (lf 6715425574329711493144) (lf 7969885246033140170794) (lf 46732801122309)) (node (lf 99517816152213) (lf 8486313016404165951532) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426767385) (lf 102261695742010) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 1103509461182251016) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1008889886126374936) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287656622) (lf 1008900881645305900) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1144037465621479630) (lf 112157300195400) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178821) (lf 1130522264061280282) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 954846693215076376) (lf 134704670638128) (lf 872488965)) (node (lf 774711505958748292) (lf 85769021325340) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 120410416439491) (lf 981883681927544884) (lf 120410416439491) (lf 120410416439491)) (node (lf 925803) (lf 1080980466318475348) (lf 925803) (lf 925803))) (node (node (lf 139275) (lf 117657073287254) (lf 8191327221019652587528) (lf 139275)) (node (lf 11611226252) (lf 126455112319048) (lf 11611226252) (lf 11611226252)) (node (lf 1531272257522515988) (lf 1035927976699265078) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023543) (lf 1080987063925211232) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 7527091320773662916632) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362526745) (lf 8264979109117012951084) (lf 4362526745) (lf 4362526745)) (node (lf 1558295504352788506) (lf 981890277923422272) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 137998104920076) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230805) (lf 810740302372831260) (lf 121506572230805) (lf 121506572230805)) (node (lf 13356277955) (lf 7084369478396991160372) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1008926169741606984) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 1130512368859136032) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 837764098019508268) (lf 1130531062570352702) (lf 11074183301)) (node (lf 127005338427555) (lf 94569275146284) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214727) (lf 1080962874132480052) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 9371927891819419615318) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 113261375783050) (lf 8053932043) (lf 6272586616372495335436) (lf 113261375783050)) (node (lf 16040452267) (lf 981902377785966678) (lf 16040452267) (lf 16040452267)) (node (lf 12618104419557713788998) (lf 8265006138411358617658) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577650871) (lf 1080990362460094566) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 9371810764144247308312) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 1008900880974020652) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 954868680830386240) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 1103469879568367636) (lf 3227943) (lf 3227943))) (node (node (lf 53328528793629) (lf 774704904525938716) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681079912863791333380) (lf 837768493851426868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 126450951569480) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162463) (lf 1130507971080994852) (lf 3162463) (lf 3162463)))) (node (node (node (lf 92919001391241) (lf 98963160465415) (lf 1103500669249847366) (lf 92919001391241)) (node (lf 127554691580040) (lf 100066833006646) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101190349) (lf 8486367065097252634678) (lf 15101190349) (lf 15101190349)) (node (lf 1080995317645164718) (lf 117655798104150) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220755) (lf 963862689435271192) (lf 972858889278455828) (lf 1220755)) (node (lf 3959873587) (lf 131952670539876) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 8265060181606887161914) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310257855) (lf 1103475376321282056) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88520954912905) (lf 7896161310237346398232) (lf 88520954912905) (lf 88520954912905)) (node (lf 96114251527134608856825886) (lf 954857687056285740) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105784551419033653416149022) (lf 1008911877701107776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506485) (lf 1103512760522489876) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454617) (lf 837755299309240348) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217821735768159698950) (lf 981883680853655604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 981896875664425036) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342697) (lf 1103489671985922086) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1130522265135022122) (lf 1138821)) (node (lf 8338730055520019054755) (lf 954848889621086236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098123517960) (lf 954862084163272756) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789404841) (lf 8855401042256591503444) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95118293082253) (lf 981890281211904064) (lf 1103509466953613406) (lf 95118293082253)) (node (lf 837765199679471754) (lf 1008911880922333248) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916691) (lf 954863184614424630) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 9372026973210245202010) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 7822230218754297856024) (lf 1044953867785797680) (lf 117108257235091)) (node (lf 134152566636692) (lf 7084369473998944649260) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709622509721) (lf 1035930175990972474) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 1103463281961631756) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 1035911484024848408) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4362592289) (lf 1080958476085919788) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018337) (lf 1008922871206674504) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 1130534358689366042) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 963856091493089308) (lf 134705744511024) (lf 1409392645)) (node (lf 1368103) (lf 1035913683316555804) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 1008905279691817012) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 925797) (lf 8855473099850629562452) (lf 925797) (lf 925797))) (node (node (lf 385035) (lf 119856096542810) (lf 6051198665889813790732) (lf 385035)) (node (lf 3288719403) (lf 139649252048968) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1144014369366769718) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 1080990361923141732) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957885309074) (lf 819738703118647320) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705077) (lf 9371783753541599313964) (lf 8120705077) (lf 8120705077)) (node (lf 122610245066907) (lf 105560230395968) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 1103490769752735756) (lf 3375389) (lf 3375389))) (node (node (lf 720662262378037388) (lf 92369446535196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 7896026217641687826484) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 119854821228616) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 1130522264463933472) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 94567328940076) (lf 1103492972534120516) (lf 73735)) (node (lf 1035923583082487970) (lf 98967321378868) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7449731143) (lf 1144013269855305780) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 1008923972329013334) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473613) (lf 756690509505986584) (lf 7010483400919983849484) (lf 3288473613)) (node (lf 1071961176664260774) (lf 117659019444310) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564384967) (lf 9371810782835944980538) (lf 14564384967) (lf 14564384967)) (node (lf 2089211) (lf 1144046255204073578) (lf 2089211) (lf 2089211))) (node (node (lf 48929945329673) (lf 1008889885857742872) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126002723126591642) (lf 1080958476085690412) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832738461) (lf 8265105220901695832128) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 1130494775867523092) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293661) (lf 7896017197248293535772) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 7896071253637961613364) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 131948912394312) (lf 128108608643239) (lf 128108608643239)) (node (lf 3318163) (lf 1103492970386636836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92369178402948) (lf 1144013269854748683) (lf 1130531063107223622) (lf 92369178402948)) (node (lf 58827831877675) (lf 1008906383364194358) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101173905) (lf 9371810780636921724982) (lf 15101173905) (lf 15101173905)) (node (lf 1974385) (lf 1144031961552978006) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 1080956279747117080) (lf 891800691847594016) (lf 1269907)) (node (lf 12148170899) (lf 131952670539882) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 954865382698156090) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555360443547838) (lf 1103486371437723656) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1269787) (lf 8855392002071987912728) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 963864884968865836) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195735) (lf 105561170149440) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359035) (lf 1130493676758532122) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453062808) (lf 7896071240443822080028) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 117661570228418) (lf 98963160629300) (lf 117661570228418) (lf 117661570228418)) (node (lf 9076843046387410583718) (lf 9371954907919625748556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244399) (lf 1103492970520854566) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1130534359763107882) (lf 1204363)) (node (lf 95119098552483) (lf 8486466129995403804700) (lf 95119098552483) (lf 95119098552483)) (node (lf 58829979639883) (lf 8265105214304626065460) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108036264) (lf 9371927890719907987540) (lf 16108036264) (lf 16108036264))) (node (node (lf 112710479093893) (lf 105562445381696) (lf 5460866824533992112136) (lf 112710479093893)) (node (lf 3288703019) (lf 105564391538752) (lf 3288703019) (lf 3288703019)) (node (lf 14698569923) (lf 963870383869182006) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1080987063388242016) (lf 2056403) (lf 2056403))) (node (node (lf 86321931657349) (lf 810731502521712664) (lf 8191327254005001420868) (lf 86321931657349)) (node (lf 12282388647) (lf 8264961094718503436332) (lf 12282388647) (lf 12282388647)) (node (lf 119311374647448) (lf 102262635315258) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195149) (lf 1103469879031496716) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1143997876692353048) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581246) (lf 8855473077860397006892) (lf 1581246) (lf 1581246)) (node (lf 15101321437) (lf 116556286296136) (lf 15101321437) (lf 15101321437)) (node (lf 3457353) (lf 1103475377931894816) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 102265856811066) (lf 1103489673596534846) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1080949679992946716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980293) (lf 98963160858676) (lf 13758980293) (lf 13758980293)) (node (lf 827437) (lf 116556286476372) (lf 827437) (lf 827437))) (node (node (lf 647215) (lf 131948912345099) (lf 7010429357724455305228) (lf 647215)) (node (lf 3154468903) (lf 1080976072030158924) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 100063612059702) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 8053932132) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282175635) (lf 7527136356769936703512) (lf 12282175635) (lf 12282175635)) (node (lf 1405189058732671000) (lf 864785693166534700) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 9224371956933029609626) (lf 7822338327135587500096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 1103500665357533196) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489035404) (lf 6862963500321660567580) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 8486322028001467220020) (lf 15235375299) (lf 15235375299)) (node (lf 7047258181) (lf 1080987063388209224) (lf 7047258181) (lf 7047258181)) (node (lf 3490135) (lf 1103512761327796256) (lf 3490135) (lf 3490135)))) (node (node (node (lf 40133852274697) (lf 1144008872681259052) (lf 1103503967650562116) (lf 40133852274697)) (node (lf 92919941079177) (lf 981883686088294452) (lf 92919941079177) (lf 92919941079177)) (node (lf 1827023) (lf 837769593363054646) (lf 1827023) (lf 1827023)) (node (lf 132507192058063) (lf 1080981565830103126) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940489) (lf 8855139800492854706200) (lf 855760899175481356) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 119858042585178) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967038151) (lf 102261292859450) (lf 14967038151) (lf 14967038151)) (node (lf 2007261) (lf 1130480481410842632) (lf 2007261) (lf 2007261))) (node (node (lf 5972959257) (lf 1080947480969412632) (lf 5972959257) (lf 5972959257)) (node (lf 69823350956091) (lf 8265060173910305767468) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034767) (lf 963875881427320896) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 1103486372243030036) (lf 3326251) (lf 3326251))) (node (node (lf 87046201075363972919787536) (lf 7084369465202851627036) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 8486367063997741006900) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 1144046255204073544) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490145) (lf 1103509463061299236) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 100064887078966) (lf 1130522267282505802) (lf 352267)) (node (lf 90067113590792198824411146) (lf 100066833399862) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159128408208) (lf 100062269603894) (lf 123159128408208) (lf 123159128408208)) (node (lf 16175194345) (lf 1008926171352268890) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161240211) (lf 774702703623634968) (lf 8560172043696106668064) (lf 14161240211)) (node (lf 12550824099) (lf 6715425585324827770924) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 8486484160886587736122) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 1103490769484300296) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 963853889852588056) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200686117039) (lf 8265123224305089069100) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862871) (lf 1080969471202246720) (lf 140202833862871) (lf 140202833862871)) (node (lf 3506491) (lf 134700509560858) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 864776898415689756) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575865442498) (lf 7822338320538517733428) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454243941) (lf 112158239916108) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342703) (lf 1103503965637296166) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 1130534359494672422) (lf 548869)) (node (lf 12013838499) (lf 85768618442780) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 918833287144243252) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 112158239965260) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1663115) (lf 981886982677020730) (lf 1130534361910591562) (lf 1663115)) (node (lf 102816082665643) (lf 1035930180151722042) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 8265060179407863906358) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 1144034160576069722) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801155093) (lf 8486276976612030644248) (lf 1044925280483147812) (lf 46732801155093)) (node (lf 3557187605) (lf 8043591158634331406380) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769417) (lf 1008908578226700346) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 1130522262853320712) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 981868288362102808) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327662) (lf 9371927868729675431980) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 140202699579599) (lf 963882476215304264) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309887) (lf 1103490770692259866) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3506559) (lf 138001997414448) (lf 1597603)) (node (lf 99517145063557) (lf 1008892085149630492) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291233317385788735498) (lf 9371909858729212428340) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 9371954912317672259668) (lf 7181262891) (lf 7181262891))) (node (node (lf 7527046280383705464964) (lf 963886877818667092) (lf 8560172030501967134728) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 119858042454088) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1008906378800791606) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 1080987063388291168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136316053) (lf 9371756720948718764056) (lf 8560289168072744091736) (lf 117110136316053)) (node (lf 4362526773) (lf 7084387488397454164012) (lf 4362526773) (lf 4362526773)) (node (lf 1558297154224275530) (lf 918839882200711232) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 1130494775330652172) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 1080947481506611224) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 1144008871808679980) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 117654858416200) (lf 15101272225) (lf 15101272225)) (node (lf 3293515) (lf 1103489671583268896) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 11275427946) (lf 1130522266477199422) (lf 10000375941)) (node (lf 100617059377319) (lf 918828893258481708) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832738445) (lf 8855473082258443518004) (lf 14832738445) (lf 14832738445)) (node (lf 62129856929871) (lf 981902373222563926) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433739) (lf 126450951569419) (lf 8191020978444014092300) (lf 1433739)) (node (lf 7449600047) (lf 116559507701844) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 7527136375461634375738) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783927) (lf 1080990361923174502) (lf 17114783927) (lf 17114783927))) (node (node (lf 14362542226) (lf 864774698452910104) (lf 14362542226) (lf 14362542226)) (node (lf 1414164371814563866) (lf 954857684640268332) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853197) (lf 918839885153534016) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 1103512759985618956) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 7895981168451274506268) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 837768491569725492) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 131948912345160) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 134701180649508) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205143287027277830) (lf 963869285632622644) (lf 1130534361507938372) (lf 9740205143287027277830)) (node (lf 127554691580068) (lf 98967321772084) (lf 127554691580068) (lf 127554691580068)) (node (lf 14966972615) (lf 8043645207327418089526) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 1035945570093285462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1319057) (lf 92369177870360) (lf 7969714097152671875092) (lf 1319057)) (node (lf 1466419) (lf 123156577583200) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 7822338323837052616762) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640382) (lf 1103472077786349576) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780617) (lf 8855355973274968883224) (lf 10805780617) (lf 10805780617)) (node (lf 96111964126363120197550110) (lf 8265096202707324796972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451407) (lf 9371927879724791709760) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 1103503964429336596) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454621) (lf 837755297430192156) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 918833285130944564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 8265105227498765598796) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 137999849750566) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 1130511270018580522) (lf 548883)) (node (lf 15235080355) (lf 1144000075715379228) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 7896161325630509187124) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 963886875201421396) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000833945388945089052676) (lf 102263910498362) (lf 1130531064315183192) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 918839888374759488) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 8265096208204882935862) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 1080983764853407834) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 7084360455804573614104) (lf 8560262121186212380714) (lf 83418980732527781374738436)) (node (lf 134152566751396) (lf 810742498040643628) (lf 134152566751396) (lf 134152566751396)) (node (lf 103972048137830297584074776) (lf 1080966172667314234) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178761) (lf 1130531058946473992) (lf 3178761) (lf 3178761))) (node (node (lf 837755303000948874) (lf 1008889886529028120) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1144019321196298414) (lf 1008900882584829996) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144037465621446862) (lf 1080976068271767624) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227973) (lf 1130525562596212762) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 810733704162213916) (lf 138003205521456) (lf 1409359877)) (node (lf 810740302977712260) (lf 1080949679992897564) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8043708269824413548682) (lf 981883682867068980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 876645) (lf 116556286427220) (lf 876645) (lf 876645))) (node (node (lf 253969) (lf 1035947770391609434) (lf 8560262102494514708488) (lf 253969)) (node (lf 95119165653132) (lf 11275157576) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531270608053633044) (lf 100062672486454) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 9372026976508780085344) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283269) (lf 7822239225953552613400) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705079) (lf 837764095402262572) (lf 8120705079) (lf 8120705079)) (node (lf 122610379350171) (lf 1008911876090298432) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 1103486371706159116) (lf 3195163) (lf 3195163))) (node (node (lf 88521223348365) (lf 864783497901375516) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 819754093060210740) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 119853479051336) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 1103492970118201376) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 864785690750451719) (lf 1130534361105285182) (lf 13221666949)) (node (lf 127005875298467) (lf 94569275260972) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 98964100431924) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 1008923970986836054) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187857) (lf 9329115242) (lf 7010456379322219577356) (lf 1187857)) (node (lf 12819226791) (lf 1008923975550238806) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856315822150) (lf 864793389747929146) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1144050110474928310) (lf 9372026979807314968678) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 18143619751945) (lf 918817891968155672) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998078634) (lf 94564711465004) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304989) (lf 954868681233039424) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 1130491477332590612) (lf 3260711) (lf 3260711))) (node (node (lf 35736342732825) (lf 8486276978811053899804) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289283) (lf 864790089333997620) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 1080990361923141704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211615) (lf 1103489671851704356) (lf 3211615) (lf 3211615)))) (node (node (node (lf 756688309946753156) (lf 98963160465419) (lf 1130522267014070342) (lf 756688309946753156)) (node (lf 127554691563656) (lf 918834390816620598) (lf 127554691563656) (lf 127554691563656)) (node (lf 16174932173) (lf 864791191127326774) (lf 16174932173) (lf 16174932173)) (node (lf 1144046262788145326) (lf 1144031961552863318) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10403094675) (lf 1008898685709058072) (lf 8191237155624174780436) (lf 10403094675)) (node (lf 12282405043) (lf 11275272292) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 9371864826031473524794) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 1130496974085505032) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 119307817394325) (lf 8265096191712208519192) (lf 119307817394325) (lf 119307817394325)) (node (lf 96114251527134608588390430) (lf 9371900847131911159852) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424664121374) (lf 1035933474257403968) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522869) (lf 1130534358286712852) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454609) (lf 837755299711893532) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007486173379) (lf 1008905279020531764) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 9371927886321861476428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441003) (lf 1130511269750145062) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1130525563669954602) (lf 1204357)) (node (lf 1351717) (lf 954848890023739420) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8855392017465150701620) (lf 1663051) (lf 1663051)) (node (lf 16108036326) (lf 963886876543598676) (lf 16108036326) (lf 16108036326))) (node (node (lf 112710479126669) (lf 105562445217856) (lf 1130531064717836382) (lf 112710479126669)) (node (lf 1417261) (lf 105564391374912) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 8265105215404137693238) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 1144034160576233562) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 7896017195049270280216) (lf 7969876249829001691198) (lf 99516339626131)) (node (lf 1499191) (lf 819749695013699628) (lf 1499191) (lf 1499191)) (node (lf 123709622493337) (lf 8855473085556978401338) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 1130484879725854732) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 83569998069784) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 94566053871660) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556818520) (lf 116554944118856) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260743) (lf 1103472079396962336) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 85769020735499) (lf 138004279394352) (lf 2483134469)) (node (lf 56628540137507) (lf 8855473069064303984668) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982089117834) (lf 1008905280631341108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 925773) (lf 1035944470581657684) (lf 925773) (lf 925773))) (node (node (lf 253959) (lf 1144034161448697946) (lf 6124985642184786214924) (lf 253959)) (node (lf 3288719399) (lf 1008918477992099916) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 1035927976967716918) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800679) (lf 126451891093604) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230218758660702340) (lf 7084387477402337886232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120606745) (lf 864785691287486508) (lf 8120606745) (lf 8120606745)) (node (lf 122610245001371) (lf 1080969471201968192) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 1130512367516958732) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489084564) (lf 92369446584348) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 8043600170231632674868) (lf 14161600707) (lf 14161600707)) (node (lf 126459072495778) (lf 1144034160575987784) (lf 126459072495778) (lf 126459072495778)) (node (lf 3359063) (lf 1130525562998865952) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 1130514570298343492) (lf 319495)) (node (lf 1035927981128999074) (lf 918833291304992820) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7449862223) (lf 7084387493895012302902) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 9371954913417183887446) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214731785) (lf 6346382606463792283672) (lf 8560027917512914272268) (lf 2214731785)) (node (lf 62126769446957) (lf 1144031964371599446) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038163) (lf 954865381221662778) (lf 14967038163) (lf 14967038163)) (node (lf 2056411) (lf 139646433427562) (lf 2056411) (lf 2056411))) (node (node (lf 5972893717) (lf 83569595187224) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 94566053642284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8265136760400524181660) (lf 963875880085143616) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195179) (lf 1130496974890811412) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 810733701544968220) (lf 53330676293657) (lf 53330676293657)) (node (lf 112163408068740) (lf 8043645206227906461748) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777095) (lf 8053932104) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 1130514568150859812) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92369178460297) (lf 864791188308672523) (lf 1103512763877933126) (lf 92369178460297)) (node (lf 32438747488291) (lf 100066833236022) (lf 32438747488291) (lf 32438747488291)) (node (lf 16174915729) (lf 954863182198407222) (lf 16174915729) (lf 16174915729)) (node (lf 7584211049) (lf 1008926170010091610) (lf 7584211049) (lf 7584211049))) (node (node (lf 1466515) (lf 92369178263576) (lf 972865486348222496) (lf 1466515)) (node (lf 12550856883) (lf 11275272298) (lf 12550856883) (lf 12550856883)) (node (lf 48934106505241) (lf 954865383637680186) (lf 48934106505241) (lf 48934106505241)) (node (lf 1148555359906676926) (lf 1130507969201946632) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 32437673631771) (lf 954846691940007960) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200686117051) (lf 8486466138791496826924) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195727) (lf 1144019866924908608) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 1103473178505953306) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453062800) (lf 8043645193033766928412) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 126457663250626) (lf 1080962874132201524) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076870068535266164902) (lf 1035940071327170636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260783) (lf 1130514568285077542) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 138001460478000) (lf 1335435)) (node (lf 99517145063587) (lf 963856090218020892) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979607107) (lf 963869283015376948) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960547) (lf 1008922871475208276) (lf 7449960547) (lf 7449960547))) (node (node (lf 112711552835717) (lf 1144019866924613643) (lf 8560009900915381501960) (lf 112711552835717)) (node (lf 24741897609229) (lf 1144019869743693888) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 981884781036519478) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 123153356193888) (lf 2056371) (lf 2056371))) (node (node (lf 99516339658901) (lf 8486313005409049673752) (lf 8560262135479863541828) (lf 99516339658901)) (node (lf 12819292327) (lf 819749696892747820) (lf 12819292327) (lf 12819292327)) (node (lf 123159866687640) (lf 1144016568390074426) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244301) (lf 1130491476795719692) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 9371981900930087698456) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953567392) (lf 1035922480349102124) (lf 12953567392) (lf 12953567392)) (node (lf 15101321433) (lf 1144030862041055304) (lf 15101321433) (lf 15101321433)) (node (lf 3162443) (lf 1130496975696117792) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 105564391079947) (lf 1130511271360757822) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 85769960898588) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14832738507) (lf 1080962874132430900) (lf 14832738507) (lf 14832738507)) (node (lf 630829) (lf 1144030862041235540) (lf 630829) (lf 630829))) (node (node (lf 81605370723245044590002182) (lf 131950724382820) (lf 7231790286609372577804) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 112161461305420) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 1144014369366818870) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 139646433312868) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429659283) (lf 7822284261949826400280) (lf 14429659283) (lf 14429659283)) (node (lf 1531963) (lf 8486367059599694495788) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 7896125303430559924288) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 1103503963892465676) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 7084324429206577840156) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 819754095341912116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 123153356161096) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277145) (lf 1130534359092019232) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9739988966106397196292) (lf 819754091852234763) (lf 1130525565414785092) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 1008905283852566580) (lf 128104447402149) (lf 128104447402149)) (node (lf 1958095) (lf 837769594302578742) (lf 1958095) (lf 1958095)) (node (lf 132507192058031) (lf 117655798054998) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715085) (lf 702645112806801432) (lf 1044912086343614476) (lf 10805715085)) (node (lf 11216124835161333678124) (lf 119858042699866) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16577716439) (lf 102261695512634) (lf 16577716439) (lf 16577716439)) (node (lf 16779215068) (lf 1103463281693196296) (lf 16779215068) (lf 16779215068))) (node (node (lf 5972893705) (lf 83570937364504) (lf 5972893705) (lf 5972893705)) (node (lf 69823350956087) (lf 918828888695078956) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 9371909865326282195008) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 1103489670777962516) (lf 3178801) (lf 3178801))) (node (node (lf 88521223381137) (lf 819740900799725596) (lf 88521223381137) (lf 88521223381137)) (node (lf 56630151028807) (lf 864790091615698996) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 139646433427528) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 1103512761596231716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 100064887128118) (lf 1130525565817438282) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1144014372185554998) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131955221430416) (lf 1035927976699035702) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175186152) (lf 1035947767908565082) (lf 16175186152) (lf 16175186152))) (node (node (lf 1220629) (lf 7527046284777389129752) (lf 8560181050895361425440) (lf 1220629)) (node (lf 12550824083) (lf 7084360466799689891884) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 981886980462428218) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 1130512367248523272) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 8855401009271242670104) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 981879283478380588) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862863) (lf 105561170198592) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522875) (lf 137999044444186) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 9371810766343270563868) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 7896125296833490157620) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 1144026463994675276) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 1130525563401519142) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p39828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48a41c78317063e401c02b8201057a08ec3a687030e4a02fc919c0cf20760e8c918c0d501b23d24789922f807e48b60b38070a453482436b80c701960acc167921b200e40ec7ca8057242a149406a9229210d48ae2208432841f083c36c86d507120e2c18b831f05660b2c803901d00ae080411d807d0e961bfc3ab862f04fd48a621984411e91489e38291551f7d489611d92238e0e1d42910c751017e1c1c394423385960a42115c22b003208ca90cc6d90dae06fc7ca81958106065205bc6d90daa02dc1c592190745487e18f9006a43b080411d52198dae1b544e48f95038e485e8aa90989393020c90d40b7817202dc05980af0db21b5c36a80c701960b3c1659219200e40ec80e9099040216442c689c907120c5c11d87490e961bec37f875f0eae0b7413e92170dae05ec481c14112060ce45c249c9817202cc05786d70722486c16e8f950ebe06fc37d8fbf0eaa079c13e817b02ee272290dc6d90dae065290cc6d90dae071c90bcf95032b03d40ca521585ba484e05f92118ebe483e40b87208e0b1b6436b86d501b60b743af87650df61c143908743017e482484c858d0b26076c0cb920d03263e52906c1970332066c7b78f492417011c05152098dae114c2279207a0f2465c84352058db21b54901c0c3071d4806167820304a547fe25c8136a3fb080c12a51fb818647e61d1838aa3ef1abc3739139a2721b4a8fac69b0d26092c2f851ed808a455a8e0c0dd00e52cbe36c86d70e1b020c0ca420f841e2e5c36a8b9906b21abc373881d0e1a202c8e09093165e24142868b4e965f083c5cb86d517320d6435786e7103a1c3440591c121261b6459786d716fe215436d869d0d16050409e8b75032a13ac7ca8b6902f212f409089cca3831b545cc86af0d361a4c27286d30bf647042f8824b1491083e10791ed172d083e36b8b7f0daa2e645c4855f2132083c065858ca3db1b5436c838923da2c7a8f9c6d90daa0e3a8f6c3a3066207b448251e985a60e2a8e0c6d517320d645c886b717261934373881d0e1a202c3d586d716fe1a7c34586d30bf6180c5ca91e9167a0ce419a890523822c2a8f4c6d506f219fc22f8672a39f196c37951bd8a0e183c8d1420fa37a473c1c38b89172e47a48f6420d841a083c35351a78aaa469a8f6d1cf23da2e22385c70b102947b658f83590ab247b41be8b99239647c640e870d0fae165a8f6d1ed163d47be35486dea3db21541988905074611740f480cca39f0d645c48559172e473c1bd8b9923c2207438687d723d247ae2ac8596a3cf07442cc51cf972e479c8e751e98a0e2d3a8f3cb3d0672050448251e58d62181c36951e382f206828f0c6af0dd1473e8de8b97171215645ba91cf09e21acc37786ed169e468c2fd860714922e4412591df8bee17c423383b907e946ce8d987748ed7206c3b551dd823e475635591d4a3b7039c0fb51d983960e8a8ebc6bd07c213228eac2ef0621473e1c580cb0b1d46f61ac8559237a2c7c1c08b99239e1c3440e86e90d5e2e5a8e9d1c50b31473e5c485590fae165c8e78b88a3a3081c01451cf969e141c5cb51bda37a2e5a8e6c7af0959472e35d86e8a393165c8e2c7ad10361f628ded1bd065e2cf28e1c6a9091e144c2a98121097946f61ac8b890ab20ddc1b98b99163e1aec374881d0e1a1eac3eb8b97066224148de91c30b1a47145b484fd0b2d471624b86a90a26151425e812706562c2a8e1c331120a16045bf91c309fa2da4354832b238a2c2a8e3c6a9238b0bc40938310a3870cac58586ab05e2470618880ff024e2da48dfc48b095946f65c48331120a2dd4278832b16161aac178831101fe049c5b491bb891212b2402c8050d0d1ce639c87af90221eba8dcc0e7074546de3e487df0ef91f0640f87c0a36b1f048d9c81f101546c629486870f8a204440251af89921eac3dbc81f0f6d46b636c835106a60bf414751ab8d4e46a601180250b6d469e0f2809703714696164828ea3471b4c8d0c597090b203c40887da88f711ec0628484a33f13a48cec4890955466e1a88355010a0814165828ea3330ddc1a8442f876a10ba8cbc08708c20ed421b51958d560c3a8c9c0ed02614646170918f8e92463640b875e86ab1b641aa4781902e1e028c5c6d50dbd462606281f2a30f0fdc36483f4a30b038c0b680708bb70fdc2e9c5d30bb61a9a8c1c2f1061d46060648028840f081c10486a6a2ff11841fa517d81c6059c0f8517b88d603328bcc0f3094145de22e8588a2eb038c0b381f2a2e7038c0b88070a2e3148c36a915522bd1f3640b87cca2df05848b6c0ed026545ae2d0845d090545a636a86d91a3d459e1318072a2cb044c1108028885f021c230842ea2c7169436f51618b3a1b7a8afcf030a4a3c2a8a6c087075e45328aec45b22b70eb41fb515988b6120a8abc0e500e545562d0915388ba16328a8c45b07ed453e0728070a29b10f422c842ea297116c1fa51498d3a1a3c8a3c5550dbd45161668290a287082c1465141901a1f8e40d87e2a27f1a74347913d8a9a1b7a89dc5eb226544e64059137903e207289ac493092a00a2899c20b0592096a898c55b091a149a897c4ef2255325e64b84f109ea34ba64bcd2b0a0e3552548ca9118f2141c64b4a9189e213d463d4a7195220cbc53a84f114e12a4654884f1152944b66ae8d6d09de34e2895c3e10825) (ReplayFast.packedGroup 6 0x34540bd8e88a507020436c86d505960a44153838b052a006442883a3245a099293cc6d900f601f47bf9009165e0b2c0118294a4af015c36c823b243a07ec80482cb0529241e92b8fa2887702dc94091f31fce0b1402b86d90daa4904796922700f2402493c843b120e02fc1c780c724363e8c36b86d513923dfc0e391552065486e0df921b1efd2c8636b86d513923dfc0e39033161b13742c84907840201e416280570dae1c8439187250df61bfc381870f0eae1d3411e85c90b9a40dc8139197205618a413f829f1f92098c779802d00be05340af814909aa40ba21dd279240a1b6436a83892482489c8048f2d23e63f9c05b80d301a23e8c779838f01964a0c21d8263008619fc81b91730b9240bc3688ed11d921914766443b9e5a1a7c345830f1f920a7c21d90270b9a2c84586832902ce241a21dcf2d0db61b5c8cb915d2056408c224862908762d82941c6db0dae1a6c34985f10bf218548cb915908fe07b4224927d808a01c293cd1f31fce4904913900904023cb403c80b725020b1402b86d70d361a4c18b823b0e961d3437f87030eae1c9493c927d017e17c42fc80d1232e3bcc81582630c523f2414f827ea4fb3f9c9209227201208041628057062e08ec3a687030e4a1d2c37f87a11e5a01e49409279017e034c93e8fa2a5031b5c228845524ff40ac8cb9026a4fb27247bf9241244e402479680790dae1b5434e869322aa039c8198457017e0344779816724f649f41bc80cd002a00740109173028e4544271527d93921b6c8be9185037549ee22b845908b640ac81386290756149421352798dae1b544e48f7f038e06fc93bd033175745547d14b9d8756108a42ec6d5173a2eac5d148578daa217442c864d10ad2eae3268baaa30b01048c25275a32e41c2939cf89232e3e2a938c04322cd49be0218072a4db023416e926b8e3a49a640c8760a4cf021c90c526587323eb2931c8090e4949863838766a4bf001c1f3525d80f601f47bd525b8db21b54923520b810206bc90552598f42108a921c05f241f02fc907870e8e631fe439851f3863e47ca428c6d90daa2142545c6d90daa09d4545864d150d47ce16791f2a43f1b6492c40b78db202dc9218081243e240c16782ab24b3082c14a4903a43e3f8480381fd00ae02dc14b86d90daa240c05780b920760aac165838f0716494e18b83912495240e81d921f1fc2401c0fe92430102240c05b82970db21b5c36a869d0d260aac16582950032008c5978f9500f6494c92880db01b23efc789915522e6033422d816724ab138c0a352538596490c040890308960332928c2b700ae1b6436a80bf242a1c941c8870307121d34926c3170475491e18f838e841f083c3a4521fa486495418b924d1e26015405b903b054e407415a921f24a640ec9268f1301b2491c7df870f24a1494e92192471f7e495418b80b7207649347898055054e407415a8903052e494c90fc6fb0e92487490f52578352214a929c0d900aa1c3c3af82dd072207c40d79252a4ab490c05b903b249a3c4c06c8055248e3efc153901d056a0a5c36c86d507120e4416e87630e061c4c928814501da494e7b7802f02a6017a928c055029a058402f802f1edd49369218049248e3efc481922ca48f491c167924d200d493e1cc82dca49b490c05b82a7203a080402b903b01b6072c15a82970e0a0e6418b924b85ba463c11d5249902e1d22923c1cb0db21b548fc524590321cba921c0b724831b64156923f856248f604282cb242d240e05b86d90182030c48182ad24770ac490bc2050529240e36c86d5018621461c580df074502de913901d016e214481d829b1e92037c913901d10a240ec05b829b1e92020414c8fe10092028c0d48f95032e02dc913901d10a240ec14d8f4901020a647f080490146029c36b86d5120611048438525242d48e640b8790920740ec14d8f49120611048435237817e1cbc912c8190e45240e81d829b1e9206bc7b780eb00fa10e436b86d522aa111484c90672412071c481521988b20332481c3a90302108439887f90f4921467df86d90daa240c91b819710a60e8c7ca838b01862142481d227203a1c1418f9007057a080402b83171f7e486403e814d02a205747b7909301da051c2699099241247ec48180bf244a1ca28fdc6d90daa47ea91bc6d90daa47ec913901d0e0a0c7c80382bd04020c5c7df9219120640ec919c057073208ec0ec8749102e1cfa918c1d9241b02fc907873e92073efc36d80d301ae3d247898081007e486c05181b702c601c2429c6d90dae064e041819290a348340cd80811e911c1636c86d507460e2213cc0ed0289083e40b870e816f02dc913901d00fa1b6436b86d5041e21445c18b2b04f609e4382838907162ce418b80c301960b3c803903b04761d34381872507323efc429890316e1214e36a86d710a213142c89099241248c405f47058722489c80e86d70db2083c5958b8304f2214c42880b700fa1b5491980c3019640ec3828fbf22aa42649049231242948ce9139233203948d621c8420a453207c400420fa44e083c80e52278db208ce0428232841f083c1c880b70dae1b5403e9229213248cc06180c701960acc16790072076015c913523387221b6436a838f062e0c7c803805704020af411d87490df61d7c81d923305b948a603e820f072202dc36c86d52412)) (q (ReplayFast.packedGroup 6 0x2fc32c81c70ac6070c2b48f751cf23dcc6b1804901c2079c05148c580fa3d047ed8fff0102012402b80e1014e10ec21c84450e96417c37f83a924b105fe45789c9057605fc22886290ca61fd4381874d118a3ffc464c0570875231636b88c90cfe18544628a211d11232636b88c91d1e288621d89cf8a4a3de20bfc29b05320a5c03e88af0dae465c15d8f3b1fee3f5c83f80570876012422b874b0e9a1bfc381872f0e4a1fd4329827502fd22be233927682ff020436b919713923e2c15d80e108b6028c93b819720fe115c0e380bf02fe036c0758fb124163d8a0e6c0ad115e0a740e6427ba2aa0e8a0e6c1cd115e01f48f99279139202dc05682bb04f63de4100843b0e961bfc3ab827f0c5248ac7c5485d8c8a3a3213dc8af04e209ec15581cd00fa47cc93c86930d3617e44e480b7015a0aec070922b253e21744e78ff7040210ec3a586ff0eae09fc13e8a21254e4a9442b4a218dae1b5433d864521063a34131817b1e06036492849cf8c523b1c31a8eb290bb09c415582bb0db21b5c33a867f04c6215c3148d151d123acc0bc8a35014218ec70048579fee3c0c21d80d9232109ee0e688af00fa47cc349869b0bf2272405680b70db21b5c36a8b8116622e6c5d0827b0c521944070922b1fee3e2c0bd817924a2273c06d80d9254a45c47d841cd915e01f48f992790d261a6c2fc89c9016e02b415d86db0db21b5c9208b7703722e7c42e829b01aa2e045988b9b1442273c13d80cb02f2215c7bc8f7317160734928485d80fa3c9c78d8f1f0876036c0df922090af1b6436b885717022cc45cd885d139e18a4239817908663e2a5cfc6d70daa112c22b8455253e3cdc838808708660a6c2c6847310b92dde05680b70dae1b545cf8b7708ae11548aa9070973f272436b86d50d3a1a4c06780d901aa3b748aa8167254a01c48ba80170b4e49525bbd241115e01f48f992790d261a6c2fc89c9016e02b415d86d90dae1b545bb80c3018a0e2c51081ef0536163451d4b77a48222bc8f986930d3617e40568b77016d217636a8b9b1742191442e4b7780fa49e44e482bb0dae1b5434e869322aa28ec14d8b8117422d4451092b509c62e7c5bb856509ea422a51dc07d1e4e3c6c7a092990875288615d86d90dae1b545c08b3117362e843229256915f47cc93c86930d3617e44e480b7015a0aec36b86d514764a4c7f18f7b20223bbc22a80d9253a3ca401692a1080e100c80a900f229a404c51080e722aa4ad494d90170a4a22ba510cf291ef6497436d86d703723e7c0cd92b3146a106c51052b593921b6c0b485a703f207cc1bc827903754ace0df819b017e023c958c721102e1c6a94ed2b1147647cc9498eef2022020494e8403201e0384222804b014d4ac60568a3b23e64a4c77780d9016e404422a8fe324f2272415d86db24820aac040929d0092101c2019015201e0384222929b07b6029406584b908fa169c0db52938db2021416582912526490251dc6d90daa28ec04282cb05220a541c592410032037403892af82ce0e8a51dd1f324f21a4c34d85f9139202dc05682bb24ba3f8c7bd901108aa03949528a3b254e19fc13182ab1f8a07f411e87490df61d7c9558f29255b035415182e0a557020401f80a294770aec36b86d50cf6406c13182ab1f8a07f411e874d0e061c9495492ab146a191451d52ab82ee05e405f82d917014aa636c86d51a32191468a52a78db21b5c7458d1702f228da952c6db254601c40b38163036d4a8e36d803f008206ea950c02d0e0e018c11e870f00221bec3c883e6a4571164915529f88a21154835525f8f3602fc384872a8e0f1d243a886fb0e0e1c3c3cc925ea53b47cc949808124f202dc05682bb1fc64044777845501b2038494d80cb2456404c1d583e70f221e6437d87070e1e1d44031800504794a6e4e48f7b24ba1b6436a838f019a0c5c22e823f202e4a663a681c7252f1c0c94ac725017d4a4e04086d905960a441538264a52302fc39087250df61c0c387879524bf497c031528f90121e5292bc9c90db21b541c5838f07220c5c172875f0df61c843a480bf047e495a946c2a705214a2e80d86d120294a0e2c684e2a4f71d443ea8798a4f3015c02c8ff2a4af05ec7bc4b2183f60a5221dc201047902b68f980b71fce10ec59080ad019e4a0c804927b007e08044e48f7f01020b1492b874b0ea21bfc38392790f3240cc944c45d2502015c36b86d5245640ac943c59124ee131481392858b9a0eac1f65257858a495c18b922d0e0949ee7f39283201208044e48f7f019e02b404082c500ae1b6436b86d51de6035c7d1915504ca40cc02492790dfe1d2c92b823d062e17142e6838f204e032c8cb915d20560fec81186290a4a13546d8840d205d49e604092810eae1e8493d922b205618a4292827f084a0a5c21c80a6a457020436b922aa43705340384b21887602048f98fe7016e49e49419009250a032c1009281058a015c36b89c91efe486c11e85c50b9a409c8cb8b21205602fc31487230dfe1e8493b90330a4a109c1d283f6a4ef1b5c36a8b0ca43727247bf9281058a015c36b86d50e9a1c0c39280bf2436071c93b5285a3e63f9c05b843b25064024100808124f24a0416280570db21b5c36a869b0d260e3c18b8851047603344e4874d1efe1c0c39280bf038e40cc23384630bf2409c81585cd0c52) (q (ReplayFast.packedGroup 6 0xd641ce52bd92660cdc5df52bba4160e8a95cc2d300714ade17683650689482e06f920aa56b1dfc3c587cb0a514aae36a82d308be19f4337481d903e20748f0472d8e5a206438852a7a4aa2934952c62f14914a867bd86291f1547ee07191faa53b059c03a515fa2be3b822b4c17b0ad23e3a949c6d70daa455292ad25500720b4c36a86d907160e8c94984690ce6175c136929b84ce038c0b39299808601c2949c45f24c71a6c34986d50ce619bc30a85f4a4b7117c0665259856a0adc7f1525788d6163292ac03905a6496a5d0c453089e2e82928c0dd255548be0778b2e9e9f3d3c9178f1703323c6a917c19f03363d2a7a7cf4f1ee6067478f522984fe489605f92250ead3c8e40b8754839b3c8c0e68f28a38300fc8e047038dae404c8cb90108df7015c15d80bf0e4a1c0c3a687210df61d7c36c86d5040210ec90e92510b8a0c5c545838915f20e4432482e4a427021416586d905220a5414b81fb24a1481636b84330dfe10e4016808ea3f308042e68240a007015c90e823f0b9a40427b1c8090e993c8e151829b1f893b1e3a0871390121c4a0bfc05702fd39e63148ff69c031b5c228845517433fdc8cb8ff28eeb207c3ba4b3181ce22c62d381f88dff1b5c04391970866110479b456381b6036477242db8eae49a417041cd85323c8a0bfc02f00bd00e68f986d9166200e2056cff70b9a41aa01cc17f139202dc05682bb23e61b5c92e81cd05b61c242b18ff7010e22c437f8643245611648a68f2708663fbc14d803908720b845cfd26b01212e1e40c871c934b484c17046ffa3e602b445880b70dae465c7f985c720061bfc4d248b181aa22c24d2c0b723e61b5c8cb8ff308aa49e405682bb134a0b843af86fb1c022e0c59ad22b2481269614d88b1a4563c9a37fc6d50c9248ac9208f2705362e9a2b1c0b723e627240bf82db0e12073492e80ad05761b6436b86d500ae172437f9197115e158c841907f052e0a6414d8457038e3f5c79d82630102012478180d9017e1c8439286fb0e061d7c3a6921d062e0e2490287050722028c90581e105ca3d8c324864302a6269237fc0b70b9a080402b80ad05761b6436a906b173e2cd413f87550eae1bec37f875f0e96487418b838907220b7406a88b0966b02dc2e680ad0db21b5c36a864f0c9a48ac9208f37170e2cd406a817b24a12e7e05b85cd015a0a6c458d22b1e6d1f3e18b921c8e131b5c7bc8f8b0b9a465c7c442db839a272492e817f0b8a02b48f980b708a218a43e78f7900ae17242e68f911f120b6c14b829905363dd478d826300923b8406c808101c2116c8ae83f707f6029c7c283a509aa10e40198f8d084610343d480630e121c6216dc9c90b923e44100805705761b6436a827f0eaa1d5c37d86ff0ebe1d2c90e831707120e4416f82dd0c9203645d382db1dc11f3e05b81cd0c5211444e4925d02fe02b415d91f317421f3c7ff88af24f23fcc2e383ab20060a7433c88b105c21d7c37d879f1c02109a458c6d70daa036c8aa8f9a8f9f11442e282bb0db61b5c34e868b038e14947408db10f9e3fcc22d915d07f63fbc26a83c7173d1f3e36b8db111620eac1f084270f421bfc39187cf017e15b406780db01b2164c7cd8eeb254a45d2700c7210eaa09fc14081ff02f63f0c05f826301b23baa5d0c0b7039a272492e80ad053a2e8268acf37115e3d025d0c20100ae18a415d86d90daa09fc3aa87570df61bfc3af874b243a0c5c1c483910cf20b7a3f0c68724521f825cfc4bb1c3107364e4925d02fe02dc05682bb23e61b6436b86d51fc63dec02b85cd2022465c4578b9f2026405c22881c70a4a02fc39087230e4a1bec37f87030ebe1cbc3d0874d039a2e8411d831707120e4417286490c863a4a5d0c2970dae173480891972026114436a800d002207f40c0842708423f140cb864d011622dc7948b7781c2012405141cd80ae114415d80bf0e461bfc3d087210df61d7c92882e10022190c213417f939202dc05682bb23e61b5c0e69197115e05fc5bb8fe3202e3dec8098457170301fc5cf8057115e405c36c86d5038e2e0405f92150e4a0e4438183890e9a0c5c11f4b9f819e036c06c80d51f3e3bbc9178f28970322bc80b8525038e01fc02b89c9052e2e0405f80cf01b203547778f2917174a949554b81852e01fc02b86d90daa1c8c39286ff0e061cbc3d0874d047e08f418b800d002248141c781810842031c0cb8439011602a47944b778db22cc604282cb05220a54949821d04ce0b6e92086d90daa00fc06e826300e20aac0b382cb23f105fe0e688af139202dc05682bb23e605fc2b1862914763de416d8ffe947701f402b82010876288613f874b139f20643ab42db816e47cc05681cd02fe158c314845104e201f415d86d70d361a4c0e3852511623a245c185f10c2a0aac1118e911d1e30b416d833524290b6e36b88b3019e0b6c6b1845b065603341bc8ca08ac701f445786d7232e27247c58ff720fe071c100845724a2033c06d80d901aa3ec4781922f1e7505fe03e88af0dae465c4e482bb052e0a6414d817f0cea0b5c16c85631f163fdc83f81c700ae10ec22b9220918b498c3a645638dae114431488c50ac6015c4e788b08ac7114431488c500fa1b5c51d80810ac61c0c3a6843b1ef23f0c070845b0a4a01242418d63014619660f383a28ac7020436b87250fea) (ReplayFast.packedGroup 6 0x39c22f935120264d14043843301a200b40668439011e0acc95852b388a60f74292807b00aa1b5c22f935120263e7c9a280870866035c016843925664d4e15c9008a6a3117c34d86930daa021496d82cd269f19bc339867d0be94d36392871300c54d2e97f9026a69348ac7a05347a4563d22995d0491e6214949955345a02e3ca4292922b20254d0e7d6929f03361bfa395c72b017d4d061a082818c52107c140533f8e06114480e52078dae481a99ec6d7208641248cb852520894cee3818525202d4ce625c81650a414cde21c8432a54305449508f94a66b3cec7a48525266718a421352fd857e4bf2998c721102e1c3c02a932f8066100c03149e78336279a140c2810c7e108a97fc6d525fd107e15f8341001e00440c2841f05054a46204864b80aa4a42323c6d50c8e192c6c0529fa53e41e42269086a65b1c8405f532ba4564112994c39706822c9a993d3010572402a992c0bf134a1c8440b875f2412402c14c8fcca423484405f5323a4ba3dec1009312a4e71b5c227845324e5484690882e4a64340dc2eb9026a63f1b5c2278453208a465c821531da63a0b141638feaa63b401c161904ea4eb49d483f531b872e359a98cc6d70daa402c80986e30a4a3a3298bc07b1fde3c9c019819b011d4c563148cfea627488411e52f98dae114422a92f8a61f4c3c11f53118c52402a987d18f05c9200e40d88030d0d4c3610282b098b31b5c36a86d918b20d6c1af8d02a6171b5c36a86d918ce359c1b28ccaa6130154018805ea60f0d041b353058e261d8a907d20f00cd4c0e2e28672a6030afc15a901ea5ff17ac3394ba18dae2e8297ec2c720394bee97586750cfe17ac80890271f5a410c15f80d924130e5c1724ca588ae4822462c8c5047d316636b86d50db232941ae8c58a5f33ec48cb8faca5ef1b8c1b752f58ff21e12139c27319a14bce394827d0eb71f543ad5217810a485a978c4d3028d1e3e404878e8f371e243cd47338faa1cca958d2b1017d4bbe39180bea5db40241a0901ea5d7021496d52e99d8e0762973c7130e3d4b961a0827ca5c712342ad8528a5c301f413e52c3a58602fa96dc6d925b51dde40d8776a5bf1a7c3498324a5bb177c1fd52db84160b2414a497392e6248460a810513b125ce4b98103020e285a4b9c9730216236a96cc0e300ed4b5e0e5839ea5ab1a4c34e92d182d2138a906d20d03b54b0e3fc87268e171c2c3d9522f890a166249cc52910421f0e40d87c2901f19042f841539022203a0a8c15102a61b5c56e86d515f21a2c34f92c314c60c44187804d127227240b080ed253a23cc0a38ee102be3e342698f8f0abe2b940f3851122dd3c6e39480be9273054c9618a630d3e1a2c18881510db22a2436a8af915320d749658389071648bc0b0831f062e030c15982cb1efe3de40f88f7b127206bc14d8f1aa587054c96892c311e54b464e4815102a61b6c345869d02d205847c684bd15ee2b1c19584eb14f2050456952c382a60cdc57b41518db2054c54486d515f205441ac835d258505460a889c91ee50546965815302a223cc96887051042206c3e186d702a62b7436a8af902822b4c24685650a5105469658153029a05440ac89c91e963b8402091fb00dd4b4e3de87df104d1eb640d87aca5a31b5c56e86d515f21b6c57b91e10ab2157c2b28ae515a614542d452c3873e2a6292ac2eb0689054e4e4815284e70e4436c827282a7495436c8f8102a64b441c88273a58609cc8b452d1a4aa3e040a9839d258d4b3e3aa918d05b94b1e36c92d082a7054c92a869f0d26487e123832494431b5436c8b33174e0d745a0493980ae3dec92e8201144248720a9d25502a6487c49c8f78a43f3e0496786d50db2487c969824b258e2ccc5d3835d073a2d02963cf7f1f020aac12f839d1f220e4c6b892c71af14b4e7bf8f810db20e741c992d1a586334249cd255046a0e7449c52cf810a0204156885892733dfc92a8f810db224e492a8f810d3e1a4c19292c29643015c36c921d04762c847bd52c1a5724b02966c24b06494b0e36a92c306b60d946c052c38daa32fc1ae8c6ea5831b6436a838a84e70d7c62e4153939209cc0a986d91f023dfc1ce893987263342428c2830eb21d5c40488190e9a1d8490e843b06be1714150c2e50cea19a20a9c297244e27247bd8f7f05320a6c7ba8f1b00924ae436a86d907161b64446885101460e8c0f08153127109ce4e4827282a7482c7a5815302ae3b848b98f8c84e70a5c96092271ef60a841394b9d8d7215843744273852e4b049138f7b04e64ae496186d50db23dd41c7831f1ef2015c90e87510faa1e9c14b922724ba3dec95c80391efe0a6c78d80810092214405380cd0872112c23284691f162e747c452c1a5824b2e4e48f80a587272496152c5a08a114482752c3862e4b0436a86d91f024ae41c752c18daa0d64960836506b60e746c052c1a582272414b86d91ef64b0c04281fb05254b0e14b86d70db23dec04282930522006401382050416030c06582b3059a10dc7ba8f791efe3e547c582a300ae08ec03f84511e361d4405387d508721e9c21183a9088a3e12960c35913924b04961835d25894b26207803300c54b16962869f0d260e7463783251ae2092c12f8d791f224b1e2ff8d7ea58b3dd414c8f7ea5870d6436a8f7f073a0e4c6c052c18daa0d941ad8d81257f)))) (q (q (ReplayFast.packedGroup 6 0xaec1628fe6a0af1b5c04386d926c9413e05b904e9a13024c36b8759232e05f465281c700f6015480e8fe320160b14684936b252e33ea684c17d203a3f8c1628759010e1b5c0658437075e420a67dc74d058a1b5436c838f062e400a049c759010e05f465281c700f6015436b905701960acc21b83af01264bac99d900f201200cc20180d92699024e3ac80870dae415c0658437004e0acc36c91690526024c4f8d22b26cd024e14b817d0d261b5c3ac91970d3617e40438437075e00942198ca5038e01ec0ba80550db61b5436c869d017e1c8439388170ff21c3c3c293310dc648ac0498d1f06e2346418b86431a4611cc684855b19f6138c0a2816902ca06e47a789f0812701ec02a80bf0e42205c38d80870dae10cc21c8179012648147938f2d0b9a41d2998c05520f24cbc833516982fa40748b480d12689415e3ac817d194a071c03d80550dae4dac82b92eb26764bf405f914d2662403a9b5c087019e486282bc17d06b24c7436b8759010e32940e3807b00aa1b6405f8721102e1c6c82b916926cb0a540138459086d4d6e0168090a2d31b8c0be8ca500f6071c1ac931d00aa02fc39487d50ff61a4c36b8759232e1a6c2fc86d526763f8c2e68ecb0c5a195a82bc08700f61b5c36c901d05220a5414b8027040a10d47f08439088200c40488f488eb314940be8ca5038e01ec843875920ae404c9ad9045059e4ae48c79168a6b7149482b90130eb20acc0be9087194a071c03d805506821b8c81580d9017e1c9c3fc878507260db284bc5930ae1415e0be8ca500f6071c3ac82b300aa149481580d9017e1c8440b870f018e4b6c84382cb208a1b8c06590750b8a02b48ae905700660fec031840d09aa41f283ac0bf0e521f543fd86790cad1d660be8525210e1d6480982c1194a071c03d805520ea463c05f507582fa1494843875920260b0436a86d90e4a20243a6909720ea411284bc7270ff21e1484382c1038e0d04371836d072640aa3acc17d0a4a421c65281c700f6463c3ac9096a31f036481551699fee1bec815509780aa1b6404292db052a3fdc01381fb058a4c4c2e283f7015941d61c7831720ea0c7c7fb507580aa487241ec3191fed1d66064817d0a4a421c65281c700f6015436c92db052a3fdc01181fb040a0b147eb80bf00621c84392881710121c3c3a6805f0476159e0a68317028905f603d80550dae05f42b3883d010e465c2329357086e41c480b83af20be00cc201922b1e82034483182b305a240cc7ff829b040209f403187130eb1418e23286d510a34acc337483d8ace05f403d80550daa41fc22f883d05660b4416982cd20663ffc824901701b208040e2906320e241d420e885122d141d622f80550daa02fc98987210b8a205c334915d0e1e19f482f92c9212d418e22f86d5089a4c4c2e285cb0cd219f484b483d88be159c83f817d00f6016c36a86d90cde19f4819871d212e405c83181c5037e41247db838f01ce0c7c066826d1079418e15a80d90daa19cc2e280550ece41c497f8fff040210ec989874d083a20243ac82828ecf036422692908eab0b948c7921c8acf01ec36b86d5038e14943b380c701960acc16882d3059a159c805933d208a407c7f58433087a10dc06c9365074a4da482685c50cfa19a22b3c767059a0b4415980cb018e14940e3817d00f61b5c3aa9197086648ac21e8437074a420c9b385670cfa11cc9ad906320a6103c83a50638812100c831456780aa1b5433485c526d23fcc2b39026a6d30154229929726c54d9e06c80d11e594d8e02a87950e9a0f9c201843b1fdd420e29281c700f601549a28703201e0344016845326c51d5616682d10566032c02a901320563fdc06c82010ace197c33e908326ca41ac8ae90570066103c031870f102e1d5414e827ca6cb036422985cb2521159e10086d50db219a42e2823d26261d342b388091a461d643c1827d05ae0db29b1c403269b4d3405f535f8806192a3b3c525038e01ec02a86d50db24d7c22f866f0ce619d42e2871d25664114809902b0716036415a839105ca1d8c3b388090faa1d34394843b017e3fdc22992ff20d54d6e36a86d919ca157c66d484d88be1c749ad80cd20561b64426535f8a4a05f436a86d908be19bc38e92b3202640ac9ad80cd109b020479d82ad053621329add02b20260d6436c80e701c23ec41d093599e760ab4987c29b26514ace36b808726ba10ca38ec6d9010a0a4414a80cd040a4d62380c0e9001e000c13bc3e500c213140a6814682fb015436a86d902fa1c0482482d3071e0e2c18b831f07223ffc22f866f0ce619d42e2827720651c0636c8341202e02141668291052a081422f935a82fb015436b86d50db21494959817d267a0b4c1c7838b062e0c7c1c8845f26c219bc33991970cea17147fb902b04ef036415b930e82fb4acc292817d02f205ec03d80550dae0f74229935f08be4d84995904501a200b40438433086e10e41d2808f0e3e1c7440488190e021c8c0098277017d4d8622f869b0d261b5436c82d325560e3c339831f0be94d7e36b86d508be4d44809900b010e10cc169866f26bb11dc06652b38a4a1b641a092b3267602141668291052a08149ab906b08b64d6e066935981c20ac29abc6d9010a0b3414a80270dae119421b53558b8a4c4a959c3410a4a05e40bd807b00aa1b5c1ee84532566) (q (ReplayFast.packedGroup 6 0x24c36b86d5083e3fec06582d10b22163426283e5080e2e7a7f7c569057e01ec0e28055017e1c94404874d1fde3fdc18c921c9fdf15a415f807b038a015405f872510121e5439188190eae1cbc138835901261b5c36a841f08ba3fbc2c8858d05aa13141f283ed0812101c2e286690b3e19f48474ffb8ad20afc03d81c500aa02fc39288090f2a1c8c40c87570e5e024c20f8fef80aa1b5c36a845d0b22163426283e507da101c2e28673173f167c8494569838a024c03d86d70db23fec20b8087232e118c21984370872009c1d7856913e64d5c14982971fde481c813905300661bfc5cf932e9fdf1b5c8cb845520ce4d1c998803325ce02424f9c0870dae118c21b83af0daa105c1ac81750db61c0c80784032456455479481b91f3e0e840cd9009072e27ca2b4c6d70daa118c2c884c5010e10dc1d783a5232e0d6402a856925b64d5c98e80bf0e421c9440b88090e1e1e549988fef1fa63fca7f7c05507ca0fb420185cd1fdd15a636b8463010e10dc1d2841700aa1c0c2b4879510121c9405f82b320c64bf27fdc0930df64acc82b82c7038a024c03d8055017e1c9440487951ff64bac809931725d60eac22e856980aa1b5c36a85910b1a13141f284070ad13fee82b809326063fec04981c500f64cec99ec8af1fe54cee1638055017e22bc7e9c0850e4a20243a68721102e1d7c38782c700aa1b64813932f052e0a4c01181fb040a08ec7e9831726124cde0a68144a65f0b1c36b86d505ba0e5c8aa8fac9ff70b1c03d81c500aa02fc39288090e9a1e5439088170e1e0f747fd8ff7015a08f411f8011000a0c5c1f6805f23ff13144f84ffb80f6015405f872510121e5436b86d507564cbc10d80cb0b22163426283e5080e1d1e2cf8ffa8437021439188190dfa1c8440b87470e1e01ec02a86d905220a5414b8019004607ec1028fc30062004c02f821b00c603ac0a68303080e100c7aa8ffb23fe3fba997c3ab010a015405f872510121e5436b86d50db217341f684c50b22032c14a932b83f64c4a981c2c700f6071402a80bf0e4a20243ca90131fc64c0c98bc8af20214c0e02a86d70daa0eac2e683ed098a11742c8505781261bec8439057256722bc94f5057a03a021496d8359263a071403d8055017e1c84392881710121c3c3ca9057252f22bc83c50578dae1b541d59057080e424c946c45d0b3e163282bc08500aa1b5c36a86d907ca018c262802d006216447a48fe101964a3237dc1c500f60154235905725d60b4497f901122d21bec3ca88090e4a4d4c05f5057a106415c902c8af22d305f49a8901082fb0f74226817ca1070ae41618fe6a0af11ac0e2807b00aa1b5405f872510121e543a686fb115e404482b82cd2605417e166871ca0af015436c8ff320220214166829503f608f237dc6d70daa11ac2c884c50b1a015415283ab07da0f942e284070ce60b342b4c59f20290a961ee817da6a2404a049c6d70d361a4c36c817d01264264152919720e215a482b8d1920921bec0bd91f300723ffc2fc8a878b9a2a1a37dd0990df60b0422a807b00aa08042e693129a33415c03d81c51a31415e06893489a33426416086d7232e41c422a808700aa02fc39088170e3640cc91584591a123d024f8c14d029115a60be809321321b5c152919720e21154043807b202e4b6c7ff82c50b9a15a43ac9049038a27c22b4c0930ad127c64f886d7232e192c83849f18dae465c8388403229a417a152c093054a15a606c9032854b05f4049909920fe114415290490eb2405c31485690df747cc7ff456982fa024c84c8759202e01ec0ba86d50db240cc01c8af90df615a4544475980aa1b5436c808525b60b2c9138fff052a0e3c1c58297058a07ec18b839104761d2440b875f05ba40ca152c17d01264264228807b00aa071416380bf0e46206439787570f420a949759341202d0a960be80932132114403d81c500aa0b1c05f872310321d5c7ff82a5202e18a41a0820105050a96049817d2132114403d81c500aa40cc33c82a4886b0b1c1b28649047d0a9604282c70db2269414b8293040a0a947ed409382fa1d64049843513e2346406891f326553466049817d0eb210d44f8904f0582021c65281c700f6015436b80bf0e42205c38d91f3203e34649954d0985363422691c6431bb127c60e3807b068227c415f8ca500aa02fc69187270dc61fe43c2837106da1b6436a832f1a49348e65282bf00aa02fc39088170e3640ec04386d7268e346614d84591a134cdc9ad44358eb227c40be8759012610d468c904f010e1b5c0658437075e0e941599197194a071c03d8055017e1c8440b870f1a124da42e6932f1fdd3466138835905a910d63ac89f1012605f421a904f05821b5c3ac9197010e32940e3807b00aa02fc3908725102e202438d8d092456453422c8433086e10e41d280cd26c6039c2e693171f35342682790431fe6409c01c86fa886b05f43ac8093038e01ec1a084350dc61b5436c8d1f0d261b5c8cb869b0bf234643218d2308b24aca21ac43501a24d1a21ad00704020afc36b9197010e329402a80bf0e421c8c40b88190e1e1d5c13e903b26620a6c1d78f49088610d2049c0931a124bac8f9900a9a1305f4049904f0eb2021c65281c700f61b5c684905701960acc1658437267a3fac80f83af0b9a03649af903ea0af342482b8758a0eb) (ReplayFast.packedGroup 6 0x1a6c34983dd0b9a17e456d4f5b8e020d6403d80550daa1b64320845f05a61c741c7867320120c5c2e28f5b26963f9c13d82bd2066071c4624f5b87ba4d82380c07b00aa407c0e28f5b20760b1c05f87270e521fe43ea87d30ff61c04813845b203e40ec16381c5012649dc81990750e0a1b8c80484c50ade1c742c980c3206f456433a86570b8a0fea380d01f038a01ec02a8f5b20760b1c05f872510121e5439188190f42024c36b86d5206e4bac804870120ea101c68c928d205d40de81d934708ba02b27add01f038a1b5422f8f5b25d60b449a590090cde1c0433e8409206d3d6e22f901f038a024c03d80550dae1b6484180bf0e4620643978f5b24fe417c80492ed23193d6e80f81c5012601ec1ee935120124bb438081850306101c20180e901d6065c81790231eb6059402784b9026549fe36b927ea6bf22bc819524d83f649329a9c35d05c94d3e03d8055017e1c8c40c87a10e5e024c015800700060014016842103024d247a48439032e0a5c055534980f6015405f872510121d34049921504760c5c62c4b0d961a410a42ec85d1d114d1e1ee86930d3617e436b86d5203e3f9c81d90330dc61734746470180f6015498080bf0e4a20243ca872310321cbc39088170e1e09c404992ed0e02061299dc07b00aa02fc39288090e9a1c8c40c872f0e42205c3af870f01261b547f1900b0e8e018c2e28003000a19a40c2823b0cea0d6c1724e8b8dae1b5474a8e8f0c9a3a2a83ad01f268240ea481d31d20ea240a925c0cb01921b6414a829103f60a5c925532f88ba117c997933b26864d0498a534388b6410a9a0c6d70daa1b641a086e31a054cee22f845b20f14cbe22d9010a62b1b5c36c9071202e42648cb8341262a41fa68cc09300f6426480b8d1920fe4c5e1d59332a62307140e39048a56701540ac805f000a08ea3acc759202d231646280bea0df0af490e48b38dae021498888b2a0a71b5c22586d50b1a024c0ba86db253e48ac8a691550b3e06e4829934320de103450152638dc61c14923ce8d07c236da8c6c62719fd3fee3c98b9f90321e82219c087086526f618c82408e8f015405f8721102e1c3c031800526251c163718572883f0714049807b001e0eac0c283410549024e04989bd0e8e1b5c04986d5173e16342c8841f1ff645542cf88af0c8200e47d6902720de056c93283a30e0a0504472441f8126107c7fd827ba09e1b5416986d907161b5c13d4ffb8e8e024c20f8851915e410a3a3c0930dae1b545cf8591098a163420f807b00aa21443a3904f23e6115480f92fd13820aec20381bf02b62a1e05f87210e4a205c404870f0f2a018400383e48e8f0f7404986d5083e01ec16886730e8e17142ec929320c6491c9b0901f260241343b3904490a30f745cf841f012601ec02a86d70d361a4c36a86d910a2413c2fc8455015a41d43ca88090e4a02fc0df817b138200e48aa8a871f35270636b86d5256521461ee86d701261b545cf858d083e4bfc931844d1382101c7fd92fd05a621424e0cb9f07ba4bfc931844d01261b5c36a841f02ea1b6c8c682d3059a407c822900b2456455479882ad03723e940cd829b138146361ee869b0d261b549a74791a31a1e4297fc69b0d261b54159934ea4c70f7404986d70daa2e7c2c6841f0d361a4c931840725fa0b4c9a752fd8b3e411a931c3dd01261b5c36a8b9f0b22131403d805524c602fc3908725102e2024387879507ca001c0315263883e024c36b86d5037e05ec93182d3256745547d252638db2498c54152478daa1b640df92471f491d1e97586d50db2491c80540ad88aa0f7436b86d50b2213142c680550e8e0e941d592a9015a3fec1f552a98dae345e04384368e8f115436b86d50b2213142c6805507ca0fb420385cd0e8d2eae33a86d50db2347c32486d92552345a20fc093083e26f606b80d90ad31b5c36a8baa85031cbc3ab87a10501107e2b48341083e4acc36b809308c6465c36a827102ea1b6c36c90270dfe022414d9155055a3eb40dc819b13794ace049841f13ce15a2594c2d120c5279e04386d708c610dc1d786d50b1a10cc1a0827106b21b6491591550b3e11cc15683a113ce416c6708b2905ae331282dc4070806416a4f3c6db02ea06e436c90231e5a3e8c20189e6883f024c20f8cef256641aa97dc2d125fd4ace0498569083e33bc1a0841d115e41f61ac86d70daa1b6481391551f5a0e847f7c39719a133be36b86d5089616342c981c500aa11347fd91550b3e3ec483e815b20560e5c0338ec703b9107e2b482bf038a024c03d8055017e1c8c40c872f0eae1e8420f8cef050241aa677c41f0ad20afc03d81c500aa02fc39088170ebe0d640498fef252e4acc677906b915e41aa959c6d505a219bc33985d925264bea677c6d701261b547f7858d0ad20afc03d81c500aa02fc39288090e9a1c8c40c875706820d6436c933d04020a0c20d929720ae19a48aa8473074233bc663835f2439415e02a93549fdf119c2359078883f15a415f807b038a015405f872510121e5439188190f421d5c397834101261b5c36a841f05022e7c2c8858d098a3fec7f783e49ff7101c2cf907c9fdf1d5c03d80110c460a0a5cfc45d01250a061a082bf038a01ec140441f8ad20d047f7841f210e0b44426441f8ad20afc03d81c500aa02fc39288090f2a1c8c40c87570e5e))) (q (ReplayFast.packedGroup 6 0xe44320835900f6015413d8fff038e4842054c701001a0ad436a80030db2003e169838f062e0e2c1c88055243a1d2440b875f05ca19d422f866e801b1b5400186d905a60e3c18f870100060b4c22f927725561b5433985c520c6404c34d86931fc617d492c8b8080071c04049807b00aa1b5c20f800325d64c9c05f872310321cbc3ab87a1015a0a8438e800d209e410c8cb9045116618a49998425001e004421c818104fe065c14b829b1e620384054400da65e4c9c20f807b0dae1b641a08cff110e06140c1800d01d6065c13e829705360a6437f82a5268218a483593148e3b0a84056841f00f60154380800325d64c9c05f872310321e8439088170e36024c36b871d209e4c5c8228087245611646848f308e3b0a84056841f00f60154380800325d64c9c05f872510121e5439188190f421d5c39780930dae1b5436c834119fe340c44381850306003c00680eb032e09f414b829b05321c7415293410c9a34641f684c50b210a967b78f491fc20134152471d8db21b5c0498341110e1b54681807b018a117422c8d19266a1b8c0518f6f009a3f82150c0ad083e01ec02a870100064bac99380bf0e42205c3af8093203a402c99386d70daa0e741c98d631ace191417240ad883e01ec02a870100064bac99380bf0e4620643ab872f0daa0b4405682a108be19cc97d85c50bb2410c948904c85430b44049807b0dae1b5436c8341110e0614006827d0536117c8318673019a21342e285d901c23d1497d87671e6d02b616892eb0daa117c33992fb0b8a176480892912035000e20f8701012601ec02a86d705424c7405f87210e461c9440b881910121c3c39787570f421d34056871d0006410c7f5904f232e411421d93330b8a0ea48ae903e8007024c138932f263a107c03d86d70db20d0467f8185001a09f414d86ff000639e48034003883e01ec0498341030a000c0748055243a159c02f471d815a107c03d805505424c7405f87270ff21f4c39188190f421c8440b870f0e02024c36b872920864d0c7f5900b232e1c7482280c310ba457481f80330752018c210840d08720fec823847d098a13442c9856d2091217604280bf0e4620643d086d90b8a4c4c0fd80110526108414b8439134a19d423f4729815a107c03d805505424c7405f87290faa1fec39387f90fa6024c42e90071fe63f8c99e845b1ffe1c7438286e30ade030c2628593206d2176056841f00f60154150931d017e1c8440b875f0e02024c36b86d50db222dc042885d16ee032c2e28cfd1d123a347498643134a0a5c1fb802705253a3636b86d90c9a19249a98cfe9d131c8440b875f0dae1a7c34986d51fa641c43718e930c8648d267ec70100f6015405f8721102e1c3c9039079269e45740319067081a0fec26a9092916f02b4150870101261b5c36a82d5203a1c0c997841726064c5437188b7019a039c1d0931b1f3d2dde04280bf0e42205c3af86d9118a4c4c18b81fb18b20a4c14b82dc90bb021438086d916ed02b620f807b00aa0a8498e80bf0e4a20243a6872310321d5c3978721102e1c3c38083dd015a21741a08feb209e173421d485d8d261a6c2fc809300f61b5c36a86d919fe340c4438185030633f400680eb032e193413e8f6f26620a5c14d804f1e920a9607080a2815b1a4c150869b07ba17e498e841f0e02024c03d80550dae1b5436c80ad1fd6402c82780850b9a3a249898e8d03f619141498297134902b604982a10d261a6c1ee85f9083e01ec02a931d017e1c9c3fc87d30e4a20243ca86d70daa0a948038fe3043602b49318ffe8437032c22c821b07563fda152c09305421a4c34d83dd0bf2107c03d8055263a02fc39288090e9a1c8440b875f0e021b641528f5b010a1c74061885d0cea2694172829718b24934149485d8d261a6c1ee85f901261b5c36a8fc30b9a21747454fc381260f7403d8055017e1c8c40c87a10e42205c38786d72662453484383ab26913d6e1ee86d70daa1b6480e90030b9a33f41b28e8c854b0a84349869b07ba17e420f807b00aa4c7405f872310321e8438086d90192032c22e8459054a2dde14a8f5b05210a9680e8d190b9a4c62150c41f00f6015436a82a508be3f0c98080bf0e42205c38782a120863fac10090570cd2457433e903f25924132150c07b00aa02fc39188190eae1cbc22f870101261b5c36a86d90682340c4438185030600340cb827d052e0a6c14c8b7700aa02fc39288090e9a1c8440b875f0daa487482b835f05413f0e22f8fc320be402a7e1c41f054a117c380809300f6015434f8693057202fc39088170ebe417c3818fe31f8619d491ac2e5064a31627e1c07b00aa02fc39188190f42117c04986d50cde19a4061905708fe004491a441f838a06fc4e09310854b0a949808701012601ec02a86d70db202fc39188190e5e1d5c20f8feb0682221c0c28183001a065c13e829705360a645bbcf2716ee3f0a20fc72510121d3439088170ebe117c02a86d5243a10ec18b85c50b9619a433a867d05ca316482642a587ba1c04049807b00aa1b5c36a845f26a24bfc80581c5017e4cec39184090806206480d900f0e5e1e8433e914d083e19bc15280c32693108421c847e9eb707ec14b93488e03024c36b87011eb640ec01c918d204e49fc946c45b24ee40243148adca4ef0b2c38e518da3e63f9c01c903b0dae) (q (ReplayFast.packedGroup 6 0x2cac1cb829b1e3d15a636b86d91f463cb4819819b0a4a27aa21bc6d720123ca47cf901703360e5c29289f68833000c36b86d91dde3bcc772915f06821c02150c21b1ffd09ee18c930684ef086c80b42739e82086e29286fe82ff1454038417d8c5209ca05cc45d019902de958809080bb189c7c5400f82c601ba001c05d23e62724007808702fa02bc05c805d00061b5c36a86d91ef23dfc05b8f7b05960e2c1c7829507220c5c01382a1086d02de0018f7f1ef21b5c0079197082e01740a8869b0d2605fc05b80390bf21c245458b35149505fe0be80af0172017436a86d905a611941c5838f0cde0e4418b86750e05003e4e4817d015e02e402e800300aa1b5436c8f791efe003c042922705960a5414b838b071e07ec929400f800605f405780b900ba1b5436c821b001e3dea0bec05d04ee47cc4e4817d0dae465c02e800300aa1a6c3498f791f123dfc15b817f016e00e42fc84550b9a4c8c422921282fb01748f9817d04ef15a406c80031efd05f60be89c900063de415b8f7e82fb272402e835900063dfc7c58f7902fa113c228827b1f1d05f60018f8b00fe017402a86d50db202fc909872504363dec40482d30e9a1f3c1c7405d8006017496541558896113497d904280bb000c36b86d502aa05f497582a5165209dc0e0805d08c616344e485a11ee509de36b919700061bec001805513923dfc92e8f9501b2115405f87210e4a205c404870f0f2a11649548025074a0ebc7c28033080609da0bec6d702aa465c00180550daa106405780bb00ba118c2c892a9098a0e941d789c909a63e147c4905b006605f403144198dae05548cb800308321bee4e48f88883305544e4908302fe105c00180551f2a3dfc7bc870908aa036422c92a9075e3e1420187470e0e002411e417f8dae465c00180550daa11949ab92a9004a0ebc5978f851efe3e247bc8f7b0066100c06c80630e1e205c3a4843b0b8a172c334867d1f21055637d872308321bec98e89c900063e5410d8f7f1f163e247bc807f08a20554457805c82ab036402a80bf0e421c94393881710121fe4387875f0e9a1f4c06c808500061b644578f8f0dc61ca401180ed05260a547a58297018605fc16e814d029e05541c88f7311623e32394c08500060154394930900be3dd40158033040a00a41d68f848e53000c4578f8f00aa05340a28147062e131426a823b0ae23e34002850900c5106637d84190e474bac4e4821a8e3b40ac80486292075106637d931d13920f7494f80030dae1b547ca8f8b1ef210642e6807f00063dfc06c80550632231237dc45f1392000c7c5800320be189e7bd862702a115a606b80d9120e4d9a20cc1c100ba45547b942a5a6024c9c804421b80064a820bec3e5012748e4387405d839227247c740038dae024c00180cf01b201749b380812456463c05680b7007246349469026815b0b4c92d405d8006036406b8093015a01742b4907520650176049800301b202b406b86d70daa4d9c2b4901f20764024040903325b61b8c9a3902708b605f48ae902307f636dc743805d081a0f1c4c5902f0a2638720bec6d70daa000c06c901f015a40ec06b856920661b8c04993670102402496d9347204e2b8422d8fa3019e1a6c34985f10c2a120c23f8db70b4e1114817840d204502b600180d90126407c37d845f0006033c9b38081019a0b4496f40038126000c22580bd02fa02b405b91f30072060c22a927704364cfa056c17d0006112c04986d70daa1b6432082d307160e3c339866f07220c5c33a82a520c602b41ac80bd04f610643818ba11ffd1c0e02a8754883340ac2279032854b0b4c3208359001a418c809844f04f6405a0bec00301261b5c36a86d902fa0a94652818308320d0467f8d030ca242648aa83a11f7e1c061cb8cca8833000c1528ca50dae4b148279049232e115482942a582fa000c22582a525f60b4483184192086113482244198daa112c337906301261b5c36c8341109a33fc4438419019a11dc67542a58006112c36b86d5054a1c0498f8b0d20911c0604986ffa5be1bee1ce841e854b0a940be80030896024c0ba86db0dae1b5422684530df64124822858d13824554915914d0b3e06e4798905b0336280a37dc00308a6113404983410df6279c67746fb84e21b5c36c907f24560ab47a0829b16550a9680f817d00060a94813927f089e4d7a20fcc5926150a96001844d08a640ac4f3903282fb000c049817d194a060c152845508a2107c4579052883f1b5c93a42a58dae1a7c34986d5209e407484c808525b645541d08fbf072e0c949854183a50240ea0bec003001a402c0be8703082e113c37d901682fb114c0be89f3202d0036225905e8007024c3808003001a02dc8f980391206060c10dc05500b61b5c34d86930daa1b645428ae115ba193413a86290c8a2b6c42b91970bf1060e001800d23e6240c01c80b70e02024c36b869b0d261b540c192771fc62b8456e864d15b617e41ee8b810e05060e001800d23e6240c05b807b00aa11740c180bf038e1d620c1c6d500061b64065838f062e0e2c1c8870108b600348f98903016e1c9440481830542086c7f942a180aa492a0c1ccfb1fc5003600180930dae1b5436c82d307160e3c22f8673001a02b612583a3108202a607380cc801b1b5400182d30db21c0400682b50152117c33786750716) (ReplayFast.packedGroup 6 0x3e940df807b203e036c7f58057056e4b1405f8721102e1d7c82783a1208a000c77b86d720921494072821b24e23f340fe839926260b943218d628437413c80f869b0d2619fc2f8904d0cf63a2a0f8d01f1f4a036c0df83a11fd60adc02b807b0732086c82481f1017e113442841f188d6036c15b86d50e42205c3af82e50cea07c433782cd2015086e03d86d70db2113c2929215112a332c6b1829704ea451480541f18e4a20243a6846b056e015c36a86750cd2171421d4183873a05fe0b380e303e24a8c038400d8dae1b540bf9155001905f636c834102f90036006869f0d261b541ce81832056421c83f86e3064a20f41c98c7483070e74006869f0d261ca437d832507261cba0bfc3a1001a420c0e2807b00061b5c36a81831e063fdc81590871f62015c1cb80db02fe086c83f827304f6163415087430ff21c9c3b280bf0c8e482213dc44b0e4509ce8158fb101b601ec36d86d70daa3cec0dc827b0336032c4ff89fb0b1a19442c9920c8437000c7818fb1210e071403d86db0dae1b5436c8ca50dc602fc6b38cd50e4205e440b89ff0e7e4a8c0dc81d901ba486a0bfd02b1f620e5c0018f0307420b5480982770682020401f80dd017205fa0c1c3a1001a09cc0c1821b04fa1c041c988af0e391cbe31092c68e3b3efc7cd869b0d2617e43978fac8e03420c0e2807b00061b5c36a839701b61c048038eeb1c0211742c682a10e861fe439380bf115e49e2380c0db072e071403d86d70daa015c3808451017e1c8440b873f0e3a1c8c150858c8e47015c04286d901960a4414b92148e3b071403d80db00ae114405f872510121e5400186d70daa11742c884c5115e4a1477f470180ae036c1cb81c500f6000c36b86d51e2611742c682a10e861fe439380bf089a4a5a150c59301ba00fc90d81dc84fb156484181c500f61b6c36b86d5037209ec065858d0b22164c262827d1f363efc97c8f1f00ae035405f8725101222bc3ca92851f5909f60e2807b072e036c1508f27033620c413e42a1838a01ec02b827d03363d2422880bf0e4a345440483ab0b9a1e541f6427d8dae1c0210dc3a1001a09f4391871d0542037401f8729038a01ec06d80572106114405f8721102e1d7c39f83a104360e5c3a48071029a077490485930cea45623a4c69b0d2617e4838872f8b9a18846bc472984364262391c0030dae1b547898ee522be3c2c1cb86e31acd09f61d086db037209f438ec21b1f6d09f61cb827d04363d04384c19b0c4227ea13ec6d721323d24292819b13ed060e8418fe71f46060c81d821b206609f438488af204e1734944927b0ac51c2604286d903f607f414982a71f91158e02b89bc84fb015c0e2807b0dae1b5479680d3017e1c94404879504f6032c943427b810a1b6491d829084e70e8400682d504e609ec140827d0102037405c427d801a0e8413986db0db20ab40dc85630e1209ec1d090830dae1b5422e858d0b2609f22b1c2ad1f3e3ca41cb819b137e18cc4fd428180061b647898eef1dca18a41a08fee84e7420c36a86d90e3a3f9c80492ed030640ec4448d1f19a21b8c1af8281206620643a588af23f2409a006c273010a0b3436c8291052a0814158800d01be496a006c273010a0b3436c8291052a08141588297001a420c0e2807b0e521c8c0018eeb1dca158c02b839724291ca60018ef30e47037492d47099f364c3c7934703855a000c77787231de509ee13d82a08dff185403942738d3e1a4c36c82732056404c1a08325073a20f41c98c568c4f038c038417f8dae1b6466586d519aa000c78186db20fe15942af8cc9199a05fc2d44277a02640ac36c935884e71b5c36a862722aa09dc38182730dfe00fc073922c8dff1b5c36a91550006457c37f42738682420c0e2807b0dae1b64156827305360354595884b1666149420e8fff017e080497947038dae1b548aa86fa84ef1b5c36a915504ed189e22f9083038a01ec00186d70daa1b641d086271dd63f8c7f38f9b01ca0d041cb80db11063344665841d0a4a02fc7ff87210b1a205c2c9873f03b607740cc819b029a3d54793804700e1189e1d0845f2106071403d86d70daa015c13d858d0b26167c13e86270682080438186ff0e123ed41c9845f0daa1b64668841b198e11142398fa90cd2331420583ff1f76175c7d6470980ae117c36a86d9072e036c668841b083a331c23993550cd11c0e02b827b21060e8422f86d70daa16342c9827d0c4e0d042cf8fa3205e1bfc1ca845f0daa1b64668841b198e111423990230cd2331420583ff2641189e36b845f0daa16342cf85930742420c36c90091f3e40541cb80db0dfe189c668841b198e22bc2229011201e0ffc6624627838a01ec0bc81db0e861fe43939205017d09f602b81c500f61b6c36c82ad03721c0c1a082010e12189c3948f1f05360354599827d083a4892394c72306821b6c0dc86d9072e4ca44f281cd1e9e010c0b1914e8e47000c36c8ee5261e3b72384c3410db23e8c796819b072a2792381c1c500f61b5c8048f291f3e066c06a83970e03076c4fd89f70e86107496145698e4e02fa13dc0570742420c0e2807b0db210dc2b483410df61bfc2928fb7072e036c668841d017e1c9c3fc878504f51bee10d90328ad302249a286fe886f1b6c36c82ad037210dc1a085690c4e14947db930f1e81189e36b86d91996))))) (q (q (q (ReplayFast.packedGroup 6 0x9fe03e827e830301ec0c0418580f606121f4c05907d10f9e02c83e6811b01e4046442380fe108a1f2c05907c90fb602c83ec87d701641f5424180ae090211ec057047908fe02b823e884301fc210442580fe1092047c079011d0a0e03e8282884f01fc21347cf902220123ddc8110f751cde40d87368ee320243b847c9902e4cb23cfc8170fe51e2e40b879e8eff1e2c3bf476f8f161dba39ec78b0e791efe3ef87dc8f7b1f7c3e447b38fbe1ef23d4c7df0f651cee3ef873a8f431ffc3f8479d8ffe1f9a3cac7ff0f391e263ff87e48dfb207c37e47878f121ff23c2c7890fd91dce3ea87fa8ecf1f543f547598ff21f4a3abc7f90f7d1d563fc87728e871fe43a140139032004a343c8070d0d1bf6400868680271bf4009430f81ae015418747518682071415f83668e9b015c837474981ba00fc037473388b64b72397c6d5239d1ca604291a48e4f01448b3472581ce45aa055c0810155029e04080a686271aac1894431810e10c214ac08505290a36042828c851f02141474291810a0a42391c08522851be636a86f88def1b5437b46f38daa1bca1a8c6d906a11bc636a86f08deb1b5437a44bd8d5212f229dc6d70a7514f636b853c8a7f1b5c29f45398dae14e2052c0810149028e04080a289871aa426144bf8d5212fa25dc6a90975130635484c086231aac18843158d560c521abc6d906ad0d4e36c8352869f1b641a74191810606420c7c083031d150636b85408e431aac8c1471d876a45fa384c0e524e11c0e02291728e03000c78546fb80063c1a323c0031de510ee0018eee886f000c772443580063b7220fc0031e1d107601f80dd00e11066967827e861f4ba402f42a582c209e2150c16702890a4e15c80db072e0b72140c31902a909f6934875684f716848bb4277804e08c20f8c5a7090507362c6858f092e14fa0c1c7d50f0d05561618057038a4c1c0aa921c82fb1ccc3a841558e9a20243c141518ac22dc205fc7890f51003e020800e801b2724006405d804a005c1ec400d801a4bac02e800d25d6000c34586d70d3e02fc0a88ef7208a402c80f815504ba0e747e682ab061e0a640be8525252641220becb07170a0cd459c415582a202fc00181831ded054605f800d25d61b5c36a8155068207340be825d073a0aac0f8915502a107c636c902b04ee3f5a0a8c69f0d160c3c1a081f102a21b647ed827787260a6459341f1a06605462928150839b02fc0be8183873a45f4951929c82fb05541a080bf00061b5c36c8ef3073a05f41c98cca82fb000c8b84155801a4bac15281c5017e4974001868b0d3e3bbc804901302aa098412e839d05563f14187839302fa00fc9058f5706122f8c8b9928a82fb1b5c79481cd01aa288459c884f083a48520aac00d25d602fc1ce80031dde0554951917c82ab000c975929d1ddd054636b86d91996340419a8bc8817f0034975925d000605f477b9045203e402c05f904f0c5203940a880730082010c01f92a3055607347a789d082a3413c975900b203e000c77b826104ba19fc8268fcd055619ec14c8ba2817f407c7d280db037e000c77b92eb054a1b54168815102aa410c02c83ab017e1c94404879508be19bc33986750cfa171482683e7080240fc022915704ba4c920bec3a1001a4bac001817d1e063ec413b803f25d60a4c8ab825d055505f61d0800d25d6060c0f880e505020d0413e827b08b601cc130825d0cfe0aac23f8b8b25d61b6c20c844902fa092c8ae427b801a4bac15283a1030607c4140834104fa4a7c13d80e5054209741558b8a8543060c1a0827d22ad09ee1a081c525d6497434d869322ae098412e85ef054209ec20cc2ad0db240ec7df81cd26510a0607281c507424bac152925d201240747cf845101b60e5c140803f00e6098412e867f203619ec44d932485033e7c36d81b90e123ca213dc2810c522eaa0f8c00d0742060c0e292eb054a497436a82d102a2117c33786730cea07c413d834104fa455c125825d083e0aac150841905260a0614084351f46035478f443581b6034c7964419889a107483e42a18db201644419265204d0a4e0728b8a850302fc39088170e360a047d18fc91e5a066c01b829f01190a060e689a484fb1b6c36b86d9008200fc95180451e9e11244f589ef083627a213dd0091f3e45a480880db00b209ea0f8c2d108be03941d092eb086e02040664183a5d6000c36b86d50db23bbc7798ee508321c0c1a08281072e0b44235815119a2332c3378eff083619f46638f0f088a33142008efa82ff4894141415188d24bea006c151001a000c0c18ee082a300347bc80571f1601fc7c090831efe054436c8f7303820e5c06d81f102fe4a847ca808508a202fc39088170ebe485490482970c864cac149417f9f023de40bf844d115e3e220bfc0db038201fc13e867502fd09f606d81c100ae09ee05f8721102e1d7c9044273810a45120f8c00d1efe3dcc06d8f81072e07041d08f7900ae3e2c03f90830d3e1a4c36a86d91f1e49cc05f87210e4a205c404875f0e9a0c9418c920918ae31d443c8b21118a19d421a80cb0b8a19a47ca417f80ae1b5422f866f0cd20b342e29322801b00340f8839d000605fc77b421b808a453a0f8c00d1fd6407c15b8057208a01ec36b86d51f4a06fc06d81f1258a02fc39088170e7e086c1cc91530b264bf40ae81dc8437) (q (ReplayFast.packedGroup 6 0x6dc02380a6a0fb1b3427145278abe149a83cc0a105592c9e5938062a0eb05b41d1507183da0e7a837c10520ad41ae41588648e5f1b0c397506790e6042c41c50638a8e2196043808100420054432505f8d0e1ea4255505b8f521a1a829c41b22612e865d086f6905f150c417486587b21122416c081010620b2419c54b0a223cea417c087010615e429e482d8a9e079c0dc482b810e020c2a29052905320a4417882b021620b2417c10502062192414c829105e041c4195057891213b4256476f8ede1ed2586c081003a00540418b0d0369414e248853ea09f00b402f504d81020ab2465c081010a0ab245dc4970b06150242ac081010a0ab442a88590c7a22ea42ac62f0c66215245fc8bf0c6a18bc46548bf917618b445f502f8102020c815d02f205643940ce90d4a05f40bc87950498afa16a2823c01d002a1aac3548138a08b157c2945043810e020c81fc4970a7d40ee0f0839e913b0204041854f03c606e2440c881113a0c9c43950378e1612b2819c7cf104540be871819f219d40ae0cc819b2179409e36286f4a0470b2410582548423084410986a6a03f1f0c3ec8598a03b080c12f8254a03711441d585cd07d9405e2e683eaa02b10c468b85471f11404e03f844f0f9140460918314a01f0d340c7500b8d6e1b9a804c46907f5401e102828ca00700947f09135026501be071804300dd3ffe30686091b9d3fde30186070bfe371a40ec81d10153ca624b8f289fe71cb4066808306a93fbe2d685b1195d332666483e49fd70adc15d90ea9fcf013409b408da5ce023232ac6290ca91cb604282cb0199043e20684a900c21cb40874fe380a200a27f0c5b30d961a9a7edc0c501861bbc3374fd781320ab27e9c2b505ba09f4970427f856a07fc14c827e9f9b11542e383e69f93032c0628255003201ca7e2c0f502953f0e2688fbf88ce0fea7bdc4611ef53ede1b982f7069d3ed62aa80a103793ec65328a670c1229827d6c35925ad3ea60f683a29f4b122427384ac9f2b12247ca4fa38912139c2b091d309593e7e2738561173a3e6e2cc87bf104d3e562738b9d095a1ebc4114f91823e0c427c7c12706213e362a586de9f17152c25d4f89892e14ea09dc0ef031d04d609d801702693e1636b85490dbd3e06165838c9eff124425d4f7b876a0fda1edc04f07ad0f4e1e9801b07b53de607080a69eeb110c1d783d49ee7157c2cc4f6f8a8a124425e4f5b85e20d527abc49109813d561ae83469e9f1b5c36f4f4b85e20c4a783c0a11e0d3d2617883109e8b19043724f41891e12fa79dc48f09793cde17783129e63156429d4f2d8a923ca60c5853a8a57157c2954f2789163c7e8e687c49e270b2c1c54f0f84462a12785c4fd095a03fc783c1bd1e07072c2cd48c7892214e245cc8c70c5e22e277fc66301993bee09084bc8347042c0d14ef78c121b4a779c6a923151cd63ba87349ddf0bc41a74eeb85d60d22772c205051d3b862ad92e31dbb1f0c3ec8e93a5ae1662746c45d1d1711e4066452d891614b2744c2cb069a0e3a73cc6c50df1387602b8799251e488c94a8e01801208f26b3c07f08a21f2268cc08101be033268ac5470a7d342602580a486e30d041b849ef81ce27ba681c3e71a03024c0314cff85760b1c86e4cfd81ce02e267dc2b9072e0d9a677c6ab045d335601980d9081e018a666c54f0379332e019840307ce33260498060998f00fc0524cc588be19b2652c0f5054131662c08c57892e14e25e4c0f5031d2eae06280c30cdd2e862c48b8b8d8a1bca5c2c4970a8615d429c4b81828a052c269817296ef03bc0d3818e8327063c0c980fd0a710b6e14c81ff05b5179e2f085e70d4d2dc62db86a696731aac36f4b358aa247ba597c5530dbd2cae36386f096530ee41db86a6836306c436f417f80fa0afc1a0817e964f083c11e4b2187660f52586c1370aa606e2570c6610de12b6e0fe9309041e08ea545c46907ed2a161779194949749244fb4a3b8d8a15f437a4a21a5ce023a4ffc54f0dbd27de18c874c93e7148c0c249ef8b4207da4f5c133027603c48ca49e781da052a4f2c5c507ed27060a3802507e926fe1d983d8937b005c0384809a4c22022458c4671161241e1d683f484f7148c13d4903856e172433d8652918b0b4c8bd48b388ce22ca45bc379019922ce26e83fa91630eb444a484d909a1d32457c2eb0685226e2a884bc912b13741fa488988b611f2443c3ad09a20fd2441c207045921e615b85c90cf6464411e485d822e087c0144857840e08c2428c6c50de121363a787550675212e169884588d2033216dc2b505b609fa420c02301ee0c44118483d85a603323d9c7b30d0d20c619f8391070d207e0708445014d206e1d683d8883301f414c81ff08312066021862687670ecc1d886a6902f1b142be86f0888f111c36f47ff81aa00dc15187fe9023039c23e480985ca18e416e4807a4f60f9a402c6d10679200606d923288330ad420c4277803609da3ffc07924d902de03c80b68ffb015c98947fb80ae23123fcc04100e11fce06b92b28e0f016438347f1824645923f6c07d25c91fae15c92088fcf01fc98b470588ae1c123f2c6d923351f7e64b912c8fbb01e49ad47d5857a28ea001c00322bd1f4e36c919880c70154031405f80aa017a032c05500c9018602a806080cf0154033423b80ae08ea048c0790121) (ReplayFast.packedGroup 6 0x39729b1c3351a9926ce3179361066a26ca9b0cd75064e32ca9afd35b261f0cd4987535b9afe0c9c65e5359866a355a9a8d3511aed4d5e19a8d5aa6ab0cbc5dd5353866a3b029a8c3351d894d3e75f86351da91fbe3e787eea0171924805534b9d524d2619a8d6aa68f3a7c9a2c3351ad14d0e74d86351d4d4d061958ca6a67f1dd43eb533d89f613f4506533b8c5a3b0299ac4fb09fa3722999c4fb09fa18bc6e4533189f613f46eb532f8c5e26ca996ca2d0c6a28f2995c33711c54ca66a6862f1a9d02460488bc8a64f0cac635532586ba0f1c81e532384160b2414a531b8dee1bd43619204a6074c7c31a8a2c9f63030c14a8023031d3e8607781389ecf13ec27e84e71b513d765ef8f59989e33fe1978bbe97832f845e0832f18a526ce3168d7281234c0c2a3842908561b5c0438439052e06341a682890dbe1a2437a92ed0052033c01580e7087a039423b82b126020134112861d26463ec47ac931b19fe024438f87131eba067c4d94f5d9f4e3e8466a8ee299ff3cbc76d8f3f1e8e3cac67f81c900aa4c927accf671eba3b7c7b68f5903920154163932588ae19ec4d253239f72412c84a8f43206a3c3484d81c305720154990c457016d4c6e085931b263f18b498ec62f145d4c6e5168a090c1a28fa981c42b013e4c0a98cc62d0c5e3a7298bce1f0c5e388298acc330c5e30d2989c62d0c5e38b2988ce3b0c6a38aa487cc130c5e3052486c925121e0cbc486530381ea4c0c0c7530f865631ba985c3351ae14c1e76986351d794c0e04392fea6030b3433752ff851200a27aacbcd1eaa314297ecc410c5e313a97dcbdf0c5e2f6a5e2c32f17894be61ce81f6a5e713ec27e8bf8a5db0a1c06652e9a5d24bae61e862d187d4ba631a862f18991dce228877285b30ad416c51318a9e44c242ec22710b905fe0e2817e908303b4420525f88ca4052927c45324bd418e4159062a46b036c9274371857e0dc23fcc0e50ff148ce01b92348027015c0095119a46644628b2c1c722c9451619c9144a1ab1aa486a501788aa405a7ffc5ff1ffd1fb615f87ec8fd7036c3f547e7889a1f9a382c1c90e094b660b892d881a700d406952e58a9a21922f0c6c50bc13ca62a48f288fbb03443ee472385921c8a96fc61507ed4b760b49188a5b7173438352d780f601f477552cf88d64b2e16680cc910f119c44352c98d320d3a3e9c6990fa54b1e17b8324a58b0dec8b34cc986b2459a543ca870002002c66452c38406095a959c7c900160f92958c6a30be94aae06c8706a54708fc107805ea5430bc41a8529f8292279c0b9429385320a4a902c465059a19b2383d2050e0d4a5e23586ef0b1909061008240a5271b1424b858309c53e262c18f88a287013409c4e05a286381431b86351bf138168a18ebb0c7638128a1c62d228521ce43988c31072229408583c91ebd4a462a584bca51b1af435986b91da1374e30586050c1e3ada691d28b1a46374a945c6490c8a3732944d289179e0cdc49d5289866a0ce4488528797e2365c0858a069f2b042c7ca4ff79556183c57745fd8bfa182c3048dd08f4f37247fb8dc2811b00b404640fd81fa1e9a942c1fd058608ea663c0dd198d4a0602080ed02c604ca93fc6a7076649e62da8028a2731abc89c86e4a4ef0eb48a54a8b8bae2a2a394c20b0e5149d616183190ff50236068808d00bd49ce0ac80d700bd2cae1c58b2b070d26b623185370b1926ae4d589b5043226b2936c02f01b2017a335c20304b519a633480cb0cd549a627684f309f2389292fc07b00b2131c0e3925f22f945c62e69170a4cb15540de52638aa213020d4c1a90149497624584aaa4b31eb43ec859aa4a707f48c7524d8a6e06422d1c5a30dbd453621e914d1ede0f52925c40f20a1034e0cf80d2802701f4100801281a7034c047523b8aa63cea91ac2a30121446e0fe823a8e171c2c36950a3880a102c8515119a46a4464208911aa46b10342079124a467100c2048407223d42ae10087fc91930af446450a7a1560ffc85352319ec608f2915c6a907b145fe0c5917ea44b1bf4405521d8dc213142c7521b8d56451a2fbcb9f0e9517ce2fb86950be5484e2a88f3aa42300b4921520d80160fb2905c6af0dc93fee1d5901b1ff61082904c3ab0841481e18485c2a40b00440028d02a3f312248eb51ef8a8e2ce28e9c5511671332e1d38ccaa1cf07cc87344b7896e1b7a8e7d1f10dd147361bb83a0a34b151436f519b8aaa04ca3d9c6bd0f66475a8ccc48923ae165c3db87d699f7070467d518f856e1ff2383c7070479463635086a50429460e14a917f85ee0d428bec3a707fe0f928bdc1fd22e30b1411e516b803600840139135097d1e3e3c787a2a2d307041ca9230a2cf1b1c37947a78a6a1c32106c20d04a51dce21186530ee61e9a8b2c5250309457e24c9159877a1a9a8abc161028d090615e82408fab151c2148c5885b3173403f862904021ff411e87d50ea60b643c38652a28b0ccc53351438c6218bc6fd513183723334896c0ef0e1943ce23283bd086117862be881714761b54288883320920a9418d848f0d52138c25d915d0bc21a9a46cd0f3225a23640838a14a25b040c0858970a1e724744eb8105182543ae36c86dea1cb196c871c6c30de1437635886d2a1ab123c84cc6cd0d4d424e24983d6a10f1b1c1bd86f4a1071abc369507f8372))) (q (ReplayFast.packedGroup 6 0x1dfc983877b0db2028405487c70dce4d2c27e89b51c763aac3048ecb9ae20cbc6574eab8da61ad419a8c6e9c7735f41978cba9c334c1c3bf93a30ef70a1c4d98bd90ef638ec70c8e3f274e38823bdc0a117b2105c3bd8ecb1d560cdc0508555082e3a6c753898f0c1207840dc81750a5a1f140a993a121053aae5ec8eaa9d97122c27e87cb136a3b5475f939f0c123b2c36986ad0d6a32fc57c82f706e64b327aac33313453c2e24c80289dd718bc68fc3351aed341e3178e2e9a0b18bc7624cf58c5e3a12679c335265133261978bdc97b3021c5d9c475243129065e9832f176528d69aa8bda9447288c5ec4a15865e2eda054c28701421554043846501520d3498d40a9815206e24f6c1df026d1a0634086d28f8f0e043e349b58aaa203440a87ad0f7e3c2a4c4c33912391f2e24585550a4e1f143e187af0fb23c2a3bfc28726664ba2373d13d0d121bc21a3c0910dce09c420b83470a561dfc3e587a08fdf1b2427147cb8c5e18b47168a2f0f96343a3d0c62f0c5a3a0a3bfc0910dce0d1c295877f265a14ac3d047c78d8e1be23d0c271082e4d1c0bc8eeb0efa1ef429693108eff024437383470a561dee9cd8e8e8a570d24991919704e2105c315852b0c5e1dfc3e38cf31c6228540bc8eeb0ef61e849bb8e290be6185456247c78c5614ac20b82710c5e1dfc1a49323232e122c3e38a3313da0bac3f78a2b0be618544da47ef8b621adc3f747c7882e09c4317810b0f9618ac20b8d131a223c7c2398d048eff3a1419a83371ac21dfc4c3452b8c5609c420b87c7131233d471f8a1702f23bac3be87bd0a5611cc71049898c561f1c1a49323232e09c420b8989145a28fc5208cc90bf617fc2f98a34999311cc51493a1236a149a4c4c41702161f2c68f8d0d08de11cc21e8d171a0e337c012801b0abe0f1c09c90ee8fc31f842e147cb82f214b48db8eea8f8f3a4419a83371ac626243bfc39d074607a4237872c8c570d2437b82cb052a009c2378d168693119416693a8868f1b9c048932304e2105c48792e90c5633243178bcb1856275c62181790a5a1f1c3e587a10efe4ddc1a38349256e30ec1ac82e717761b2c1924cc9979a30b44ec8cc902f21f2c3bf8f55068e4afc97d4cc9979a30b49d589d88c5743949d7862f1796310461589d7187605e424585b10d6214b43e287c70f961f3c3d0877f05da18ac1a38bbb0c8233229d7cbcd187a313c61689d9188a05e424585ad0bfe1ac429687c502a61f3c86e82ed09d614145df8c23275b050449053ab82f214b29d4c295004e345a9d3c6af0abe46f46cc53a589fa14046e053a3866a358a9d0c4fd0a0236ea9cfc60321b94e7627e85011b794e5e350869509c54e2630786d2a6cb192430191f6a68703d40c8531d86be2efa98cc68509593c1e073848294470cbc5dc49b386ee4c6a373cf07050e02448cb841713664c0c37347c1866a4cba373ca230a9a1b6489f86df0d221a2434692e90dce18b499d931304e24c7c085862f0f823b0c741848b095a1ec43d487a1102a4ddc8418eb50bf617ba981c4650cdd1f0627284eb09c64d92373d311227e4c649839303227e042c9cd934f0d5e122c31a931d095a1eac3d491370f822054296908302ea19dc1a883590dcd4c7627284eb09c6396a98cce8f272e3b4c2459319095a1eac3e0852d02ea0cd419583511afa0dcc65d531989ca13ac2718e6a94474ba45119313263218b498e810b267618bc27e8ec3273a3a0a511d31126864e7c9d08a23148228fc9c48a2ca743042c31a93071d023c7c75f539f9daa3a3c9cb8ed31e3f149c24584fd1e3d4e2635784fd0c124e229afc3351ae526ce974935f26360e041bb89b2a6bf4c6c1bb838126be4ba29cecf270a4d4e6e31a8e80a7331adc32486e49c6738ec3248e32a72f28f40858e3a9b9f19143268dcea72b19143268e34988f19143268c469e0f11bc783539389e2141c6c953898da6122c9c445278916149a8dad1b521054e4624d86a6a71f44dc5ce538d8c9a47da9c5c05107b14e169c58ea89e0f4e1421f86d908ee3c1a9c5c55f1d214e268da85269e0f1b7c3968f06a70f0cd457b538581224e0e68b802503214e0619a8d4ea6ff18bc6a6537d8c5e35a29bdc7c10fad4d9e1439333810e4c96237935c9e0f1a441a84091810e10ac2a3809101420a16783937d264a0a140c4933326ce021c05082b1040a00a41128af595ea18d457553479a3618d4686533f89fa12c2142c1bb0a76127c14253339e0e4ba2992d37d014248fc1ce4285a6660a149928028a6674c3414a5325809a0ac2783c0a10856021c99281891e0e4c3401482b1044a2b1c3178ac4a64b151c9bd4f07810e10ac9be80a10a8e1b5c138817503124c3414a802905960b34158804d044a014423986f7073a1b7c9928f0726fd4c9699f92fb18a22f345fa932518793c1e31793811dd61df43df934726663c1a9c0cccf066a344299fca8926963bac99f93311e0d4dfe3178a60a6fb151c0c5937ba29214ea3f7c7ef26ed38e63218e38a6c74d8c717537987c2173a9bbc5b10c9a18aa9bac35d1a21187e30f86e4a6e7420c36986b3184d4dc61e3919e812302449b5536f8f522054841528ba51637529b6c3f50bf14966273810b03aa49647d24f4f8a8e3d3a9b5c5470a764da63478f4ea6cf4cbc19a933b8c5e4cea9b2c62f0c5a) (q (ReplayFast.packedGroup 6 0x29da494c33506560cdc4944f5d866a3d729d3c24f0bf14dde2b28e4ea6c713d4727527f81221aa42a290ea87b7151424883da9c071abc3588e02a3430c9c5924f5d866e250a71dc6c90d4d0f6e25d8f6f075e0f6a5d6c33117592dae4cd85131cbd21d6365927e850b15142488051009a1302048c091050a38ac43a863d16d50a161429377010e116423b80cd06ea0e72142c62f0509149e8d0908286930bdc1ab428581224d8c14280918a4e4b241a493a726ee02447ae8e3b278a149c1a493a725920d1a71dd2c91c750d269d5837706921bdc04893c8a7e3122472553c988ca10ca9d3c52725924eac9bb809106924e043178633274d0d261bb86f70692119433193f31a2d28b6198891c93a30cac65a461f93a218f451645278a4e4eac9f845278c3e4eac43a8417174e4ff49e485271d3618f45c645278a4e157c27e87c30fb2165a9fecb830c7a3a02985d30b18794fee27d83c709554eee31793baa7f31b648a34c0d8c76303230fd3ab0c3e4fc622c93f0924f2f9419c8926a7ef193435b86e48c3f4eac43a93e927024f0420b862f0c3d2c6e1958b1a8c3f4fdc30f8f1f8c662e2230fc48b0d5e149c2af8f1f0f7a0c1c413861f0d0d4fde3198b7ea7eb0dcc6fcc24b1bf14ee631793b8a7e7009c14753f188e610ca9f7c3350c7a2d025d3cebf0c7a2e9a9f6c63d161d4fae27e8ca6a7d318bc3198b98a7cf116421953e5866a2a5a9f1c6890d1a17ba9f0c33516294f7e3b387988fdf13943f753dd8ac21b9258ac32b16294f6e409879d0b9d4f662d8864d26f14f5e1958c8ea7ab4f54319863d1c554f565b493d38c5e2daa9e8c50717d14f363df93cca79f13f450253cd8ac2165a9e5c49720f94eee31989cc93db025c0dc89ed03754eae9bb8875276e4eec9d593c99d7a4f1631e8ba4a7574f149d593878c7a4e1a9d5d3c50a8e0cd431e93ab16814c6698c830aa78b4f149e3c32b195d4f162a38335275635c29e1c17503414eee43a93bb278318bc9dfc633172d4eee43a93b7277618bc31993bd86562c7a9ddc62f10ea4ddc9db854727560cd49dcc63316794ede9c093b5961e4ece31e8c3ca7630b341a753af8e524b1a9d5cfb706e643ac3948689258d4e063179380a75317ec33f53a7963e0c9c59e53a3865e2f6a9cfcafd065e2bfa055c04901554e6e19a89f8a70f0cac5915159877645629c1c4eb09fa393a9c0c63316154dde43a8b61a69e2d829b5c2f706e60d426fcc6cb258d2d866fc863d0c762d826fccb930c7e37e29b3c6970a754d569a78ba50c7e381a9a7c6310c5e18cc5af534980920292520c6e7183218ae3158d508dcf1b9c5205347864e32aa999c5ff21b94cb619a8ae6a6530224156532799463af2797cf2f1ae14c76318862f1bf94c6e07080a4935318bc4d44d5f8d66357a1a3d30f068d32361938c8ca62741f40a08520a6230cd454c52fb998e0ac2469c49f031a14ea43ad2fb0122234c43a862f0c76381c976832b19154bee469887525f64bb4657832b1d794bee4698875012218c46fe92ed06563222976c37307394b5e22c8430a5930e0436386f4a1a730143188c3ca1a30cd46a150cf8a6243aa775c3351add350619a8d4091a721d40488eeb11a53cfe27585011b4d3bae3178eeb1e5f18ec6a14eeb8c5e0cd4651c63b1c0d234e43a809111a6328a679ce9f09ce397a651cd7117b30cd475e48d391a626a63188d4091a70cd43188dfc91a330f43068bf490eb024443a48bda63a314243ac875115330f444fc63b180d222e1da8461086121d6318862f180921be0c5853b106f1a3c875462b864e3252295c32719450d2696486f4834718bc74f40918122068a142c62f1825068e22082ac81530dd40664091850a068c6798091050a02a40d14091850a068c050809100f601e49b3834917b226a43158f130e1a433c86990d10dc621d44688eeb11a50a160d180a10aaa021c2158284834714ac048889f117a068a295c8370122227c0d1852b1e5d20de048807b113e01e422085470dae1b7c5e48f18834701ec03c886f106e22a444581a30e6a4b5a45ec62f0c5a22f2797c62f10d1227e36c809100f601e421f8441113e3c6436f489f913e11649c1489fa6d60d342a38429012201e4043844121d61a2479f8f2f0dea4bec976847701ce4c0478e8f2b1e8e0e5c371889ea5f70d341ce52bf8daa1b14353523f8c0e2ba290cc6c90bf13bce2a88ef2a36f0cbc6e451b58aa21aa487551318c1218345fb50ef88b2345a7aac7cb26c13aae283850b12ad39fe9c38d7e91b7075446d44858b3212143694e519eaa35fa723c5611c8d38ee3e58ebc9c330cac6584cff8a0e13d47284c659a621e861978c7c868f33fc5ef409181220d1c2aa80a10f423192679c0a10aaa31965ec870d037606e40b08fe705612f660118025052a032c68b4bb383ce44c24dac025003604da487c90f19e6341c71e49b38c9a39fa4d4c0a10aaa11bc1588d17247e00941d081e11fce1f0638681ba8f430d1c048936701511dfe19a8337127d1b9e19a832b18c902a63d086e701521f043bf47cb866a4c9a3e3c32b18cd1e8637380a9050e26cc9898bd90142105c3d0862f0c5a3a743e58ec28ef7361419989a88dcf4cec054c77f260e1dec9c0877f260e1dec14380a1010e105c70c80a90dce2ecc9a446e78f964d3a054ce190916) (ReplayFast.packedGroup 6 0x156427e8377142a2c4258dc3771636327c7708c9896370ddc5888ee1162b0cac60f4b119856319ca484b098f8a38ac3198b68960f246c3e28b07281e2cf41978b1e960f246c3e286331ae20cbca078cae95ff0cd4609491b8f8a245e5cb86331d791f1648b86c528a21f1457f8b071236252ca1581750ab22c449d7863d171a2c245be8b1d0b5e122c35a82e92361246e3e289170d8a18f458a891b16392c5657f87c50c7a0cbc59d4b0795fe245c3e28b07162230449d793d696230ddca288ba0960f1f1457f8d4b292e1f1457f89170d8a0bc45838bb727fe323a583c2f107022edc6474aff8f8a526a57ed347186d1f1648b94510d8a4f4c5c194a109fa18f46468aff129650ac9d78b8b010605d42ac85870f8a285458d47c589fa2c1c57e941d283e1ad43e28b1102a63bda57fc6c515fe0cd436293ff16292bfe57f832f27fe2bf2646c37707024f849cf4a159dba50723e3c7c7066a28523e3c7c717ad2d0e5a191a1162530be32d867e97733234605452b8a5630ba5c1d45128fa5144a5094730c7a18bc5dc8b828e371e2c38d4bb9a54205d477784fd05e2122c3908205051e0b345dc8e78a8e70e0431e94730c5e51e2a39c62f28e551e61978b22a8e70bc4637833128f52ee62ac9472976f0cbc198947892370e049ff4917a9123edc48b94a112360cac5dac62f1951246ea448fb7122e527ca508377177240ec48d4917a9123edc4a5818b27a65284a3e8917176a18bc1958c9a976b13f44a5818b02ea0ddc77089198c7a18bc5c149179f6e252c0c5817506ee24645da83312076245a48cc4fd06ee3b8448c8bb6a94318f43178ba4a93f5224a4ec94b031651f2a4dc62f1d51525e19a8c10a913525c5c98b610c7a18bca448b0f174a526c9874b418c7a4ee45a0549b87021b1c96494998de619842c45489a7f21a44a4453d38c7a4f4aa44c18b0a925224a1d94330fca0d549f387290032084c4f6943ca92f1aaca4546c18d820ba4343541f8cc6507c0664d8f87920f1c6c754958792525278fcf1f1d3552561e38d88a9271ae4246856512721ba2a19c0232865027604e9264a923327c1948986a69f4fe49a7548f961618cc61e548d8a9243aa7cdcf9b0dd12e4e5c9862d0c6618bc5ca4e498abe158472441518abe05424bcc55f0ac225e2796c54903163cb4a1cd4390a7d522e9fc8b60a8cf062ca3354898b0a10a429e548788ca456468b5473a8e614a2a42cb2907f9520e0238136841b0b441065469831651a2a40c5091b3951fe1f09124a8fb0ddc5d0ceef17420a3c10287209743032c1668ba0a8f73e444a354799f2224faa3bc499257d51d67c8898ea8e751943e2547185e23e42a37c4990d4d51b62af848b05e213f4a3287c5104641148f0817506b24a82a32c7af28c951aea318e06a8cb5194256546985e2519e3f28720a8cb03fc1885463878613ec8e4925ca73315849cc5461809606ea7c0c3551f020d424a5c3771295517e2318430a33f1acc385919ea8bb0f0c8cf545b892e5052a29c6410de1319e195833528a6319aa2cc1e1074524661bb8918a8af1b14a154919866240ec48c5455864e34e2a29c3772075507624585289f6f3edc39486c7283941162459044a8a3160c7944e279c4e510aa27c4fd0a0214144aa544d94a20cbc5294e2789fe140c6df4d9f9c4e141c6cf4cab995613ec642544b865629d29e8d44b1a954bce9798bf9186e13ec60c52f3a89a4bcc9e8544d97de1404608544b8a0e34a2a24cc8f0a0231ea944d28917f2257c1998d38a88f29f41938a9c94d70cd41958a6aa88b0cd447254439322257c27d8976921b24d4486543f8a0e2542a1cc4630b1d50de06080c909054e4ea1c8f67272650daa1ec21505160332934d4391ece2c344bb92691c2d50e6a1f943d287151067e281b6a87f383471284f51b2950f627585011b4550ee041801f27cd50e66df84e91ca950de70b84ef1b3930c62788bea92370cc448d4bc3924a2f0c1968be2984f04b41884c1b983630c42ad8c26983715842af8c1aa273191489c5435810602141a94b0d8a1613c4283895283f303040fc8b0ca867061c9f35431a86213e42868da2a863255427a897a85ff0bf417f8028a35b020c04081ba92970d4c1a880850d3246b249ac93512951f4e3e9942a926b0e444948327066624d24a5c92918e60ca44a550efa1de11228d6c377235a0d4ca17c2cd0de550b61df8028a8570ddc37a542986560cdc4995427875e10c24b5c33712d550968f886e4a847141c2cb540ba81618cc3168ba8a843158427891f12415507e0f283a0a59b1b2c966541d86e64b1aa0dc45f090550661b9903aa82f15949054c69a68e0cac19a8c68a82b17d42f8846907e94ffe17b93fea75f0dcc7db86cd275d504e17b838106a1504617b8381069d503e17b940d87021b1c9ff540b9da618e45d24ba38ac2479a1cfc373073d2e4e5d186390c6a2e4aa04ccaf0c6a32eaa03c6af0d6a32fa5d1cebb0c7a2e8aa02c337128d500e2838bf4a80313c42838da69c8f157c7234bdb8d522f6a9ffd3af069d4ff636593f38b6a1a9a9a3d3471ad935962b2855f1ca914ae2958d6497b7154c875498993122f6a48fc339123d4e9e3508697274d4f9e1aa8351278b0b2c1474bc5978a2f9293fc32f175d024693f93c501214f2619b8930a78b46d49f353ab8656)))) (q (q (ReplayFast.packedGroup 6 0x39a2529ca9d14a64ef4a0c4d5d9a7213a46ae538185de3f82323d38109d61404695443b94aa141c52f44358c8e10ec21a53918d924e42890c083010a0d5288bd121222d29a60438a68a89340fc29e944788ba163a3b9c3ab0c5217343b95121a23a1b8c89053af8d2e516a953c189275d426624b9098839b073429e522798c20cc449d443ba44e4a9c14d843aa0fb163483e4cf181ea0512534c3af005123e647c8a6899af335c66d850119e1335e27e8cd6a88b0b4c1c748f9866e23e2a21c2cb05294aa6954800ca87b1a941884c77a892141c63b543b85322cdaa19c4731ef1294e9de8a52a7e30b4c3394d259a4a0d6c6615283867223e253fc32f14fd42a606583f7250531ee20090a8984f309c9f88e1a98ef31dc63d84fd1909475e8eb867ea8632acc56484fb15cd31ce3658b8f0d4d317e62f8c72a85f0eb48a24b0d961a50c266bc50719ad507e07c86a6a7a3030c1c553a5822e00a25a3cb4d09fa2d1a8a2c2f305ea00a25c7c2f92289207e025881e96af2d5c5c784fb16d94cb624b93bea3af117c23e514585f600a2669c45d08f925564aa89510a1636524aac50509fa255252dc33514b531ce669836518e5392e2b08e4a9c4f389ca2194811c4943de9968a5e89371b3424d82fb0d4d367e246856523ad2f962a991350052046425e498b93164e946cf494d823e0c52493c6a506491dee4a689270ef525364a68d85066e2f92493c335124d35b60a0851899574bcc6a98335064e32566558c949aa734bc69c8d5109f635b2697d3d10a0213f4697498b9bbe391427d8eb0930b361469d85011aa525ee1c9839521ed25e64bc89850aca25ea4c1c98b0ab6260a543c059150d2a7654e914511ed50668a288e0a81b2a749f7ca7d065a23da471c339065e238a62fc35f06ba317a078c0f101e61a9a9f0c2fb06494f5e0ef80cca793155422453bf8a9214e29dec33728894cb69968a94a0170d7480553af893e14ea734c6b11cd14e7e535944714cd29ae535944c834f069c8ca536b893a10c29a7c4f912e913b69b5934f0a0613b46d44b1d963a34ea47ed39f0a02141447e539f968e1434480496d8a0214344b64c8d803a32329c3c62f1e7f3cfc6cc84f51c254e0669484f51a914de636485f0a6d7385c4bb84f71b394d3e4af84e913013bbe7728eee9abf0ca447b4bada1061b4c19a8d5e92531abc3598e72921b24a4486833917594d1e0c5853ea68b030c1c64e7f9cfe313a3bdc77b18a94c2e23884791fe52f0e5e18c52a4f309b494c8266a363180476651a18c1a18245584fb786562c0a77bc3c717ed3b7636c8b389cf32e0c8ca4e2b8a9e43aa646c015026e46b249cc64326f11b9635c8565091a24e43724c758706198c3794c278916123470b4a35870650bc1a74a2d88ea11b40664919865630ca3e2c98d09f2393a109c91904263c7a2c0d3411865084e5ed891904263af43e28e2b1d7e28d45168caf0d9a1604740946d187a0cd49ff83731ae1160617b94690b0128b648c82131d7a1f1475f8e2b18ea24641098ebd28d228b251ac91904263af43e28ebf1c5628d4740946d187a0cdc19a8c27132d28d651a82f70426246475e818b28ce4dac9854a359232084c75e87c51d7e38ac6578a3518eb3a04a368a2c984f51646b84a358426246465787c51d7a3cb43529467145b0cac61e421384261a449a7421397b6084a41bc4f11919084e51a8837275e31d448c82131cf124d649a93c9177524d61958a2c842728d441b82130f8a309a41bd433146a24d448c8c75106e39e631993bd2701323e1958c2a906f1f1441b8c27923231d47c88edd184e323c198946d12e1309e198899c946b31d448c8a35184e31d448c93b90c660ce4482833523ba4e02646c50b12f9309e63a89190f96309c48c8c750f96246463a8c8d28ce39e41978edc9dc313c47074edd9922327ca368cb49cf335346bb946d1ac13236646891918ea28d617b82f10f971f2c51a4c8da81e3232647cc9f0662261a646cc8d18ea24643e54c8da81a31d448c8a35184e1f1263ad3bf1233246417b8b110c5e4e1c48c862f05e24fb2633c1cb245d2f161988910925f0cac19b892e9787182c5fc4bb98d921a9c48dc5b324f1246648d8919162218bc5dc83370656263ca0c8ca89773246c48c862f26952ede9fe802892372c4448c862f186a2edc48d8f9119520cc44c74bb7923218bc61a8b111ad60ce4a3a4ba7983a13d45f74ba1879e13025c6d2d309952d2628384f116912cf6342852892332464588862f27de18f419b9459121127b68e18c14926b0dcc81d81469233246431793ec906f15243e288371e591606a19818b092e3ca42a4835127ce14fc2c0837f0032009c21889ed1fe51ca649a8bc2842750ec0c587e527ce0d5439482129233309c5888b3d12324f4a5c1c21f044e00a248cd46728da2462549ca93065e29ca0d3c7e5034e0c4259ec7c5167718bc5d34b1d866a2fea58dcbc506560cd463a4b11a942245a109c18b06aa084c01385491e52125c2c0853f287a469c2184b0798aa36141938cc2942b2ee46a3491b85e23e44a19891a929712647f0491b86e64ffc36681468f8b1f1448d894b142a30cc583832b1f6e329a584d34518652856a4e82f11ad23e4419c898c9297246c3e28b07129605d40c58b0928fa28547db8b06942b13f458d86c52856) (q (ReplayFast.packedGroup 6 0x42c4c088ad143d2ace123826c915b397c45685fb09ca1b7434686890d524e4c6d481e30c02182c2d48e671ce23a34124865f0be128762728a1d1566140427e85052a3e5464473551f943a1aac52a810b1361546607f951915512ace2728a1d0d56299c08589b9020e23dc07f8ab309f62b9ca8cc1e32a31547633f951b8cbe1cf2a8cc6dd037a47040b94e118cbe19fa706c6dd0d521aac4ab8db9250e078c2d44a1d8d522b14564860d1545286e3548ac093eb1aa43558a1d1842042c70849938d521aac50d8c1d021638324c1c6a90d5635245ea810b13e925e64bc898313252cbe3548b2eaa2f1aa4a0f90d5028d54561bb839caa272634317898e92730dec1ce46058c0a24e23ffc39705721ffaa72d4e5261146961bd9167073607a43304b8d8d521b5c8d2478f8d66156c8d143cd8d722e3437443a98a86153c0c840dd8752108c3c783cc807f00fc06e55119066152c288950f809e12ea8d7d19d091246baa86c5530981541e18c9506aa170214166873caa131b740db5507858608fa493c697124d5416101831f059e094a96dc45525b5540e334866d08d61bd2a80c2cd052953fe22d83faa9fb092c1334f71a8ce1bd278cc1490b220de48b34a25947e106c512419983323dc40cf8f18833306740cc8f1ca9f703948a58021019a53e61bc839aa9ef42fc85b90c108aa07f41d383ff100d53ce0ce94f2a9eb0ffc1d3820108aa201aa79c3ff09522802579cae929e1293e5778a670432293a574caf315da180c5744af38bfe182457954f195662bbc3058afaa9df1d0c3b243df80b20f7c3e454ed80420f5aa75c211051953a62ec8254a9cf498416e54e5a60a0b72a71c74303b9538631c8635169d509e22c9426a9bf0bb41a254dd863e0e6aa6dcf6322f53f4e0ff82991fa5536685d90b5083242e2a6bc027004a0c041d954d580fa0ad414c9214a9a70ad41724a0581ca01da501ca0f140a157c50154d18542005c94e54cf81ea051a8c9c0412325533623083b507f9532e177804d06211e162e4917b0ea61e1430854c99c3a0f9ca63c00b00221ff2a62c41d04c9530e2a185790a75318ea618c63066a2ec2a61c32f06562f42a60c127062952fe2ad8598a97b0cdc58154bb80a208c2a5cc65d0be152de8a2802902260c42a5ac5b307e217d29b7c48909d64dbc25654b3825a47521dec6a10a7614fc1de945ea06740cc37453818d564e02513ca270c5e28a2a58c1e9074552be8ba83a2904b1e7441254ad85a2099aa55d13304cd47be36b91eea9530c9c97952ab856e4aaa993d31d264d32e665c8d7b064e3122a53ccfd294b116c271534d80aa4d32a51c0e50171527e04282c90199527622683ab07c9526e07a924c821f00bc087549781ca167c669522f839648baa48c0d900c53bee2a98efa9d2717ec74986d2a913151c8c552e382f24b8a749c8150f7e3a4a8d9d1b306893b1e06b81d91d8e0182917c507245e4792a3ec10b096151ce2449037a06e1b4a9e4c0a505614f0e8ea822e86e307141b8534781424f22987c549268d48ce06a9232a54f15249534f7f8a8a3dfa8abc0ed22ad17862a585e0a007009c8014801856e2002942c319250946ee2e6901b24f608fa403c5cd100e45c2895c74f0e2a402602f800504792c8602191d093e3013c590459d8b3a322c23994088b3b21fc9e184790cc2167440b89f09267088c8ca46678d86199c37945a5891a05e4294459da8fa24cc65e930f0b3a2efc53c85a509ca167c28b85151926320464d86b3237651cc65d88130cb611cc3ca8cb71916181c1e1912a8b4b24cc65e85a5201241242a69481991651fe31d8caea013320464d84f5237632ec32d867d196e4024303947e8b3b167465d8817193624cc9878bbf14f232048ddc6b30c1e13d4369880d0f5a18e45918223062a03fc09391bb1925167640b8c9b126611cc6408c8b0b3a1bc48718697197a32dc27a930f0c0e47945df88130f2a44ac1e18c93024e3bfa2cec59d197a1b549878b39177d51f62d283a287ab013c1ea547b829651e617a8310a8eb01b406654738da647943078cb721ca32ea2d2c5a519791cf6073925a8b4b16942d086f50de20b4c39e887f28e624cc0f5925aa8e70ce4637473d8b4a168439e86f486a71bcc1668a3506a603ec0c8546f83de519a948cc6f067224ca77fc5172521169634485a5231519863308efea8db088c39053c38c6e32ea39ec1e713c207b449981ef039621fc1bb946718ba15fca3686970d121b1464d873d19791ed621485388e7b13e4a378c93020a1ce482b8ca10f6a150c29d873d278551be36a8f8ca8db21fc0f794670afe117c378473989160414256873923c551a61ce946786fa0332a2dc1d50b314e8679f857514b34e846cc85071c41207640e908291d723ac19b8a58a397157c8e541b58096013c0da54518102021c22450a58106021c29f4c7ba232429463d90aea82b09b4168867ea22704fc0144d5d8d96092ca0a40dd81ba029a634cd5d1aa125ee4bd9113073243ea62cc33524fd288e6348a22921b152462c4729921a1ca2a26cd330c9a34d2a0cc5050a02254a2f4c5e90d4d12be24584ae98b331640664c958d9617d263bcc77192939f60f283a283f3154c8d6812103f1392e0de81b901de3f9a6b2cd651c9639f2692cd251b094ef624c83be9cd31b34a374a9da51a) (ReplayFast.packedGroup 6 0x12a477c805110360f6477e85f9074a0ebc780844d07da1e6491188c92a163bb201dc6a90d5629040a088671c2d00d6354802f006a00ec77c8edb114311141e9478d81260192373d2390f1918ae2228d08833b1aac620810b1461066635593611881043e3558d0681d718d43e5403f833a3ea40ce8ba909ca1b7435486ab01d6066451d885508e20334087803f0b5211cc0b383d3282a19f452084a920ba4194810903d0dc60e4c4c2403f8332067401f80eb01fe043c45386e711421aac97e86a9021618aa453c57503c60654a8446e78d521aac45386e70d521aac280810b250e18bc5fa48a78d521aac4538501250e27563178a08914f1aa435586e6914328c43178a3e807f13940cc80eb033a2ea407f869122420d441a788a10af615d4066828708e616849a18ccd007e05ca450c6dd0d561a3c2d4813f03c6064404885388333067427286dd0d56066443388ab184a22840f18e8d0b51219e35486470d563e1c19a8501181d066607586a90d56043c0cc88670dce14047c348678c5e397a0ccc6a91e7e39b2087c6890d22487a075cba9033a27bc0a086ab01d60e141c0810f0af215fc0cc81e3130603344558835866a219a0ccc0ff0dba03340ca8081235a066441a410f89ca077c36e86a90b5211cc59583d30cfa418439e84a9114d03ae2728ba9033a27bc0a0814d0d522c741c58f1305660b3c169867f0c2a04f423994ff07a627540f185a102ce063c4fa8265269203ac08785cd1dd23fb47fe8fe51eee036492749d581fe1aac0b9806b24e20aaca198ccd1306063c0cc8a1f066a275258ec19d0d220dfc98549ef833a2ea435486ab1b22390437384a90a023e1c4f78b1d071a0b4c33f861508e60f4c8328c5928993e1e35486ab0c8e0cd45f54e418d22031c89083869b2306746a9c473264d341e4508c2493df198440b48a18d52385c0858a1e833b077c354939309ca1a243478e4103390efe2c38ae0833b21545d480cd13de1aa49c981410d5632ac36e88a10c2a06747bd915b0d524e4c34488b30de2262c3478539028231dc35592f3074607840b383bf14260cac3b9938494271aac35492f302164cf451347738d52341a1dfc6a920ba3c24254840d065636720cecba90d524e4c45088550282185407f8a13033a11f41df872d0ee527be354939302820b4c3b9c39d0d521aac65543bf804e1a3c35493930d1213942718855019a050409f868d0d5627bc1df867d0ee60b3ca92477388720acc33a86ab0ee611140b382ad297609924f7c0cd0dba1a2434883af0856163451a86610de61104167837d0f8227bc7d58fbd1f3a3e64a7a8fa6833b1aa49c984e5019a050463b813f0d564bcc0a686dd0d121a3c6c88d53074607841ce917506ea0b3c169837d031e42a481f847d088210f4075810f1f5e3fb47bb94f31e49043e3548f4720ca53cc7c940eb9dfa3e1c8288f3501a203ac0ce810e9f5f17341959519147136463549393028231dc35594a88ee73eac7de8f9d1f321dcc7d74a138d561aa49c9814103963642450c6a927262ea4272952907463ee46a988a12086284c0665043a06a19fc1cb9042aa532284a9381672829549e344868f294f529c066504385a6412a5d4c47929621aa435593792725289635586a925e62d5c10c8a1d9c5e4cd474f442f8a0210ba456cdb9266a365a0efca1d115a1b440ef4a138d121a3c72048a18dba1aa400a802101020304064904307b243bc23e442f8a0e387a0efc8a109ca17ec35488ab03be1014208840b1426389c23c847307a6414477c8071083a006c8a8951d1e6603fc666842e942713945098a2517515296022881a975322ac5d4816707465292a92c39d1955529635486ab26f305046554ead8d52206a6c8c3a319552ea677c8efd08b6457470880cc944b1aa40368ef908ee0f4a509c6a908e60f4c8288ef91752331c7998167085f11cc36e85a91f4e15d40cf842f1426289482a4ba98dba078c26e85a883bf22ac07f86a90d5636745fc8dc90952042c0838a0d12be077c5d484730c7636420efc6dd03be03840de4ba989ca1a243478ba91c831174a524ba98d522ea40668cd30cfe0b346eb90790c662d5a5d4c4e50d121a44354868f09c6050464280cd0cfe198432f82cd05a6262c8ae834f207a0d9467148a191422ea4706cdc91b7b18d46ed4ba9914236f4a9284e501fe1b7435584fb175231047608e9f021628c40f185a9199a15ec070847f088211149a38639172d2ea66de80ff0dba1aac3058c531d5a042c52181e30b5233342bd80e108fe110422293470c7a2ea26dec6a91c81228635488a12a4e18343078e2c914354940a684e501fe1aa435584a50a0213f44508db9250e371c70681e30af63334070847f088211149a394e0914317ec07f86dd0d1a1aac89886091ffe042c5058dbd1142078c82485a9199a54246ee85590af615d40708175019a36cc29482490f7a4de4413864124155496a9295290a0214144ae860912ad54a635495270a1a18344b855278d52365c3048d9aaa4b1aa4a9295271c8338bc720860b1b39549e0839522aa4b266c4d3860b12bd548e35589250a062fe2a90c15712ed20a607f86dd0d521aac8d68828aa3f07840b950678cc619fa455c0ff0dba1aa435591ad20ce22aaa8cc6a90d5638dc738c10b189122b650e86a90d561b446128e17020e))) (q (ReplayFast.packedGroup 6 0x2f465e8833918152d964828b058c7e25924ddc63d137527169a88c42937718ec5b248ff8c7623fa480d3751ae90d6e65a8d7706b6344a1afc35f18d60d94667435f86be0d7462d4259920209624b4cc5f1a492406335826e91f735444fe810b17c5235e46b88fb138a041c4dd48fb8206041458248d79202235c08588fa927b25a4489833512793bb600d83f69d1b15fc5704e41a7ca29826c8d09b20e617348004139808e04e2694c04b0d523dd2683c6a911413096027813897530b143a34b45954613f45544b378d5211c49c94b1d963a17242e59076963b40142e38ff08cab0b0432a4a5b9e8a19fa520c58d039a033207dc0fb031d28ee31e8b36943718ec5a24a13804e0f624f7c1d523c522462478e3a90c7218c19a8890911b04b42a991ac8837042c0d24275891213ac256408b84ea021c04080850106022c86c90cd083605e444649ab8a9e462a157c081010a0aba4c9c38f0739073636b80c9010e020c0e649858d321a8c2f74983849609b24bbc62f119d25c634c92b092c342d42df90be92bb163c2a1853e92b3021404183810691253617b9120927f092c2fa86a3064924be04280831eb50c060138025060122de125861504cd22ae111894c914f1b5436193f290a3009424e818f1a2920a6050818900524c3483c47e1885215dc29c47dd84460aaa3c9c58310a11dce77183991de11d5e97387dc8e2318d4629457b8c5e39b2254d1410b850a9e125861683bf1a2434792d083333b0c3178ed4821f17e430b403b97e217fc5f94035983e18345f54013802600d401d81df021e0a9c0a086a90d564bcc5098198854f1aac0f082a6821f077c01d803500261aac50d810f03c243dc27e8ad4821f004c50d81df132613f408744a5a60a0b920efc03b006a07b400986ab03be0a9e0a0939e83bf00ec01a81e303da004c355810f14b6260a0abc6ab273d00ee01a84e501fe05cc01a8157074600ea0cccc7706562b220abc013095247b47d384a901fe1b7435591c101a606f48f68fcf1e66067c15889aa81a71aac021822f040a08ac8e082ac806b055c0ce80130d521aac475850111ce004e009803501a6041c0ce850112ae00d400980d3020e067428081df283220a427286a912aa06644b041df854e00d40ef8013105212a425280d3020e067428084e50dba1aa42bd86350eae25544ae85a90c2a5472153c03503be004c0698107033a0a9c2808107094a12a4354871112ae18d43ab895512ba1854830847307a51d5e28089588e23255c2bdc6af0b5a0c2418387e0854f0a9c01a801301a6041c0ce850112c10a9e01a801301a6041c0ce94190afa513a0cec99b0c5e268a069d5230d5614042828910806b004c35486ab006a055c00980d30d5250fc4bb40d380261aa4069815712dd034e00986a9033a055c4b880d312ed067600986a92a42004c354892e83331b74086ca3b102e4124080c2d30e79034e41486a9066a24fc01f863512e900fe23883a3073a07bc45b403582ae2452009c013255e139407f86a92a3e05cc0f69393028231dc35486ab25e6284c19587731c79004e01f81df0d521aac01a806b0e220f4c75683d90872009c1d283af033215ec8399081293a1e4c009825d1fba0c249744013970e077c3559001033a059c01d83091f7204340808fdd01a6004c1188f43054e40622bdc03f006a01b403587111d5a1aa41ec8199074a185c93882610b8a06741848fc71f823f4415b83e90f32488c11f832b28a90676355875683331a343448035033a098403587111d5a00fc30b85f900da49c435483d900420f4c27286ab0d1e229c0b388ab0282138c65581990af60334166844505525282455c6a907a603fc9c9810f088a3332453c5010075067601a87110d520f4c01f844503be3d0c07f86dd02ce00ec7dc81bd0a02067c0ce88678c6a290a388c1df0e222c7483047118e2200d403686a90d5649c4453886706122f4c2808be2914f2c747e7486790ce0c244c248678d521aac0a0886709522902433d0210732059c7d34711806a01b40ef86ab0e2241849388fcf06121d5e4c28bf9179e050493f47118d521aac2548d9d17d20cd4694450f83fa0adc11e4035914e00fc0a681df09ca03fc0b98b1d00761c4401a85011156143c756805102e6116c073915d13de0332287d0610c2e177c22d80e70b8a3fb468392490e1e49b481040358e2203fc0ef814d007e00d44538b1d09ca00ec5d481730d521aac032870f0e2a49243ab850f10ce0504655885503d6116ca938c2520c2185c2ef85c51fda341ea8388c9207a1cb48064c259d5a457402889ef84920992388c1df029a00d44538b1d0d5227bc38787112472418483983d3080e527421e908093df1aa4032805f080e034482888a11e691c4601f86170b8a2c7407f84e502e6229c38792390e22414420383eb08a61c9482e47118e222e1c07f84e5007e00d4453803b02e61a24354868f07a610e44f78501080e11143928f3509c603440478197021d27be38a875700762ea40a684e50d121a3c28789ef10cd2ea635486ab0b264de47b34b2b8e1e017a58ec4a9007527d604c82b0914f229c77381df1e1a00fc27280ff02e60c244c2861713ea287e2ef826493eb1a2434789ef8e4a138a4c2c6ab10ce3092453c03f03be3c3430b85c509ca03fc34686890d52097c0b98ee90076) (q (ReplayFast.packedGroup 6 0x16c05d80bd0896050409e814d062e2c9c85e9017216605cc1ca859f0b1e1b841b787830e263d8c3f950179fc6039c7fe90c4a00b114c3fa4321863e42dc190831b028205340b4816b201e42cc84e90c7202e114c2279004a02f431c0e180d708be40fc18b8f171e2a0b642e29485202e430281fc2b72175405e22f82d3062e42ec15b82d90b8a172c864867d0cd9403e22f86ef201b167c2c74b278282112c226845308aa430c86390cb010e1bbc462858f0b3e40020aac1411e2e3c540b38155217a0c6c190900d2182115459382d321954036594914aa003039c8005005a1821c74861415582aa4006072817282ab05540b94ffd816202f42258407089a115486190cb010e033416690b9040208ec107c20f00cd05568598141027a053418b80bb089643141ca8c692182113422984552186431c8658087019a0b4416690b7217242ec100880102aa065c92690b098d353ec8a5927722d6191c6344fe382d24bc27d7c3b31fc53e7678b8f152612017c85a802b040600cc01483b3217d3e4e0df90b102d6134ca674f87863e42da7bbc2b3056a0adc15d90b9216e432c105826129d13dd61cc81dc964f114c59390c687cb13948be90bf008a47b413090c9080a52741f290c3074a45327b3cd2521960b442ec826104aa006494e4d258c823d6a3cccd250b9a1e64911917a9eb7432c7ad80e302ce49f485f8709229e42d403b801704c20a8485d90b71fd60c5c692927b22353d6e2628167028e005c8a74f45857242f2595c2d10199201e10193c285c30a64170475d8726534a171c629056a01f413f82990eba273c3c3876125de19541b082e28c23171c85f896108023f349ef86108feb1c74860443f887e1b7a29ac07d21550b1e0288f171e2a070c0e081bf218e42f4858845d0b3e134c04180f50b1e16247e286ed0a6a0c6c10382c68fd30564895874303b2065c16c8319217a1fa403e807b217242c407a900e8fd31f243fe870f000a49ca2b5c07d00fe42e486184590e590b6611f87fb24920004595428f80861c2407290c9051e10145d48070851f1c24864867b0086173422a828f01b642cc8b990c50da2184c3f4923924923d12147c709219219ec16284550b9a3d6c3fa86570ec60394a6482e506c242f42b5828f218e201c22e83ab0e5a0b648614f5b8b9a11549478f631e8b0f9c0089170975305ac86242d9a17642e415e82d9213a036496d8403217e2c8621e942685b3116485d90b9057a08042e6823d0ea6190411a808701ca010c38490c905b20b5406642d98f36173422a82d9218e1fdc8599173218a131c20283ea8fef036c0e18ba885b319ec22c82bd05b21fdc85981bf164242c429b84328fef1e1c3cd84550b4245cc3fb840521893cfe072885511892c9e22690c3010e528a16cc2b50402172c11e87530f0e1e6c03e867b08aa0b6459390c301b6117485985a10fee10044088e27887a42fa605cc0b217223243a987870ca618a48618537232d302e2338f171e2a0b2c396834d01c603f426e819517923f142978321181653aa2b5c2b70b920a3c11e87530f361d3c3ac867b0c8208d422b8ba90cae071c0e1856b216242cc1f581672182533c10d877a851f19ec2e48855056e07ec0048005040242e4165828f052a0a5c1a682e121621d8c3898063213a389c8638457038e2c9a713c2cb2945354619c8066975319ec2e48b2700fa01ec00490b9216221e41a682cb052e0a42593c2b700ae1ff44d281fb04020a5c9e290b888c317245938ba885830ed4230867b0b92190439690b911924924387888b087a42fc66a82c12139351e0e481c5218e14dc8584b27800200245934b21839606fc858926529351fde2e69017243a195a3e8c6e10b1d1e163cc87171f9a001c031456d85ca0e6485943df87be05240a284d3002e4314203914f21390f7e03d8175081642740b58167218a42cc1ff8405037e42fc86480e50e1247b422e872d216a098485d90b9053242dc15b80db246a23241ef875e8817016c2038403218a42fc0b484d308ba167c5c08589002e009407c83d7087a3452163c3b300510b0686580e52296116c8a884c509ba13542e290c7218a115c16090bd058e1b8c0e486570fee1d642b885930b2a11f4859921302ce2552160d0cb22961374863845709aa43148a885c509b2131422d80e51e2e3c5439690b90582351c291840b0bbe176c85b831b01ee080415090b3038616542b692310fa1102e86580e508b61cb485c82c122961374863845709aa43148a885c509b2461c78b8f152192215406682cf216e080411e87530f0e194c31490c3202a222c07a843d164242fc85a896108161e126a3d0cb01ca116c39690b90582452c26e90c708ae45442e28d472192215406682cf216e42ec1008d17047a430c3a986290f0e240a6a3d0cb01ca116c39690b90582452c26e90c708ae45442e285df0e1242dc85a9197218618a432994db0fe9205e33d90ba8ef7038c0b3929900ee01c400a801700360a8426a90c51e82137486384d9098a3c5c78a8f3708b603344aa8593102e1dec37190bd0636176c93c477b8ae21dec0e48379217934962e683a708aa0fb265ac4c509ba4b7c863848308ae1b8c0e49096981702540de496f819a117457049559c4e2554a27850d0a0e25ba5e8d19523aa0134099493d927a2f4419b83331a8d) (ReplayFast.packedGroup 6 0x92485c82a9216a0a645a84ca5a182432c85d90b7051e099a593d0bb0e1242d4072845d0636430405a90b301b63ddc59391ed04c242dc1cc8b2b21963cfc33e90bd09060704942859329c61d3a595c0b521660e640fe80db22e21d3c7b187430ec61b4417290b9150e1cb42c990bd03820772593c709216a039422e831b218202d485990bf07fe2c9c8618087019a0e6459590cb29ee0984167839b15192cae05a90b3073242d479f82cd073642e4154943a964f0c6c86090bf07fe3ddc05a90b301b61c2485a80e508ba2c9ca4f8261148a42e2593d0c1089a01fc02c80b5216642dca7b90cb1e7e42f40e0922125090c6e4f983b5076e0eb40128467016a42cc78b8f15164e431445984dd029631a47f08395063642f2593c46709a2167ca4b85890a8e11224f9c4671129240e15d90ba9097114c8608457089e432c86183b5151521161088294900f0a5468b833f13e51c0e06d80d9216602d484e46d1856a0a6491a42bd85760af2308d0bf22ba43021b3c0d907260ae4a728367052e0a6485c833f0e450b0e3ac87968583056485942bd8cf60b92150c855019a1cb415982cf217242dc85d8201109608f43a98787120618a416090c284fb11a41fe4255a1720ad485d40e3a17e0e9c30840b58542038c86080b521920b0c12a8855048e33f4863827d0e060af48628141080a1b442638da884fb0b0c12a824701c6430405a90c904ba42ec42a8f5b217d0956a6880b521924b6486286d123da09544b08aee84ab0b0c021880683ff49bc85a40e3a176038c05a90c910aa0b0c42290cb04aa42f433d845b16560e4c161825d216a095485e82b910aa038c066949f048e42e4652829903fe42c416f827d0fd9211616888448c4f34948a842c3965602d494d42bd808a189a05ac0b521820af416190bc816b038c59390b704c202d4692c01b00e52c9e0718b2721962a2c00d922c964f038c93890b516562c9c85e928508b61d3c3ac8167138201c400d8cb485873d9c16190b6857b34948658255216e117c15e425581c609540398255059e038c13090bb219221547c380cd2182117c42a90cb0b8e19ec67e917308b2431c86290c30da21014263949d27be184a12ac2cf002a010c02290bf04aa098485d90c91f0e43047adc3a70e7a432c33d861084ab006416782551fd643242ef85d91eb643027f5c045217e010c7c38961218210045554f8781c621541678ec788b60332593c45b057926f61fb83ad217d222e04292ca8587038c93890b5250a3d8c3b1874b139e42ec1c982c31a4a432c445950b2171222e0719271216a0a6413f862d05bd0af607182bd2182349486582d30ef7215406642bd81c61cb485c9271216a42ec15e81fd137a08ec3a589cf04fe1d3c3ac8b27219618a4861871d076a465c445877b0e0601147b783d88ef71c7486582350ef52cae071816700ed2c9e1698a8b08d20084066484b90aa172c2e490c11096432a4dec3170543038c15081671379262e03e8201231d222e865845508ae114486090c72186134486284d11116465c90985750b06262c32893a11bae3aa427d8e3c948b0aa414c8a44950f19d4241495d838223de18f90bc90630c7c0a580f7283d1fd602a87c9037e070485890bd063e3f123f9c2b50532539441892e0884313140a543eba27644cc86085c50bb20fac205c40921910dae862815f0da223da190c95d0b2102d62ef8fc907ed024e3708317067e0e0485e839506d50026203859f21890006863840b098e43140008403012642fc28b847507a50006863840b098e43140b490b30386492405e831700aa033c00090bd063e42dc81f87c9001208ea000c1c30f0202f409e8317029a01540678395000217ac85d400180f602d400090b106ce3b1c19f8197031d024e863840b098e43140b490b3249202f402a80cf080610241f090bf219242ec049839921860c8421e90bd073611ec2f5883f0c2a22e2205d0c7017a015406780e72166102c85d81c3218601fc80985eb056e3e1c85e440b818a102c20190bf075e10f4218440b828202f407390b3038605340678a87207e42ec85b839929ba34aa049c1cb00b605cc0a680cf018a3c5c78a90bb0126430426a94ff07ea00941db814b1fc2401418e82b7216d024e0e5805b21760e640b9805500fe0534067844d0756332c04990bf219214cc3878715247249243c5874307da0f9c26285eb217a0c847e290b1081606fc86381dd0ab6109c318842086430c5c18f8321216e3fac11f45eb83820ae43e44533a176072c02d8173029a033c0619273261200ac00290b5058e463c85b820304be4f0c129409388120f9c049806687f70e540e0807d057e15a48b492f5032e1d441b390b1067e063a107c2d10416521c8c190cf2a0102f60a683170896055484e80bd218a400410790c1089a11547fe90c3219642dc0438b2a841f050422583fb02aa02f40b990c5213a02c40a68317041e432c22884572186431c04387f519fa094485b420f8b8a542c2f585d7217242dc86482410822083a05ec155213a02c405e844b0282053478b8f15200a43045938453089a115486390c32196167c3f980870b1e162485b86c70a660c7416886a7019a43cc2f184772a05401618b8f171e2a241ca7f83f5217e17143658b2900660c7495190b682ab05ac0aa47f58282401486387f50fe7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42dc02b80f5216201ec12a80e907be43040e9814309ba0e3c863833f038e48dc8b241d387be43040c090cb08a2105c00e80d7019a033c05890bd029242dc07a90b101f20954074802507fa17140e98321218d0f7e0c090cb029242dc2e683de8303060400e80d7019a02c485e80f901ee009478b8f1527e219bc2e285e721820f7c861847708610f7e00e80d7019a033c05890bd029242dc07a90b104aa03a422681d3218e3cfc120c05700f61fec78d94c9062e488c1ef41d380ae01ec0e387fb0ad20c5c398838f067e45920c0c01d01ae033406780b1217a052485b805701ea42c403d80f904aa03a401280230dde431c0e385632186113c80985691e361d7c398922322ca0cfc14a90b90a6a1d342e283170cda0e1c33a839105ca42ea06bc0d7030242e422580c5016242f40a490b701ea42c412a801d08b602b422e90c12196431c2e681c70a69035e06b8f872139035e05a80d72165060607a90b11fd6116407a90b100f609542258149216e015c2b4873101d2008c8618295067e45947f0417f9ece4592058c0f5216203dc074802306b202c4120873102fe11ac232856f218d05fe12087310162074c07a90b106b2052485b80f901ee008c78b8f1502fe17142f390c103020dc60e2825501d200941a0853505f7061422685231a2e430a0bfc0250162074c07a90b100f609540e28149216e015c07b801d019a0bec78d875b06b2008c1b890b904021fb4319817e8adf430c8b283410301158e68b84310a8e14ea17dc2fb218e114c22790c1218609f692f827c85f70b0c86082fb089a430a17dc66d08ee517a161c4dd04f9090607b80b101ea42c40e2807b04aa052485b805703a615a400e844b019a1d943a783590046039c85990bb072e0b9433a866d0b8a23240c041d3803a033c92d40b181ea42c40e28359029242dc07b80e9003a008c8658241019e033422d845d08b2430486390c30dc6149416184c7218a02c43d287e703030dc485c40b188ba431c22c90c30a4a02c43988759030215bc0cb859303a64b7485942c3a0360b0c3824241a19603d485881c5029242dc02b807b04aa17943108f1b252a488c9478241098a0bec86085cd07da00442b142fb804a4542120c0f5216201ec12a81c5029242dc02b86211e36488c01282410b9a0fe4860424186b2052485b80f701ea008c1b890b904820c5c17d462188ae115422890c72182430c26e94cc85f703d48588359029242dc07b825500460dc485c831905f517962e290cb01ea42c40e28359029242dc07b825500460dc485c8535084f009422b8455218e0f8e4f990c086e30d4414a42fb838a0d6402b807b04e20d04120835718ba1d3c7b192f5252a19441b8414981ea42c403d80f901ee095478b8f1502920c5c18f90bd038a1794860805907c6092c2f490cb05f64c8c22a90b90682188478d8183084e1d42310d3232172007406780cd08b2430c3148a8887c717948608149063e42f40a1832301ea42c407c801d07c6033c066845908be117486185412196431c37c85250dc6491c7264427872642ea1f1c0f52162052418b831f217a17948608427219601640e2813d028601ec12a801d0e7a117c85980cd072a0394a6e909d02b225144a083e307c2483a213c059038a01ec12a801d0046115478d872b0306498405f8427019a039c85990bb246a0e5467d82970ea20cfc14690b8884f115422c845d2186431c1d585250c42109a2f2c14901ee03e478b8f1506461a9c0a180250bca116c1fe414981f203dc0118f171e2a096c0a490c10bdb17942f686a682933c5478b80f901ee008c12d85e904a603d485882551e8a3ddc84e8f8702923fae0e38fe188ba431a7c3c0d921753d9e19f829482933c5478b85e91eee4274865845500b2171403d81491ecd3dde865845500b201ec05a8261216642ec86481bf0732036c78d926105793d1600e80cd1e8a039484e4f45803a03340678f151e2e03e407b802304b617a4865845500b2094c2e280f5216201ec12a81491e8a3d9e3259243081200c47add0c904be42d27a2c01d019a3cfe0df82ff81ce42ca0a4cf151e2e17a486584550b8a01ec0a681490d921a9c2ea90c90812192c0e390c709a63cfa12ac2551206432a17dc2fb01ea0c7c1a8425588be0acc01182ff052a095217fc01d05663d6c012801700463c5c78a82ff01f217a412d867307023d1485d45e98bc617a27add03f216d3cfe0af90c497530be49d393fc858b42dc0fe90c122e21d4c7b1879b058a329486384c7175132960a68b26858b115416285cd029a015c1f6800b194a349659390c6994b02d485981c3252a035e06d90ba80c3035c0ad806080cb1d4c924879b0e1e0f9c0038064965705a45984b278636430405a90b308ba039459390c51f26167c2418ca5016a42cc85d80db0cfa432c15d84550e1242d433a80e500b22cac85b949f217201f414c89a4965742ec33e90cb05761c2485a80e516553296652845d01ca2c9c862859f0cfe120a652c45d01ca215459390c50b3e120c33084d30b1d2c9e072845d0636430405a90b3164e432442a8405019a42ec06d8ca51e7e0b4416690bd216e42e40e083970b9623243a78f630e861d8c0ee94d30b262a1a652d0bb2192039486090cb0cf632948f6926f01c5329686490c12196171c85d80e510aa0334652949f04ba) (ReplayFast.packedGroup 6 0x31a41cc90ba8587070c85942bf839223da0ecc27103b10a7619f8cfa83b342e40e590bb063e42f41cb82fb058642ec18f90bd072e05644ae81cb062e1c0c02a807b07360a741fd824b048e02f449b8945068242c40c7819703b21d043a2877124c20afc19e42fba17a42e404190b106920d041cd88848587056418b870300f60cfc17b8cfb0f061c4c1918f9c857f17141cc870329a61b4430190b505434074864429da1760e640e583170e06015403d835907f60e6c05e88e484ff07ec3f990b884fb42ec13e87150eaa17ec02d80c302be096418b8805072623da13ec0cf02be019a058c2b70e0601ec3898f6300ce159c058427b880e10343084257a2ba42fa12ac0310e06018c3878f23057609fc96d90b9293e42da120c5d70c2d07c6073867d08be07c2049d0bb219219f422f82410182030c07380e52166427412a90b704ae09f485c827b0126070c0e090c7217a134c8074093856e0e643818093217e00cc93988090e2d024e15b81590e060c5c56d90b5040a01541cc807b00a229a401490c3075a01fc860844d05b2485478d85c5052e060c3388093051909ee85d90b3213a42dc15b805507321c0c03d827a84fb42ec864824101ce42cc072909d08be19f412a90b7056e01541cc870300f609f418b827b9702431c42581c304f61fa213ed0bb056e0e64381874d1ec61d8c14e82dc84af090407380e502e6431422f867d213a095485b90bb216605641cc86170b8a175c8608407255624ec425839b1fb6431a12ac0c304a9090685d867d08be090486282a1019a021485c8257216e176430b4257a18a1c0c33e82bf249209f43878399216602d412b42bf84f6232213ec2b70e0609f2150c70305660b4c16682d1217a42e485b831907261d3413ecf6324921d8c38782dd053242d43848257a13a057c033840d080e42fc86083ad1515090633e845f090642ec2cf85a7218e42cc42581c304ae42dc120827b8b8a185a12bc2d104ab176433642418e06262c44590b8838f0154899866b217242d403e82bf0062490a0e2c1c7038a42e20e3c451038e074e18f9132838f48e478b8f150b8a177c2ea85dd21820eac1f684c5106107167918629217609fc85a825f2a09061638690b082ff0eac228923907ce173485b949d098a016403f90bb0e061f243fa817f216506062048fcc82ff039c3c5923900f607248638fe308ba4314a4f8407217252743f384c504f505f6a4f90b90e2e4984387879f00aa215406682d1059e42ec86590bd0e0619ec2288d67057a0d8432a413f88c614dc68b40f98b8a4832074c5cd01af3874a6383ec81635244002823a815f17b41fb407b84aa03a401280f5216201ec05880af01ae432c16982cd05a242ec85e90b9216e1c0c1a0805701f204fc86082c3218e09f48619165089e48da09fc0b101ae432c16890b705a642f416690b913ee02c406b90cb05a242dc02b80f521620b4c85e82cd21720d0485d8703015e032c03d825501d200943a58f63248a0bec94a40f98162035c86582d1216e0b3485c820121761c0c16990bd019603d485880f901ee095478b8f150b8a179c860837102fa08f206bd0bb0162032c07c80f7004a008c78b8f1501ae42dc09f90c102fe17b41fe814304ad05fe09f90c101ae42dc05880cb004a09241fb413f81ae42dc09f909d00aa03d485880b1059e42f416490b906821c0c057807b04aa115478d926102fe0e4c3818fd3057a3d6a0bfc0e901ea42c405880d7216e0b3c85e82c921720d04057870300f6095409f909d00aa11542b48731030a148c97a80f706ae0e4c1b68a810dc21b8c1cd9155218d04fe07a90b10162035c85b82cf217a0b2485c834101ee0d5c85e80b521660e5c3818fd3216a09741cd8a8081af1c0c05780b1019603d4858807b04aa009406b90c708ae04fc84e817f21822794381853521720b2c93a90bc82ff1c0c2e69253051e42d209fc0af00ae03d4858807b04aa4a549478f1b244604fc86085cd22e21fec0088005062e0fb48ff9242827f02bc07a90b100f6095405880cb01f203dc0128f171e2a04fc0a485db1382432426a8411218905263a3934d0b8a00cc4de413f804a04fc1fa40d7804a035c22a83e281af015c38180af016203d4858807b01f203dc12a80251e36488c06b90bd015e03d4858807b0162032c01288952182173493a40d78196030c16590b9040245c406b90c0815f02c406580c301ea42c407c80f704aa009400e80af0176071c0df81c5218e42cc85e88c5016a0b3c865909d216e035c86092db080e100c00490c5217e334c2698169165610f468a8f1881af3c5c78a82a109ba43242e983fc8163007406b80cd05fe0604865842701ea42c40df80b102fe430c00e80d7019a033c0a490b700ae01ec12a80e9004a008c2b487310a6a201c85c40b18162430406b802513c902c60bf90c30302432c00e80d7019a033c05890bd029242dc07a90b101f2095401285cd08aa039c85981bf0482158a0bfc1812196007406b80cd019e02c485e8149216e015c07a90b100f60954074802308a2074c86085cd01ce42cc0df8569048214d439890c702fe42e20e9c0d7004a0fd40e986e10302432c228801d01ae03340678149216e015c07a90b100f6095426284dd218e071c29285690eb215ca0e9c1812196114400e80d7019a033c05890bd0292)) (q (ReplayFast.packedGroup 6 0x335438b92610eb905f610190bb00ae427405f82c921720b4486582b30196031c03d90c30c5205f466a90bf00a200a41d690c10812171c55782491b99038e05f82c921720b3c85e82d1219642ec78b8f1501c643042ef873322a23dec1dc90c30c5205fc12f92c3063a39a20bfd0b90e0642d41c9841881c705fc071815d9642430a071c0bf059e42f416490b905a2432c85d87030c52038c12f839329b1038e05f82c921720b44865862902fe057422a82cf217a032c85d870300ae427402a8181216a53641718255072e19d407190b28303080c02893c3258505fe05f82d121960b3c85e82c921720acc85d870300ae427485f80330806060c0c090c302fe1c3c03141838e06015c84e825f00c642d438b83930532539a0c0c057213a42fc201815d017e0b2485c90bb03024b0c52290b48303015c84e90bf080600cc05f82d12196115416490b900fa0b3c85e82b321760764859870300ae42749a682bf0726351c8638a8d258a45520aec0bf05a2432c22a82c9059e42f415980c721761c0c02b909d0b8a17741248251049a05748618b21217e00cc1d384031a0505768658455217201f402b909d0c5229e45578403217e057485a82a9053229320aec70300ae427402a807b1e2e3c540288faf045e08b4178829715120e4c1b19214817f499c861815d017e43020aec45b0ef502fe05f90c708ba1dea05fd0bb00ae427403d815d0812101c8648093218a432c05f82bf038642cc0b48144817f0aec1d5844d00fe1c0c02b909d00aa01ec94a8f1b251e060c05f83ed08420c7c18b90bd07264bda05fc2bb0e0601fc02b909d00aa1cac05f8d670ebe1c3c2e2901d216a4c240a682c10576169c598839105ca19d4321847b0872108a0aec44d00fe42ec3818057213a0574864809321960aec0c0864b269a1714018901d2169060602b909d00f60afc0e490bd038a0514387814d00cd05761d590bb0e06015c84e8855019a117c86585c70cf61e140c092610ece1e6c15e86130e3235420aac2b505c1038e02b909d080e120c2d390c480ef1024383405780ae4304071815500ee432205ac8312179015e0728057219642ec23480e310aa02d485980cd05660b4416682d3216e42e485e820102ba171411e8f630ec60a4c0ff415d81c6057202bc0e502aa432407180570b8a171c86085c9216e01cc7e48eec82bb0394313405782aa432402b90c101c601de8f690bf0802038c8f680e502aa432493789611555015e22d90bb00ae42dc0ae90c701c60394652807682bb0554864867b10aa240c05a90b302ba42f416780e50199057622b86e30fd6195c3cf875e80af05548648903016a42cc0ae90c7038606fc85e90bb0e0619ec02b87ea837f115c0aa90c9016a42cc3fb90ba82bb05548648903016a42cc0ae80bb038206fc85e90b1102e302a0aec1552192240c85d87030cf6057402bc05710aa01ec3b1875f1ec6359c11e917b218607ec85a83b5008600a2071d0bb02aa432442a80b521661c0c07280e308b6033415981db2196077412e90b700ae17241cc82fb06360af4863876324c2115c7b18e011e3507760aa90c903b6432c33d885501ca038c22d80cd05661c0c05a90b3216a077485b949f059e09241cd90b905520e6417d807d05320b6c42789a50c9e2cfa0eec155219219ec1598703016a42cc2e481fd047a21e47b182990ec642e43f582cb2179076e0aa885501ca038c22d80cd05a2099c05a90b310aa0394071845b019a0b4c85e81c1072e0b4485b82cd21720804159807b2532053418c828104762004858874f032e4bd414e818e81c703943818855016a42cc03d90c1058a077407190cb08be033416882cd05a642dc85c90bd00fa080446483970382463c3a7844d08a61d0c86190c703b6065c92682812161038e0ee90c102aa432405a90b30cf60aec14780e30436053459390c703860574a778320851f097414790b683bb4304162870302aa432405a90b30b2607740a681d7043642fc20083a70682432c15e87911f990d0605a90b303ae164c16280e50e06215422f80cd05660b4416690b7217223247b18763150e0b92162c0e502aa432442a85cb0b8e42dc86582d124b5077686080e502aa215416281dd00fa01fc45c90b921861164066949f059a17ca162c4531a49077605a90b303ba42f41cb82b900b203943818155219217ac3af815d057a19d4a0d90ca83bb0164072870302aa432442a80b5216615ac05690cb0b8e19ec15d845502ba1d843af8b9f0f3e1f2432b81c3037e1b8486390b122a611744d685230e5a430c3f390b882bb1c0c05a856c82ab17ec0aa84c50e12024c85a90cb02ba43140b584d5140a086c8608261217e1e6485b415d8bf6024c865815501ca0774863845705f61c2485a84c5016a42cc0ae8595058a116c85d83210e8a1cfc93087cd0da215c485c86e30e5a42f2162c0b5216605540ee90c70b2a05742fd80932196115c17d84c521820b1402290bf22fa1e5c3a190bb06431c0c7ba42c58bf6024c8658709216a0394038807304c20b120eec0b521662c9c26981dc85f702d485981c3218e3e4c59381dd82ba43120aac07b028e0bec860807b029605540b590c5029a17ec05a90b30e12024c85a90cb164e431c0e18595098e42ec381839903ba0b143a0928f07c90bee03d814b02d6431405a90b308b6) (q (ReplayFast.packedGroup 6 0x135486290bb00ee42dc15b8057213a001c067807b01ce019c859827b0e86056c2e2912a80f7015c84e90bb00ee42dc058874100cf000400590c109ba431c26a90c52176015c84e800701ce42cc0ad81c30b2a0c82005d0bb00ee42dc15b8001098a019c38792392492002c074823d00220fa2005c0670e1e42ec03b90b7056e00042628057213a101c86280e909a6002c863406780ae427485d8077216e00042628007019e01ec86384d3218a101c0be806680f70adc003845300f6070c17f407b800e033c06b40778002001c06780c100ae427403d8077028a1b3418e80af0e1e3e740ac82fe815f02bc8608057213a42ec03d8077028a0c7c85e82b90002131400380cf00aa48e405990c9081202d413e90c525e2431c22982bf256502d603d81450002131402b909d0b8a092c005836b25e2431a059c07b028a0c7c85e82b9063a000436684c51e2e3c5405985c50baa002c35384d7218d02ce3c08057213a01ec0a2831f217a0e4c15c831d00021b3418b8007019e030c02a8f171e2a407485a80b3218a4bc48638453057e5354809836f2172430c371820f219502ce02b909d062e001c0af836712ba0bfa057c07b00ee051418e80010d9a001c0628f171e2a136459480ae80ef0004003805700ee430426a809280ef00040a0814d000e033c0618057213a01dc3879309216a080c129825f0816019a03bd239000205040a690bb098a015c84e8077218e114c05982bb056a432c1f590b88167015c84e90bb1e46001c06780c3016642f400585c504b24074899825b04fe42d2005c4532472001c0678057213a01541f6800b01ce0b0c3e440b388a648e400380cf0186015c84e805503921f2407c81c680ef001c02b807b01ce2e02000c007019e030c0608057213a01ec78b8f150296051c18b814d017a02d486090bb00ee42dc18f8323063a42f415c83931f3a1c3c38a87170f0200043aa9261067a0b7417280b3216a080c7d790bf1996171430182a081670a5c1c982b9029a0c5c00380c50186015c84e829906ce42e44ae820b051a42cc19f81eb0fa20da203bc0b5218203a485d82b700ae427405a90c100f6052c0a380bd029a0c5c00380cf199608fc16c8077217e492405990c901ce1c3c29990b2816b01ec0a3814d0296001c06780c500ae427478b8f15200a42ec8a594ff207e0ae42d986cb016a42da049c0e702e5002627884fd1a91001e0048007218242ec05f90b7056e015c84e870300aa116c05d809310aa033416690b900fa052494a85350e26171466a8256829302ec00390c108b6215406682d302fd02ee00390c108b6015c84e90bb017e42dc38180bb02fe1cb485c81490b8a457485f803302aa1e8c3898f6300be05743a64155800e430422d81490b8a0fdc1d294ff02aa430c86580bb02fe1cb485c862900123c5c78a84230872222426e90c70386458c859414982aa430c86580072182116c05d817f0e5a42e431480bf216e080400490bb056e01ec464874b0ea6273c5cf87870506194c19f867508fe10e4212852302f6061205dc155218601fc0c090bb017e42dc15b870302aa430c03f8057213a002400390c108b605242e294ff04f602ea0c0c009217602fc85b82b700ae4274381805500f61ff43fd8005062e4cdc921417fa17a116c0e481c1218e42cc45984dd0e4a1684397858e82ab001c8608f7b0b8a02fc00390c124ce42ec865815505aa42f41da808708b6002485b82b700ae4274381807b1e2e3c5438e918709b2135426e8211218a431c37c8029039200ac0bf90c9082211820bfc155217a001c860871d001242ec38180bf216e0adc26e90c70dc6072426a90c5076a116c02b909d00aa05f4921912b10921d6465a417d80ae057c84e4155800e43041da845b00ae427485d80bf216e1cb485c914b1ef6171459088c9217e4924019870f2922103405dc4d52189002600390c100ae427485d80bf216e01ec78b8f15001205140a3831709b2135426e90c5218e115c22790cb2186024c42a83b524ce104416690b90e9a4924387949119aa00ac85f8b8f10ea4572004c0072182015c84e90bb017e42dc381807b029a02f40a584d509ba43148638457089e432c861809310aa499c2088067015a0b3438790bd149642e2003c07b000e02ec00484c5028e02f40a54007817e42dc07490bb056e015c84e870300f61c1c20390c502aa001c18b814b028a134c0b482c3218d057618b807b266d001e02b909d21761c0c05f90b7056e03a403b809321961c1c20190bf000e05f48dd815c82fb053403d84c5028d001e05f90b701d2015c84e90bb056e08fc924870f0ea61e6c0aa87030e0e100c85f8407218a01ec56d805f216a001c16383ed216613140b4814682ab02fc85b80e921760adc02b909d0e0601ec00484c50296051c18b814d05b103a62e68154801303a422684532186002486340e9a17602fc85b82b70e06035e06b80e902ab172c04990ca8013117402b909d24ce055420180091c4e11f20aad0bb017e42dc15b8057213a1c0c96d90cb01260b342e590b911921d4c924879b0e1e0fa4003949081c714bc0c840bf817e0b2485c82d1219642ec3818057213a038c864867b02fa42d416d81550c521d8c86187131642335485f417da17602fc16890cb01c6432433d82cf217a0b2485c817d00ae42743818b21217e) (ReplayFast.packedGroup 6 0x2b21dac0e10c550eae010900286a70e0c1a943a98d5621ca1d2c49d275d069e17881a686e3005c420436f8dae42621b6c6af15390b0616084ec86d7238c9f7436785f24ff21b1c60d247d0d5e6d08db70ac236b21a1c0df1a110d063e3852a8353037c0d4433f809a474218ec131026a013c7bf41ad80960ebc22183d681c703bc0d680e283af0c740e881d713f50c7646d89468473049c059407d989e234411c831d186a313c03e8c2309e21acc18cc6d3102a1efc2cd407d80fa2f7c627832f177e0ce49d6423997ea0c7461a8319182a30f411c807d17be07544ec8c4f276a227c1e3860d03963ed405080ff267e0ac43d887a9042e1e2440a86810b850c6603e8bdf063a30d40ea89d9041e0c7461a807d17be075c49081d513b2470c6118bf5063a30d46288561187a08e403e8bdf189e18341ca881c847301f45ef831d186a07544ec81d71242313c27884fd13da308a11bc67525d1083e36a8b2e80fb4ba403e8c3c82a705e4822407d867e0c7461a8c4f00fa308c0a98c510ac20d5a0a9cc4f00fa308c3598153210e43945df8c450b5a4ccc4068341053254545e64153a3b21564438831d186a313c03e8c230d6616643ed81530da605de2fd836080fb4fb48ec8c4f041e0d8c5df86b50d8a0c7461a829700fa19fc37885fb0ab2121203ecc4f041e0d8c5df86b50d8a0c7461a831913b221b443886410cb6198462280cf0b5a17fc999880d102620543bb879d0f7e17442e78599047208dc229855928561bd45e6835929be0bb40bb807d06850d8e18e8c35189e421c96285590cb6166462287db02a64cca107c31d186a313c18c8c51041e18ec60383570abe30b424b85470a7614e40488bc886c30b1433f434189120d8a18cc31d186a0d042ac836118460c642b0855b18a230b48729087188a2efc61e85ad0d7e15245c6886f189e30545e6848905da489499943618682156418e8c3510e20cfc1b08c510abe30b424b932d0a9214ec7948c3d27662c3c5c68c150c76301c0509079085620a41588019009a01445fa9501052a3ed41e382cb03c2148488b43618682156443886c5077e39f47b8434186820cfe19f8bf4868321c41a08c2306ce313c1abcc51063a30d4357835706c20d64749436998ce1b4a1b3c6c5077e0e741d181e528cd0d0618c839d06b2313c359835706f62efc198834086af0c7461a8c51103a17ec1ab4363982a12345c68c2c86930814a8043458b0a2b821a0d45912410cfe18e8c350a0e313a107c55918a21abc18e8c3506820d2419f8bdf1eb20c7461a833f17be0d0462884c506ce1ba441187bb104e1efc1b1945b13b20da418e833f17be0d04262858b18a20d9c37488270f7e083c5e688230f7620843bb8175068a1a142654369863a162c2a4943886c7121c265420f863a30d4a2d89d90a9221c417b83631e5a084c0c581cb093a127c10792ff06a90d9e5ef8c5106b20e541ae88bd179a0d8c3ed8153189e0b846fc8c4523ca2fd21b1c31d0b3230d219fc31d068230d419f834989de2fd21a0c31d186a313ca018c230692248419f8bdf065e05045df433f86820cfc18e8c3506ae31421b0c67f0c8250921a4c341067e0d24628831d186a313c2858357a3b216643eb913714b50d265ef8339189d0d066278bf50bf60c7461a8c510a0e149a19fcc3d0c6a313219ec5171df50c8e2a6918a86434d0ca09431da5d211cc45443198632313a18dc5ad0c02173a18cc4f517e90c4e36b8491050a220a17fc2a122660d3a17dc051142608c2171c10b03410b8673f931114c50b6e5e082db18e20cd466042db864e0cac6c142d985b23b343268ed285b319143248ec885a32c6c58342cd9da23b643218ed680f301e402a80d124210b1ea5b812323a90b1622f839d0746039c41e42c3859a19c2160c2c109ea25b2160c2c109f214146c942c192a213ac4a942bf8aa212ea12bc4b904ad01f603e9228857b0bac18542b584ca0a86167825a853f18bc5a9429d82f2537a14dc55f23cd0a661768802851f0d745ce428d8c1618246ef42839b1e366c1e28de2850304ac25c942c84ff1b0c2bf827d8cca1bc213dd1e104b320843bb87c3167a0d1212bc04f136a0f6212acb2907e9093600c8023026508f61678386847704a408b891a8437036493983990949082e201820a841f06e402381b684173404a4e420180aa0adc92141ff818207da079c0f31e1507ee27a83e127b647920f5c2ef27022eda0eec63b0c623afa0edc047263507660778190838f037c0e2c047014906fe59483f8833f288c57e418598be330a0c1c55f203e14a20becd651d61015e02b8dd302fa18343038eb482fb374c0be8ec0830334e4642832717f105fe34486930dbd05f66e991b082f7008c00b822c80eb010c03a415f8752462a0aece8713663a0207cc12901f1056e11282b082ab123c2498d5c82930f449314107a9962a12082c2ef02460c4a07cc2291e9503a6012801b0261035e06b8105020e276a06bca190206305a03bc07721be435c14c90da817f290c0818c52817b156c73940bb9cf6392474a40b59d1a3a2a059c5131e7502c60149135079e5432051c0e1014502be3518695064901ee0cf87fe80ef01dc885829f220d01de151829b2209019e2208f7900364b5a02bc7a71ffe17f46ed400b86562fc2003c2031f5d0006000800b2182)))) (q (q (ReplayFast.packedGroup 6 0x18f458b400b9012205c3f6800b0c422104402852d09fe113a420c8cb08e64e4c4aa8831877e52c43bd44ff906228340bc84ff17f2042c8df87ab0eea0e7441ec35924a913fe36a86ab105244f44af84ff1b7d20c6418883d13aa20a431785c709fe36ea41ec6d50a9a2ce449c8fa9107a0cdc195892a907b2f145d74831940e11cc6dc84ff12ae20a6465839d074607a423794668c43188440bc8171b2d18863108809853e1e123f9d3351b7118862e9852d0fda18843f98608900b1b548a386890f3e41e410287fb852a540416586f28fe7188414b862f1bae34d41978805190118866d78dc91a6236e43e984fd0daa486c503817909fe18844ab855b1b4a0cbc3e6c14118f90a7e31e829e8ba71fb42a686d51672174c304c62f0f99174e3f6854d0daa2ce4295455d8fa634c2296ccdd0c5e337a06ec0dd0c6a18f45aa40dda9c2371a005c8090ff61fb406e8e0d0eaa17ec296800b0c1236cc3f9855d0ba51fce245893919060e741ac87fd141605e4a6f87790fe616bc6ea47fd8daa486a005cdc700161f9ca70452d99ba182467040dd81ba36f43f687fb01ba14b431a8bf70abb0cac49c8c828a5b1ff435586351b6624e464183230d6a122c9ce86d3101a1eb4084c2990b76497206ec7fb0fda36bc66e8dc91b8e18b406e800b801624e463e40dd891610e436a86ab1272486c1918c7d140e36e435a817909fa40dc3698109101a1eb43e1925d283a14b42ae80dc901320246cd48178c5e3662404c6351b2d201e31a8800900b2abc7878b529003371c3168dc48fff0cd45f647fb8ff618d469b86351bb60cbc64186350c7a2d5419a8bf71e1e2ac23fec63519c11fee69891b718fa371c6e494e1066a2fc47878aaa8fdb1fb46c587f78c5e36323fac62f1bad1fce17686b50f9d1fb631d87e98c6237123f3c223062a09bc8c283a28fc31b5459c47d3866a2fc23e8c33500f90ef62a283bc8f9b34d403e83351bad1cae2bc882f0e561e9a3e4c5131edd1a060898e7885b30b64340415fa8561a243e9818d02bd127e24f818e857f0f3c15f412982524e923e3c7bd12be0cb464247bd865e0ce449547b395de0cdc53046058b6218123d7c33700f91e9e2bc86f08797152c59c43a7874e0f2a3d2c54d16711e8e2a28f568f3f0284158479b825a50f4a864797809e51823c0cb950c7e37ea07bc12723aa3e3c3c0851301ed083635186990d3e1a942fa820d13091e4630e85f48f03215409383151f1e1a9425f8051285e12f42a882f51dfe1a648ea87808f172dcc27a8b4c8f0f097c08747859b8a18cc5a74783859613623c0c3a303d2052c66984e28efb154c261477b8cc2519c5c5476f804a475442e8a848ecf4c8c155475d8eba174c30686090656320a3aec75d09ad1d961958c3e8ebb183c5f8875b865631f23acc08301991b4660d86d118511d56a7891a11fee2bb23a9ce850abe3a7a3a8d1f300190976378838e80eb155c36f407384ba010c101807300ea058c9e1474f81061d0c0ec474d9d3a508472e4747925e0e2a260d13509811d163168ebc8e871b5c3538741893e1274014473f94ee2bbc1978a9687770eec9c0473d89d613f456747398b660b1a398c0ed028d12d625a91788e571bd408085a88a6b14d44a4833717c114d619a85348e4744cc13247199d3a39742b08ec28e2b0cdc61f470f84460c52383c72304660c92382c4eb269d1c0e04292ce8df3036402a82bb08aa490a371c39d074607a441e46d19872159460e4695a6ee3a82349c09107c9094e28084fd169901ce03980c304a51a1606b88dd0216248a16cc4c5161a36fc279895e859b0b641664681961a26046d485091ca919be34c86a30be119b630a867e8caf1b1c2bc86f48cab0e14333465384aa17e2328c4ef091a156c3d9464f8c821092325c6b70abe1ba2322c5ad078e417a321c76f237d13fe0e884ff0e710b8e3bc877d0f5e1cec3de91bf05c61654a0e462ba46649ac956462989fa46fa313c615185d1886a0e937b28b509ee1ae827a8c270054a764611a63e28f22fec55f04f517b681788388bcf2a5c3068a8c8bcb34b43068d608bbf05e424592b529bd09ee0bc827a8bbb0874112802881a3034482745db891e3e2a05fc0bf134d174e8988bc281f703ec8d5818e8b9f18d460445cb957218d455e45c99a8230122e3c9570c5e256a2bfca8f066a295a2b9c3351a8914a631a862d0a5115c65e48f888adf32c43178cba8adb35cc3178d7c8ad315a44cc862f134115ae19c8d6e8ad318d431689968acf4c8c154456392ca18d44b341d798c628520e7c1d71ad628a40e7898e8a9312c43b782bc8a6b0ce449145339ae64d4c61f433386660d7e7ae898886b70d7c1ad452b9a622fc419a8dc88a5335c45ec807c89db30fc70c8ec0866735d44cd83331881136634c86910d3e1a9442244d79c3230fa07bc0f70295132e35186990d3e1a9410893232a0217c225cc18f0a7d12961b28b9c88c733d474841a383463aa2230c69f1669113e6d8862f1b5d11066b28e96886b04540928028884f13a49e644258d724f72211c6a911211086215885083f322340fc43a58d420e9220cc44d2411105e2a6817e881715445d043fda48210d21fdc5430fc10fb60b1919287d71b24a5a43e988ca4c021f2c545118d071e0d781c6877f1b141df43e3891e54421efc0e710aa) (q (ReplayFast.packedGroup 6 0x30fc9fa8d0f05d624e4761824b0d9617ec0f081411b8e39742128e2d0aa604840aa81b7037a12f4a86804b035a065442a85fb03120f9448d8887192910962448427104e1a1c21285ab101d0a369af823b8846215414686ab05de47744638ae911e2142c46e8a971272475457894b301fe08ec56288e315a20dbc56c855f239218a2471c5612392415a46ed1dd067223c2463c423051a4774301885523aa1dbc7878a8510ba231c2fd824b11b70fac0a3428d851a183c3cb485792fa0cdc60f428d8c1e050414686771b490a1635486d7050a215a2aec60f0ab923469ac8c1e91934e6c4eb48c78c722e421b8c721044e3c3c35582f70db221542fd86cb04960dc473c891b117b2ca464a48b99a3e310a211c423100f183c4034891a3aa03b4448442390aa17ec3aa80570d96092c2118d73066a0ce461f89990d560bbc0828141064a04f43a6c91b258232545948d5c88471d5402b824b0d9621542fd898312721d344cc8337187e0bbc542810723aa0c9494c80ed250247ec48d8423028d1d363aa805710aa01ac0a0874d027a246a3a6cec30eaa015c12586cb0bf617c4320874c91530cd461f456b8ad6265244fc5611f3519de33b9420820b089c08248959b72183c74e489197062a123f8c2ef23aa1fc48ca488d9ade0cd461d488b951a0cbc53648019e920bc48ca821f044e51b435586d901e61fd45dc823b0236044c3bd47f581e638ea227c32b18ed037622780dc8fd312645dc47c783de0e8a3bdc2f1232a089c3f28f4901de04ca2e3d135057d113e165844f19060cac5fb946d1561113e31a844e89ff1fa463f444f98fa0b2c1958bf115560bc449980dc84b30d948e5855f02f20962165c09505331fd46e440959002002c227809510aa1dec195888d05962fec5e38bf117de274c1b285fd17da2e34979863b17ce0d842a385fb05310b2e446877b06561ad404a844f1002002c445889109fe171c3e38b45073a0e3c16587dd0c7a2d1a3e3c89506ca1f1c55485fd154e18ec8f78aa08f8f0e741c782d305961f7433f85fb2106202c89b863d0f8e2d348e58b4a912b2ad41ce838f05961f7431e8b588b8f1ad450785c7144e26c41b2839d0746072c7cd838f14060b2c44a44ff99ca2a0c27f8cdb073a0e8c1ac81cb1f360e3c2af82cb19b222563ee87c6912302540058aab073a0e3c16587dd0f09223604a877b00160cc4446832b066222447d4891091230e744488fa910a12246355838f05964ae43ee913d108922367d489569117002c07b886d873a0e8c90181f2812b21b404a832f0ae1025604a886c910b1b5c2a18b388f8f18f442291ef16011ef628885da8213122c08445c7a79e2802227c44f28b21dec19885c68ef732043178c7c889f21b43e38181089e0cbc54688ab1475113e3e3818114da22ac227435786ae157c2b28da28b5f531415844878ef602843de429986ca1abc841881d101a15643bb92b702ea14ec24382990b5e1fde195807c851b002c6e5828d1bb91fa61958bf285ab091c16a400b80161b5459a87f700161b5459a87e88fa318bc3e848798a3e3dba43ac66322cd21be1bd839a85533464154485194da0cc4473484faa061bca414d4b128d11ffe3ff8db4902f123c5dc47f39b923aac6dc47db824e47523e3c7c7244e34e23e9c1490051194ea60831104520884352840b296d060632981808f83161c06647bd8aa63dbc25e84950f811e8642a946684fb1b142c3827c8ef7154c7b784bd09861254249870d0ef51e5e0af89568f27156c242477b8f2e0f5a329cc5918c20cac5e7460987b60f920aac6a102a9174e35086a50ca50a9e153826e81fb154c19e81210a2e078c2d480fd036d0dae2ff8aac83570efc3bd415f866e2fc203ac57902bd002e03a9515001501d640b80750ae234c204ac62f190101d603a80950c12372204ac0750c121f4a03ac8010fb601d4005892f0d8a31d41df935c80eb1f6c2e98801001601d43f981ab10de255203ac5d30fb62004005809500ea06ae42282f10d561b1463a83bf0daa2ce42ab8583092e1e4c37a92bf1fe643cc2a0834d01c20ab203ac00b0d561b546e487a10b0601d204ac7bd0ba61f6c422800b05e23e44400800b077e24bc3628c75019a025415882230daa2ce4290836b0702504c0d5897a8f7b174c00582131b921ef455547db909e18244278851109e1fd42e9939300160bc43f686d50d561b7c2a3884f10521f6c31788751b760754a5f8db090eb1b5490d8a08909f1fb42e9800b0daa14ac355921b0dbe151c42748738d8e0e04964917f293121c635589aa8f434b243d0486fa8e2002a3dec8ab1e1e1ef2436cc651b91213e9c98dc91a6236946dc8a070a5636bc0ea82f1297e20a43ed484b8c5e18d46ea4829891213aca3245718c5e34d2296c57929864dac29e400b902e002c3f68547109e15c440087ed109611cc29688290fea4e4c42885b90c5e24e464048518c5e369a414c00b10021fb442585470daa2ce46e48dc517e20cdc319895710522d3a427c7ed100a2022425c00b0fda212c8f786089097002c3f691ef0a5521263e88d34908b18f450d47f78c761fda3f4c7e91b15064e0c9853c8b731acc24482ed108a16e42de905e908b1acc24486d3101a1eb414c85bb2339200640388010c5e3752420c11f1f69188635582ef04a913fe66b8ce2889f) (ReplayFast.packedGroup 6 0x1b643d240358da200d4303856a806b00d431086d10e9a057c1ae836b066a30ec7878b9108e61ce23b7cb4f0c7e362a3a6cd6f0c0e34c21aec35d0e9a1dbc005836b006a181c759833518763c3c3198b908edf18843a6835d006a35bc303800a8e9b0d74306800a89370bbc5e891a909351a8631e862f17350d761ae86070da215ae310836b1a620cd45f88f0f0f090d7635086d1006a0d7468586210ad6471c44646a18da200d41ae8d0b1d723a643108d6f1c523bac61d8f4901fe15ac8ee814114561a8472c435d8da200d43108d6f067226541ae87db11190d7636880350c4235bc75c8e99067226541ae8e291dd630ec8ee8a2b03aa3e7c0a08e588e7318fc6fb472b866a247a38ac33518411b961ca85988da318342ff80350c4234cc1b5833517e60bbc499863d16a11a860ea8fa28d2b009c00d822c8cdf312c19b899e8c53005c053462182be05de42a81768bd32bac3198a488bc71a5473b436b806a0d8e1b1836b06c62aaa29fd4011b7512f62488545097203bc29f403582be00d4211c8550bf619fca8d83a287c718bc52643cd92f20cdc36843ad8f6623c21d5cee11c3d0e9656084f115850d5e14482aa863f0dfc066424f80360eaa0aac2ef028e03b41884035879a0bbc01a8f8f074900d621183e302be18a432d865d0b1e00d41f18423097a0f3417786290d56057c32d86cb0cba18841d2866f0bd2178c12791dd0a3205542f38855063e0b1c1d683b3093a0d5c891911d08022a0c55489b1154e0d742fe431f849e477436582ef0d563d24091874f063e4a82337c8550bf632542da87388c5300d41f18423097a0f3431483a4897b1b5436b858b097918a617786ab0d9617ec314824f0cde16cc59485ee8cdf2154163462985de1aac36588550bf617cc2f88b290b6a0b1a25ec51902aa1b5c1ab908a835b04bc0d6442382be215423c842308d3197432f80cc8847057c1f186cb0bf6108c1288468897715442f284bd09760f3c21a45e58aa2124c89a843507a2130a264c5b50d4216cc21a84bc86af0eb41ab860d1c8e2b8a1a8c2f7299e0d420aac1550991176e6d284eb1b2d132655284eb154511a642a847908e20332211c5f30be216cc8a543a5806a0e942f343e3806a179c0a083a4875b0eb455a43cd806a179c19a8a550c1a29821d6c60d15e10e9619c88f10c1a239a0c4c3e303110dc6a8784bc82ab18342808ac4806b17ec12580350282055413387df130505560af8035028218a40a0824b0bf6055432d90e509ba17ca0c4c3d70bb500d60af874d0ede00d4314815584961b2c2fd8370806b0e940af874d0ede13241d680350312139427581550e5506260af874d0ede13241d685fb08d20f341d280350e2a092c0c4842317ad11a6238866e884717ec0af874d074a1dbc1d68715006a092c0c484c9079a1ffc3068c2a874b057c3a6876f09920cd437283a509f213d4272864702aa24ea1d2c15f0ede0c0c314815f0ede0cd4372874d08d20c0c264824b0bf606242f28543074a0f342f9866f0e3a119c29c43cd8cbe108c2fd824b10aa150c1d28807079a2312403c53901220e2a0aac24b027a21542fd81548cdf092c36591f50cde17c42f9868d04a91dbe2fd94fd13061dbc3efc81907451dbe2fd898329fa010c12586cb10aa04f4211806d12360de4a5c80cc8e9b092c36585fb0ae3196c8ef90e48993092c36585fb09920dc431444c98ae2057c21183ad06b21c5401a84c917de183461944c98ac213c4264472b97d21834609471597f618346214571860615c431446e59aae18346954629a51218341af4571866a11a4314860d0ae118a63ef815f08460d646b48d570abb1584264d1f1173911a669d860d1aed0a162488284885b4ee46b8437185de0dc419293d124f1108e12586cb10aa17ec192893f0cde11a432f80cd079b01b44c143ad84961b2c09e88550bf61aac17781050e9a0c920c4c48d0d960f342b286a3031105560aa8eff1f16049448d8d5d075a32521f5d08708d64b120afc15f0c1a212a13dd2c12551062635786cb192a17c41ee864109924b4c905415f80ae057c0c488550bf61d5412583eb02822664448871482bf015c307818910aa17ec0a0875512ae092c1f5889102bd062602b880704f6062449c8ec28313201c72e8189133213e436588550bf61d541258337187e0bbc44883cd0aba3a0a13dc8070312108c4cc41ad823600a20c4c18904f607b4437880704f606240f6839f1a1e17eca7c86cb1cba06b45178ec30eaa371c12584f5027a18a43958e8302f20f3421686e48e57150c1d284b88c531c7498185f284f7201c0c4827b0daa09fc3aa85330d96092c09e88550bf60414310891b192909ee4038d730d9639740d68a2f1d861d546e3824b09ea18a47418565079a09ec17b8d0e8c53201c3aa824b1ae621542fd86d7074a109445445778a861caa2aec6d7074a4e02216c6410cdd109609e86ab020a07aa1e6c565091a0c941ac83cc835b06b402b4423867235ca0d6c1ad0ea908ee38a8998835b062432c823b035a4d7c61f43e586722a5a11dc755047619640c4428d8aee14e41fd842d25ad08ee0d6855c831322540c4823b15e63c3c5c9423b8476108c0c48aed035b477442a85fb23aa1dbc542824b11b621720c4c23b15da015c11d8c3f08460a3449c8ec30d5e062419b89988313))) (q (ReplayFast.packedGroup 6 0x214401d87ff06c6325c369880d0f5a1c3c07f862f106d21463be868506c6212e093870f0fff18bc39f435585fa0a240ec835486af009c2ee835682931a140a481e30a9e1df408f94408efb18bc46e433d83c6153c0de809b1f6a0cf428b90930ef91e6e2a781e3024251020a4c6b50d0a00ec0a4800910961b4c40687ad0f361ffa425c685033e2a5408f870f06c51ffe317884b27711e6e07f811f06562f4c7d28bd48293325c9be803b0d6a1b4c40688130f2a1f0c34281210f36102c317889711ba0524188479b86561a1409087ff10a20f043d1879b17ae075c8298bd490a300ec3178d5711ba1cfc082912f1add212e46e870f0e7d1ffe3178d3089b3030c26c82aa8d0b1a1494886850c5e2242342c7ff1255035e34280d712e91ffe31787fe8e7b4a4c7bd873c902f3acc1f08dc48f1f44d4144918c8f070aac15891332989052635281488d030bc434044cb8d22132a25ac4f10f1d0ec61d884b48967002c6e5434b86961e0a205c49308150a0625982808c0f0154921420181b208020fdc60703f507ae35581ea8753411c1d443138d520c4a105c033041517ae06d85ea8fdb039ca934605902e32e2129c25316ad15c635e86048adf15bc2b6c6350c5a32ba129cb4704a6141c5b3412d825a48ea230cd6b1a9e3e946ad4105820a118478787ed0ae215b431a862d1d951fb6499870f28da088c15593230f0609940b6839a8adb15b4197856e8ae318544714461820a088c39084608acf011c020856704c91186082857108c2088c387879f13d6027c1584461820a15c423089328ae315c430a8e048ae304141118851034f107415841818d3e24ca0aac66528d104165c98615030204148ea83a3230a260a082c1810d96092c5c9861502aa05042b8810482ab0bbc365824b064a4b040d3842502aa185444a838a834f1b2c12586150cb643942f984dd23bd06065c9861503021fb442a839d1096185442a83a3073a24ec43a4181972618543f6885507460e7449d88a9034e060449fc0e703e522a61ce8615115124ee872837d19f9161e2c388288e9f16cca3b41058496041479b874782c60992082c6cb04960bbc1928105084b031c3a34105a3aa087c17786cb04960c94960813d020a477435584251706246c3a783b727ce47a42fc41558e42055417786ab0286252c5c14801925e200249bc127287a3bfa498c1ad17060c520a4c2f3035a05248a2484da21e2134884492b865e0cc44a3438387063fca490d145124101be03783a2848b2e2c2c39466842b091410a49238242154c0db48379aae09d46a647c5906e1f12490d4b7004639e248fc02508611a063408f48922b089c808421585120852382c7051c2a14144bf4911821609d247bc4fd09d6307246dc6b30d6a3262463d1bf04ea39322f1ce470bc5221e35a86b11959056e04d815a90a31d9c1344833803208749e4420d8d2208321d5d3830755205e40b832b1991205e636833517791f9e3f3842c8fdb0d8c197842c8cd709bc136866b059e0e723adc2f502891d368a281290621187e53f8a9e8ad70cc419c89dc885b10b458f862f164510b6319863d195d0e361c682f10e423b941a74363968210b204ad3bb0c3d00ee04a80570ad6025401d8809006a17ec1b185ff8fba088ca55456b8c0e183404a803510aa17ec656832f06c21d3227fc56b055500ee3f6809500761fb404a803509fe17fc3ad47ed812a181c3068035195a0cac61d460f81be0ab2211c4bd1edd03a641980e903110606178839d112a4c2a04ac423030200d404a91b50fd9108e30684230c1e00d465888c70846183c30680351962060444380f709ad179e35488168847108c42881770bf6238c30685e711b521460bb885091c303849a4488b91160cac19888e091cb45140d6831091174cac5284851806a18343e54423884600d4306891110a11f9e19593b68ecb2be45728a89136e096456e4181806a0604005860d0c1e1f9c65888c70302002c307860d006a1f9c3aa85fb0eca2e4a3f3c8f7030300d42fd818101ba1d54306860f1962222c463876599621f9c3b2488b83022e4a437c4f50a02383a3ffc32f0662250a0c0c7ff030205dc01a85fb10de239446e486f806a17ec46d8c6b066a238c5dd41818ffe05dc44581808fff24543ff886f12230cbc216485d8d3e27fa3ffc85d006a17ec48887ff073a0e8c44a838f034e1dea488c911006a17ec43a839c90bb245442e948e922b183414f491190aa17ec425839c8303183401a818092070e74a58827d28cd23de2fd8c2e8bcf0cbc2f348e7883a09ba472c73f11c71aac111946d0fba132c8ca488b806a183406e809502ee51b444548dd86564e8a46dc03514ed231e1978d7291530e3c44ac0c3049249e2448cc6b067224c2443c331133121d6708838e90df00d442847f58d561b6417887211e92087c113811312361fd242ec0350656214658f8633195d212ea5880a90cba19fa407c91b0be11ffe01a88510ffe1834403c33111e11ffe01a8a6d0c1a29da05ac77f0d8e02d23d9c06d04dd1dfe1c288748e7b160c62b43a58e7a0e92240d1b909011ce63bf87388f0b10d477f4739922a0ce45e94009801235542758d4a8da318c403e462183aa166a2b5d3490559040633f810107390dae2b0945a81e346a4078435d928a0cdc5ee40fd8a961aa487580fc82bf) (q (ReplayFast.packedGroup 6 0x47dc31786330c9a2e42124c86f05b20ee41ce91ef07462154122820d07e2092437e90e5062a3d24188914504520ef22c3ced70b0e32f2209d4070da64f5440988150f2a1efc209859b078e3a6a2c3d3850bbd0ef63b2863310e90ee644b820c854b287c137420d85b221bc42a820d23de0e8c1ce8245054a0ee44714245a52e11dc1229154841b08341c7c5db15e90c3631a8aee841b2154106830d0d324652186c2f307790836437892105b208348f78249071e0c448ca804d10960c34011824d067e1974371438f90de1b2435182f5028a0e8c15281e907720c540d5884b24ae17e2124c39d10021854313826d059e0e3a106c86f0d920924495820d06220134186820904061e42106c20d049321bc4008587043e089c18683110d460bd40a28903128225c41248992928321bc48188010d921e1ca22839c861b1aac18680f31772044c13c458790de20043648315232a1a9417a82a5028a138c2c38265073609241c7492b841a4652490d1d305b30b6470246fd854a0e8a271c16509c51a6610f83bd8c2e1bf2106c61d04190ee615283110d4a1a64968433f8d92246c2fc42d990de0b640a082d9067e0e8c1ce81e910de21540d5865510210cfe1d182a51e910b6619f852111fa0b648ea433f873a0e8c0f980c1231221bc35588fd150a475408382ef0d9a24e41b98b7722de050c2479517067e0ee41de907c91fb0e8c47bc2a511c751e40a248dd8eaa107a096c12d12aa1bea27bcc7b2232428c27b47e9a7221fa4014450391fa2db4281890a912b206444a48a9a15e05648ab9102912f116c34241d983b24f9a374c5d904c9040608083a2896f465418a869f05b31aac25b40bd817a0b622bbc6e90aed02f658680bc912b461418a48918c2a0ad243ec04f07b121d695287648203232c080486f90de4754a3d486fa2ae0e8a428c04d11051d963b28a78888f0df44b742e58e5a0ab422384fe80bf0b94982805e8bbf28fc71e8d1d0bbe3a42425d20107392106012801b02651c4e06c82b705ba1d8c3898f63201120de17785b884ab2ca48c082548fff1e94702479b8c7626622edc62d0bb50006017802d00011ba669186e88dfb09b4150839c856b0ad41ce450987fa0e7227bd119214d02f605e850909de260205ec99109ee395205dc0bd01751ba66e78ddc8d6b00b418746859e0e0e8a05dce531d5e159405d40bd9c9202f405d465581960e3a2edc62f15d916e68ca8311009a45b22b3c70f28da088c2b389ea8aef4a2c6ec452d8d8e15da275cce90ab633b225ac6c70a8612d42bc87a703261194218852d004a063a25ac3810cad0d1e36387a6867b048419e43238caa28b2173cd1319ba33e49ec8d0a83f71ac43598d58832b1acc0fd41818d8e092c872865b0c2a477a053c195014e0d1c17380670d0a29e40c0842c85cf029c21680a7032a32a43428c6f00ce27840ea8323068e12d464984fd10fe00ec53c870f020a51b44998123196e0b9c8a286b121ba3fbc210880b0dfa122c65044b5995200ec08f85db0aa2326c35984850ac21f8465f4323832a029ca404067814e019c25a8685068e0c8c2164067832a029c34284eb096a0d1c35a806689d706540538c8b096a167465f86850076326c2dc8c9309d6420c40687ad28ba320225ac0a7032a12d4a0446b5915629e225ac0a7032a32a425a86b5191632040ca80a70d0a470c64984fd007632bc1a383c70ffa32fc841880d0fc61eb431e93fb16461a0c3cf82170b851ad6053819528fd0d1e0ca8346896b06540538c9b0d6600ec65484f10da620343d68815190212d4649945d084e322c65f87fd068d12d60ca80a719363204654868502421acc01d84f10da620543df88130f2a165c25a85590ac2328465f87a321ca0f048978cb68b73470c3cd41958b72029c0ca865388e615ba2edc11f152116e6053842d014e16e43178ca68b731a1405381950bb6194c3178c6b10fa1cfc2dc870f115651b4499880d01fe048c4ef8c5b0e6e27bc8a28421193d194e2ed80a70d0a212c21645db8c5e1f2a2dcc0a700761cfc2dc810521ba32b22dcd3eb192106560538108829318ec5d841098c5e18c464440a7865e0d8c19780a7029204240ca87ff0d09042619780a70292176c35a8685007635c46b5883719a2194c6a784fd0b721b4c6ad880d10161ddc89b81091ac6151c24b87e11b020d9495b81751e621ba2084c7ad0211194e44c81270ca520de053814928da2a622edc32f0bb51ffe0c08a988efb18d46be45db814e3cba0cac32f032908e627e859a832b029c342814911562a620a4c347014f0cbc1b185db014e11cc99740a78d0a05242ed877d014e047c35a868500764dfc69786d30c5e203444b873f0f5a1c3ca3680ff024646fc49084211ac1047e2a88238814f22ac3ff40678a2a078c2a7811f209233340db8067032a3d2c02480a701864d14777406780ce2e122edc32f1351052619781488647078c420418183020c8a1a5c6992a020d2c37944d989b2140427a8c0e89b32fac2758be886b723dc60784f118210d5643785da853b04848908355086907ee2d881fa829318bc3be88511a9a355c41b814905390c8e355870f28da088c499913d02460ac426c80a4853b13ac35a803b0da620343bb89f90d5622146b089a902be0c8c1ad829d199d21463be8837126e1a1241bc6b50efa) (ReplayFast.packedGroup 6 0xbbc0238721043e3d243f280ef125e089c014940f0d562d840af948b03b2151c2158741288e14e2023c32d006a0bbc0838b61037e011c08f801f004203242db827b21a9047e08f94b30aa21b3417786ab23aa04bc08d87f9014604b41e78449150a457c20f825f07fa0c92096c0291706090c132404797262d842398047085e18bc52c4047865a06fc5b0803505de011c8ee91950a42486c0968263211d011e0df8b61065a0a3c02386ab0db6126a023c2ef0d564754420824d041a0dbc0a190ef008e04ca147c32d028206fe5c98b6108e62d8419681bf051e147c173801d028d0b9e8ea87f9035a090c10f8264835b04bc2e381ac851f0cb43ed81bf97262d840df8473272506fe5c98b6108e60cb401a81070a3220241b193d509ee2034409880b0f5a1e7489b87b70a1206fc1b685150c660b9c5c48b99051e2dd228acebf1cb63a6c1478d0c837f2024284832d05de1aac36a86c70e0e06fc28a863316ea2e440ca83e10c46443228aceb31cb61ac440b848909991426317863d26e22de227bc6d321ba1acc731862f1cb1138e27b800a87df26ec1f7436f884216dc1b744e18d8e0e1490f44df8c6a1c1226dc5ad0ba1043628a810c899718ec31e8b5c87b70f6c21144b7a63a3af2209d31d19450fbe6ff863f17310f763f9850d08250ede016821a844718fc508420d908221f20a2c43d07b503ce87c8399222102ae59491812909019e08381450156019c11180f2828b02ac0a291950d5621720a2c0ab028a0bc44998212828b051410689330fba132c2ff420d820e0edc0554145841a041c0558145076f019c07942ff8c5e3b220a2c61502890bd617f93951c6508360558e051726088c3cf4159841a0f2c7604145844622ac3c140f3a9420bd2071c0c3018a19c2055c159028a057c0ac82f10db21aac49780ab0d02038c59483b707de0514012946d020e0f74079854709b614e2217c8ad085e287217fce431c7238fa071c14501c6153476e815881c70fbc0a28159125e02ac340946d020e038c079c02505e20f742a3849d0a720bfc2c740e3820e02ac48a8159125e1a040a280e31e92009c07983ef004a0bc41ee854709be14e21f7c14502b224bc0558681004a0bc4083842b07b9038e4978f49004e03cc17886d90d56138c7c080e30dbd0e362748e2e828b02ac0a28159125e1a0401282f1020e1aac36c86df0a860f720a2c15901563d240b1814485ff032c1c64145896e056449780ab0d02009c178814507de0bfa25bc159125e02ac34082f1028a0fbc8e381071e921c8436c86ab04c612dc59484e10d9d0e261c4863b0c7a2d6a25bc3d302ca1b6436f91db0aae3e0494f85310a5e4e5c9de447d908a1dba1f7c721125e1a048e3946d020e1fd430a8519096e14241f7838d018611f2284c5f300e6476c94f44b78cbe0e320a2c14502b11106374826e879718d431d8e0882b3056438780ab04461f74991874687870f2c1e18e2e83ff331c3914159972605640ff438996d218fc6f042f5814e245a0ffc389044e087c08381ff01560cb44b482f50b0e0ee4210801d296d0f0e1e183c71bf90f2e1e283c71bc90e268ca82f301560c540918113020e07fc196896905ea0ee42c342f5865a4d520ffc107071202ac09394c10622087c17a832d12d207fc498840b26a907fe0ff85ec865b041c05342798c7a2c12106c6370c6a37f20c2c0e5041905161788933036102ae05582f11e921c841138107030a04cc0778f80815706142b3810704f20c4434f81450d5644f418a80ab071233c447b80a712d240ac19688de877b158c31b879a830b06140a289330d3e0f2a0c2cb93028a05662398b60828b21540a2875b126505160a2877b028a12dc4719281020e029c4aa8441071207d40c290a102b243ea0c2cc5f077a061225bc521028b238c097811b028a142410f8b83226a12da284c145025e46543529145096f0afc5b04441921618cc4d14145896e087c113814511c9104e4cd8eab13190bfe17f826c87bb06447c0432d8ad6278c19689fc877b0cb46c243b98842151c0e6802885cb341476b42d9a2ae0e6a165d4390a7506c60d886390c6e18d45af41b18f0218ec31e8b6282fb35940be84410ab639d2083c1b1020e1f1c7d4820da53201c4020831483630834a2c81b0841b52bc08341b1820e22541d14107820e1964437820d020e52cc8ee812d020e083435591d503620e8a122c8430c5e211a096c521025905160128144841b041c1d181e111ed0716a4a8d9483130f141e38b5a820f041c0c4869f062208341228f0f05960e8c1ce924103de11cc0e2424585b20626083886f041a3ea4355913d0d9a0bbc2dc85110f7a0ecc0c4420d820e3ea447e4107841a041c34f83110dae21bc1dc82e505b2232c1d1839d020249040e380df06f2186c12281f3019a0fcc96a42d98d3e0b6418843b9820e0b2c10681070d3e0c4478782d8841b041c34f8311041a0d860b083a285cb1a7c188919504460b6695d85088597187446e420d820e1b5436c886c820f083408391d505b20e8c59a916e849318544c1420d85b21aac1dc839d08ee11bc17283b910aa0d84124861b07720e8c16c820d049211dc42a886f03560e740e591ef07ba248433586fd0bf63d241658359077a094c209863314b10ef61de8587a782161a209ca1d0c5e161a1dec41327d2))))) (q (q (q (ReplayFast.packedGroup 6 0x524023853f0ac70ac406f82aa8a0b13cc2b141499f520522250c3c7094105260a48567150a1414288c51101f1159e15582b107460e740f780a586e6029400c9442854f4bec15382648447088c4e64511866e09e2074c51101d114fe31e863b16050c5631a8311a7562982154c72d0551052618a814906210ad61588833198e0ad20a4cfa9008e24d40a4863b0a7d158e61f8637180914fe489832b12590526198833702910c5629f82b102020e8c7d48cc7038e07bc18a80a511160064448453f81263ea429f41238c7a18ec7db81228a7f011c49a8493808e14121abc01f06ad08562da8214857f124c15f42818f0e187207dc85301f5046608c82808a6324ec397421585fa0852296c57f157d0b8e08582e28a0b09e431d863d297913f60f4839a89f3100c82c44f7a6ce1bc2279c63b0b9d138e31d86351c150a36416854f051a033206fc3a3073a462406f872c8187259450880c31bd103e6585863f1809024e07c809286030c048ac44d98106021c29e427996ca09e447f44a18a02467a24dc6d710561244639443b818a2eac2e943e380fa0cd4a02807c870b15c403e41b5802a4f5c0da4347868e195c1c28cc486bb1cac1ae41b3992e0cd40d943818d8e0bdc1c091672762213a1ddd0d100f90ece67f853e87634d5c03e436b9c420dac50b41fb8d661ac438a81fa85eb0bd42808576858f0b1c27885071b550b1e1638dc086a318a45d941e783ce153c83f41739ada05ca1a2d18910210d0e1b99442864b0bc413243218b06421a189d32328860c92178c16707350b1e27a8e56851f420c86e866e851323ac28284fd11dd09561588343074509462c19456848b512c52f422d88760cac53a850714d9089e53d832b14c9084e2c885a88413141c64041eb95220cac0d9cba70a0e30c20c3c7a1073503463ab80d082f7191c19a84d88253001c0239283153d048e31d863d163103e631d863d148d030e2798ba28127292431f8ab880870a3c5ba40078d561b5417882ef000e030c0218093125e504ca088187042603e4144891b0fd20e048ee8350822f045c17786ab044204a47d783bb268d030e17886c705de011c04983812822408c19240aba2b24d1a049c0070ffa159c17880070d8e14c45b082210fc206cc3fd82ac808721c4003c2f10d8e1b540238209000e24bc1c094130e423d241909411258e0634101812303d6408a003c20905e2050417882ef04121b5402380ab008647540898123232a0884003824503d5001e00380ab012645dc8724093a1ca1b5435591608087001c055865b04120bc43bf86c70daa011c35585670d2a030c1a2822704a20fd428c8ba9045a0054091804301260332061c047000e082405585670d2a196c87282f10daa1aac06185890192119c5d482c6818702ac02382090ace1a5417882ef02f61b1c36a86ab126e128445382550ac502ae17882ef04121b1c36a80470d560c4c8ea81270226048c8ca8221015605940b180c323de0f8a061c20905e21b1c177804702c6059436a86ab01860ec41d984f687c727c40614313808e17a4114c63d07c5030e30d84e2800f0bc410482ef0d56030c003874f1726232c3f8400781860bc410486d50ace001c5c991d5044208a408988cb03d5095600a82c684a3011c18940078ace030c17882090d8e0bbc36a86ab0a5a475411082290226126c27c825100e60a5412a800709c60bc410491d5024e15ac28c40078d564134003456b8daa1ffa27cc2f123aa044c11482210d8e0bbc36a86ab064a510c826891b117a13e2296c56704120bc436386d50a62049c091856322f2159c023869483d71d040f540c385e208240a082f104121b1c17786d5008e1aac29686190ace080c03991fd018e032c09e8faf290a030c271452d85e2082436382ef0daa011c355813d0a62048c0b281630c322bcc2b3852d044202ac27188cb1f5d14b617886c705de05840b28123024e0c941c2814d062e1b5402383030d2a401c2b191790a5a09cc42691150732440a104c20905e215aca0993430b064b22104c56b05e21b1c17786d50a62161c3bf85670b7243542478b3504120a542db81db055916de02386ab10a1161e2b582f105de1b542dc85e1166a11ea2b5c7310a61159e54282f08ac7011c35588828ab71d241564531a3aa0bc2297c5131e810bc608382f08a2b117c22e86f689f3044c091802885e3029c02382f089ef081c5b840ef81de18dc6f8408da15e023487044eb8daa08443fd437d86fa199a273c32f14dd12d64038a768937011c30e442b8c762aea1bfc0a7043d0d2e6798e2e86230c441a5436f8c6a34821a5caed0c6e2ae2196c0470e7d0c4631d85ca85e70d1441442f195de0b9e3178af6851f18f431f8de884f709ec28584f111d909ee56784f911dd09ce1d28ae715aa139c564424da26a3bfa119c0a7281904be09785e6844f20bc19184b48187059418840678186120a023c06705e224cc023421fa6764c1a0dfc7410856511c9df4067837e019c7878046837f06fc023c047162108363178e3c83b3240476241bf92660bcc1a587dc82bf399c71b84e71d49022e4678839111e216c452808b116904ce3008ea4825b247c0c7411f84e608cc3794047808e041c78780a6820b13ac67540ef9d3a18ec6f94047820a2e4c1968047125e03bc36693ff06fe4c945b040ef865a) (q (ReplayFast.packedGroup 6 0xd143e3829509fd02ee17b89391f5213cc298812327ea04f40cc80bb04963ea4a57826481774e4c0238035043a08941319143077205cc3178635039624a405d84851d4d066617b84f30a62092c09e8fa9024650dc49c93f506ce14d419283590c5e18d43088d1b1d1e06642fe8ea68a6b24e42ee840b0c5e18d430882d91d4e3b5468d8e8f06b217f21d9c62f076514c630b850b873a232c284c379264913e627c8b348a0b097c3b344f98d3a05a48ab889a89e70bdc052821d09cf4bb41ce94b1288613fa1f1c62f07c5138e5d6937285f3011c17c42f785ee185426744358da618bc406807d07621eb419a919d1a9d0bde02382f7006a10d431788488993346415844a7894e01f2227c035001610d60fd817b0da620343d6862f00fa0ec419a93711a9d0be601a81058c76041217bc047089e185423e42158a2e0afc2a8824b0d9604f435484c90bba0be421a838b0db20bdc10a85e50d4d10d606582d326d90be612592cd124e0be43c243678dae1aa4248842106ce10d43e944cf808e11f623e833525d111f6317877c889f185c227847308fa159a265c243027a0ee223ec47d0995014e04f812507a2014a265c047036607ec01a86d3101618bc253c7b7066a06cc0fd8d351b024d2c1d88d790ac20f842674493827a177223ecef3089f011c1ddc62f0c760eea215c04705e5106e31a853487f7153485283fb01990ce63d68635067216b418385c1061212c2183c7ad0ed61f8c2e19319060e129c40143bd9c863854711835b8ac22e741a8cfad0b310ce67328a37122238d2179c3bd09e50b8e31d893c8013002419a835a85a3008c0a341b58c6a18ec2b984f2810715540418021018e0324a2881b507b10ad6083822285530afc5f242a1a8860e72111c3a301ba0784317822284fb16143da411d8aaa49940dc81110e19038e071941a813b047404e427989f241b2104c50927a5079e0f383510e19037601d80dd014d07fe30f804705a10376083827901ba545410440dd83fe082477980dc83ff07fc13e862f194232a46498c5d00fa27840bc839d05c620f213ec209055203742a3862f0ade21fc8c5868905e50826104862f197d07fe104862f03fd08260538107054218bc03e832b1952082413e42a98c5e4af2150c10704f2194c06e427da10620543df83a30396166c5da42798656158a12ac32b25d1088ea14807c83ff167465f41dd9f5a121206ec1dd008e18ec08380dc83bb158c195863b0c5e322a091c61502010296052812303ba011c55c41dd8126029409185c883a74dbc56241238246029404981d28247048c19a86d083a7011c542873e8247024c05286311ae10296052812282932a3c19c88e882471f44049863b0c5e350a082c105066a34f469f84a11a4d04165fe8be709422ffa06fc9af06722352052ca850126029431d80dd89ce2a3a052c093008e18ec0eb409381ba037c0a480a50125037e06e8105020e0c42052c2ab05620e8c1ce80df03d20292082c0dd01f318bc21540dd81ba24e40e980dd01f209e4082814906fa011c091839d29620e8c0e582a90cca09f401d90e311b6156424285808247037409180f981ba24e407c41d3820a03740238149001606c6283858081f309e40d88105008e03e20e3c32b18b503e622780f8836352c415a410581ba04143138e04820b03740828939055607fc158410581ba0414091c189036104160d8810509260374023800b0c76048c1bd9087234a0e6c2ac922f1145062642a8531074504160a484ca81bb041401a80470eba041401a814901ba011c2bf8934820b037408281dd1bfd04160c480dd029204146f88b8d038e37b42af8526838f141c6c541059c0a074c0a480dd008e071c08241d196160cdc48241c787ba071c28384f117e2369419587cc838f0f746198db9065613d465381411c9d04160a480dd0312420c31f8223102a2e243df859b0b2e07442ac855f0ac224145bf8b750a26182206ec1c7020a0954285850709e218ec4a780dd0282361a12ac2a10292041420d863b04a9106e15081490c7615aa150c41b038f071c0e9c2b1198e0aac1ce810104ca18540e941c7820a071c283847c838f18ec0e38105029215ac12ac32b1b12321c27a81411bcd071e023853e820b00ec2828105054218ec4b584e3029237d40c482b1171a0e8c08082551bde072c0e386150a5e380c3c98dea85430fbc082ce05210620343bb85050312052431d8b6105560ac45c68271198e15dc1ce83a329620954080826506b2071c419852f0c2a207445782a125da04122bbc2b10556052406f456b866e258a282c189008e052460680472106205431d87bf18062e3460091d91ee506260c48e048837011c282418984f20624976841b16c106260a48279031215fc2bb856b089f0cac644863f163d06260a482790afe15dc0c48149272605040a4844e88370aac1ce94b11066510a0c4c58725da22dc0a482790afe15dc31d8e030da6203439b87770f5a062415582b1073a0e8c138808906b2072c45789e90836339a0c4c63d0c7611f41c489c3031251f22c3c279008e048c2b5c2b1020252c42b5457f8bf61ecc8eb45778292011c97985671866310c8418571902a1efc78183a28ad720cc66388908acf011c2b1c62f00f90ef619b83bc84f3159c0a483370ac609e22b3c0470292159c2b180f88acf) (ReplayFast.packedGroup 6 0x404179408380123ea404140af82d20e6a041c083001201c4080838e81070024038808313060bc41ac8101127200d40a0863512520ecc369862f101639ac753938f1da9020e0a080710012020c0808939029a0e4414b8035062e0db49c985190da644544068813101620543ce91370f7e02bc31a811304ce1e7c11a8105077a136c15d82df0ec61dc419c833a822718d40388009015e020c0809437004224e401a8217044a044c0f0903b01423ed41b9811d022206fc2ee411386da4e4c36988150f7e202c89b880d0fc604141de85ad0b860ce477b40af81064e4c01a851902020f4c88f86350505020e0108101028202bca1b84bb0226020c13782ab02e20e6c1b98294822700d4080893906da008425d84e50da620343f18635102a1efc40591370aa2085c112862f020a16b42e183c1098205bc1cd83591cd63b545ce8ea6820b3b3c751835b1cc902be0808e048043090c10e826680130f8c0a1814100e2002412584cf030219fc32f8105004225340578d5c820b00242678071006a1b2c125813d04ce08941368181020a19fc32f847128e904160d984e3101644dc31783b100fa0cd49a588991b02193c40740af871602ba004c1410286002423e8473020a03f417c4105801211f42398035020a0024038847d08e60294112821d08e219fc0898673018e2acc0b1824c8227145c01a80b50016218c309811309ea0f1488f412f83c63ed4088854f014206e41a383810e19044e41a889280a7089402940c98a2e0afc51684e1010608945c7400982820022041c24704cd0026041800903f600d422784e3086a203431785c10b7601f419a83071a9d020e0b98ef30775014e035805280e304bc08380710226020c0648473047104be041807114a6044c06488cb007d020e0a08113010622148ea812701fe001c038803502374e1c08d86af022f18bc3858116823706d438586b30c5e39ba08bc1c5158d044e0a38107045e1b34089814705de46548ea8071023604c44aa8521030a18ec41b86fb0292155443281168237001c17794b30236186c0c2824f025e435421285d5015d093e0fa84370c5e073a117c147020e044c0388147119608bc28d926905de46548ea81310d9620dc0c286fb022e08e631d8148845f051c177919523aa013411088e52966044c355807104f604c4127851f030a1bea089c1411196051c8ea8113024e477417791950442013407f80070d5601c401a81310d96246c083874303f307e435786b315ad07e61d286d30c5e203440a87ad0f7e06d40e2846106d6384a0e2d1bf04ea2b320dac8c71595051e0648071006a232c0418a5307460e741bd8379039623e40da81c511d60a2431d9083102a1efc9928146838b0d641bc837b006a123c5c6861b038a039c0f99267165e1a6c99288890ea248620e2c6410bae495c3f791f6836b23e4529839d06b20e8c0e588cb04f6420c40e8815079a1efc5c688eb264a18ec0a3c239156d020e03880c91196020c0cc8142810701c404141438c5e0b82041c143014a5164041414381064bb41d1839d03d248f4a2c84fe826301c430d40e9874607a427f40c980e21872058c63511ea0cdc5324015803e005411740838c7614b2038c071010602c44658141007e11cc0da40b1810601c430b80b1073a0de406488cb145903261ce83790cb21f1c7d48939008e03a415383d30262032423f4131844a092c06683f30286246c2ee833f26064ef2058c071008e050420d4083810602c428580710106050497681310a0a16ba098c07101060504098852102860e741bc83a311961b342ee8499028e39f4a534147868a0e8a098c08300e205041ce83a3068a2cbc1ef8038823352c4a2c80bb9066139a058c083127201c4023861704964fd40a080b105e650dc2d782250286177424c83f126260cfc92b8fe708d610847838fb4816301c404181410c2e092c49c80bb043a08940a39437026241e415484d502860cfc48d80b107d20462098d4370c2e02ec112804702861774098840a828f01c40a0842a8177092c2d7408380e2050402383e280e302ec0388659008e020c1f14071817601c40508147056241e410e81afa5da0a820add3f5288614220a3c083161a02ec03882630a3e1bec023803525122cbc39c83c7028e18540fd835d0f3e1b4c2d682170951051e023841a80e302ec038865903f101c604180bb008e07e449c81af05e60e8c0ad8e7d288e072c0388615008e0f4c28f8b0d006a0a3c40a87bf028e009495383f9079a42b4891911d0b32100c0e241af83f2020c28f80bb25da0e8c1ce8487165e06bc92041f9810606d602382e2810702ec0da85550142020c49c86592076078415888cb06e602740dc821d027a05ee38681bf0051020e0da80bb03f2020c023817b094e078c29a8fb501fe00d4271880d0ed61e7c02382170c5e41e403e8a2d066a0af41438cd08a6b11cc298c3230c2d129e0fc8263014210e40a682970a321bec8a38f3d01a23c12131c2630f3d0bde439880483f30cf409081f90816124c3cf41b58176516402382f70c2a06d217bc2f9017603f4107804702e718bc01a81b309c6129c40540bb808e0bdc05d81730a62048c2b4833725d1142612586cb27c2051a279c24b0b5e048c28f943705a2089489a873111350666284839c82e7029410e80bb05ee4bb41d1839d06f2))) (q (ReplayFast.packedGroup 6 0x346409240bb92aa148405d4125855a0ac41028342823b015c30b851f017a449a08dc0570c2e44a205dc0570c2e43c2059d4cf023901c615f8be507a204ac261404d802e011c004862f1ca201f2014c89b07ae12fa00bc00912ee002400b802908e6104a00bc1410012011c00b8029009a516497691a5015602cc9c9839d06b218bc754807117f236a46ef8f95141901c61ce8359017601c473640bb9892399c7688f95147101c61e3807081674e4c28c8e451c6e33dc70b8d9d183238942d6863b05d60f842b086511bca386c210944707f2448a055c047024622dc30a8249027a0492043c1e10139020e68c82ac809b050400b804700124e4c0268083078e002c69c8bf91b7e36a46ef86b90b7a17042dd81308107005c004820c809b005c014939300120834055804d00161b1c00480870af60f8435e919d235e1ec42ac879d01061bc2043c00905fd01360048017005208349c980ab008e046c0598c371b7e013472a808709124a341f087b9099902ce0048017041a4e4c05d8d391b52377c8ce87ab0f5a44dc3ec80b28177002400b8029041a4e4c055811b008e18bc73680718c0216b4244928d233a02ec3d887a900e2315208dd3931d4a35ec6e88e671da2109c8ce88270f5a1f6408d40ab8c2a260c09e806b00da11a405541338aaa028425380b1224904c618387d9104202ca093c21713e9012602480a28237399c0af80b31da1044e2ee8266817713ec35b83e10ac246ba059c5610dca2e72038c78900e102c638e9277089101c62e183050d0d005e00b854b0a2e02cc32c8071016102ce00b80b308e6044a059c0170242049c0598531019102ce029851709760504121821d067a011c10a861704d604a41f68efe802f002408d8017016600a48d2813107462e34a58816d028205f42c58701166a02ea098c14126aa4c941bc82d8823b151408e40b38012005c2098551016613e41d1412580d608c448d80271ab9005e0898ef3020a00a400b81130282154408a812502361aa40238009026643ac0984133808e04cca2386928267011c1dc821d04860fb4132409f84220aaa00bc0171de6044a014c009043d005e08281130aa2102c09987a324c643bc24a809f0bba00a409d80168267044c2a886a921d604ca09dc357005104ce00481130282046c0238133026318bc03e934b1dae375c51f8e6d1afe3a440988d1c8267102c082811b1ede0f44265849302d60992098c1d509de12340bc818282530874121878f002d049e00483ca82430024a05411d89220b2a08dc1050226045e09085530d5202840dd89c90dbd044e0049326820b0024a50404d826636fa00bc243231a3c4c49340098012005c317863d10b1005e026810700124edc00480170c7a18bc19b890881f3147c18e4017809a041c0268fa9002d02c607c81ed0b5211740a080b081f30dec83840b183da084a038c51703da0e7c7bf81450845005e0048229001218f400b82530282005c31e804d001200d407c80b100e2420a07cd1a5172502c65b78b7b09422d6200bc63d0012050400b8b490f15005e00481410162013401a801701f22cec9769083101a1f0c31e810502262df45b98b2d0aca1692089c6af02a2037e0ee881c802f1aa42a290eb006a002402681410162037c59d9083101a1f8c31e862f002e044c9db40178922151435482cb031e04ec00b80250f460f042e185ab0b5a126c3504113806a04142488545061200d4841880d0eee1cdc16581750342072c1cd835924aa2cca082c9cb01ae271a07cc3eb0b12421a06fc6c706f60a1405280af064a090c25d40d7a1064f3440a40b1a8b20132055c6cb0496185440740878fc61eb425584b10d06481a026c04d001218bc31e80471499020e320831a80e320343d68209053d01360048b41003b0cd49db400d988e01f2004c8cb001a0024542804700e200d400e80870106013405887a500de107a026ca850442475402682ef0d9a16e4355874d0ff2107c4df80aa816301c40438009030a00d48ea801d05821474454800d010611cc14b80b1032e028404640b1810e002402380df02521abc00e803509be18bc3858ac715a641bc4794087806a00248ea8141003a003407f8007008e221408d401d801a00243558071006a24dc0c2841f227a00240068937020e035a006c009020e02c40048a8523aa013400386ab020a00740438425001a03e436f85512335041600480b102521abc542822123aa01341778007008e1aac0388035020a52cc3a680f90aaa044c366921b21d6107c189855a822703fc93481bf022d041600480b105de01c407c85b9087207d4542822123aa013417786ab006a128c47281ad079e18bc0e78fbb21fa061428f909f098a1b340198b2922b243fc8808403293a1b9c1d340f98162002406bc047047102c600481070012475409391dd01fe001c02380350282020c8f781f88107002402380f8801301c40048101010602c400483a300e2020c06b8983103253f206bc10500121964041803500e2044c09a839d00421f1c49c8101068619a427f80390a9a1b7c7b4863501ad044e1ce86a91f1a107c20e9240820b00240418071020202c408282b1010601c447341058106002403881010162044c004821d020a06bc83c411380e200240808083016204141d1839d043a0dcc0f994431fad041604180710012) (q (ReplayFast.packedGroup 6 0x47e403e855928a60652043c4f101ad01a6029800d003a002449c812307460e741b681cb06b201a408c8043017a048444f885680d306640064053801a354c9938009001a397c00e8e9f00a601a44e28d7518820bdc5188ef324b2005a034c00d0012007474f8e5f00a61b8404380690a5613bc2ae4087801a002400e8e9f1cbe014c1998eb71b92002474f856100a613bc0828e2f264e00246ba8e9f022e28c4a2d87d7226e4fdc75e4053801224e409183a3073a3b1494681cb06b215846e484ef1f35005e0a18e2e801b3814006801d002e014c0438323025d021e029800d003a005c0f18fb5022203fc2a680a1016202740048fa90a5601c419e808d138a021c365824b123617d42fd821f26de050a029c009001a005c7d4807100a602bc19189c5043e00d4464814326de042c97440af801214ac038808d0a66015c05986bd043e23240a18489206e042c11b408d86aa0e32043c009138a14cc059864900e214ac02b8617010e1b6433491292136168a043c009010e050c2448130810f35d47178d1109120232029c00d003a005c7d4805306460852029c01d001a005c28b84bb043a090c0298fa90c2e0324135812902c63bfa00bc009003a003400b80870aaa0284058852b004201c427784a7015e146405d86cb049617d409e85b3022502ee0048071004214ac277805702660f84059c88d1d6d02be08b801c810f1554050893903c240ec04382b11f6a06e41b9821d022205ea046c3e10d72402c41187bb0999005e00480170a5214ca038c8d11cbd00865848e9e802f0034004893900424e4c00b93f5011a02bc0388e831d3a38b461f8a2f028e343a046d3f50d96092c09e818f0dae151c165868f124e10ec1bc80cd0852512200bc0171d3a39747168dc71d86041475a401780ae4e4c0468ec51cc2005c718836d28e5023602b93930a32185c059808d0c92038c89440b3a7263a7c72f8dc91c5e28c475b856101be4e62010c01d001a24e4004802127ea04f41b380af043e01c474e81511b8d02be0048ec51d420b1c73080350d66054a038c0090bc6087c01a80711c9e04ec6d240718d5e178c0388db909e2054a038c6af237a13d489c8e9a8043002449c861700ae008425d80710e3239746e38ec31d6a052475d407180e21d142728057011a4d941ac80ae811b3a6472c8dc30ac204ea038c62d1d7d003600483331c0a00341ce83791459010e619898d066e3a7a006c47b001200741998939024202f428f8043032e0a5c050855520f21e7c10280711c96056c33488190c2e015c08d808d001a0b32021c04300120cca021c939008600240908159001200d411d87c5210620543df80ef0c6e030a021c043003a0a5c93481350a360e44004831711b202ec87685c5049643a415b823f1ec61d8c16e9235019e439a021c01d09e624e40048043006a08ec586879710ae0a3c09088130f3a0512021c01d09e624e405989390b1605f408e401d9622010c00e41318d6613d49c4880b0f6e0f84266404380863ea4588813100121442098c04308e604c20a2c6af028a0cdc1c28c3a828b265c9ec899482632c44004823b001218e40e840df8912208441187ad0f7612b48fc8e7080d3002403440ab8b623af2021c043101101a61ac8df903b1010e02180091e3d010e588801d1272010c034400d866e0032021cb110086007204acd61066a30aa021c0431726025445b824902821f7a04ac0431622141c01a8009012a02aca2c828f024214841d1839d101620540e58359226e1efc7b991e123ee15640a2815c81572d8404a8009008602ac5cc86331d7d02ae9768b110a0e00d435780ab092e1f5421083f72626156406f40ab806a420c40a87bf101644dc0048141015502560218b110a0e05040048121006a0a3c40a87bf101644dc5c6809507460cdc0e58f73185502ae04a833713ae0a6c6154095930e26547b98fad0c95010e0218069801217a2021c1311622010c00e824b0c2a22dc055824924f20b44034823080872c44283803500120db4369881502da057c02188b90286109c4684043806a141c3698815001202541c483ef084e010a04ac16f001200d4369880d0f5a4f549db809512222dd43198e5a82430484621416f8a8e39f48a4839d288e14e429d837908521d620afc0350a0e0db4369880b0f6e00240af816e82db2e340b6401d803a0d8a0b6cb11006a141c1b686d310161edc004816d02df223445c85e3090a20741ca8d571b3e35820b6cb1106da141c0afc03500124bb40a99459079a0da41d141538da620343e181530bc6037a0a9ce611466344c9718e8682632c440988151806a141c49486d3102a1efc00487192845052635c93f7104a4f620a3c10b1e4e054a0a2d3cb1ef64cb20a1caff1a9904ee2839083102a1efc1a8881c826319d45c94121933a0cdc762410589f615848cc40179466310c0858e308013005c00482e6820728fc0858e3c817f042c564408982060222026c5470325005e0048977009a041401f804d020a196400b80470012048431a80be825705e492a412180120134090839d06e60e8c0e58359008e1c441b78867011304ac15e821705620aac0448271034a1cd4457412b8ed21db43ba873b115e06941389328820b01340048105073a2c4409280a10825046e4aa8521023504160268017020a0e741d183792312) (ReplayFast.packedGroup 6 0x52a059c7a70a8605fa057cf0d015341cc2019060810f014c03ac82f0af202a403a946f023207bc06686f70cc607b42c98617010d01d632c80a900ea15e42a180af08ea02ca057c187015302a42bc908700ea150c06580c508b211b428a845f0226064a054c57900ea150c0548659093e14e422c865901b601d42a180af2315036e2a1857900ea02ce054849f025a14e2054c5790a86530c29e84f7093a44fc23284308147002415a80528133045c029409188f21982042c009197901fe134808c800b026400280490a8e1b5c0c5807e8093001436b85471672026413b8121009204fc03fc6df0d221f92024c099000a1b5c2a38b3904ee2cd49c58049089100ae0b28256800b418c992800500561b5c2a38b3900c20dd404640618dbe1a441a7402b8a8e00ac030906720d64c92030c547005611cc0e6867f295a4c92015c0050a8e00ac8da90eb10ca1a441a78375264900ae0028061014e00aa030c0610efe256499240618a8e11cc23784770cfa073418f82d5264900ae04c8b10800b00142a3802b010a1b5c04c86df0d224f9c145932480571b5c29b86df0d560242002c5470dae1b7c04285470a4610e434786910d1214e4002844908e611bc23b9325293e1c0c1598a350cfe511c262802b0cea18548ae80611f8e40e48148fe5204a07f4071917080c301847fa8f251fe23f0420c871b24650186030807f0c563cd203fc1fd00fe1d2c3b09171255a3d1a03fcb9f170e10649198f3880c33f7c7ea8fd108aa3fea015c68d0c3622c490c40058d1e34541a6818d0a8e14e498786890d221aa435580850132494409c847308de11dc0519325076a527c381801b005628d4a2392f9098a19fc1d0806125be00147de8fa71f2e3eac3cc8f9880c31aac04640058cea4b7c0548061204240e47788fe5204a100c0a7800480c301848208efd20ee41a47f881c1029e01fc228820080c3036c05980611dce082c7ea40b39df2419482a903d1fda053c22a807f03820802030c0db00c242141058f1080c301643cc84551fea3fa403f806081533db47af8f511ec21e647a940998a8e1b5c36f91ef11962cd409081250d22232c2ac82ad069e02641ac88c50cfe11cc237831f01520e0c0598615273d02ce65580a7018602cc17291cf15f904961439324824304842a393690a7104868f78090823b00240064095829a014c08e8094823f05340298095820e025208ec04725f904660f7837d04fe0332043c119010e544c1948331186e011c57341198012014c08c811b856a02d408b411980a6002465980090c7a18d459281011981045e00482b51269021e043819d022e021c004800d06524bf2043c117010e002406e808e812b00244458094822f041c029411384ba079c34b828c810f1964029c08700a504460048226820b002416d40eb8efe4c9205ec05300122494111891c807f00fc004856c807f18d418b803f065a0c5c075803f8c6a02f401f8af1017a0c5c31a8007062102f631680470fed00fe05e8635020a011c7d489190c6a00fc58a4105820e0c5c18a40bd8c6a02f405ac047016902f631a808e81070dec1f586c70efe0e8405e808281ff15e43d382d30de903f62d08cd280c31fac2f5875e808300cc030400f81da01040b1800f008e04da077cf6b1ed21b7a071c5f70831037e00482230621035e3cf834920f10326081807c81870bfc75b40bd8efe0fac3fd811f040a13241d040bb80121cfa05ac009096902ce35f86b71985021e0238086816300240eb40af8af2153434786890a761e9c37a82d307f602647d882ac807f158433b803e811f002449a406580121f2a008c71b011d001622a85cd00ca45c400880050f1a0f9a04fc00909d9027604e8beb001231e41958da8813b011c552409594fa357c5334093801229aa046c009273d022615b911a810f00241194071801201a615a80a680a7002439440358012029a00ec0090c09003665e862f1965002642a801d028200340238009020e014a00ec00d008e0024003801d23aa03fc577803515a22bc40e98aee803b0034177801d1f1e011c004805395de0f94478401d820e0036006800900a6002400683ad28b20072021c60f09fd0076006800900a60074021839d06f2049499288e101264c9a029ce4115dd010e006838e807f13c42934021840e027a006c00d001201a4010803f001a0024034807100a600d4006800912720e8c1ce945903ca0d641bc80cd008604841ee881d08b2157c4868987066e30aa038c00900e200340a0893f0745014e029800d003a00240348009073a049405084b680a7014c0048071801a01a60a08332802f005c7b94053803a003400483a3073a4bb46888c41028228c41ac81cb0112266a010c00d0282087c004823b001218b43d78996802f47148df400d801a005c0298035001200840388069010e02d44e240878b9214ac27a835f2106203440587ad226e1edca2e81430d52152c28b80fd21d60f6c04a94171b3e190433680b280d3003423980168043003401f801780a600d4004806900e2008435984f10da620343d6808d0b92021c4e2809d1192083c00b945d09650276004805300e21acc01a84f10da620543df86310c4235c2046c0530012003403480710d6600d401084f10da6202c3db880d0f5a007404389c50d8e189c17b80b3119214ac77980171222)))) (q (q (ReplayFast.packedGroup 6 0x3f681086ab019719e408240b1813a1aac346868901524144140840720b207c4028c3a30195005635486ab00a23ab400a8efd016209dc14b83d30d56008c21c84450211005600a80fd00a23ab436e868d0d121aa4355809d07a621940928281058a032a092c6ab1e1a4f8c162812c81fb185c02b8f0c802b1aa41e986ab002a02c413b829700a23ab4011868d0d1210e422280d1013a3cac20380fd1e7a097c30b828103e23c942e28f1d07321c4a058c0512455024605880158d5608ac00a868d0d12002404680f10126212c1628aef0c3a02442f8812481631aa4355812f07460e7407380b10012215409a825f04060b3c12d8ec727c504d6058868d0d1209b409a845b050104d607881339f521a12058c3c10dba117c058813128a20b12098c6a90d5604be010890f078e0272058c0f101623ea424040b18d521aac010890f079202c2096c1050c160082084c0d11e6902a602d8109015104ae208840d20c1046682c840f2119045e01980311f9d044e07e881f015e0426084924b1df9042620084091df103f67a18f3508123b6a07cca4f1fb103de1d5834a80571b743558f0d1f7242340a7802b01dd03c63558099804602640ce40d78d562d0a065c021018b18d408240ab8abe122c819409d853201c4062408381aa0a8c16e400b813a03c400583c7000e01f40328ea902064cc431a8ed30012008ca8a8cbd033a347417481890a92030c10c80ab0d7e2e9406584130106035c74840f180ca38f204ec009000e01f4032935a812f140409640818a9e2274646406580120192006c00d082e1b1c9938065807e029a006c007001a00fc0388064801b003499386892911003636280970d86030c04086c70d5a027400681a2813b309c70b80f10139003636180c3015603dc363800c815716b405540f7812e0ba43628c270d86030c36087a90016194470d93711d0903c664e8e5f05d2191204bc00725f90206362939280eb07948d38097225a499201fc113007e001c7d48116807f002415a800b000e06c400482b5000e1604004803f056a221c01d85710da500fe01f8009185e001c12a856e807f001c08b8075007e1854040403f801201d42fd8fa9117e0ad448183a32962046446d81cb02aa438c01f8559090a3a7203ac5fb0c2e04c47d48009056a215403a883101ed01d600380750016545415a8887073a0d6407881c7000e01d40059515056a221c1ce835901e20cac64f8cad21ba202c3ba812b13bd03c65dd8c2b13ae4c545e5850705da05e48d986d28107232c1ce94b10dda111a03ac0070daa01d40848583022604cc04186a9105604bc37580fd0cb6198427e887901e203e2097c1090b0601d496282b5023204cc9d492c5056a01d400385810212160c96282b511b61b4c40a87bf23d5020e09981090b061564a8a8075000e00ec0978083056a236c1d591a30b0104be5b081330212151c08995150b0a04e443280070b0600d403a948902fe04dc33080fd074207a409a851b025e3d9209cc8cb02fe04dc33086631fae485c4fa41378de611dca334133917e04c4a5881090b0a51a2089c00728b2045a084c1132a2a04cc06b9087056a0cac0848cae81af151c8c584d901ad044e0999087056a5454003886b026e151c8c580d78d1e1a24089853b0dea1bc4a338fd701ae3ec209bd087056a001c8694133a10e001c3f34131800e045a097c8d70c6625ca079c0f307260e5487a412d8a0e4c5a087c68d021d00a601486f8825300a4303411d80524d32080c029242903f623586ef0b1d036e0858643061502fe7628a311d3e096468840b5820e024a051c009065629ca048c26d0122040418680da8123041c13681011f5200241d181cb045a024435880db0c060c6204ac0bf14cd0206003809280a70e74046404b80420f1c48740298012014c0258029066a217c023883a80a700a4197804b8096041c0048029056a21ec19588688097012c4308047107d012e0148009065621da021c047004500a6460862f1199008e011832906620252011c023066e0472011c14d01320252010c06501fa310200cc019000e00240348021014e023c01180428043006400391c30131006610780070012014c010802311020062011c6c528ae0ddc2c1943506a61f040f491cc8033014c2898021003212ec99340198a261b5424780190046009c17e8029053a179c2a2873c8043014c36286d5091e1aa401080090a26028c15680810976012c0ed852e8097020436280070daa1aa4a6b804b2225028e362848f0d5213aa021c6c5091e1aa427586d5166a010a029c6d500a62cd4362848f0d525454275804380860e8a044c0d9056e46440444035816a028c7d48034816b02d400481ea823304a428380c481ef002c2838128816b011c05180b501ee046205ac04704e5028e05180b5013104a69b180c4824b030c00482b5003904860048cb2800710cc00140db81b6002454d8a7b065e2bea08cc00914e103f60048f548083103402040df81ce03f2049c0df0125044e2a3827c822300240ff410d80120d0207fc0091955038e00484d681b7041c0888afa8197122c82d84ae818b032c0628bf08197011c55540c5801231f41958dc8816700240cf409180120912043c365292501d6059882f012201d404386c706fd021e41780870a86043403a85790dea03fc004838711a6) (q (ReplayFast.packedGroup 6 0x400a803108e600cc84684dd002a19f400084730d521b7443284670d123efc30a858f026e03ac0ab40338d52134428c40318d5202741e18065081e00cc0008011002a19d406f8037211a3ecc33e8031212100de23384d12019004604e8001002a19d4354801107a602a401180330806409406f867d1f5641dc018c2bb0435008e04e86a907a6008c0548001002a19d481080df0b3e334c33e8fa701c2419479982bb076d0046008809d00461aa4000802d8b3e00b2008c43900021aa4355801120da40942cf84450a423cd40a680d1052e0a8c17d8fd08023005423986a90dba219402e809d08120044000802d89a61462008c4390002005436e868f205a4234239843d088a036483d8f3d005a00c48a98523000a12e420c8197002100c600a867d212211dc000845d0d121a44032813701d61bcc1c18157047a18547fc802f8b9a030a011c279081a101c82840018062005433a86ab004603c442a805100020e447d483610746078416281690cfe00dc30a805f005e00ac848902d0576014a02fc6a91ebe3d948ae81df272500de35486ab012626e4a1880951ec9000635586a9121e0054018805101e2027400083d3006e2cac0b08059a0b23d7c009c4e9002500de810905d01e21b7435486ab1f4e070c1cc80371ebe05942d480ff20b100de355802100460024354802f061e065c01b4001802a00c402880f10dba1aa4355868f08e603fc0009031204240b499c805d087a11140b48539205206f408681910a4a3df2000c6a90d56005423980ff08ee00c402880f10046016400080ed02ca41648448fb3088a30940e183991e7a065c35a400180621aac01180f1002a014423b84730d5203fc02c8855264a017c0178001088a3d7a02fc2b30d56008403886a90cea1b7410d8fa71e9a111431781bd0191016606c84391656058482c8f6503ee1114017926d032e288479e4051826200cc42a80f10d56008c33a8391074607a4162816900a2014c15982bb019a1fb459b909080a30144816405381b2017a025c6a90d56012a028c40d0139010677886a90d56010426280131dbe03b4a418fe71db60ac477382a30a060272020c6a9058100c678486dd0d5603c40188f05008213140098edf06c2058477185a90b2a02ca020c0091e1201044f38ede808300c478280090026052c263802522963bf2018c0f102ca05a41d18030806f037447d40318d560084354890f0ee63b7c36e809d00e20f1c47d8ef9114206f2015c6a9002613149c9402980520b5c08240298d5603f46ba4015805217ec00a826f0ea900a60148015013a00ac01886170c3a171401b8f0500823be41ff82a51df901067738f051de21b7435483d3088a10e443282b11db6013c919846d08ea1c7c7b180cd0a1e0b3c7744037802a00ac018861d0c2e0a9404e86a90d56018c033805880633c347ee908d007a019a015c02b0d560142015c6a9005500a63548037005200ae2d381690a4100a60148f0d0c3a0054015826507423bc478686ab0bb2032c78840298d56014c078809d008200c401b802b002a1a440a692cd02d205941ce82a5088201dc0538079080640f481090651f4e07040144079873a1aac0798f6106122f8a03bc0150d520f4c22282b11725010601b802b002a1aa47e38fdd1f96187415c809d054a3f442018fcf07a610f42228fd51e421134078814d02d201e40e08f96806f010400a86a90d56027403180371e0a0166816906d080641641e9844508723cf4151802301a100de04e80150d52019c7788ef51dfa0ae402c83ff1df20f4c21e844508723c0476d844d006e035415180b70382072477187251e11019e04e86a9081a101c828902507a6111421c82b11e6a0a8c068814d0a05018e7738fd1080e3f62020c02b002a0104152861c80ab3bc42069020809f0274354809714490106786908d007b116c36e809d0256241c75684c5009e004c077402b802a00f402086171e1a40d47ee904b212a036415c803103920274015908d00aa04ac8ae90728057169c01584d529fd00ae7dc8f0d002a3f7401890730056040202ac40708a60472020c47b002a010415880e1088a0274241861708b602ba020c4390d1200f437a86dd0d1601040318061058600f400a84830c2e033c0708f0d206a3f7482590951e86426c02a803105720724151932080c701040338689007a1bd43348041002a0a4424180cf01ce038430b8f0d206a412c84d90951f7201dc02a82b90392115c0584041887200f400a844b08b6027430b81131e1a40d47ee904b212a00b406a82a300aa0ae40e480b6807b005436e86890d221aa4355868f08ba00f406080c7214a0abc890884f14824b9404080a5011500f63928617206a3c3400a8fdd01b2412c03d9061007a1aac7dc83a10202010438b9261010601fa020c06300823f0c08c4083a06a412c1cb82b90526020c80c8f430592038405c4101838240d415c80d920e602a4031811d0e2e11542269261213642041499205203103f610c8be2807b045c77c803d1dcd01ee8ae8617002a3f7482590730e4a00ae7868031206a0ae436e86a91f720704015844d210234a41d7843d1e860f5403d80ee80573c3481a80d9023a00ac09440b1872e0402015c4070055024658e8d90802b1aac04880f1002a3be404e80b108b604cc08280210c16418407e824120c9) (ReplayFast.packedGroup 6 0xff432a809b014206a42c68002800300040198d75001a3ea401b4001801a0c0c04c8019001e3a7c0008ec5002e397c2b080051a2200cc6ba80091966021c25280bf02ea209c0f089230f7e03dc2cb4019802e397c74f800d000a34440008ec5006228c45c68e2f1f2a0d940904017800200140048cb3002e02fc007802d000200246598017000a02fc0078aef003210bc24b8d111d8a0d9435d8e9f006635d48e793550ab2008a00cc497098a053400285450f922dac25e8f7f06e204541ed8a6908862c4410e82b0802f001468880011d8a32cc1b286bb1d3e003417580312386003c71780ab239620843bb88af0c4a3af2006c03d18810016002803b007a00cc6ba8fa918820034518800f006635d40008ec51d3e00d4717810b0746072c2178016801b00040138011005d00169938005043d0006010821f003e001c04c809d1882545468882eb1d7a000472f88c3073a0034a588446801b003436185450a96030c0078e9f0b621942000c8c303560004a8a8d11003201d425b4019800e31045188001001e230c0d582eb02f200ac2be8633172e006400f8e2f085e155c09380da8057001c62082eb0002003c84390e5204e32cc06183590d7e16c492a86330ef22e5c3e78019091638ba000c3bf0d8a001c36a8031092e160c128832121ca00ac45d8001202900ee00d819c805f3b1474f803b0db237f4017800f165e38bca31809c807b011c577403b8b2615642b087531e52397a01bc303013100d68da932680670e44010c0bb008e0082000c001060100c60008f84805f0004a46402d80023d3a015c00101f500a60009146804f00047154025800244f200fc0012315007600086de8037010c08f40138026029a00ad1d9002d004e00a8013065610b200ac013056a041c04e80150036007408d801f0a0e4d0200fc03f056a274415a803f0656329c644801f0ab215842af8c99001e125c011c0e9073a52c43968e8908b2150200fc6370a4e05dc04f401d8002006c00a8013056a00fc04e80b5003a025c4e886af003e008c1d18177073a072c1ac8f9b23ee15642af8641001e00e421f80490099008e0838013056a038c31693c6803f0ad49a0401d856a00540099341056a041c04e8507003a1abc5c6800f0abe46f404f83a302ee0da200ec03f056a2744009401b820e0ad4a2c808e802b041c15a801480270ad408392eb020e0ad4009948e802b3ea40474013813a041c05a8013007e0ad4621803b00fa0e740918359271a30ea009c50d0a0e02f47d49314801f118c004800f00260ad464f40138026011c00482b5191d004e051810714b9004600093f8801f0434007804715bd003e0838009008e2a4a000c0f1013a003c00086a90d560054008801f0096243c0098026802b03c404e8001002a0074957804a802b0004072800f002a1a3434486a9003601cc39385f10cfe024402b80c32136019417a401b9a0e00048f686a907a60114072809d001e0ac4012801b009e40942398405004640d2012c09d001e005400086a91fbe3f442028fdd0046098437f84731f82025c017401d81e20274007801500021aac828840520c2008c0128fa9011a098430a8fed003a1734832402581e2003c00086a90d5600ac07f90751ebd006e00480f1001e1aa435583d31a0e0ac40278fa908e6029c01480d6801f000400d8015004a19fc00080e50d52003c38486ab205a3f647b2800901e20c240b38fb307460e64010806917c500960008025013a008c00880f102ce05ac1d1804b20b10096000801b002a000434686890d564244816908d00ae19ec2f785f1002201cc82c8fd90b7e027a011c01500021a2430e8261021d0056000805b0d521aac078809d002a3ea40258021121e008c03285010222183484188130f2a1052011c0f10002058c078800102d60054078802503c61b740db86ab0d523ea448780230002023403680090d1616a44628fc501ea1c0c2ba80610e19009607880151f52009407886ab002a3ea401084730189009e0b18f5e804b000407886ab011a01ac354890f013a012c1e98cc71e6600947d39173230a0162012d021000203c4355808d00d61aa41cc88fb13fa3d7c0cd8fa11f05008e35486ab25ca020430983a8802b0054000801b82d603c200ac0f100021aa43558015255e03fa00ac6ab002a01c400f8020802b005400d801f81e24abc000401b813a1aa402588a120b100560788001002a01b4035809d0d1a1a2435486ab1e7a006c158927100e6423400f804b00424164300881b0bea030a00fc0f100025164a57401ba05a002400086ab00363f641518b1301ae0c241d191851ec9006e04e86a90d5609dc11883d9003e4164162804a802b000435486ab2382034c04982b1286203e2008c0010d525292000c001002a19d4355809d002200b420684110046119c01e84dd116222cc1fa873300aa1854013802500363fb4677803502963f3c5338aef062e086404440238062004404e802d081a005423980228063004404e802d080e000401586a912aa4e4c35584dd00623d82016c011002a1aa43558041005a11cc0158edf00630d8407f402d8022027400086a907a63be41ff83c31dfa137401a401180021aa4008802d1e0900460008011006200cc4589058806700042cf80328063004400086a9006240b4268859f0a3100c6008809d081e))) (q (ReplayFast.packedGroup 3 0x449c28ea9013a003c0098003165e00a4a358e3c8023041c7d480988017001400b800f000e3b5c00586591d524e140088e07013a518c5ed8e3c80230044005c0050db2005c00780071dae006c0128ea90016006471e93310029002e002800b00fa0064081401b800a4c9a00cc0050069005e00286d7000200742a38ca280270014588400b800a011c57b4007800a000400386d5264e004c012800a8027001459a9326800f0014003807d0012006c65e819d064e51646bf400d947e096404240058012004a001d459000a069c0014005a8b2000c465806f073a39f405680388007002436b800f0daa1b6432c83a3073a) (q (ReplayFast.packedGroup 1 0x341938007008e01f2000c005000100360028d7e8017001465e4007800a2bda001c0050016347400b800f000e3b5c0088ea9001a00140038ed7002e) (ReplayFast.packedGroup 0 0x1862f0001000e004800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39828 : (runProg 6 (evenMask 217) (s39828,get4 s39828 0) p39828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h54 h64 h75 h79 h88 h94 h100 h104 h114 h117 h124 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s39828 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z6442,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4992 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z5365,Z1821,Z1821⟩,⟨Z2669,(R Z5743 u117 117),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4364 u124 124),Z6666,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,(R Z5102 u20 20),Z1047,Z1047⟩,⟨(R u104 Z2080 104),(R (R Z5450 u100 100) u117 117),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2939 57),(R (R Z5824 u114 114) u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,Z4774,Z7477,Z450⟩,⟨Z1282,(R Z5196 u100 100),Z1282,Z1282⟩,⟨Z2256,(R Z5564 u124 124),Z2256,Z2256⟩,⟨Z3321,Z6006,Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4874 u124 124),Z621,Z621⟩,⟨Z1592,Z5287,Z1592,Z1592⟩,⟨Z2438,(R Z5649 u117 117),Z2438,Z2438⟩,⟨Z3606,Z6260,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z6502 u88 88),(R u65 Z30 65)⟩,⟨Z895,Z5031,Z895,Z895⟩,⟨Z1893,Z5385,Z1893,Z1893⟩,⟨(R u54 Z2722 54),(R Z5770 u117 117),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z293,(R Z4504 u100 100),Z6852,Z293⟩,⟨(R u54 Z1083 54),(R (R Z5127 u20 20) u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2131,(R Z5484 u117 117),Z2131,Z2131⟩,⟨(R u121 Z2961 121),(R Z5842 u114 114),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z479,(R Z4795 u117 117),Z7814,Z479⟩,⟨(R u75 Z1386 75),Z5217,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5584 u124 124),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3382,Z6046,Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4898 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5306,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u104 Z2489 104),(R Z5672 u100 100),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3663,(R Z6306 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4160 u20 20),Z6574,(R u65 Z63 65)⟩,⟨Z943,(R Z5053 u117 117),Z943,Z943⟩,⟨(R u104 Z1954 104),(R (R Z5406 u114 114) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2825,(R Z5786 u124 124),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4687 u114 114) u124 124),Z6894,(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5148 u20 20),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R Z5506 u124 124),Z2187,Z2187⟩,⟨(R u57 Z3034 57),(R (R Z5860 u114 114) u124 124),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u75 Z529 75),Z4829,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1461,(R Z5243 u117 117),Z1461,Z1461⟩,⟨Z2347,(R Z5602 u114 114),Z2347,Z2347⟩,⟨Z3471,Z6092,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R Z4925 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5324,Z1712,Z1712⟩,⟨(R u54 Z2579 54),(R Z5692 u100 100),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3733,Z6350,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,Z4263,Z6622,Z163⟩,⟨Z1006,(R (R Z5082 u20 20) u114 114),Z1006,Z1006⟩,⟨(R u71 Z2016 71),(R Z5431 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2859,(R Z5806 u114 114),Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4752 u20 20),Z7032,(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1205 u20 20),(R Z5171 u20 20),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u75 Z2235 75),(R Z5529 u100 100),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3211,Z5968,Z3211,Z3211⟩⟩,⟨⟨(R u75 Z573 75),(R Z4848 u100 100),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1563,(R Z5264 u117 117),Z1563,Z1563⟩,⟨Z2407,(R Z5626 u114 114),Z2407,Z2407⟩,⟨Z3546,Z6142,Z3546,Z3546⟩⟩,⟨⟨Z796,(R Z4962 u117 117),Z796,Z796⟩,⟨Z1773,Z5349,Z1773,Z1773⟩,⟨Z2651,(R Z5711 u114 114),Z2651,Z2651⟩,⟨Z3775,Z6400,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R Z6452 u88 88),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z4998 u100 100) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z5370,Z1828,Z1828⟩,⟨Z2677,(R Z5750 u124 124),Z2677,Z2677⟩⟩,⟨⟨Z247,(R Z4405 u117 117),Z6690,Z247⟩,⟨Z1054,(R (R Z5111 u20 20) u117 117),Z1054,Z1054⟩,⟨(R u57 Z2086 57),(R Z5458 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2949 121),(R Z5828 u117 117),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z458,(R Z4780 u117 117),Z7628,Z458⟩,⟨(R u28 Z1302 28),Z5201,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2260,Z5571,Z2260,Z2260⟩,⟨Z3328,Z6018,Z3328,Z3328⟩⟩,⟨⟨Z632,(R Z4879 u117 117),Z632,Z632⟩,⟨(R Z1602 u79 79),(R Z5292 u114 114),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R Z2449 u79 79),(R Z5656 u100 100),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3613,Z6268,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3976,(R Z6510 u88 88),(R (R u65 Z34 65) u67 67)⟩,⟨Z907,(R Z5038 u117 117),Z907,Z907⟩,⟨Z1899,Z5390,Z1899,Z1899⟩,⟨Z2735,(R Z5774 u114 114),Z2735,Z2735⟩⟩,⟨⟨Z297,(R Z4575 u117 117),Z6865,Z297⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5131 u20 20) u100 100),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2151,(R Z5490 u117 117),Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z5848 u117 117) u124 124),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z483,Z4800,Z7851,Z483⟩,⟨(R u28 Z1397 28),(R Z5223 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5588 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,Z6056,Z3388,Z3388⟩⟩,⟨⟨Z680,(R Z4903 u124 124),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5310 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u128 128),(R (R Z5678 u100 100) u124 124),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3670,Z6320,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4187 u20 20),Z6592,(R u65 Z67 65)⟩,⟨Z950,(R (R Z5067 u20 20) u114 114),Z950,Z950⟩,⟨(R Z1975 u118 118),(R Z5410 u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2830,Z5793,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z326 71),(R Z4709 u117 117),Z6899,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5155 u20 20) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,Z5512,Z2210,Z2210⟩,⟨(R u121 Z3058 121),(R (R Z5864 u117 117) u124 124),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),Z4835,(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5249 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z5608,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z6100,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),Z4929,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5332,Z1729,Z1729⟩,⟨Z2620,(R (R (R Z5696 u100 100) u114 114) u124 124),Z2620,Z2620⟩,⟨Z3739,(R Z6360 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z179,(R Z4291 u114 114),Z6630,Z179⟩,⟨(R Z1019 u88 88),(R Z5087 u20 20),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u71 Z2022 71),Z5436,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2872 u117 117),Z5810,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z387,(R Z4757 u20 20),Z7103,Z387⟩,⟨(R u57 Z1239 57),(R (R Z5178 u20 20) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2244,Z5533,Z2244,Z2244⟩,⟨(R (R Z3234 u61 61) u64 64),Z5978,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u75 Z579 75),(R Z4857 u124 124),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1575,(R Z5271 u114 114),Z1575,Z1575⟩,⟨Z2417,(R Z5632 u114 114),Z2417,Z2417⟩,⟨Z3563,Z6162,Z3563,Z3563⟩⟩,⟨⟨Z801,Z4968,Z801,Z801⟩,⟨Z1789,(R Z5353 u100 100),Z1789,Z1789⟩,⟨Z2657,(R Z5719 u114 114),Z2657,Z2657⟩,⟨Z3793,Z6414,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,Z6468,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5006 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,Z5375,Z1838,Z1838⟩,⟨(R Z2689 u20 20),Z5756,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z270,Z4428,Z6698,Z270⟩,⟨(R Z1073 u117 117),(R Z5118 u20 20),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2115 121),(R Z5467 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),(R (R Z5833 u117 117) u124 124),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z467,(R Z4787 u100 100),(R Z7698 u88 88),Z467⟩,⟨(R (R Z1337 u92 92) u94 94),Z5205,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2269,(R (R Z5575 u114 114) u124 124),Z2269,Z2269⟩,⟨Z3352,Z6026,Z3352,Z3352⟩⟩,⟨⟨(R Z647 u79 79),(R Z4887 u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1606,(R Z5298 u114 114),Z1606,Z1606⟩,⟨(R Z2453 u79 79),(R (R Z5661 u100 100) u124 124),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3642,Z6288,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4069,(R Z6522 u88 88),(R u1 Z38 1)⟩,⟨(R Z915 u114 114),(R (R Z5045 u114 114) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1920 u117 117),Z5396,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5778 u114 114),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4633 u117 117),Z6885,(R u7 Z306 7)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z5135 u20 20) u100 100),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5496 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z5852 u124 124),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,(R Z4807 u114 114),Z487,Z487⟩,⟨(R u28 Z1404 28),Z5230,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2330,(R (R Z5592 u100 100) u114 114),Z2330,Z2330⟩,⟨Z3446,Z6068,Z3446,Z3446⟩⟩,⟨⟨Z691,(R (R Z4909 u20 20) u100 100),Z691,Z691⟩,⟨(R u65 Z1694 65),Z5316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R (R Z5683 u100 100) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,Z6328,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4221,Z6602,(R u65 Z71 65)⟩,⟨Z961,(R Z5073 u20 20),Z961,Z961⟩,⟨(R u7 Z1993 7),(R Z5414 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,(R Z5798 u117 117),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z335 7),(R Z4719 u117 117),Z6929,(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z5159 u20 20) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,(R Z5517 u117 117),Z2220,Z2220⟩,⟨(R u28 Z3091 28),(R Z5868 u124 124),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4839 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1496 u94 94),(R Z5253 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),(R Z5615 u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6114,Z3505,Z3505⟩⟩,⟨⟨Z771,(R Z4933 u117 117),Z771,Z771⟩,⟨Z1756,Z5341,Z1756,Z1756⟩,⟨Z2635,(R (R Z5700 u100 100) u124 124),Z2635,Z2635⟩,⟨Z3753,Z6374,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4300 u117 117),Z6644,(R (R Z189 u67 67) u100 100)⟩,⟨Z1023,(R Z5093 u20 20),Z1023,Z1023⟩,⟨(R u104 Z2064 104),Z5440,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2876,(R Z5814 u124 124),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4762 u20 20) u114 114),Z7168,(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R Z5182 u20 20) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,Z5544,Z2248,Z2248⟩,⟨(R Z3258 u128 128),(R Z5986 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z590,(R Z4862 u114 114),Z590,Z590⟩,⟨Z1579,Z5277,Z1579,Z1579⟩,⟨Z2426,(R (R Z5639 u114 114) u117 117),Z2426,Z2426⟩,⟨Z3583,Z6234,Z3583,Z3583⟩⟩,⟨⟨(R Z805 u79 79),Z4978,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1805,(R (R Z5357 u100 100) u114 114),Z1805,Z1805⟩,⟨Z2661,(R Z5732 u114 114),Z2661,Z2661⟩,⟨Z3806,Z6422,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,Z6486,(R u65 Z22 65)⟩,⟨Z882,Z5018,Z882,Z882⟩,⟨Z1874,(R Z5380 u124 124),Z1874,Z1874⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z5764 u117 117),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨Z289,(R Z4456 u117 117),Z6708,Z289⟩,⟨Z1077,(R (R Z5123 u20 20) u117 117),Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R Z5475 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),(R Z5838 u114 114),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4791,Z7799,Z473⟩,⟨(R u28 Z1346 28),Z5211,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5580,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3359,Z6038,Z3359,Z3359⟩⟩,⟨⟨Z653,(R Z4891 u114 114),Z653,Z653⟩,⟨(R u28 Z1623 28),(R Z5302 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5668 u100 100) u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3649,Z6298,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4116 u124 124),(R Z6530 u88 88),(R u1 Z42 1)⟩,⟨Z935,(R Z5049 u124 124),Z935,Z935⟩,⟨Z1924,Z5402,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2787 54) 62),Z5782,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4675 u114 114),Z6889,(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z5142 u20 20) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z5501 u124 124),Z2177,Z2177⟩,⟨(R u57 Z3030 57),(R Z5856 u114 114),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,(R Z4822 u117 117),Z491,Z491⟩,⟨(R u28 Z1413 28),Z5239,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2342,(R (R Z5596 u100 100) u124 124),Z2342,Z2342⟩,⟨Z3454,Z6078,Z3454,Z3454⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4919 u20 20) u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),Z5320,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2561 54),(R (R Z5687 u100 100) u114 114),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3718,Z6342,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4240 u117 117),Z6614,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u67 67),(R Z5078 u20 20),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5423,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2851,(R Z5802 u114 114),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z340 7),(R Z4745 u114 114),Z6976,(R u7 Z340 7)⟩,⟨Z1198,(R (R Z5166 u20 20) u114 114),Z1198,Z1198⟩,⟨(R u75 Z2230 75),(R Z5524 u100 100),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z5872 u124 124),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4844 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1553,(R Z5257 u100 100),Z1553,Z1553⟩,⟨Z2401,Z5620,Z2401,Z2401⟩,⟨Z3521,(R Z6126 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z779,(R Z4948 u117 117),Z779,Z779⟩,⟨(R (R Z1762 u100 100) u114 114),Z5345,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2646,(R (R Z5704 u100 100) u117 117),Z2646,Z2646⟩,⟨Z3759,Z6386,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4320,Z6652,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R (R Z5098 u20 20) u117 117),Z1038,Z1038⟩,⟨(R u104 Z2076 104),(R Z5445 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u54 Z2882 54),(R Z5819 u117 117),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4767 u20 20),Z7454,(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1276 121),(R (R Z5189 u20 20) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,(R Z5553 u114 114),Z2252,Z2252⟩,⟨Z3263,Z5998,Z3263,Z3263⟩⟩,⟨⟨Z609,Z4868,Z609,Z609⟩,⟨Z1584,(R Z5281 u117 117),Z1584,Z1584⟩,⟨Z2430,(R Z5643 u117 117),Z2430,Z2430⟩,⟨Z3593,Z6244,Z3593,Z3593⟩⟩,⟨⟨(R Z809 u79 79),(R Z4985 u114 114),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5361 u100 100) u124 124),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2665,(R (R Z5739 u114 114) u117 117),Z2665,Z2665⟩,⟨Z3823,Z6434,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,Z6444,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4994 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z5366,Z1822,Z1822⟩,⟨Z2671,Z5746,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4369,Z6668,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R (R Z5103 u20 20) u100 100),Z1049,Z1049⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5451 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u57 Z2945 57),(R Z5825 u114 114),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,Z4776,Z7484,Z452⟩,⟨Z1288,Z5197,Z1288,Z1288⟩,⟨Z2257,Z5565,Z2257,Z2257⟩,⟨Z3322,Z6008,Z3322,Z3322⟩⟩,⟨⟨Z623,Z4875,Z623,Z623⟩,⟨Z1594,(R Z5288 u117 117),Z1594,Z1594⟩,⟨Z2439,(R Z5650 u124 124),Z2439,Z2439⟩,⟨Z3609,Z6262,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R Z6504 u88 88),(R u65 Z31 65)⟩,⟨Z901,(R Z5032 u117 117),Z901,Z901⟩,⟨Z1894,(R Z5386 u117 117),Z1894,Z1894⟩,⟨(R u54 Z2723 54),Z5771,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z294,Z4536,Z6856,Z294⟩,⟨Z1088,(R (R Z5128 u20 20) u100 100),Z1088,Z1088⟩,⟨Z2136,(R Z5486 u124 124),Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z5844,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z480,Z4796,Z7827,Z480⟩,⟨(R u75 Z1387 75),(R Z5218 u117 117),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2295,Z5585,Z2295,Z2295⟩,⟨Z3384,Z6048,Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4899 u117 117) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5307 u117 117),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u104 Z2491 104),(R Z5673 u100 100),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3665,(R Z6308 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4168 u20 20) u114 114),Z6576,(R u65 Z64 65)⟩,⟨Z945,(R Z5054 u124 124),Z945,Z945⟩,⟨Z1957,(R Z5407 u114 114),Z1957,Z1957⟩,⟨Z2826,Z5787,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4688 u114 114) u124 124),Z6895,(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5150 u20 20),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,(R Z5508 u124 124),Z2188,Z2188⟩,⟨(R u121 Z3055 121),(R Z5861 u114 114),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u75 Z535 75),(R Z4832 u114 114),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5245 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z5604 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z6094,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),Z4926,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R Z5325 u124 124),Z1723,Z1723⟩,⟨(R Z2584 u58 58),(R (R Z5693 u100 100) u114 114),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3735,Z6352,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4272,Z6624,(R Z164 u20 20)⟩,⟨Z1012,(R (R Z5084 u20 20) u117 117),Z1012,Z1012⟩,⟨(R u71 Z2018 71),Z5432,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2860,(R Z5807 u117 117),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z365 71),(R Z4753 u20 20),Z7059,(R u71 Z365 71)⟩,⟨Z1206,(R (R Z5172 u20 20) u114 114),Z1206,Z1206⟩,⟨Z2236,(R (R Z5530 u100 100) u124 124),Z2236,Z2236⟩,⟨Z3231,Z5970,Z3231,Z3231⟩⟩,⟨⟨(R u75 Z574 75),Z4852,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1565,Z5265,Z1565,Z1565⟩,⟨Z2411,(R Z5628 u117 117),Z2411,Z2411⟩,⟨Z3547,Z6148,Z3547,Z3547⟩⟩,⟨⟨Z797,(R Z4964 u124 124),Z797,Z797⟩,⟨Z1782,(R Z5350 u124 124),Z1782,Z1782⟩,⟨Z2652,Z5714,Z2652,Z2652⟩,⟨Z3776,Z6404,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,Z6460,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4999 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R Z5371 u124 124),Z1832,Z1832⟩,⟨Z2678,Z5751,Z2678,Z2678⟩⟩,⟨⟨Z267,(R Z4407 u117 117),Z6692,Z267⟩,⟨Z1060,(R Z5114 u20 20),Z1060,Z1060⟩,⟨(R u57 Z2089 57),(R Z5460 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2950 121),Z5829,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,(R Z4782 u124 124),(R Z7641 u88 88),Z459⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5202 u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2261,(R Z5572 u114 114),Z2261,Z2261⟩,⟨Z3337,Z6020,Z3337,Z3337⟩⟩,⟨⟨Z635,Z4882,Z635,Z635⟩,⟨(R Z1603 u79 79),Z5293,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2450 u79 79),(R (R Z5657 u100 100) u114 114),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3620,Z6272,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3988,(R Z6512 u88 88),Z35⟩,⟨(R Z912 u114 114),(R Z5042 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1902,(R Z5391 u114 114),Z1902,Z1902⟩,⟨(R Z2745 u61 61),(R (R Z5775 u114 114) u117 117),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z298,(R Z4584 u124 124),Z6867,Z298⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z5132 u20 20) u100 100) u114 114),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5492 u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5849 u117 117),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z484,(R Z4801 u100 100),Z484,Z484⟩,⟨(R u28 Z1398 28),Z5227,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5589 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,(R Z6058 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z682,(R Z4904 u20 20),Z682,Z682⟩,⟨(R u1 Z1672 1),Z5311,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R Z5679 u100 100),Z2507,Z2507⟩,⟨Z3707,Z6322,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4197,Z6594,(R u65 Z68 65)⟩,⟨Z952,(R Z5068 u20 20),Z952,Z952⟩,⟨Z1977,Z5411,Z1977,Z1977⟩,⟨Z2833,(R Z5794 u124 124),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z332 71),(R Z4712 u117 117),Z6900,(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5156 u20 20),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u11 11),Z5513,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u121 Z3059 121),(R Z5865 u117 117),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R Z4836 u124 124),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨Z1484,(R Z5250 u100 100),Z1484,Z1484⟩,⟨(R u126 Z2386 126),Z5610,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6108,Z3500,Z3500⟩⟩,⟨⟨Z758,Z4930,Z758,Z758⟩,⟨Z1734,(R Z5334 u114 114),Z1734,Z1734⟩,⟨Z2623,(R (R Z5697 u100 100) u114 114),Z2623,Z2623⟩,⟨Z3741,Z6366,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z181,(R Z4292 u114 114),Z6632,Z181⟩,⟨(R Z1020 u92 92),(R Z5089 u20 20),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2023 71),(R Z5437 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2873 u117 117),(R Z5811 u117 117),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4758 u20 20),Z7106,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5179 u20 20) u114 114) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z5534,Z2245,Z2245⟩,⟨Z3254,Z5980,Z3254,Z3254⟩⟩,⟨⟨(R u75 Z581 75),Z4858,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1576,(R Z5273 u117 117),Z1576,Z1576⟩,⟨Z2420,(R Z5634 u117 117),Z2420,Z2420⟩,⟨Z3564,Z6164,Z3564,Z3564⟩⟩,⟨⟨Z802,Z4971,Z802,Z802⟩,⟨Z1790,(R Z5354 u100 100),Z1790,Z1790⟩,⟨Z2658,Z5724,Z2658,Z2658⟩,⟨Z3799,Z6416,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,Z6472,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5010 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u40 40),(R Z5376 u114 114),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2691 u20 20),(R Z5757 u117 117),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z271,Z4436,Z6700,Z271⟩,⟨(R Z1074 u117 117),(R Z5119 u20 20),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2117 121),(R Z5469 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),(R Z5834 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z469,Z4788,(R Z7701 u88 88),Z469⟩,⟨(R Z1339 u94 94),(R Z5206 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2272,(R Z5576 u114 114),Z2272,Z2272⟩,⟨Z3353,Z6028,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u79 79),Z4888,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u28 Z1611 28),(R (R Z5299 u114 114) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2454,(R Z5663 u100 100),Z2454,Z2454⟩,⟨Z3644,Z6290,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R Z6524 u88 88),(R u1 Z39 1)⟩,⟨(R Z916 u114 114),(R Z5046 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1921 u117 117),(R Z5397 u114 114),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5779 u117 117),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4636 u117 117),Z6886,(R u7 Z308 7)⟩,⟨Z1129,(R (R (R Z5136 u20 20) u100 100) u124 124),Z1129,Z1129⟩,⟨Z2166,(R (R Z5497 u114 114) u124 124),Z2166,Z2166⟩,⟨(R u57 Z3021 57),(R (R Z5853 u114 114) u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z488,(R Z4809 u117 117),Z488,Z488⟩,⟨(R u28 Z1406 28),(R Z5231 u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2332,(R Z5593 u100 100),Z2332,Z2332⟩,⟨Z3447,Z6070,Z3447,Z3447⟩⟩,⟨⟨Z696,(R Z4911 u20 20),Z696,Z696⟩,⟨(R u65 Z1695 65),Z5317,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z5684 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z6334,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z87,Z4224,Z6604,Z87⟩,⟨(R Z964 u67 67),(R Z5075 u20 20),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u7 Z1995 7),(R Z5415 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,Z5799,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),(R Z4731 u124 124),Z6931,(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R Z5161 u20 20) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u75 Z2222 75),(R Z5519 u124 124),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z5869 u117 117) u124 124),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4840 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1497 u94 94),(R (R Z5254 u100 100) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2393 126),Z5616,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z6118,Z3506,Z3506⟩⟩,⟨⟨Z773,(R Z4940 u100 100),Z773,Z773⟩,⟨(R (R Z1759 u100 100) u114 114),Z5342,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2642,(R Z5701 u100 100),Z2642,Z2642⟩,⟨Z3754,Z6376,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R Z4308 u124 124),Z6646,(R (R Z190 u67 67) u100 100)⟩,⟨Z1025,(R Z5094 u20 20),Z1025,Z1025⟩,⟨(R u104 Z2070 104),(R Z5441 u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2877 u117 117),Z5815,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4764 u20 20) u117 117),Z7298,(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5184 u20 20),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2249,(R Z5545 u114 114),Z2249,Z2249⟩,⟨(R Z3259 u128 128),(R Z5988 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4864 u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1580,Z5278,Z1580,Z1580⟩,⟨Z2427,(R Z5640 u114 114),Z2427,Z2427⟩,⟨Z3585,Z6236,Z3585,Z3585⟩⟩,⟨⟨(R Z806 u79 79),(R Z4979 u100 100),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1808,(R Z5358 u100 100),Z1808,Z1808⟩,⟨Z2662,Z5735,Z2662,Z2662⟩,⟨Z3818,Z6424,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z6488,(R u65 Z23 65)⟩,⟨(R Z885 u20 20),Z5022,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,Z5382,Z1879,Z1879⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z5766 u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z290,Z4457,Z6710,Z290⟩,⟨Z1079,(R Z5124 u20 20),Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z5477 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2958 121),(R (R Z5839 u114 114) u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z476,Z4792,Z7801,Z476⟩,⟨(R u75 Z1379 75),Z5214,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2291 u124 124),(R Z5581 u117 117),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3372,Z6040,Z3372,Z3372⟩⟩,⟨⟨Z654,(R (R Z4892 u114 114) u124 124),Z654,Z654⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5303 u117 117),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5669 u100 100),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3651,Z6300,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4131 u20 20),(R Z6532 u88 88),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z5050,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,(R Z5403 u114 114),Z1931,Z1931⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5783 u117 117),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4680 u114 114) u117 117),(R Z6890 u88 88),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5144 u20 20) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,(R Z5503 u117 117),Z2183,Z2183⟩,⟨(R u57 Z3031 57),(R (R Z5857 u114 114) u117 117),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z492,(R Z4826 u100 100),Z492,Z492⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5240,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2344,(R Z5597 u100 100),Z2344,Z2344⟩,⟨Z3456,Z6080,Z3456,Z3456⟩⟩,⟨⟨(R Z703 u94 94),Z4921,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5321 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2566 54),(R (R Z5689 u100 100) u117 117),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3719,Z6344,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4248 u124 124),Z6616,Z141⟩,⟨(R Z969 u67 67),(R Z5079 u20 20),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5425 u114 114),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2856,(R (R Z5803 u114 114) u117 117),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z342 7),(R Z4747 u117 117),Z6980,(R u7 Z342 7)⟩,⟨Z1202,(R Z5167 u20 20),Z1202,Z1202⟩,⟨Z2232,(R Z5525 u100 100),Z2232,Z2232⟩,⟨(R u126 Z3198 126),Z5954,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z564,(R (R Z4845 u100 100) u117 117),Z564,Z564⟩,⟨Z1554,Z5258,Z1554,Z1554⟩,⟨Z2402,(R Z5621 u117 117),Z2402,Z2402⟩,⟨Z3524,(R Z6128 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z782,Z4949,Z782,Z782⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5346 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2647,(R (R Z5705 u100 100) u124 124),Z2647,Z2647⟩,⟨Z3760,Z6392,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4347 u114 114),Z6658,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,(R Z5099 u20 20),Z1041,Z1041⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5447 u100 100),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z2885,Z5820,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z430 65),Z4768,Z7457,(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5190 u20 20) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,Z5558,Z2253,Z2253⟩,⟨Z3318,Z6000,Z3318,Z3318⟩⟩,⟨⟨Z615,Z4869,Z615,Z615⟩,⟨Z1586,Z5284,Z1586,Z1586⟩,⟨Z2432,(R Z5645 u124 124),Z2432,Z2432⟩,⟨Z3594,Z6248,Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z4987 u117 117),Z811,Z811⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5362 u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2666,(R Z5740 u114 114),Z2666,Z2666⟩,⟨Z3824,Z6436,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,Z6446,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4995 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,(R Z5367 u114 114),Z1826,Z1826⟩,⟨Z2672,(R Z5747 u117 117),Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4372,Z6670,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1050,(R Z5107 u20 20),Z1050,Z1050⟩,⟨(R u104 (R Z2082 u100 100) 104),(R (R Z5452 u100 100) u124 124),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u57 Z2947 57),(R (R Z5826 u114 114) u124 124),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z453,(R Z4778 u114 114),Z7510,Z453⟩,⟨(R u28 Z1290 28),Z5198,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2258,(R Z5566 u114 114),Z2258,Z2258⟩,⟨Z3324,Z6014,Z3324,Z3324⟩⟩,⟨⟨Z625,Z4876,Z625,Z625⟩,⟨Z1597,(R Z5290 u124 124),Z1597,Z1597⟩,⟨Z2441,(R Z5652 u124 124),Z2441,Z2441⟩,⟨Z3610,Z6264,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z6506 u88 88),(R u65 Z32 65)⟩,⟨Z902,(R Z5034 u124 124),Z902,Z902⟩,⟨Z1895,(R Z5388 u124 124),Z1895,Z1895⟩,⟨(R u54 Z2726 54),(R Z5772 u124 124),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z295,(R Z4548 u124 124),Z6859,Z295⟩,⟨(R u54 Z1089 54),(R (R Z5129 u20 20) u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2140,Z5487,Z2140,Z2140⟩,⟨(R u121 Z2963 121),(R Z5845 u124 124),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z481,(R Z4797 u124 124),Z7828,Z481⟩,⟨(R Z1389 u92 92),(R Z5220 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,(R Z5586 u124 124),Z2310,Z2310⟩,⟨Z3385,Z6050,Z3385,Z3385⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4900 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5308 u117 117) u124 124),Z1659,Z1659⟩,⟨(R u104 Z2495 104),(R (R Z5674 u100 100) u114 114),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3666,Z6316,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4171 u20 20),Z6580,(R u65 Z65 65)⟩,⟨Z947,(R (R Z5061 u20 20) u100 100),Z947,Z947⟩,⟨(R u104 Z1963 104),(R Z5408 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2827,(R Z5788 u124 124),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),(R Z4693 u117 117),Z6897,(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z5151 u20 20) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z5509 u100 100),Z2189,Z2189⟩,⟨(R u121 Z3056 121),(R (R Z5862 u114 114) u124 124),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),Z4833,(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5247 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5605,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3473,Z6096,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),Z4927,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z5326,Z1724,Z1724⟩,⟨Z2613,(R (R (R Z5694 u100 100) u114 114) u117 117),Z2613,Z2613⟩,⟨Z3737,Z6356,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4276,Z6626,(R Z165 u20 20)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5085 u20 20),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u71 Z2019 71),Z5433,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,Z5808,Z2868,Z2868⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4755 u20 20),Z7073,(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1207 u20 20),(R (R Z5174 u20 20) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2242,(R Z5531 u100 100),Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),Z5972,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u75 Z576 75),(R Z4853 u114 114),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1566,Z5267,Z1566,Z1566⟩,⟨Z2413,(R Z5630 u124 124),Z2413,Z2413⟩,⟨Z3548,Z6154,Z3548,Z3548⟩⟩,⟨⟨Z798,Z4966,Z798,Z798⟩,⟨Z1787,Z5351,Z1787,Z1787⟩,⟨Z2655,(R Z5715 u124 124),Z2655,Z2655⟩,⟨Z3780,(R Z6406 u88 88),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,Z6462,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5000 u100 100) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z5372,Z1833,Z1833⟩,⟨Z2680,Z5754,Z2680,Z2680⟩⟩,⟨⟨Z268,(R Z4408 u117 117),Z6694,Z268⟩,⟨Z1070,(R (R Z5115 u20 20) u100 100),Z1070,Z1070⟩,⟨(R u57 Z2095 57),(R Z5462 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z5831,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z460,Z4784,Z7669,Z460⟩,⟨Z1322,Z5203,Z1322,Z1322⟩,⟨Z2262,(R (R Z5573 u114 114) u117 117),Z2262,Z2262⟩,⟨Z3341,Z6022,Z3341,Z3341⟩⟩,⟨⟨Z644,(R Z4883 u114 114),Z644,Z644⟩,⟨(R Z1604 u79 79),(R Z5294 u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2451 u79 79),(R (R Z5659 u100 100) u117 117),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3632,Z6280,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4012,(R Z6518 u88 88),(R u1 Z36 1)⟩,⟨(R Z913 u114 114),(R (R Z5043 u114 114) u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1908,(R Z5393 u117 117),Z1908,Z1908⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z5776 u114 114),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4616 u124 124),Z6878,(R u7 Z302 7)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5133 u20 20) u100 100),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5494 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3018,(R Z5850 u124 124),Z3018,Z3018⟩⟩,⟨⟨Z485,Z4802,Z485,Z485⟩,⟨(R u28 Z1400 28),Z5228,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5590 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,(R Z6060 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z685,(R Z4905 u20 20),Z685,Z685⟩,⟨(R u65 Z1689 65),Z5314,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z5680 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,Z6324,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4200,Z6596,(R u65 Z69 65)⟩,⟨Z956,(R (R Z5069 u20 20) u117 117),Z956,Z956⟩,⟨(R u7 Z1990 7),(R Z5412 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z5795,Z2836,Z2836⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4715 u117 117) u124 124),Z6920,(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1171 71),(R Z5157 u20 20),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2213 u11 11),Z5514,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u121 Z3060 121),(R Z5866 u124 124),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z546,Z4837,Z546,Z546⟩,⟨Z1487,(R Z5251 u100 100),Z1487,Z1487⟩,⟨(R u126 Z2388 126),(R Z5611 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z6110,Z3501,Z3501⟩⟩,⟨⟨Z762,(R Z4931 u114 114),Z762,Z762⟩,⟨Z1735,(R Z5336 u117 117),Z1735,Z1735⟩,⟨Z2632,(R (R Z5698 u100 100) u117 117),Z2632,Z2632⟩,⟨Z3750,Z6368,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z184,(R Z4297 u117 117),Z6638,Z184⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5090 u20 20) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u104 Z2058 104),Z5438,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2874 u117 117),(R (R Z5812 u117 117) u124 124),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4759 u20 20),(R Z7124 u88 88),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u57 Z1248 57),(R (R Z5180 u20 20) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,Z5535,Z2246,Z2246⟩,⟨Z3256,Z5982,Z3256,Z3256⟩⟩,⟨⟨Z583,Z4859,Z583,Z583⟩,⟨Z1577,(R Z5275 u124 124),Z1577,Z1577⟩,⟨Z2423,(R Z5636 u124 124),Z2423,Z2423⟩,⟨Z3569,Z6166,Z3569,Z3569⟩⟩,⟨⟨Z803,(R Z4973 u114 114),Z803,Z803⟩,⟨Z1791,(R Z5355 u100 100),Z1791,Z1791⟩,⟨Z2659,(R Z5726 u114 114),Z2659,Z2659⟩,⟨Z3800,Z6418,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z6480,(R u65 Z20 65)⟩,⟨Z859,(R Z5015 u114 114),Z859,Z859⟩,⟨(R Z1844 u40 40),(R Z5378 u117 117),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2699,Z5758,Z2699,Z2699⟩⟩,⟨⟨Z287,Z4440,Z6702,Z287⟩,⟨(R Z1075 u117 117),(R Z5120 u20 20),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2119 121),(R Z5471 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z5836,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,Z4789,(R Z7728 u88 88),Z470⟩,⟨(R (R Z1340 u92 92) u94 94),Z5209,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2275,(R Z5577 u117 117),Z2275,Z2275⟩,⟨Z3355,Z6030,Z3355,Z3355⟩⟩,⟨⟨(R Z651 u79 79),(R Z4889 u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u28 Z1612 28),(R Z5300 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2461,(R Z5665 u100 100),Z2461,Z2461⟩,⟨Z3645,Z6292,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4088,(R Z6526 u88 88),(R u1 Z40 1)⟩,⟨Z917,(R Z5047 u117 117),Z917,Z917⟩,⟨(R Z1922 u117 117),(R Z5399 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z5780,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4644 u124 124),Z6887,(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R Z5137 u20 20) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z5498 u114 114),Z2171,Z2171⟩,⟨(R u57 Z3022 57),(R Z5854 u114 114),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z489,(R Z4811 u124 124),Z489,Z489⟩,⟨(R u28 Z1407 28),Z5234,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2334,(R (R Z5594 u100 100) u117 117),Z2334,Z2334⟩,⟨Z3451,Z6074,Z3451,Z3451⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4915 u20 20) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),Z5318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R (R Z5685 u100 100) u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z6336,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4232 u114 114),Z6606,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u67 67),(R (R Z5076 u20 20) u100 100),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u7 Z1996 7),(R Z5417 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2849,(R Z5800 u124 124),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z337 7),(R Z4733 u20 20),Z6937,(R u7 Z337 7)⟩,⟨(R Z1177 u88 88),(R (R Z5163 u20 20) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u75 Z2224 75),Z5520,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z5870 u117 117),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z561,(R Z4842 u100 100),Z561,Z561⟩,⟨(R Z1498 u94 94),(R Z5255 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2394 126),Z5618,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,Z6120,Z3517,Z3517⟩⟩,⟨⟨Z774,Z4943,Z774,Z774⟩,⟨(R Z1760 u100 100),Z5343,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,(R (R Z5702 u100 100) u117 117),Z2643,Z2643⟩,⟨Z3756,Z6378,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4311,Z6648,(R (R Z191 u67 67) u100 100)⟩,⟨Z1032,(R Z5095 u20 20),Z1032,Z1032⟩,⟨(R u104 Z2071 104),Z5442,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2878,(R Z5816 u124 124),Z2878,Z2878⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4765 u20 20),(R Z7437 u88 88),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1271 121),(R (R Z5187 u20 20) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,(R Z5547 u117 117),Z2250,Z2250⟩,⟨(R Z3260 u128 128),Z5994,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z599,Z4865,Z599,Z599⟩,⟨Z1581,(R Z5279 u114 114),Z1581,Z1581⟩,⟨Z2428,(R (R Z5641 u114 114) u124 124),Z2428,Z2428⟩,⟨Z3589,Z6240,Z3589,Z3589⟩⟩,⟨⟨(R Z807 u79 79),Z4982,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5359 u100 100) u117 117),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2663,Z5737,Z2663,Z2663⟩,⟨Z3821,Z6426,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,Z6492,(R u65 Z28 65)⟩,⟨Z891,Z5024,Z891,Z891⟩,⟨Z1885,Z5383,Z1885,Z1885⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z5767,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z291,(R Z4464 u124 124),Z6713,Z291⟩,⟨(R u54 Z1080 54),(R (R Z5125 u20 20) u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2126 121),(R Z5479 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),(R Z5840 u114 114),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z477,(R Z4793 u114 114),Z7812,Z477⟩,⟨(R u75 Z1381 75),Z5215,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5582 u117 117) u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3373,Z6042,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4893 u114 114),Z657,Z657⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z5304,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u104 Z2482 104),(R (R Z5670 u100 100) u124 124),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3656,Z6302,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4136 u20 20),Z6570,(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R Z5051 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1951 104),(R (R Z5404 u114 114) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z5784 u117 117) u124 124),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4683 u114 114),Z6892,(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5145 u20 20),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,(R (R Z5504 u117 117) u124 124),Z2185,Z2185⟩,⟨(R u57 Z3032 57),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u75 Z522 75),Z4827,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5241 u114 114),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2345,Z5598,Z2345,Z2345⟩,⟨Z3458,Z6086,Z3458,Z3458⟩⟩,⟨⟨(R Z704 u94 94),Z4923,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),Z5322,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2572 54),(R Z5690 u100 100),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3722,Z6346,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z159,Z4252,Z6618,Z159⟩,⟨Z999,(R Z5080 u20 20),Z999,Z999⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5427 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2857,(R Z5804 u114 114),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z361 71),Z4748,(R Z6983 u88 88),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R (R Z5168 u20 20) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u75 Z2233 75),(R (R Z5526 u100 100) u114 114),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u126 Z3205 126),Z5956,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4846 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1557,Z5261,Z1557,Z1557⟩,⟨Z2403,(R Z5623 u124 124),Z2403,Z2403⟩,⟨Z3525,Z6134,Z3525,Z3525⟩⟩,⟨⟨Z783,Z4953,Z783,Z783⟩,⟨Z1765,Z5347,Z1765,Z1765⟩,⟨Z2648,(R Z5706 u100 100),Z2648,Z2648⟩,⟨Z3762,Z6394,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4348 u114 114),Z6660,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R (R Z5100 u20 20) u124 124),Z1044,Z1044⟩,⟨(R u104 (R Z2078 u100 100) 104),(R (R Z5448 u100 100) u114 114),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u104 Z2910 104),(R Z5821 u124 124),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4772 u100 100),Z7466,(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5193,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z5561,Z2254,Z2254⟩,⟨Z3319,Z6002,Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z4870 u114 114),Z618,Z618⟩,⟨Z1588,Z5285,Z1588,Z1588⟩,⟨Z2433,(R Z5647 u117 117),Z2433,Z2433⟩,⟨Z3595,(R Z6250 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R Z4989 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u67 67),Z5363,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2667,(R (R Z5741 u114 114) u124 124),Z2667,Z2667⟩,⟨Z3825,Z6438,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,Z6448,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4996 u100 100) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z5369 u117 117),Z1827,Z1827⟩,⟨Z2674,(R (R Z5748 u117 117) u124 124),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,Z6672,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R Z5110 u20 20),Z1051,Z1051⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5827 u114 114),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z456,Z4779,(R Z7520 u88 88),Z456⟩,⟨(R u28 Z1291 28),Z5200,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2259,(R Z5568 u117 117),Z2259,Z2259⟩,⟨Z3326,Z6016,Z3326,Z3326⟩⟩,⟨⟨Z631,(R Z4877 u114 114),Z631,Z631⟩,⟨(R Z1600 u79 79),Z5291,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2444,(R Z5654 u100 100),Z2444,Z2444⟩,⟨Z3611,Z6266,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R Z6508 u88 88),(R u65 Z33 65)⟩,⟨Z904,(R Z5036 u114 114),Z904,Z904⟩,⟨Z1897,Z5389,Z1897,Z1897⟩,⟨(R u54 Z2729 54),Z5773,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z296,Z4556,Z6861,Z296⟩,⟨Z1108,(R (R Z5130 u20 20) u100 100),Z1108,Z1108⟩,⟨Z2145,(R Z5488 u114 114),Z2145,Z2145⟩,⟨(R u121 Z2964 121),(R Z5847 u117 117),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z482,Z4798,Z7849,Z482⟩,⟨(R u28 Z1395 28),Z5222,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5587 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,Z6052,Z3386,Z3386⟩⟩,⟨⟨Z679,(R Z4901 u124 124),Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z5309 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2498 104),(R (R Z5676 u100 100) u117 117),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3668,Z6318,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4176 u20 20) u117 117),Z6588,(R u65 Z66 65)⟩,⟨Z948,(R Z5062 u20 20),Z948,Z948⟩,⟨(R u104 Z1965 104),Z5409,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2828,(R Z5790 u114 114),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z325 71),(R Z4695 u117 117),Z6898,(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R Z5153 u20 20) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z5510,Z2194,Z2194⟩,⟨(R u121 Z3057 121),(R Z5863 u117 117),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),(R Z4834 u117 117),(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5248 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z5606 u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3488,Z6098,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),Z4928,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5328 u100 100),Z1726,Z1726⟩,⟨Z2619,(R (R Z5695 u100 100) u114 114),Z2619,Z2619⟩,⟨Z3738,(R Z6358 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4280,Z6628,(R Z166 u20 20)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5086 u20 20) u124 124),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u71 Z2021 71),Z5435,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2869,(R Z5809 u124 124),Z2869,Z2869⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4756 u20 20) u100 100),Z7078,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1235,(R (R Z5176 u20 20) u124 124),Z1235,Z1235⟩,⟨Z2243,Z5532,Z2243,Z2243⟩,⟨(R (R Z3233 u61 61) u64 64),Z5974,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u75 Z577 75),Z4856,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1574,Z5270,Z1574,Z1574⟩,⟨Z2415,Z5631,Z2415,Z2415⟩,⟨Z3550,Z6158,Z3550,Z3550⟩⟩,⟨⟨Z800,(R Z4967 u100 100),Z800,Z800⟩,⟨Z1788,(R Z5352 u100 100),Z1788,Z1788⟩,⟨Z2656,Z5718,Z2656,Z2656⟩,⟨Z3789,(R Z6408 u88 88),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,Z6464,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5001 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z5373,Z1834,Z1834⟩,⟨Z2683,(R Z5755 u114 114),Z2683,Z2683⟩⟩,⟨⟨Z269,(R Z4416 u124 124),Z6696,Z269⟩,⟨(R Z1072 u117 117),(R Z5116 u20 20),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2112 121),Z5466,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),(R Z5832 u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,Z4786,Z7683,Z462⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5204 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2267,(R Z5574 u114 114),Z2267,Z2267⟩,⟨Z3351,Z6024,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u79 79),(R Z4885 u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1605 u79 79),(R Z5296 u124 124),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2452 u79 79),(R Z5660 u100 100),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3635,Z6284,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4060,(R Z6520 u88 88),(R u1 Z37 1)⟩,⟨(R Z914 u114 114),(R Z5044 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1919,(R Z5395 u124 124),Z1919,Z1919⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z5777 u114 114) u124 124),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4632,Z6879,(R u7 Z304 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5134 u20 20) u100 100) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5495 u114 114) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z5851,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z486,Z4803,Z486,Z486⟩,⟨(R u28 Z1401 28),(R Z5229 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2325,(R Z5591 u100 100),Z2325,Z2325⟩,⟨Z3443,Z6066,Z3443,Z3443⟩⟩,⟨⟨Z689,(R Z4908 u20 20),Z689,Z689⟩,⟨(R u65 Z1692 65),(R Z5315 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R (R Z5681 u100 100) u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,Z6326,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4201,Z6600,(R u65 Z70 65)⟩,⟨Z958,(R (R Z5071 u20 20) u124 124),Z958,Z958⟩,⟨(R u7 Z1992 7),(R (R Z5413 u117 117) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,(R Z5796 u114 114),Z2837,Z2837⟩⟩,⟨⟨Z334,(R (R Z4716 u117 117) u124 124),Z6923,Z334⟩,⟨(R u71 Z1172 71),(R Z5158 u20 20),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2214 u11 11),(R Z5515 u114 114),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3069 u124 124),Z5867,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z557,(R Z4838 u100 100),Z557,Z557⟩,⟨(R Z1495 u94 94),(R (R Z5252 u100 100) u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2390 126),(R Z5613 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z6112,Z3503,Z3503⟩⟩,⟨⟨Z770,Z4932,Z770,Z770⟩,⟨Z1743,(R Z5340 u100 100),Z1743,Z1743⟩,⟨Z2634,(R Z5699 u100 100),Z2634,Z2634⟩,⟨Z3752,Z6370,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z4299 u117 117),Z6640,(R Z188 u67 67)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5091 u20 20),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u104 Z2059 104),(R Z5439 u117 117),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2875 u117 117),(R Z5813 u117 117),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4761 u20 20),Z7149,(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5181 u20 20) u114 114) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2247,Z5541,Z2247,Z2247⟩,⟨Z3257,Z5984,Z3257,Z3257⟩⟩,⟨⟨Z585,Z4861,Z585,Z585⟩,⟨Z1578,Z5276,Z1578,Z1578⟩,⟨Z2425,(R Z5638 u114 114),Z2425,Z2425⟩,⟨Z3570,Z6168,Z3570,Z3570⟩⟩,⟨⟨Z804,(R Z4975 u117 117),Z804,Z804⟩,⟨Z1803,(R Z5356 u100 100),Z1803,Z1803⟩,⟨Z2660,Z5731,Z2660,Z2660⟩,⟨Z3805,Z6420,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z6484,(R u65 Z21 65)⟩,⟨Z864,(R Z5017 u117 117),Z864,Z864⟩,⟨Z1871,Z5379,Z1871,Z1871⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z5759 u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z288,(R Z4448 u114 114),Z6704,Z288⟩,⟨Z1076,(R (R Z5121 u20 20) u114 114),Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z5474,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),(R Z5837 u124 124),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,Z4790,Z7772,Z472⟩,⟨Z1341,(R Z5210 u100 100),Z1341,Z1341⟩,⟨Z2281,Z5578,Z2281,Z2281⟩,⟨Z3357,Z6032,Z3357,Z3357⟩⟩,⟨⟨Z652,(R (R Z4890 u114 114) u117 117),Z652,Z652⟩,⟨Z1614,(R (R Z5301 u114 114) u124 124),Z1614,Z1614⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5666 u100 100) u114 114),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3647,Z6294,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4107 u117 117),(R Z6528 u88 88),(R u1 Z41 1)⟩,⟨Z932,Z5048,Z932,Z932⟩,⟨(R Z1923 u117 117),(R Z5401 u124 124),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z5781 u124 124),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z311 7),Z4648,Z6888,(R u7 Z311 7)⟩,⟨(R u7 Z1135 7),(R Z5141 u20 20),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,(R Z5499 u117 117),Z2175,Z2175⟩,⟨(R u57 Z3029 57),(R (R Z5855 u114 114) u124 124),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z490,Z4813,Z490,Z490⟩,⟨(R u28 Z1410 28),(R Z5235 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2336,(R Z5595 u100 100),Z2336,Z2336⟩,⟨Z3452,Z6076,Z3452,Z3452⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4917 u20 20) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),Z5319,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z5686 u100 100),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3716,Z6340,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,Z6608,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u67 67),(R Z5077 u20 20),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u7 Z1997 7),Z5418,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2850,Z5801,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z339 7),Z4734,Z6957,(R u7 Z339 7)⟩,⟨Z1197,(R Z5164 u20 20),Z1197,Z1197⟩,⟨(R u75 Z2228 75),(R Z5522 u100 100),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z5871 u117 117) u124 124),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4843 u100 100) u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1499,(R (R Z5256 u100 100) u124 124),Z1499,Z1499⟩,⟨Z2396,(R Z5619 u114 114),Z2396,Z2396⟩,⟨Z3519,Z6124,Z3519,Z3519⟩⟩,⟨⟨Z777,(R Z4946 u114 114),Z777,Z777⟩,⟨(R (R Z1761 u100 100) u114 114),Z5344,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2645,(R (R (R Z5703 u100 100) u117 117) u124 124),Z2645,Z2645⟩,⟨Z3758,Z6380,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4319,Z6650,(R (R Z192 u67 67) u100 100)⟩,⟨Z1034,(R (R Z5096 u20 20) u114 114),Z1034,Z1034⟩,⟨(R u104 Z2072 104),(R Z5444 u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u54 Z2879 54),(R Z5817 u114 114),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4766 u20 20) u124 124),(R Z7440 u88 88),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1274 121),(R (R (R Z5188 u20 20) u117 117) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2251,(R Z5549 u124 124),Z2251,Z2251⟩,⟨(R Z3261 u128 128),Z5996,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z602,(R Z4866 u124 124),Z602,Z602⟩,⟨Z1583,Z5280,Z1583,Z1583⟩,⟨Z2429,(R Z5642 u114 114),Z2429,Z2429⟩,⟨Z3591,Z6242,Z3591,Z3591⟩⟩,⟨⟨(R Z808 u79 79),Z4983,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5360 u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2664,(R Z5738 u114 114),Z2664,Z2664⟩,⟨Z3822,Z6428,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R Z6500 u88 88),(R u65 Z29 65)⟩,⟨Z892,(R Z5027 u124 124),Z892,Z892⟩,⟨Z1888,(R Z5384 u114 114),Z1888,Z1888⟩,⟨(R u54 Z2720 54),(R Z5768 u114 114),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z292,Z4467,Z6791,Z292⟩,⟨Z1082,(R Z5126 u20 20),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z5482 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),(R (R Z5841 u114 114) u124 124),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z478,Z4794,Z7813,Z478⟩,⟨(R u75 Z1384 75),(R Z5216 u114 114),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5583 u117 117),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3375,Z6044,Z3375,Z3375⟩⟩,⟨⟨Z663,Z4897,Z663,Z663⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5305 u124 124),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u104 Z2485 104),(R Z5671 u100 100),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3661,Z6304,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4139 u20 20),Z6572,(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R (R Z5052 u117 117) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1952 104),(R Z5405 u114 114),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5785 u117 117),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4684 u114 114),Z6893,(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5146 u20 20) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,(R Z5505 u117 117),Z2186,Z2186⟩,⟨(R u57 Z3033 57),(R (R Z5859 u114 114) u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u75 Z523 75),Z4828,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1447,Z5242,Z1447,Z1447⟩,⟨Z2346,Z5599,Z2346,Z2346⟩,⟨Z3469,Z6090,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z4924,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5323 u117 117),Z1706,Z1706⟩,⟨Z2576,(R (R Z5691 u100 100) u124 124),Z2576,Z2576⟩,⟨Z3729,Z6348,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4255,Z6620,(R Z162 u20 20)⟩,⟨Z1000,(R Z5081 u20 20),Z1000,Z1000⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5429 u124 124),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2858,(R (R Z5805 u114 114) u124 124),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z362 71),(R Z4749 u124 124),(R Z6990 u88 88),(R u71 Z362 71)⟩,⟨(R Z1204 u20 20),(R (R Z5170 u20 20) u124 124),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u75 Z2234 75),(R (R Z5528 u100 100) u117 117),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z5958,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4847 u100 100) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1560,(R Z5262 u114 114),Z1560,Z1560⟩,⟨Z2404,Z5624,Z2404,Z2404⟩,⟨Z3545,Z6138,Z3545,Z3545⟩⟩,⟨⟨Z795,(R Z4960 u114 114),Z795,Z795⟩,⟨Z1771,(R Z5348 u117 117),Z1771,Z1771⟩,⟨Z2649,(R (R Z5707 u100 100) u124 124),Z2649,Z2649⟩,⟨Z3763,Z6398,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4356 u117 117),Z6664,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5101 u20 20),Z1046,Z1046⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5449 u100 100),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),(R Z5823 u114 114),(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z440,Z4773,Z7472,Z440⟩,⟨(R u121 Z1280 121),Z5195,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,(R Z5562 u117 117),Z2255,Z2255⟩,⟨Z3320,Z6004,Z3320,Z3320⟩⟩,⟨⟨Z620,Z4873,Z620,Z620⟩,⟨Z1590,(R Z5286 u114 114),Z1590,Z1590⟩,⟨Z2435,(R (R Z5648 u117 117) u124 124),Z2435,Z2435⟩,⟨Z3596,(R Z6252 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),Z4990,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z5364,Z1820,Z1820⟩,⟨Z2668,(R Z5742 u114 114),Z2668,Z2668⟩,⟨Z3830,Z6440,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39828 ok39828)
