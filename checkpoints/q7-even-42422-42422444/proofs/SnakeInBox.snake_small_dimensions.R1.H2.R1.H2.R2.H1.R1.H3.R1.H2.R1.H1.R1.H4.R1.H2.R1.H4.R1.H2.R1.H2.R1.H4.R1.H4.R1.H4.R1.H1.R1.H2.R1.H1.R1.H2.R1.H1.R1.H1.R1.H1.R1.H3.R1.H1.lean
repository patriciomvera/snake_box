import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34746 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954875280517398604) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 954855485617012776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 7114276936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7583965233) (lf 7231754255613330292744) (lf 7583965233) (lf 7583965233))) (node (node (lf 221195) (lf 12080185396) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 1026915280154820652) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898653840) (lf 1117010363385856086) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195139) (lf 7969714092754625363980) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 136353669906516) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 963875885588070464) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 1130531058946473992) (lf 794715) (lf 794715)) (node (lf 3178809) (lf 936856480001851454) (lf 3178809) (lf 3178809))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530236715075) (lf 9371909862027747311674) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099008067021611204) (lf 138000520839204) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3359103))) (node (node (node (lf 1335431) (lf 139647305891930) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 1008898681950912552) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 8265096220299510841420) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 6272640657369000624136) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 14228570196) (lf 112711552835717) (lf 112711552835717)) (node (lf 516143) (lf 918833285130944564) (lf 516143) (lf 516143)) (node (lf 1098997070630109332) (lf 136347495743578) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260685) (lf 7969687075554907602964) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 15033253984) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120606761) (lf 1026932877441138764) (lf 8120606761) (lf 8120606761)) (node (lf 105784551419033653416149022) (lf 1130485979774369812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211591) (lf 8191327255104513048646) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 9371864809538799108124) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 105559156654144) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66528037642341) (lf 1130525563401519142) (lf 66528037642341) (lf 66528037642341)) (lf 13691347020))) (node (node (node (lf 4630618117) (lf 125354795368476) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 7822230229749414133804) (lf 7046766601) (lf 7046766601)) (node (lf 6375989323) (lf 9150593979034708475980) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 7305793433487435923464) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 117660629778496) (lf 1695889) (lf 1695889)) (node (lf 106114751783081) (lf 9150539922645040398388) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976631495) (lf 9372063005305799114848) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244315) (lf 8560172040397571784730) (lf 3244315) (lf 3244315))) (node (node (lf 10256777031044682629126) (lf 136355548954736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244511) (lf 123157516910682) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690018385) (lf 1130496975025029142) (lf 53332690018385) (lf 53332690018385)) (lf 3490133)) (node (node (lf 10625756950164884652048) (lf 9150593952646429409308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 113263053914246) (lf 9371909865326282195008) (lf 113263053914246) (lf 113263053914246)) (node (lf 136905372803241) (lf 1130525564072607792) (lf 136905372803241) (lf 136905372803241)) (lf 17046790270))) (node (node (node (lf 1630343) (lf 11275124776) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 864785693569187884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192781) (lf 1008922871877861460) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264484952) (lf 5903624713299868942348) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214731785) (lf 868424) (lf 2214731785) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 1144013269855191092) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865737) (lf 1130480481410842632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 7305793449980110340134) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 918834390011314204) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953452704) (lf 139650191573094) (lf 12953452704) (lf 12953452704)) (node (lf 15369789635) (lf 1130514567479771162) (lf 15369789635) (lf 15369789635)) (lf 3391851)) (node (node (lf 2617548835) (lf 810740299017388072) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 112156226453576) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523751531) (lf 1130522267014070342) (lf 8523751531) (lf 8523751531)) (lf 136351656763512)))) (node (node (node (node (lf 155659) (lf 116557561413716) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 92366090862632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 1144037459110920264) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507057856689) (lf 675614715057192968) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 12080332852) (lf 1269899) (lf 1269899)) (node (lf 129753983303820) (lf 954863188640956468) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430150867) (lf 9372026971011221946454) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 7674611223571009454092) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 125358687682646) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751380) (lf 105565330948160) (lf 134152566751380) (lf 134152566751380)) (node (lf 794709) (lf 1130488178260787212) (lf 794709) (lf 794709)) (node (lf 3359035) (lf 999907975236206654) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 954848888547246108) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530236715013) (lf 1116994970223067194) (lf 55530236715013) (lf 55530236715013)) (node (lf 6912794663) (lf 138002265882660) (lf 6912794663) (lf 6912794663)) (lf 11274616843))) (node (node (node (lf 1597579) (lf 139647305891946) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 8412724196293774934056) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 9371900864724097204300) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 7453232278088559411208) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 1491050) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768768688294) (lf 7822338320538517733428) (lf 96768768688294) (lf 96768768688294)) (node (lf 52232775720983) (lf 139646433312858) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7674755343157132083220) (lf 3244303) (lf 3244303))) (node (node (lf 117110136348821) (lf 15301656676) (lf 117110136348821) (lf 117110136348821)) (node (lf 171531867521064) (lf 963886880704348244) (lf 171531867521064) (lf 171531867521064)) (node (lf 123710025162959) (lf 1130494775867523092) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342663) (lf 8560262142076933308496) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 954848890023739420) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1080969471201968192) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 1130511270018580522) (lf 57731139051561) (lf 57731139051561)) (lf 1106010))) (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289417) (lf 9371756731943835041836) (lf 128104984289417) (lf 128104984289417)) (node (lf 778319) (lf 9150666036628746534988) (lf 778319) (lf 778319)) (node (lf 8121147495) (lf 8560172030501967134728) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 12885737536) (lf 1302663) (lf 1302663)) (node (lf 97318390276241) (lf 1008905279020679220) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002144061571222) (lf 1144039658134257764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211553) (lf 765703198936973348) (lf 3211553) (lf 3211553))) (node (node (lf 819742003734659206) (lf 756690505345335324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893935505438) (lf 131953610063962) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287299617) (lf 1130512368188047382) (lf 53332287299617) (lf 53332287299617)) (lf 3244383)) (node (node (lf 123705863954589) (lf 1144000075715624988) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453701) (lf 1080969471202115648) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355549880488) (lf 138002265882686) (lf 136355549880488) (lf 136355549880488)) (lf 92363808899083))) (node (node (node (lf 9740061023700435124228) (lf 139649252048936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783720904639398026) (lf 918828888023990316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901350691461298487312) (lf 9150611997831264501844) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905574121688) (lf 6493920523659648335884) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 5436088337) (lf 116561923440716) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 918836590779400250) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043093) (lf 1130491476527284232) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260715) (lf 8560226090190170095654) (lf 3260715) (lf 3260715))) (node (node (lf 102815008792731) (lf 1026920781068402716) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 1144050657008795768) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 137999446999072) (lf 57731139018789) (lf 57731139018789)) (lf 3342703)) (node (node (lf 12013854883) (lf 918834390816620584) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 1117004865827602504) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523751503) (lf 1130522267282505802) (lf 8523751503) (lf 8523751503)) (lf 102263641817146)))) (node (node (node (node (lf 548883) (lf 123154631229530) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 8265060171711282511912) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 7114375240) (lf 1679437) (lf 1679437)) (node (lf 132506990739632) (lf 747672307484622856) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 42334217805837) (lf 12080463924) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 837768492777685044) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 123152416637018) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 882782497342472204) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (node (lf 100617260679318) (lf 112162400469064) (lf 100617260679318) (lf 100617260679318)) (node (lf 696349) (lf 1130496974353940492) (lf 696349) (lf 696349)) (node (lf 3244351) (lf 7969885260326791331908) (lf 3244351) (lf 3244351))) (node (node (lf 86321998758028) (lf 7822338307344378200092) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 102261695758394) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498697) (lf 1130496976098770982) (lf 57731273498697) (lf 57731273498697)) (lf 12080734260))) (node (node (node (lf 7158066364012550996100) (lf 12215091228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1026913080863129640) (lf 3288670245) (lf 3288670245)) (node (lf 1062962225558880396) (lf 112157300310092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 7231889363602151653384) (lf 2056403) (lf 2056403))) (node (node (lf 385041) (lf 105565599039546) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 918833287144243252) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 9150612004428334268512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178773) (lf 8191048005539336503318) (lf 3178773) (lf 3178773))) (node (node (lf 954862087519248530) (lf 139653278580836) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414164371814629402) (lf 116560447193172) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926440472734) (lf 1130511268542185492) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260747)) (node (node (lf 10671579287) (lf 85768752807964) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 8855355995265201438784) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500509225) (lf 1130522265135022122) (lf 66527500509225) (lf 66527500509225)) (lf 15033171979))) (node (node (node (lf 13221666949) (lf 105564391079976) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957384) (lf 100067101720620) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893198023) (lf 1008922871206723668) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 7674755336560062316552) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 1144013269855060020) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 139646433312870) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178789) (lf 882798990016725028) (lf 3178789) (lf 3178789))) (node (node (lf 7896026205551422750854) (lf 774704903854850076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 123157516992608) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 1130491477735243802) (lf 123709622460577) (lf 123709622460577)) (lf 3375461)) (node (node (lf 123708011454621) (lf 774711500924616744) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852103) (lf 1026926275271098432) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177957) (lf 138004279394366) (lf 16175177957) (lf 16175177957)) (lf 1080956277062172683))) (node (node (node (lf 9740205152083120300038) (lf 11543314476) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 1144030862041202772) (lf 132506252353743) (lf 132506252353743)) (node (lf 16779215084) (lf 7453151215494289850380) (lf 16779215084) (lf 16779215084))) (node (node (lf 11879456909) (lf 136353133035596) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 1026922981836488762) (lf 12550840499) (lf 12550840499)) (node (lf 123159866687700) (lf 1130500272620437512) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178801) (lf 999892582073352234) (lf 3178801) (lf 3178801))) (node (node (lf 837756402579759242) (lf 1144014371380248604) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 14161584323) (lf 9371810782835944980538) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 137999447212064) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3252619)) (node (node (lf 29140078338083) (lf 864783492264230952) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 117653784674376) (lf 1663051) (lf 1663051)) (node (lf 8523702351) (lf 1130525566220091472) (lf 8523702351) (lf 8523702351)) (lf 102263910383674)))) (node (node (node (node (lf 1204357) (lf 7114276871) (lf 1204357) (lf 1204357)) (node (lf 819747502366670982) (lf 9150503887250951602216) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 42336231399437) (lf 131948912394312) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 891787497707962376) (lf 811059) (lf 811059))) (node (node (lf 112710479126669) (lf 12483739706) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 864790090541957172) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 125351439925338) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 7674728317161321299980) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 16107044954) (lf 1220629) (lf 1220629)) (node (lf 135252212498582) (lf 131953610063944) (lf 135252212498582) (lf 135252212498582)) (node (lf 69825498701915) (lf 1130512367516958732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 918820092736274460) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 1116994970223198266) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243881) (lf 1130512369261789222) (lf 62129454243881) (lf 62129454243881)) (lf 12885426187))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 7046766629) (lf 1116985074618515496) (lf 7046766629) (lf 7046766629)) (node (lf 5436465223) (lf 8412724216084984234060) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 891787497708175368) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 139650460008506) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491159056) (lf 8265096207105371308084) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610110881943) (lf 1080987063388291168) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277079) (lf 8191327228716233981974) (lf 3277079) (lf 3277079))) (node (node (lf 1252017190627065862) (lf 17046683750) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 137451504287898) (lf 117659958722646) (lf 137451504287898) (lf 137451504287898)) (node (lf 1144036915261587614) (lf 1130488178931875862) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3211601)) (node (node (lf 1318945) (lf 1144000075715526684) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 9150539929242110165056) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751488355205487591464) (lf 1130512369932877872) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 1138790))) (node (node (node (lf 581639) (lf 117659019165736) (lf 581639) (lf 581639)) (node (lf 58827026571307) (lf 864785691287486508) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712209) (lf 1080980466318393428) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 8191327221019652587528) (lf 17114783927) (lf 17114783927))) (node (node (lf 1140957193) (lf 737352) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 1026919678201331764) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 1117024657037197418) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 891820483057057828) (lf 3211559) (lf 3211559))) (node (node (lf 50029725442067) (lf 8412526031313100505116) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362477601) (lf 1080989267109216356) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976446263456) (lf 1130500273828397082) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506533)) (node (node (lf 1008911880453079196) (lf 7822230227550390878248) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933166964745) (lf 1144019866924957760) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 1130522266879852612) (lf 15906676909) (lf 15906676909)) (lf 100067638829108))) (node (node (node (lf 92368171745412) (lf 136350985551916) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055082509) (lf 94565114265644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670284) (lf 9372026969911710318676) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114808566) (lf 8559955859918876213260) (lf 17114808566) (lf 17114808566))) (node (node (lf 14026940553) (lf 125358553464916) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 1144016572148334650) (lf 12282388643) (lf 12282388643)) (node (lf 6376087627) (lf 1130514566271811592) (lf 6376087627) (lf 6376087627)) (node (lf 3309873) (lf 7674737340853250474026) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 8855274910680699322396) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 918836584605384762) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229124) (lf 1130517866417356832) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473785)) (node (node (lf 55528894308389) (lf 8412580081105698816040) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979607107) (lf 1117010363385823304) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584173789402480686) (lf 5460866824533992112136) (lf 13503584173789402480686) (lf 13503584173789402480686)) (lf 1144019866924613643))))) (node (node (node (node (node (lf 155653) (lf 112159514902604) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 92365017120808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113813212455107) (lf 139646433181768) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454063665) (lf 7305541231908302716936) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 352267) (lf 112162266251316) (lf 352267) (lf 352267)) (node (lf 96768634470540) (lf 94565114363948) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 1144031961552732246) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 76969974988812) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 105565330817088) (lf 3557072917) (lf 3557072917)) (node (lf 745557) (lf 1103463281961631756) (lf 745557) (lf 745557)) (node (lf 3227961) (lf 999906875724562494) (lf 3227961) (lf 3227961))) (node (node (lf 88521223397525) (lf 864776897476165660) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 102261427224634) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 16844832804) (lf 7047274567) (lf 7047274567)) (lf 3383707))) (node (node (node (lf 1597575) (lf 139647037456486) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 92365822574632) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 954875278034370636) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 6494001586253917896712) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 1491034) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 98962086887476) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 139646433280090) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293453) (lf 7969714097152671875092) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283283) (lf 131956428636256) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705065) (lf 112162400682060) (lf 8120705065) (lf 8120705065)) (node (lf 105785658228184424664121374) (lf 1130488178797658132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227975) (lf 8560262136579375169606) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 954848888949997596) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878448541828) (lf 1026926274868215872) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227529) (lf 1130531060959739942) (lf 62129454227529) (lf 62129454227529)) (lf 14228217940))) (node (node (node (lf 2483200005) (lf 10469818396) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824393) (lf 810742496966901804) (lf 97318121824393) (lf 97318121824393)) (node (lf 647243) (lf 9371954907919625748556) (lf 647243) (lf 647243)) (node (lf 2007221) (lf 7453367386077380771848) (lf 2007221) (lf 2007221))) (node (node (lf 1302667) (lf 12885639232) (lf 1302667) (lf 1302667)) (node (lf 132503030849705) (lf 9371900851529957670964) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653068487) (lf 1080989262411513956) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277083) (lf 8560226083593100328986) (lf 3277083) (lf 3277083))) (node (node (lf 100615985488019) (lf 139654083887216) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956091) (lf 125356540199002) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018337) (lf 1130500273559961622) (lf 53332690018337) (lf 53332690018337)) (lf 3359063)) (node (node (lf 87046201075363972919820304) (lf 9371954881531346681884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117661100425350) (lf 1008911876090445888) (lf 117661100425350) (lf 117661100425350)) (node (lf 136355549880548) (lf 1130531061630828592) (lf 136355549880548) (lf 136355549880548)) (lf 85771235967004))) (node (node (node (lf 1122313) (lf 11275157544) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 9371810775139363586092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192777) (lf 9150593983432754987092) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905708437736) (lf 666609713080860684) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3288473609) (lf 16107044936) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497287824) (lf 9372062981116543303732) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 66526963769417) (lf 1130484879457419272) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 7674728331454972461094) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 954863187030343708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953452704) (lf 131953610063978) (lf 12953452704) (lf 12953452704)) (node (lf 15369789603) (lf 1130517866014703642) (lf 15369789603) (lf 15369789603)) (lf 3162479)) (node (node (lf 2885984291) (lf 9371756729744811786280) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 1008918473160097864) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584178255) (lf 1130525565549002822) (lf 7584178255) (lf 7584178255)) (lf 139650191573003)))) (node (node (node (node (lf 286731) (lf 1008923970718318603) (lf 286731) (lf 286731)) (node (lf 10847144907794660253702) (lf 1080956277062434856) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 113263389532298) (lf 125351171489864) (lf 113263389532298) (lf 113263389532298)) (node (lf 132507057660081) (lf 7305586267904576503816) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1400971) (lf 123157382692916) (lf 1400971) (lf 1400971)) (node (lf 129754184654988) (lf 100067638460468) (lf 129754184654988) (lf 129754184654988)) (node (lf 14295916739) (lf 9372062999808240975958) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 7969759128750899150860) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 14362132566) (lf 10403094675) (lf 10403094675)) (node (lf 16376045716) (lf 1080969475899916352) (lf 16376045716) (lf 16376045716)) (node (lf 794701) (lf 1130491476795719692) (lf 794701) (lf 794701)) (node (lf 3391803) (lf 1044946171204288574) (lf 3391803) (lf 3391803))) (node (node (lf 720662262378037388) (lf 85767947354140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 1144016568389943354) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 138002668584996) (lf 1908841) (lf 1908841)) (lf 11275427880))) (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 1008898682353614888) (lf 2751782921) (lf 2751782921)) (node (lf 1062963875027697860) (lf 1008918473160212556) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 16107618416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 918833286070501428) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1117024657037197402) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 8191327227616722354196) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283269) (lf 15301689444) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405189058732654632) (lf 116560447094868) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 140202833862871) (lf 1130496974890811412) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162443) (lf 8560289168072744091736) (lf 3162443) (lf 3162443))) (node (node (lf 10805829787) (lf 9371900838335818137628) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 1144019866924679232) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 1130512369530224682) (lf 66528037642313) (lf 66528037642313)) (lf 1138778))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (node (lf 96768366002312) (lf 837769597792239660) (lf 96768366002312) (lf 96768366002312)) (node (lf 14027448523) (lf 963886874530332756) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7674737322161552801800) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 12885770304) (lf 1433735) (lf 1433735)) (node (lf 132503030833321) (lf 98962892341300) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 9150666049822886068324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244321) (lf 792724797103849508) (lf 3244321) (lf 3244321))) (node (node (lf 963857191810515078) (lf 8264898035527627112476) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 96114251527134608856825886) (lf 136351656640602) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025179345) (lf 1130514567211335702) (lf 123710025179345) (lf 123710025179345)) (lf 3277151)) (node (node (lf 123708011454623) (lf 1144000075715657756) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964805) (lf 1144019866924826688) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621449384) (lf 138002668585022) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 92368305700904))) (node (node (node (lf 9740205138888510980100) (lf 98967589650476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199746654346) (lf 918828888829296684) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 101553901350691461298454544) (lf 116555346919508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2089211) (lf 666609714825691148) (lf 2089211) (lf 2089211))) (node (node (lf 5436219409) (lf 13690945612) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 954865387798429754) (lf 3959840803) (lf 3959840803)) (node (lf 136904298930391) (lf 137997836386312) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309867) (lf 8191327237512327004198) (lf 3309867) (lf 3309867))) (node (node (lf 102814874558611) (lf 100066027946012) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 864793389076840506) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339076) (lf 1130494776672829472) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457393)) (node (node (lf 15235080355) (lf 1026920781873709096) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 116554273030216) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523751471) (lf 1130525565817438282) (lf 8523751471) (lf 8523751471)) (lf 102263910252602)))) (node (node (node (node (lf 548899) (lf 9060532314) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 8412634124301227360296) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 131948912361544) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506990543024) (lf 765686706262540296) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 80999653353768227677749252) (lf 131953475846196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 837768493851426868) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1080987063388209242) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 891789696731430924) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 15033172058) (lf 12013723795) (lf 12013723795)) (node (lf 135252212596902) (lf 116560447045704) (lf 135252212596902) (lf 135252212596902)) (node (lf 630813) (lf 1130500272888872972) (lf 630813) (lf 630813)) (node (lf 3277119) (lf 8560181070686570725444) (lf 3277119) (lf 3277119))) (node (node (lf 87971467526284) (lf 918820091930968092) (lf 87971467526284) (lf 87971467526284)) (node (lf 125907840311491) (lf 1080966172667330618) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 1130500274633703462) (lf 57731273498665) (lf 57731273498665)) (lf 1491079))) (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 8855464068462118993960) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027648652) (lf 1080976068271882316) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056371) (lf 7674611221371986198536) (lf 2056371) (lf 2056371))) (node (node (lf 647185) (lf 123157785346106) (lf 647185) (lf 647185)) (node (lf 91882494649641645491191848) (lf 9150503893848021368884) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311441748167) (lf 1080987063388258400) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195157) (lf 882787994900398102) (lf 3195157) (lf 3195157))) (node (node (lf 954862087049461892) (lf 868454) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814563866) (lf 1080980471016194132) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1144037465621446814) (lf 1130512368053829652) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3293515)) (node (node (lf 14966579355) (lf 85769021243420) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 9150503900445091135552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820840) (lf 1130525563669954602) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 15033524320))) (node (node (node (lf 73735) (lf 11274879016) (lf 73735) (lf 73735)) (node (lf 127555161366664) (lf 1144014372453990444) (lf 127555161366664) (lf 127555161366664)) (node (lf 14966972619) (lf 1026937269984641108) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 8560199052099731406856) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695919) (lf 13690830920) (lf 1695919) (lf 1695919)) (node (lf 106114751733905) (lf 8412724202890844700724) (lf 106114751733905) (lf 106114751733905)) (node (lf 48934106603593) (lf 1117024657037197414) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 972870983906312228) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 774704904928591900) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 1144037462869262432) (lf 4362592305) (lf 4362592305)) (node (lf 123709958062288) (lf 137999044345882) (lf 123709958062288) (lf 123709958062288)) (lf 3391845)) (node (node (lf 123708011454609) (lf 8264916056523206393896) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874311) (lf 105560230641728) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177933) (lf 1130512371275055172) (lf 16175177933) (lf 16175177933)) (lf 1144006673658003496))) (node (node (node (lf 756683911430455428) (lf 116559775957036) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055131685) (lf 9371909854331165917228) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 1080980466318524500) (lf 132506252353741) (lf 132506252353741)) (node (lf 2089087) (lf 7674512144379207122956) (lf 2089087) (lf 2089087))) (node (node (lf 14026940557) (lf 117661971955796) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 102266796032058) (lf 12148170915) (lf 12148170915)) (node (lf 136354006221012) (lf 137997836599304) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211569) (lf 1044928579018145834) (lf 3211569) (lf 3211569))) (node (node (lf 837755303000948874) (lf 7527109337371195686940) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235326147) (lf 102261427077178) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 1130511269347491872) (lf 128108474425541) (lf 128108474425541)) (lf 3375481)) (node (node (lf 55528357404707) (lf 7527136365566029725736) (lf 55528357404707) (lf 55528357404707)) (node (lf 50032947060803) (lf 1008923970718318664) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523669583) (lf 1130531063778312272) (lf 8523669583) (lf 8523669583)) (lf 105557948629003)))) (node (node (node (node (lf 1335429) (lf 9060565082) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 8265096200508301541416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 139646433312840) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 909801896485879816) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552868493) (lf 12886392896) (lf 112711552868493) (lf 112711552868493)) (node (lf 385067) (lf 8265006135112823734324) (lf 385067) (lf 385067)) (node (lf 119311307530389) (lf 1117018059967332442) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 8560172032700990390284) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 16643981402) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 139650191573064) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701911) (lf 1130514566540247052) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178821) (lf 8560262135479863541828) (lf 3178821) (lf 3178821))) (node (node (lf 4228128799) (lf 918820093004709916) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 1144016568390074426) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 1130514568285077542) (lf 66527500755017) (lf 66527500755017)) (lf 12886040640))) (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 9150666016837537234984) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 1008918473562914892) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 909801896486092808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187975) (lf 12885491776) (lf 1187975) (lf 1187975)) (node (lf 97318524526761) (lf 954862083894837300) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415303) (lf 1117015860944126048) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293463) (lf 7969714100451206758426) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044682629126) (lf 16107044970) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 137451504222362) (lf 1026938374999277654) (lf 137451504222362) (lf 137451504222362)) (node (lf 1843297) (lf 1130491477466808342) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 53328528777233) (lf 8412724189696705167388) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821735768159698950) (lf 9371900858127027437632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 1130514568956166192) (lf 136905372803301) (lf 136905372803301)) (lf 1138794))) (node (node (node (lf 1122439) (lf 11275026472) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 7822284272944942678060) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192783) (lf 1117009263874228308) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577650871) (lf 8560262102494514708488) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731789) (lf 15033172040) (lf 2214731789) (lf 2214731789)) (node (lf 7084346957107568115856) (lf 98963160875060) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 66526426882121) (lf 1144046255204073578) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 936856480001851428) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 837769596718497820) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953452704) (lf 1144039661892517988) (lf 12953452704) (lf 12953452704)) (node (lf 123709555343520) (lf 137999044558874) (lf 123709555343520) (lf 123709555343520)) (lf 3178857)) (node (node (lf 1008911880453079184) (lf 810740297943646248) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259986953) (lf 9372026958916594040896) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 1130525565414785092) (lf 15906480301) (lf 15906480301)) (lf 1116991672963498036))) (node (node (node (lf 92368641532038) (lf 12215287860) (lf 92368641532038) (lf 92368641532038)) (node (lf 1351106279510458404) (lf 1116987273641672748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1008921229322190992) (lf 9372062998708729348180) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204511772894) (lf 675616914080448524) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 11879587985) (lf 14227914836) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 105565330669632) (lf 12282388627) (lf 12282388627)) (node (lf 6376087579) (lf 1130517864806744072) (lf 6376087579) (lf 6376087579)) (node (lf 3326257) (lf 8560226092389193351210) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236557) (lf 9371783744745506291740) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 918836585410691130) (lf 15235375299) (lf 15235375299)) (node (lf 1099008067021611234) (lf 1130525562998865952) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3187075)) (node (node (lf 29140078338053) (lf 864783494277496872) (lf 29140078338053) (lf 29140078338053)) (node (lf 99739700883462732043010058) (lf 1144031961552699464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 630578717038575624) (lf 1974385) (lf 1974385)) (lf 112155286896647))))) (node (node (node (node (node (lf 286725) (lf 1008918476045942860) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 1026913080728682536) (lf 1368103) (lf 1368103)) (node (lf 113263389532354) (lf 123152416637000) (lf 113263389532354) (lf 113263389532354)) (node (lf 1657386792259289136) (lf 7453115184498247565320) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 614411) (lf 116560312827956) (lf 614411) (lf 614411)) (node (lf 129754184655018) (lf 1080958476085968940) (lf 129754184655018) (lf 129754184655018)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 972854491231846412) (lf 3260675) (lf 3260675))) (node (node (lf 1812111379) (lf 14362034262) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1026926280371372096) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 745549) (lf 1130484879725854732) (lf 745549) (lf 745549)) (node (lf 3277113) (lf 1044942872669356094) (lf 3277113) (lf 3277113))) (node (node (lf 88521223397517) (lf 9371810766343270563868) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 102261695660090) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274535) (lf 138001863180324) (lf 7047274535) (lf 7047274535)) (lf 3539327))) (node (node (node (lf 1204363) (lf 139646433280011) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 92366091010088) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 954875278302806092) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 7231871349203642138632) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 15033876576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1080962874132201524) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070629994644) (lf 131948912394330) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162383) (lf 7453367392674450538516) (lf 3162383) (lf 3162383))) (node (node (lf 99516339626117) (lf 136354475212896) (lf 99516339626117) (lf 99516339626117)) (node (lf 171528109326376) (lf 112162400714828) (lf 171528109326376) (lf 171528109326376)) (node (lf 105785658228184424395685918) (lf 1130491477332590612) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260743) (lf 8191291228506517274698) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 105559961960512) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738633) (lf 1130500274902138922) (lf 66527500738633) (lf 66527500738633)) (lf 14362402902))) (node (node (node (lf 4630814725) (lf 10469851164) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 8264952087519248678956) (lf 128104984289447) (lf 128104984289447)) (node (lf 6375989319) (lf 1026932872340865100) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 123158187999296) (lf 1433739) (lf 1433739)) (node (lf 132504104607919) (lf 8855401024664405458996) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 1117018059967348836) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326235) (lf 8191327230915257237530) (lf 3326235) (lf 3326235))) (node (node (lf 118209782145171) (lf 139654620758136) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956063) (lf 12214648922) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332689952801) (lf 137998776123414) (lf 53332689952801) (lf 53332689952801)) (lf 3342681)) (node (node (lf 10625756967207516225552) (lf 9150611967044938924060) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117661570228358) (lf 105559962107968) (lf 117661570228358) (lf 117661570228358)) (node (lf 131957033566376) (lf 138001863180350) (lf 131957033566376) (lf 131957033566376)) (lf 1080949681804935196))) (node (node (node (lf 40134925950981) (lf 131952670539816) (lf 40134925950981) (lf 40134925950981)) (node (lf 102816082649251) (lf 94564845682732) (lf 102816082649251) (lf 102816082649251)) (node (lf 101553310987325458780586000) (lf 9371954912317672259668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708437720) (lf 6124985642184786214924) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957257) (lf 16643981384) (lf 5435957257) (lf 5435957257)) (node (lf 8855301943827363070096) (lf 864793395250855994) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12691792317210438565960) (lf 1130485978969063432) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195179) (lf 7674737338654227218470) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897477251082) (lf 100066027847708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 139650191573098) (lf 1597507) (lf 1597507)) (node (lf 125359560868002) (lf 1130525562596212762) (lf 125359560868002) (lf 125359560868002)) (lf 3285391)) (node (node (lf 2886000675) (lf 837769597523804200) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 112157031759944) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584178223) (lf 1130531063107223622) (lf 7584178223) (lf 7584178223)) (lf 918836583665713159)))) (node (node (node (node (lf 548875) (lf 117654589980683) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 1116985074618269736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112163810721930) (lf 1080989262411497544) (lf 112163810721930) (lf 112163810721930)) (node (lf 132506789224625) (lf 693629113566707720) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1663115) (lf 125356405981236) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 100067638591540) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1026943867054456922) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 792710504392294412) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1116998272918945856) (lf 100617327796375) (lf 100617327796375)) (node (lf 794653) (lf 137998104821772) (lf 794653) (lf 794653)) (node (lf 3522875) (lf 999913472794427454) (lf 3522875) (lf 3522875))) (node (node (lf 87971467575444) (lf 1008892084880998428) (lf 87971467575444) (lf 87971467575444)) (node (lf 97926090784102505085681668) (lf 9371954898024021098554) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 138003608223780) (lf 62129454243941) (lf 62129454243941)) (lf 12080021511))) (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 8855446054063609479208) (lf 7046766631) (lf 7046766631)) (node (lf 936861435992506508) (lf 1026932871938129996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 8560036922513145774088) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 16644489336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695672361) (lf 8265060178308352278580) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 1144046255204073562) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 8560262109091584475156) (lf 3293455) (lf 3293455))) (node (node (lf 810733704834072708) (lf 131956697071716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 1008922876978135124) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 1130500273425743892) (lf 140202833862863) (lf 140202833862863)) (lf 3195211)) (node (node (lf 10805829783) (lf 1008892084881145884) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 918839883140268096) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642281) (lf 1130514568553513002) (lf 66528037642281) (lf 66528037642281)) (lf 15033171975))) (node (node (node (lf 10000375941) (lf 12215189544) (lf 10000375941) (lf 10000375941)) (node (lf 127555161366694) (lf 864791195556511788) (lf 127555161366694) (lf 127555161366694)) (node (lf 14027448519) (lf 8265105231896812109908) (lf 14027448519) (lf 14027448519)) (node (lf 8523800663) (lf 7969885227341442498568) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 131954281152576) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 98963160776756) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 131948912394342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277089) (lf 909818389160312868) (lf 3277089) (lf 3277089))) (node (node (lf 963870385950048390) (lf 756690506150641692) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11732696719620923834398) (lf 139650191573082) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025179297) (lf 1130517865746268182) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)) (node (node (lf 106113677893777) (lf 7084324435803647606824) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259987013) (lf 8412724209487914467392) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 138003205521470) (lf 7181262891) (lf 7181262891)) (lf 92368305733672))) (node (node (node (lf 79791760605864921497911300) (lf 12215222316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837764100167843978) (lf 9371864818334892130348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573325) (lf 1080980466318491732) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056379) (lf 7231790286609372577804) (lf 2056379) (lf 2056379))) (node (node (lf 9731940489) (lf 123158993305676) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 963872587053187130) (lf 3959840787) (lf 3959840787)) (node (lf 136904298930389) (lf 1130494775062216712) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326251) (lf 8560262118987189125158) (lf 3326251) (lf 3326251))) (node (node (lf 6862900449933387776138) (lf 100066027978780) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 864793390150582330) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339044) (lf 1130496975696117792) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3482023)) (node (node (lf 12013887651) (lf 1144014372185554984) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 1008922871206674504) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523702375) (lf 1130531063375659082) (lf 8523702375) (lf 8523702375)) (lf 102263910350906)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6845841419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 918826689806041128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436448843) (lf 136347495743560) (lf 5436448843) (lf 5436448843)) (node (lf 132506722107568) (lf 792708304429416456) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 81000833945388945089052676) (lf 136351522422836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 401455) (lf 7527136372163099492404) (lf 401455) (lf 401455)) (node (lf 5704818709) (lf 1117015860944044122) (lf 5704818709) (lf 5704818709)) (node (lf 3260681) (lf 936825693676224524) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 15301640282) (lf 12013756563) (lf 12013756563)) (node (lf 135252212596886) (lf 12214550600) (lf 135252212596886) (lf 135252212596886)) (node (lf 1826911) (lf 137998105034764) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 8560199085085080240196) (lf 3309887) (lf 3309887))) (node (node (lf 1302559) (lf 8265060165114212745244) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1144016568390041658) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 137999849865254) (lf 66528037642343) (lf 66528037642343)) (lf 1491083))) (node (node (node (lf 872488965) (lf 10469572636) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 9150611973642008690728) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 1117004865827717196) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 8560054936911655288840) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 12483117114) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 9371864822732938641460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748119) (lf 1117015860944093280) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 999881586957074454) (lf 3162391) (lf 3162391))) (node (node (lf 954862087519248516) (lf 16107044966) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414162721943142426) (lf 1117009268035223636) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621381278) (lf 1130514567077117972) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342667)) (node (node (lf 14966579351) (lf 1080949679992815644) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 954868681233039424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1130531061228175402) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 15301959780))) (node (node (node (lf 188423) (lf 112161460944936) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 7084387488397454164012) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 116555078385748) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 7969930263337716285448) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842271574581133446) (lf 14227767368) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607913) (lf 8855446060660679245876) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526426882133) (lf 1144046255204073574) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260709) (lf 96761184387108) (lf 3260709) (lf 3260709))) (node (node (lf 32437673631771) (lf 810733700873879580) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592289) (lf 125356540215396) (lf 4362592289) (lf 4362592289)) (node (lf 123709958062240) (lf 1130494776270176282) (lf 123709958062240) (lf 123709958062240)) (lf 3424613)) (node (node (lf 864779649745649808) (lf 774711501998358568) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453641) (lf 1080969471202213952) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177901) (lf 1130514570298343492) (lf 16175177901) (lf 16175177901)) (lf 864785690750451719))) (node (node (node (lf 79174032212100) (lf 11543461932) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 1008900880974168108) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 1117009263874359380) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523604031) (lf 7969660049559096819724) (lf 8523604031) (lf 8523604031))) (node (node (lf 10805715081) (lf 14227816532) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 102266796064826) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007638) (lf 1130511267736879112) (lf 136354476007638) (lf 136354476007638)) (node (lf 3244337) (lf 7674728333653995716650) (lf 3244337) (lf 3244337))) (node (node (lf 837756402512576650) (lf 837755298638151708) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624729795) (lf 102261695512634) (lf 13624729795) (lf 13624729795)) (node (lf 130307497681093) (lf 1130512368859136032) (lf 130307497681093) (lf 130307497681093)) (lf 3408249)) (node (node (lf 29140078370853) (lf 7822284270745919422504) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 117654589980744) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584177088205799470) (lf 1130525566756962392) (lf 13503584177088205799470) (lf 13503584177088205799470)) (lf 105560230330375)))) (node (node (node (node (lf 1597573) (lf 9329000538) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 8412670153098246389800) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 1117024657037197384) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 936823494652755976) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 1491016) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 9150449850652492824628) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 7114375258) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 7674737324360576057356) (lf 3195149) (lf 3195149))) (node (node (lf 10182836931262867980292) (lf 17046683738) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362510377) (lf 954875283403079756) (lf 4362510377) (lf 4362510377)) (node (lf 69825364451415) (lf 1130517865075179532) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227973) (lf 7969930297422576746566) (lf 3227973) (lf 3227973))) (node (node (lf 6375612447) (lf 8855355975473992138780) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 9372026955618059157562) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 1130517866820010022) (lf 66527500754985) (lf 66527500754985)) (lf 1105992))) (node (node (node (lf 1409392645) (lf 10469720092) (lf 1409392645) (lf 1409392645)) (node (lf 3288670217) (lf 9372026945722454507560) (lf 3288670217) (lf 3288670217)) (node (lf 663631) (lf 1008918473831350348) (lf 663631) (lf 663631)) (node (lf 2040053) (lf 936823494652968968) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 112163071557696) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 954862084163272756) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441649815) (lf 9150666047623862812768) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326231) (lf 882790193923653658) (lf 3326231) (lf 3326231))) (node (node (lf 1252047976952643590) (lf 16643981418) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1126002723126591642) (lf 117659958820950) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338129) (lf 137998775910422) (lf 6510338129) (lf 6510338129)) (lf 3342673)) (node (node (lf 53330676293661) (lf 1008892085552283676) (lf 53330676293661) (lf 53330676293661)) (node (lf 118211393151171) (lf 963875880487796800) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789388457) (lf 1130517867491098672) (lf 132506789388457) (lf 132506789388457)) (lf 16107266160))) (node (node (node (lf 1237127) (lf 123156577386536) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 864785692495446060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395977) (lf 1144030862041104468) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 5534689831825006821388) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 15301640264) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497320616) (lf 1144013269855158324) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332287332425) (lf 1144050653250650218) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 1044953867785797668) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 864791194482769948) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581232) (lf 12214681702) (lf 1581232) (lf 1581232)) (node (lf 6913040483) (lf 1130511268944838682) (lf 6913040483) (lf 6913040483)) (lf 3309929)) (node (node (lf 1008911880453062800) (lf 8264952085320225423400) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852101) (lf 9372062987713613070400) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080994217999302828) (lf 1130514570432561222) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 105565331185728))) (node (node (node (lf 92368641532036) (lf 102266661453876) (lf 92368641532036) (lf 92368641532036)) (node (lf 97318390292621) (lf 1144008871808548908) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823360118928) (lf 117654590013526) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114808542) (lf 6272586616372495335436) (lf 17114808542) (lf 17114808542))) (node (node (lf 14027071633) (lf 14227947604) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 918839889314283584) (lf 12550824099) (lf 12550824099)) (node (lf 6107521051) (lf 1130522262853320712) (lf 6107521051) (lf 6107521051)) (node (lf 3391797) (lf 8560262121186212380714) (lf 3391797) (lf 3391797))) (node (node (lf 2214830107) (lf 864776896402423836) (lf 2214830107) (lf 2214830107)) (node (lf 8338874188302428700867) (lf 918836585679126586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099005867797004484) (lf 137999849668644) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3219847)) (node (node (lf 55528894341157) (lf 9371810772940340330536) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 123151745499208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161873) (lf 6124949611188743929864) (lf 7584161873) (lf 7584161873)) (lf 9060532296))))) (node (node (node (node (node (lf 548869) (lf 1080976068271767559) (lf 548869) (lf 548869)) (node (lf 10846892702916925472774) (lf 92365822427176) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 927853687049044106) (lf 1117015860944044104) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507057856721) (lf 7674476113383164837896) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1155211) (lf 117659824472116) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 1144008871808679980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 1144031961552830550) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 7231889365801174908940) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (node (lf 16376045746) (lf 105565330915392) (lf 16376045746) (lf 16376045746)) (node (lf 745501) (lf 1130485979237498892) (lf 745501) (lf 745501)) (node (lf 3309881) (lf 936857579513495614) (lf 3309881) (lf 3309881))) (node (node (lf 86322065875085) (lf 918820090991411228) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 1080966172667232314) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 138001997414436) (lf 57731273252903) (lf 57731273252903)) (lf 10470121500))) (node (node (node (lf 1335435) (lf 136348770959466) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 1144006672785293352) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 7305658325498614562824) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 1491046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 1144013269854912564) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 136347495776346) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 7674728321559367811092) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670533) (lf 139653010145376) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405189058732654632) (lf 1144026467752984652) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 105785658223678075989245982) (lf 137998641692692) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293511) (lf 8191327260602071187536) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 954848889755303964) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839556) (lf 105560230395968) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66527500738601) (lf 138000118300714) (lf 66527500738601) (lf 66527500738601)) (lf 14362435670))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 810742497772208172) (lf 128104447402121) (lf 128104447402121)) (node (lf 647239) (lf 1144026463994691660) (lf 647239) (lf 647239)) (node (lf 8523817079) (lf 7969876220142187741192) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 125357211287616) (lf 1695883) (lf 1695883)) (node (lf 106114751766697) (lf 9371909858729212428340) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061571270) (lf 1144039658134224996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178785) (lf 882793492458536992) (lf 3178785) (lf 3178785))) (node (node (lf 118209782210711) (lf 756690504137375772) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823216705567) (lf 12214681690) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510223393) (lf 1130511268676403222) (lf 6510223393) (lf 6510223393)) (lf 3162463)) (node (node (lf 106113677910173) (lf 85769021341724) (lf 106113677910173) (lf 106113677910173)) (node (lf 963883583311200390) (lf 105560230543424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080077480) (lf 138001997414462) (lf 136355080077480) (lf 136355080077480)) (lf 1144000076588236828))) (node (node (node (lf 40134926016521) (lf 136350717116456) (lf 40134926016521) (lf 40134926016521)) (node (lf 6862972516324592599178) (lf 1144008871808401452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901283135817486237712) (lf 1026937270387376212) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1121531563521933528) (lf 6272559594774731063308) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288604689) (lf 17046683720) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 102266795786298) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 1130488177992351752) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244331) (lf 8560199068592405823526) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 1008906382558887964) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1144046258962284656) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1130531060154433562) (lf 1876069) (lf 1876069)) (lf 3309935)) (node (node (lf 11476983971) (lf 864791195288076328) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 112157300195400) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523751527) (lf 1130517869235929162) (lf 8523751527) (lf 8523751527)) (lf 102260621656071)))) (node (node (node (node (lf 286739) (lf 1144031961552699403) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 7822338313941447966760) (lf 100616656707747) (lf 100616656707747)) (node (lf 113263322349706) (lf 1117018059967332424) (lf 113263322349706) (lf 113263322349706)) (node (lf 132506990739664) (lf 7674539163777948139528) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1155085) (lf 12080431156) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1080963978207559732) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 123152148201562) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 1144019870683217984) (lf 135801968320663) (lf 135801968320663)) (node (lf 696397) (lf 1130494775330652172) (lf 696397) (lf 696397)) (node (lf 3162431) (lf 7674737355146901635140) (lf 3162431) (lf 3162431))) (node (node (lf 87971467575436) (lf 85768752660508) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926681079912863791333380) (lf 9371972912422530613306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 138004279394340) (lf 66527500755045) (lf 66527500755045)) (lf 12080021515))) (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 9150593959243499175976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062963875027697804) (lf 112157031874636) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056419) (lf 765686707604766728) (lf 2056419) (lf 2056419))) (node (node (lf 253969) (lf 17047142526) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 918833286875807796) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 1144050653250650202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 693636810148102166) (lf 3326223) (lf 3326223))) (node (node (lf 954848892909928580) (lf 136354743648356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1026937275487649876) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621446862) (lf 137998641905684) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3244363)) (node (node (lf 14966595743) (lf 1026906483659063324) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 918839884214009920) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129453998121) (lf 1130517867088445482) (lf 62129453998121) (lf 62129453998121)) (lf 15033491552))) (node (node (node (lf 13221601413) (lf 102265856147496) (lf 13221601413) (lf 13221601413)) (node (lf 127554691580040) (lf 100067101589548) (lf 127554691580040) (lf 127554691580040)) (node (lf 14966989007) (lf 963886875604074580) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 8560181037701221892104) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 136352327729216) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 1080962874132348980) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 136347495776358) (lf 1777753) (lf 1777753)) (node (lf 3293473) (lf 1044926379994693668) (lf 3293473) (lf 3293473))) (node (node (lf 963870386419851398) (lf 7527046286976412385308) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11732696719070832476190) (lf 1026943872557416544) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025113761) (lf 1130525562327777302) (lf 123710025113761) (lf 123710025113761)) (lf 3514795)) (node (node (lf 123705863938193) (lf 774711499716657192) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 9150593972437638709312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 138003608223806) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1080956277062172679))) (node (node (node (lf 9740205152082650513412) (lf 105564659515436) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 837765199679471754) (lf 954857685043019820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178595533) (lf 1117009263874326612) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056429) (lf 7305577262904345001996) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 131955086458956) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 102266795933754) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570708) (lf 1130496974085505032) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3440941) (lf 7969786166841337839658) (lf 3440941) (lf 3440941))) (node (node (lf 711654513434574986) (lf 1080963976596946972) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624713411) (lf 8855301948771138011194) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 1130500274231050272) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 15235113123) (lf 837761896781660200) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 116555346772040) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181492303) (lf 1130522267685158992) (lf 7181492303) (lf 7181492303)) (lf 102261695397895)))) (node (node (node (node (lf 1138821) (lf 9328967770) (lf 1138821) (lf 1138821)) (node (lf 783718705347707014) (lf 8855355982071061905448) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388921869) (lf 139646433280072) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085497268139327664) (lf 882780298319003656) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 81000834017446539126980612) (lf 139650057355316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 7822284277342989189172) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 1144037459110920282) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293449) (lf 999876089398935564) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 868442) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 12214648904) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034775) (lf 1130511268005314572) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 7969930296323065118788) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 8412634117704157593628) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 1080966172667363386) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243913) (lf 1130511269750145062) (lf 62129454243913) (lf 62129454243913)) (lf 12885426183))) (node (node (node (lf 1409359877) (lf 112160655638556) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 1080956277062680616) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 1144026463994593356) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 882780298319216648) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 136351925076026) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 954862083089530932) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881991) (lf 1144037459110969440) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227927) (lf 8560172038198548529174) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 16643981414) (lf 1237015) (lf 1237015)) (node (lf 137451504287914) (lf 1144030865799495764) (lf 137451504287914) (lf 137451504287914)) (node (lf 9371954918370892693662) (lf 1130525562193559572) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178833)) (node (node (lf 999887088878043286) (lf 1116978477548650524) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 98531217821732469624815622) (lf 8855392024062220468288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 138000520953904) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 835595))) (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 837764095804915756) (lf 32438747504683) (lf 32438747504683)) (node (lf 999913480378728646) (lf 116555346821204) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 17114783959) (lf 8560226073697495678984) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187857) (lf 14362001480) (lf 1187857) (lf 1187857)) (node (lf 132503030800529) (lf 9150593965840568942644) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332287348809) (lf 1144050653250650214) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 972874282441244708) (lf 3162407) (lf 3162407))) (node (node (lf 32437539397651) (lf 8264952078723155656732) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356162593) (lf 125356540248164) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709957996704) (lf 1130496975293464602) (lf 123709957996704) (lf 123709957996704)) (lf 3457381)) (node (node (lf 1008894837821505680) (lf 7084360464600666636328) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745223) (lf 1080969471202246720) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676941) (lf 1130517868833275972) (lf 15906676941) (lf 15906676941)) (lf 94567328989228))) (node (node (node (lf 756683911430455428) (lf 123156845821996) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 94564845830188) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 1144030862041235540) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884563509310) (lf 8191020978444014092300) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456905) (lf 123159530176596) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 1116994974384062522) (lf 12550856883) (lf 12550856883)) (node (lf 136354476007636) (lf 1130512367248523272) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260721) (lf 8560172049193664806954) (lf 3260721) (lf 3260721))) (node (node (lf 1286173) (lf 837755299711893532) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1144016568389795898) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 1130514567882424352) (lf 130307766132933) (lf 130307766132933)) (lf 3449251)) (node (node (lf 55528357437477) (lf 8265006128515753967656) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 117654858416200) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584177087937364014) (lf 1130531064717836382) (lf 13503584177087937364014) (lf 13503584177087937364014)) (lf 1080969471201902599)))) (node (node (node (node (lf 1204359) (lf 139647037456474) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 9150539916047970631720) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 954875277229064268) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056437) (lf 1044909887320260616) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 13691699276) (lf 112710479093893) (lf 112710479093893)) (node (lf 385063) (lf 9371810779537410097204) (lf 385063) (lf 385063)) (node (lf 1098997070630109380) (lf 131948912361562) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244301) (lf 8191327223218675843084) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626131) (lf 125359358771296) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705077) (lf 112162400583756) (lf 8120705077) (lf 8120705077)) (node (lf 69825364451359) (lf 1130525561656688652) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162439) (lf 8560226107782356140102) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839618) (lf 954868679756546112) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273269289) (lf 1130522264866586662) (lf 57731273269289) (lf 57731273269289)) (lf 1138760))) (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (node (lf 7046832169) (lf 9372062974519473537064) (lf 7046832169) (lf 7046832169)) (node (lf 5302214727) (lf 8855446073854818779212) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 999873890375680008) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 116561118134336) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 8855392017465150701620) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415255) (lf 9372026976508780085344) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195163) (lf 999883785980330010) (lf 3195163) (lf 3195163))) (node (node (lf 1252047977422446598) (lf 17046683754) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 35738356244527) (lf 1144031965311123542) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338081) (lf 1130494776001740822) (lf 6510338081) (lf 6510338081)) (lf 3473749)) (node (node (lf 10625612834976808796176) (lf 8855446047466539712540) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 963883583311200390) (lf 8855401031261475225664) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835899561) (lf 1130522265537675312) (lf 136904835899561) (lf 136904835899561)) (lf 16644137080))) (node (node (node (lf 1368199) (lf 125355600674856) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 864785693300752428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 8412724220483030745172) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121032793) (lf 5682263784414951669772) (lf 8121032793) (lf 8121032793))) (node (node (lf 5435957261) (lf 835656) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 1116991671688314932) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769429) (lf 9372063014101892137072) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 8560054953404329705510) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 100066027700252) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581216) (lf 131953610063974) (lf 1581216) (lf 1581216)) (node (lf 7181475939) (lf 1130512368456482842) (lf 7181475939) (lf 7181475939)) (lf 3342697)) (node (node (lf 1335331) (lf 810740298748952616) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 954875276826345544) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584178279) (lf 1130517868967493702) (lf 7584178279) (lf 7584178279)) (lf 105565330604043))) (node (node (node (lf 106507) (lf 105565196386356) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 8412724198492798189612) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898670224) (lf 117654858448982) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3187075) (lf 7969687071156861091852) (lf 3187075) (lf 3187075))) (node (node (lf 14027202705) (lf 131955623329876) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 954868686333313088) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 1130525561388253192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 891820483057057854) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 8265006121918684200988) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 138000118136868) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 918826688061177896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385855918090) (lf 6845841480) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584161841) (lf 630578718783406088) (lf 7584161841) (lf 7584161841)) (lf 9329000520))))))
set_option maxRecDepth 524288 in
private def p34746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3edc6a280ed20aa06146b88199030e34bc02a81390d6a1dec358811d0086360a359cd5b216e35c40d58feb1a2a036435950b781c21aca7dbc1b11f6d1ace859805304e201a4348877d0d66047468a90b584ee360a08ec0890cda061c697811d02ee05c40b980bd003202920c3c0890cda061a859c0890cda00d401b8d151a5e061e085818702e53fe60778ff8a163109c05450af9aae17346b050ad844e366a7a5cf4b19cd42ae0248faca10f11142209086a15308cc6be50a781da4152852c0bd01863eba851d0a3214a34140bc8d08a14b06040bd8d22a14734946a8817f1a15401e80385f380ae1aac36e80b70be60832848c77b0dc541ce84890731a2142866d68f811b55427e20584210822427601a8094a13707942c4820ca133015c7dc820b0b1236aa84bc7710db5425609c8d40a127038c06e8ce0a12309e413a8d7ea11f1b2c846c7710d2541c602b822920e1422e2e68d9aa113110c22390879b363e046cc508580aa420e05b900d0281420633584a7095a14e46d0507f81d602da384c7830e1137962c285891bc941f61b78432884302347c0840b1a3210846ef4bd581ce038c6744bd38cd62f4c5ea85e717b141ee0f08208a0f31b9480e82b4a0ef12a463f507582ee058a839c2731a192d8e3358b6516c6179c5ae5071806e01a2837cd9b0b12377280fd01f012d41b67d982b4a0d735546b085891f02357a834d0511eb5419e6ef90351be13f1e30d8fc70ea141962f385df1951418e7e28d10a0c31df4372500ba0161b6a82fc1d106c5417602b903ea06b115481a505b8bc2328a82cc19702f602dc04a90578d4a1dec34d5055810e011c05250538cda19ac5ca85e11721414602e904f80ea41360238049032119fe01a868900da082434780130cfe1c7c1da4fc388963f0a800c443088e377236bc7290d1702dc34586ae8d131b5c36f867f0d121a3c3939000a0971aa405b4ffb9ff60a543368ffd1aae36ac6d78cef088e180464f8b9302ba1a0e05b86a50d5219fc341868f0e464006800806ca0931dc439150478a6a131a822c6df0e9a1c9a821c05700b23662820c1df04dd40fe0f282089f87021c7e1503d86d612b41dd50358cd640d281dc589076940e6015826ea06f3fac6b75035898a14e2819c443088e40c66dd8f811b7140be2e6836b09fe10027dbc0891f6d40b601a80d91fe140ae0248f58a0533e046f150278d6e04e2812c107202d408e02a80e3047a02dc35286a90cfe1a0c34786b7204301a40018138a00b401405b501f8d3a40763be86f2a037023422580d4a033403405b5017a01202da80ac7710d6d2f563358bdb17ae17b45ea501381ce0d647da50118bc221a2807c05f00ed403635b900b8ee21aa2804c6ab200f3db409c50058d5a0adc37cc6890df1400e11e8ce6a003001c1da4fff8b9a352a7fec0810106355a7fdc0eb01c633ea7fcc08703123eba7fbc05506060c9409c8ff58e023fce3bd86b49a4f021c0bb8179014a01346934ff180d202dc7d8cfb10d1d1b0e3b286c29b0b361467583cf1b0d3fbe33681e704dd3dee7bd82b09f933f2436b4fed833e04e27f5c1851fa93fa61ac82b09fcf1dec36b407380b601ca7f2c77d0d7d3f8e07783629fc31dec38f4fdf8efa1a9a7eec1bf1fb702dc7eccfb10d8d3f5e02380769fab19b404481709fa704240a44fd1840e3f3e35c87650db93f3609c80691f971ad47e4c77b0d1d3f1e3c1876e9f8b011c03a4fc38842102a7b2c08d1ec93f0635d81e5040e3efe34486de8ec31dfc3b04fbd8dbe02dc34486ac9f6f19b47db4fbb81123eda7dcc1e5040d3ede08881749f6b0ac47d9c0b70de23ec63bd86a49f5f01340524fab9f5601da7d6c05b00f11dae24e81328d1b1a343b54fab8cde18bc30f804b0afd3ea607680749f4f012c7a14fa581da01da7d1c0f500e53e863368f9f811205d27cec36d1e8e0f0422a85528ccb190427486649f3707a40f5863a9f3319043384f978c8e19da37ec77f0df93e563218f94895f193c1d684ae9f2b0bbc1844f938caa3e4631e86649f1f19ac32886789f1b07442ad47438f061d0a7c5c66d06720cec17e82689f130d847c3c2d9058a03527c2c02b005a159204cc099039e063a7c1c62f0c4219c2240c2a704d111e623c80c10901045e26284c1022d3e06046845106ea103a7bfc643060d3df67be8e5507a639327becf731cae0f5c7254f7b8dae3de63bd86f0867b19b419e470f8ef61c3a7bbc66b0ce13dd606080d103ad3dce1f483d11c9d3dc603083c09edf1c947b6c7650d713dae17883069ed3031c06680309ecf018422883be9ecb114c2074f638ca2194c2974f6180b603f403a4f5f81ea06b40ea4f5d835e14c27adc0f5035a075a7acc0f50e8f016c03a41dd8ef61d1a0ecc1dd017a0762334c63d0cd13d5e31e86510cc93d562a78f53889e11fa7a8c71f1e9f1dec39b4f4d889e11fc05e85349e9733e427f8cfe9e93190c2c04407811a0dbc2034f47889a14ce030836d078114be29980d10a5d3d16226847e9e87016c07c80769e8306bc2a7844f0a693cfe02d844d07813cf602d80f900e9101e20e844b080d3cee22683be8c4718e431183069e73079c1334f378eea1d4e3bf87529e6b176c33847818f061e02799c48b091a00c2798c5e30bca02da797c1e7054e086a13dc2af04f53cb622f84631881) (ReplayFast.packedGroup 6 0x2d4e1118b531b054336335866d169a0d0c5774b5383560874111822f019e06cc7db86330c4e081418d80bd219a2d4c17150e99aee3e046ba50e58d9a1ae40ca80c300a619b409c813f0202145c86fc17302ee07025a9cd690cd636346c7860d16a6362a866c1ab0446437c0d98195019e014c1a88d83053a43346bf8d8d04fa439468650c5a18a439e33a834c96a7155c33a854516a54396224867500fe438e05b834d0d5643863b28712a1bf03846b450cd853a054c19881ab0366065402990cd0eca1ae43668713069a433c33a8d7aa19f065406180530cda04e40df8101219d43761118d829fb302dc7ec81c494c33edc0d58d3b1a8a0d5c0d98d4f21a20654335866d1f6a09c43998d4104b629845b850db86a2436613882daa1af088c69e50d5810601fc6a090d384fa341a868c441088a352c7c08d48a19f05dc0b950cd852e079404186ab0dba432e05b85ef04194326083819f01060cbc0b08f79202a1b02863c33516d93f7e00a80b71fbe1a02375c74d0dd5431638a874d0d5a430e22480b6a18301740da84b902951c763b8871ca17f0a8c6c847298e2e1ca213ec0870cda09f413550bda0ae02da85dc6a7016d42d607080d91ad642d468750b9820a040c6aa8fb71a7d42de6d2832f1b6d423e045877ea007423c0df4fef865e05827edc05301b2024c0358fb1a11a1a7a7bcc1070271348e197825c99b7020c12e4171811219b415282db017a03c40b88cd19f42042c0c94cc98cde19b4145828916a30a8c137477f8cda2d42385c77f0e152f4602980e1033206fc09c8b09a02a1b2a198c331027b04f45e88d5920062c24691813d043a42aa5e8cb091a4604f410e8bd100b6012407b807697a3339c09e82371aa52e66319862706251a8e3a686a28d171a2c39e4b6580b606448268fa496a3079c153826e9613046458488910606354a584c61f0c660c22570c6eb002a2b7e3a6868694c33edc5304adb854a0852549c0b71f6201aa543c019008e064c0b941c39fb6070a540c0f506c129860d98a518cea353a3ebc6ad016d19de6ad8fb71a8904f6431811d8cda04741758677027a3edc3eb8db71a8a01545288d710332298406780d10366373c5408da704de3fbc0178d95081e0a446e480850882404a540c449150129867db87d71a8a29446b8819900aa36dc33b866d02ea05c4015802d0216064c5308da7150210d42218a83881e3722540c28f0106404a530cfb71a8a066402a866d0e6609bc05180d3051a102c6e480850886404a528c6770fae3edc6a280551b6e19ac33681ab02ea05c47f5802b005a042c0bb8d151a5e01fc06e803d01261a743be86a70de6294413780d3051a103c15a8dc90c02110c6e580b71e82069c6e74a518c66189c3378287062a294252bc26f1b4d1f5e7db8a570fae18cc313831494af18cc3138315066b0d443368334827b19b46ad813d14ae0d4419ac33515e9295e6ad813d05d61f5e1ae870c8dc71b8c7bc82b08e1b19b4386413d827a18cc313821106251e163008b968e3319ac3368a57150e0d0c530413d85d6047438c813d1aa91c666ad86770cd619b47f7871914ae2a1c1a1835d14c11c6633782848e1b0cd45b6413d85d608141ae813c8cef19bc0458087050e1f5a09ec2eb1ab2356c336813d1ab618cc31383130669193602b866d1f72081c8208d5685d70474175861f0c6618bc313866b0cde0cc46ad864d05960b1c19a86770686336c18982451ace15ec668858d199119de32682c705962f4a326c3311ab60bac30f86330c5e189c335866f150e0d0c5308a5105aa2a1418982451ace15ec541858d15010cd63358b6506862c22198cfb70c66189c19a42eb8cda295c16382eb16d9047608e825685d7187c31986270cda2bd41898245060e198c549831f1731095e33688b4827b0d4c5b6411d85d6356c7db8d4500aa09c43998da704ae2b6c6ca8fb90dbe1d3435d86330c4e0c6c5a38331023a3e840ca81b31b9e147409f411d85d6356c7db8d4500aa09c43998da704ae2b6c6ca8fb90dbe1d3435d8331023a1c3438c8785020204e409e81a70c9a19da56dc2710e66369c7db86330c4e0c5456d8db706ba09d45848d1506b242d46b84adb8c3e18cc317866f048a360c183857b151a07f45ab4ad988863722399c0890cda09b4135802b019e3e82175cad90c66189c1758fb7066b0c5445442eb84e219b46ab87330116077c136411d823a2b6419a82eb05d21ccc7db833106863edc044861f0c66189c336831516122a341af83090356042c0ba473384e219ac337866d1aae022c136826b003600bc0f380bf01a60a34151840f1aa635546ac8d6104f2015c10380850886342436f80a90e9a1044356873307fa0da46ae84271ac6184c0758601016e0d1c66d4ad996a22b841a182710c3e18cc31786270cde354c13982771ab2342418390b7062609143318d670af62f4456c8adb0b1e2b7a5e8c27103fa0c0c5e88d231ff20d7a85bcb09151a0d7c1818ff91a452b863358b651aa609cc6ac861f0c6618bc313866b0cde0c4c183824515c215ec0fe8cc896a33edc19883431f6e022431986270cda0c545a38b0906be06ac0b881d10a022d4285ac1ab1fd50cc631986270cd60c545b2411d86620ccc17682e902391ace7fc8362823b1acc08e46b1808e03b43a3411d84e2356c67990b51a2a)) (q (ReplayFast.packedGroup 6 0x33c06180530cda05ec0df90b50d9a0cbc3b28d910d4209ac1388035012542d608380810d92058284ec0391b05295e06780c30cda077c0f28a56838306e409b8205036e19ac84e8dcb038237141e783e51b8e373425b854b0a5d42761ea83eb2172371c25b8dcc838308146ad8107010206e409b81b701c2065406880bd00a642d409d86b50ef61a6c36390cb038214ec23d8411084e427468a50cb817a030c0bc817b1a5e345402690c9884e029a85ac0d1019219ac253852f0a96373425590b51b8d42e606880c907aa0f846e38dc5216b0db41df46c98cd61b0435f87710efa1adc364813b204f07044e5c4a70a7614ba12cc35101c208140ca805304b20cfc6aa8f790d6a1dec3478d7d007208dc03445f3806a272a19fc205067e354c07081950446409a19fc195210e0cfc07080531ef21ad43bd868f0be6344c6c08035044601a2843c0e104520a445a945f380a606547bc86b90eca1ad43bd869b067e0384843902701c202f40678053043a0b6c13890b5053e17ca85ac081019e030c33681df000a09bc68889cb82f6024a2f9c6ab0102065405b86dd0cd619b410685ef0be632a45cd815b1395421e02981951ef21ae43b286e90dba1aac04080e1017a033c0f28297016e2d4c106821d05b609c42f7825e867f03840ca80bd019e014c19f80811ef21ae43b286ab0dba1ba4843821d0452088c6c0827d05b609c46bf81e5052e432c12f425984b206e4102818f00a60cfc8438223045205dc6c080cf04fa35fc8648d82a10f03840ca9027853e2d4a19fc0e1040a0654067833f16a60a4414b8d5904fa355a19fc2050446354a12cc1b9040a063c0bb80e1026e065406880c300a6355404081071ef21ad435c86b70ef61d943b8868f0d561b040b0816304b2366c7c0840b1f86108c6cc8d9d1b2e0f5401d806a84b302040ca86330c4e0c6c6ca8335067e0fdc05b4205832a034406780c30c66189c3368fb7036606ac10290df04b20c6c85a8d951b4235ac87d90871b221ccc1378271005600bc0b9840f02ee366c042902706ae43346c990e504fa1d9468786a10125409e87d90b5037e2f4436690b90eca34a435081870126343a12cd0df035606cc7db908f21fe202c22482589017189c318808300fe02146b68d111b5a42847c08fc3095a13342ab8daf0a8a202a12cd08f21be06ac0ca805304b2369c6b680e1054202dc35490cf0ee2000c81350cfa1be06ac8478d6d01c2369c87f8195017a033c06180530cda1a94354877b0ee21a6c34786c70d6e01a409c90cf043a04041a8835702e636940bb82db220e09c40494259a1de437c0ca805304b2000c85981390532406212cd0ef21be065406780c90186014c336825902e600ac08081390d6a1dec34780692203087410b50ef81b2440a12cc1ab00c609648778259221605dc87f90df02a60cc40d5819500a602dc35286a90d56441c3bd87710eca440436386b70e2609d412d813f1ade36dc0e0851b069d442e14c828f1b6d09660bb90ff032a014c12c9103220e442614d80b6a20f437c0d58fb7032a014c31986270cd61a9435486ab0ef61dc43b286c70d6e04e409f8103220a43940e0851b062a2d32882cd0b030e3492881c153066206ac07080e51af2342c7e185cd1aed09660bb8153066206ac0ca805301b244041388259016e1a943bd868f00d208741af8170a203036487f90df032a0344064805301261a7c34e87710efa1adc353813f016e129c2568299078a371a87fd08f21be06ac0d9819500a6373c6bd8db301c2020c14c90ff016e1a94354877b0ee21b1c35b8355219d43fe0d990fd888637ac7c084471bc543de2e68deaa10f08148438d95216a054c198819500a6020c14c80b70d521dc439190f7211543ee01a80371a1e061c69450f980a600ec1f3806aa1ef081484390df01a2030c0298f81081e36641b2836f095a0ecc1e78d96a1eb0d5c15c4d8581a2030c02980631b123e042078d8706ca0dbc2568d85076543ce2568b80a1e30f3c1da50df9f6e06cc6a790d11a8a081469f908f1a820a640d58d3b01c206540298083016e1aac3b287130cea43561aa834c8fc715142354205835606cc7db8195019e014c3f18d3b1a8a353c070829d21a2081486a80b70d521dc436d90d714c3033c061866d1f72081c8208d40840b3edc3f18d45053a06ac69d80e10c66189c102831b02a60cc402983611a8608a41ab87df14c11f8e0d580630fc6437c877c0e117aa35ba86fc7e321be43b611482231b01437e0ca90df21870a745a94fcd819e030c3368fb9040e41046b64b5380a640843a686df040e003c0028fcc8fc706cc0ca80cf0186014c3368b5321be0a7486187e320421d3436f8fb9040e41046d9502180a61a5c35d9020a1872d4c86f829d03560654067805301c20364685818704fa34946b681031f723f3c09c47e396a6437c14e819500a61f8c3b286ab0dba081c00590c28fc72d4c86f829d1f6e18cc31382050636054c19881ab032a014c33590ed21ca19d44f687e321de0b2c5b385df1e62402e805820aa1df19ac3368af90e66294c12d8d6ca1db2d4c86f8fb70c66189c102831b0cd643ae33a8b4ca1bf3edc3198627040a0c6c0d581b3032a030c029866b0cda42cc6b88dcf01c201a434786930d2a1dec3b887650d6a1b2c8728139027e2d34080851b21bd) (ReplayFast.packedGroup 6 0x65406780c30cd619b46aa8d5b1aa235646ab867504520d5c13787f903be445a032c259035a17cc1b08449040a065404180651aaa356c6a88d5903ca08a41ab91168be711245308205032a034406180530be60cc46aa90cf1ffa355c85780b70b9a3e0420786a920d6357c1b2836f0ee2357439190f0a19f08140ca80d1019e032406180530cda09bc13e802f03be34246a9807f04463ef42c483c11abd17ce2248a6104b206b40ca8053010202dc35487710db617cc8838d6a8be71124530819500a6020405b86a90ee21c8c032817d0d561d943a586a50ef61a3c34d8259035a081406780c30cda433c86890d70cea434c27f8dad04d609f413885f31a35435e04080cf018619b46d3826b04fa09c42f98d14a1a7298412c81ad032a03440648527094e434c1e28daaa1a70814067866b04fa063c4dc817b21723432868c66b1b2a366c6c8867509fe09f40c78d0f02f626e2867c44914c206540298081016e1aa43b8872300ca05f435587650e96433c6ca8d9b0a7f19d427f853f0a45433e224819500a6020405b86a90ee21b6c352877b0d36033c061866d0b1240ec137826b04fa077c1388209044617cc686503b8cd6369c6d6867509fe328a0bec0d1019e030c029866d07e2103c017836506de09bc6d48d91219e4282032c44914c206540298081016e1aa43b886db0e461a9c3be872d0d7e1a943bd869b04b206b406880c302fa3e04205840f08220d9481d836f08b23f0c86890d300ca34640bd909ea1a702046cb8d0f007605ec04a40658102014c2c4903f076a01941e790591a2d43460298d6b1aea35cc867c58921e140ee06180d104b206b4224819500a6020405b86a70efa1afc396817d081e0d947c086a90ee21c8c8678d6b1af235d41ea903aa19f22e412c81ad0aae030c0688449032a014c04080b70d4e1df435f872d0d561d94389817d081610447c086a50ef61cdc34d866b0cda433c33a832f06962e545c681bd0a8a427c2c48d9ca19f372c6e3854507aa11920bec081089206544f690c51b9213fc2e6817ca18b19ac3368675065e13ec5c549ed8cda27b46b84fc18b9a2e12530c259035a22e410280cf0cda038407180d901ca35446b88d7b1ade342c6bc827d1f8635b44f6cd77065e173427f8b8484b322e412c8205032a033c06180530cda34e469f8d4f010227b48688a611a8209bc0178d3d04460a7c7e08fbd01c603648698d429f8303440648589078235227decfbd0411298612c8d3f052e22e46a790d1040a34e43358a611a9613fc2e68ca90cea35120bec401002205f40b14a6193da034406180531f02103c6a4836506de16246a383cf076a1c9c3a686df0456082245cc259036a34fc86b8259036a35140d78d3b06aa22e24f6c0cf018619b40ef81e504de350245cc05304b206d46a282051a7234fc0d78d3b01c2020414e819501a2033c061866d14c21b7c36d874d0ee21ab438880b706920cbc6a0826f005e103c326c4431a9509663198627026e096445c90e513da0c6c115864d218a443c06c910d053a04dc1028195019e014c0db90cf1b82347c13e8f791f8236ca867c107053a033c06180530cda433c197911d040e077c0f0826f1afd44760ca86df0db61d343b886bb0e2205041a6851b0a3a2c0c0e58b40a21f08ac14e819516a543a6221844721d1431612c88b921ca27b409b86330c4e0c6c115864d00a6038c862910f221b08ac886864ca21f020414e866b0cda44746d9832f15f2443c57a511d832a034406780c30cda09bc135802f04e2103c7da84431bd54316029829d0456038c3268081032a431288dc27104d5193614e8205032a033c06190ef0c9a1b6c3b8871121cd27b645c822b040a27b46ad51198b9a369a88bc29f00a6038c05b86a50d521dec3b886f10db60ae410485fb0bbe2f4a889c26f1ad9439610290e52226356a88ac1af1ae1444e45c822b21ca27b645c8a57032a014c14f82070dbe1d344f650e5826e18cc313831b21c944460718b52a21f06542f6820b0dbe1d3435685f1016d27b635d8f788d47024c35186de93cb19ac33689ed06862792886c29d032a014c0d78f790d721d9436e91079f9a088c6b4510383ca0cbc87fc27104b943be6b281af1aa1439633590cf068622ba867c66d113122e612c8d6b035e36846ca82051aaa19ac3368675219e364419788b8a19f09646b581af1b42033c09b8d950cea18cc313831b040a355406880c30cd619b4137802f081e366c27f8b4ca173014c111833f807201a212cc25901c208140ca8053067e356c0838f7917a21ad40bb877b03821a3c84ed09d00d50cfe0ca90b9210e096407080cf0186014c336829d16a60874111822f067e09ac8678f790d6e1dc43888349065e35fa867c205019e030c336826b1ffa065405e8053066235646b38d5705be07943068d63087a173405b906b0d52425c106433fa1720654070829d16a6088c09b86330c4e0c6c12c82051aa60654070829d0372014c04081071ef22f4435c86b702ee1d943b8833f0d561c441b082cf016e0d240ad8b470bc62d2285cc1b9026e08140db825901c2065406780531aaa36540838f7921722f4435b8d0f02ee05e43b88d290e2242948678d910532437e1978348a19f09c4029827d1b2635f4149823300720ac403490cba11a1bd285cc2051aaa020412c80e1032a))) (q (q (ReplayFast.packedGroup 6 0x42c40ef826321ee0cbc88f50b1835e06b41c6911d065e447c1c6911d065e06541028065211e3ff42238053054202dc353877d0d7e032485880c3006204040b0817721921cb43728deb1a3e0dac89150b1871a44741028065211e3ff4223819500a60a8405b86a70efa1cb437286bf075218bc318801d06ca0df488790b1065e19b489081b51e6237aa890c32f0cda44847988d4aa2430814032908f1ffa065402980b70d521dc435b9120a2471734130809107f944860ca80531ef142c619790b1035a447e33a86310a2a189c1d484cd0cd619b45c58b8109fe12b46a5511d80ca423c1029117a15e0cc2858c195017a030c85881772192445c0bd89eca22f346c27f91138b9a1002864c0bd01864322858c32f0cd619b40b0800f04ba19d4138897b2162063a887c38d040a01948478ffd088e065402982a1016e1aac3b2874b0d521dc435b8d570a7f36b46a38d6d221a14fc6d9510d840a01948478d57032a014c0da90f39ef235026a3c195035a06bc6a08db3095a19d427f8526871b111c1028065211e3ff40ca80d1019e032406180530816103c20e8fc308220e346d482a1092602da1c6c365003a00b40178447040a01948478ffd032a033c0648053053202dc1c684931aba345c33a832f006a351c82c81ad1ae5351e28a83a90c4e19ac3368631099a43cc6a344938d4a1dec347802f00a6124a1c6c20500ca423c7fe8447032a014c14c80b70d4a1dec34780cf01920e340d78ddb092700ec1e7910100d90e361028065211e3ff4223819500a60a6405b86a50ef61c6c34d818f221a35cc685803b079e0e3404a8493025e428a886c299088e0814032908f1ffa014c88681b51aca376c8878d1ea21b0a64223820500ca423c7fe8053221a351c6838d39221f00ec82c510d840a01948478ffd088e06540298299016e1aa43b886b70d4a1dec3478f791aba00ec1e7806aa1df129c868c1070275298688a8dce84b309646db82592066019484782591b4a08146ac832f0cda29846dc8f811b763cc62e684fd17092dbe14c832f0022004c0b383f904c529861028065211e3ff412c8da50532065402980b70d561d9438986a90ee21adc10282591ab201948478da5065e06540298a611ade2dbc6e081b51ef2350a5b7d08f1b4a0a64197867506aa0d2a530c3a90c4e19ac3368631035a06bc6a184cd1b821a0e256867517010ab6029868284b30ab41028065211e3ff40ca805321ca29845b78065211e439415682051ffa0654029866b0cda2f4c05b8f310d5235446b683610ee20cbc5b88b6d0e46173412c4bd388862f4a798c1af055a019484790e516de08147fe819500a602dc35587650e263cc433a90ef21be36ca798c20500ca423c7fe90e5032a014c05b86ab0eca1c4c1a68b6f80a6081403282ad211e43941a98b6e84b32f4c06880c300a619d42f68259035e35dc7c0840f1aea0d941b783b5079e35ca12cc0d10186014c6f58f81081e378c1b2836f04b12f4e874844917a52f6e33a810709fe058c5ecc50d0a452f4e22381af0ff12f467c08dea96df423c7fe819514c344546b88d5b1b4e373c0d68a611a8a02dc08386a70efa1afc3968a630b9a13fc0b18a838a260ffa531c19514c237247c08dc7095a4212157c065211e369c1028ffd01a2030c029803903c6005412f83650b9a2a0a156c35914c601940dc836116de0ab484790e5040a01948478ffd032a014c157823d1f690abe33585e30bd22f62156c2af17a60abc335866d055a17845b842ad855a0814032908f1ffa0654029825b1e621a943bd8d7f0d1e0cfa5b7c1b900ca19ac5318361211e081433690d106b22f6c5e48b6f17ae096c6ab8da70cea057c0ad8db3036a2f446a050d180ca423c53190e503720d84102819500a60d647fe866b200a2f6c2f88bd694c706e4032908f0cde43441b090e5050a298a883cdcf036a3512531c5fb03720814032908f1ffa0654029910d1b1a441c0da808f006a063c887827514c6356c6a281c102f63f6a531c66b06ae1c6480285f114c5443e10281b500ca423c6ab8da71a8205ec1ab810717a144360298039046601a434987710dea0ad487a82731b4d441e032908f040a065405e80531b1a06d469e8d831aa634346938d7f065e42d287ec6a5016d43c67e18dc8a1db0d5c1978a54a1a311242fd820500ca423c7fe819500a6439411e90d0a1cb442c1498da6a1af02dc83686a50ef61bc487a8da704e6360a868c0b70d4a1dec37883590571433e7fe8d5703ca3ef2814c0cf018619b40ef81e52225298622084451b9222e67c08dc680cb01942f9c29f054236520bec2d506c1019653088b9040a01946d08dcf1aca05f46d9832f21fa17ca3fcd0291bd517ce0be8db303ca08146b28081032a03440618053016e1a9c354877d0ee21b9439182630b9a37ac7c0840f1bc60d941b7858904b343c46ed417d840a3594040819501a2033c06480c300a619b4137802f03be103c6c68deb0446110c7de85890782378a032ca6104b206b40ca80530cd611242f9836100ca1fe404080b70d521dc4391817d219e35ac6ca8d9b1b2619d486850d386ae2f2a867d0d321da433a869c1ad06c2033c061866b0cda077c0f08a5704de360433a8d6d1b5a43461ab84ff1795433e224819500a6020405b86a90ee21b6c10347f984b206b41b08449040a) (ReplayFast.packedGroup 6 0x1b943898a631bc635ec7c0817902f637ac69b8d1f0b9a4294138826094c714fc14c832f0cea0d2c1aa8d751f0227b229fcdc71b9e3e0427f8dc8871b428427f8db2836f0814032908f1ffa06540298447036e355c6c79108836f0e34032908f0cda349c29f81b7170a369c53182af8b9a37220dbcd270a7e345c1c6819500a60abc0db9115216a35120dbcd27036d36160838d40855f349c0ac82ae9a4f345c1c683a900ca423c3138631037206bc5308da714c6351426684ad1b92173427f8c7e8a7f14fc1c68447040a01948478ffd032a014c6938d851a2e0e341028065211e3ff40ca86a70efa1afc0b181071a89349e29f838d088e0814032908f1ffa0654029815f1a4e361605b8d478536369a693c38d032a19ac35286a90ef61dc436386b7036e145488a8d21a20e409c89341b79a2e08140db4d17871a111c1028065211e3ff40ca8053026e441c6d3829b016e1a9c3be872d14c640bc6e44a63840a01948478ffd088e0654029838d1b4e0a6c05b80d1019e03240618493881e124c1b78dc48a7f0e341d4820500ca423c7fe86270c62056c0ab82af037206b40d78a611a8a13346d384ad053631fc2e68a62855f05dc1c68447040a01948478ffd032a014c6d38d71053605e40bd80b71a5e345435390a50efa360c13886810dca0aba1c6c447040a01948478ffd032a014c15080b70d4e1aa4355877d0ee21d9435f86e50e461d2c1c68d8f1a4e06b40d78a510a7e345c0b0912f001e0414083825d1a4209c47fc8d3d04ee341a68bc1af035a019484780d10186014c1978d471b5e35046d98dad07aa12b42078365076529467fe866b0cda345c5c58167020e294268bc32f1a8236cc33a84ad0a4d14fe0bb820500ca423c7fe8447032a014c15080b71b1e349c0d781ad071a1aa43b887230d4e1df437286bf02b644bc29f8d1721624324138825d1b0a078c69e50c981a202f4061866f014a02ac00e804f081e10aa858c6310c4e0ea4266866b0cda43243418d069bdf19d41a74d178c62189c1d484cd0cd619b4047817f21921a0c690453f8192033c05e819500ca08148478ffd04b2111c1508053016e363c69381ad035e44bc887838d0d521dc439186a70efa1b9406880c30cde37bc85891292246361413890a51a2e14fc2174d85840a01948478ffd04ba09840f18d8d0b9a36126f7c0cf00ca0964102908f1ffa111c0ca8053054202dc6c78d27071a02f4337808f051237bc0e582db05c209143074def8192033c0328259075208148478ffd088e065402982a1016e363c69381ad0cde023c1448035017a06bc897910f0c62189c266838d22620f641ea8def1bae12742785131840a01948478ffd088e065402982a1016e1aac3b287130d4a1dec3478259017a033c036821d224144be318862707521334335866d1a821a0c6d94d8f80ca081406880cf0192030c88e840f09260dbc6ae4d27871a0814032908f1ffa111c0ca8053054202dc35587650e961aa43b886b71a4e36bc6b6912f221a36cc33a85450a45349e693820500ca423c7fe8447032a014c15080b70d561d9438986a70efa1b9435f86a50ef61a3c12c80bd019e0cbc0b0800f04ba09c46c7512f871a0814032908f1ffa111c0ca8053054202dc35487710d6e1a943bd873701a2030c6d78d6d07aa44346d984ff0a8a36b42328d318822102a693c20500ca423c7fe8447032a014c15080b70d4e1df437286bf04b202f406780c9018605dc2838d2721464494197910f02ce003c082825d1a6209c402780a4a24b35b40bc8d2a9a4f141c0bb838d040a01948478ffd088e065402982a1016e1a9c3be86e50d7e02f4061912f065e059c892800f2162097413880a51a4e0f5468e512f871a0814032908f1ffa111c0ca8053054202dc352877b0d1e36bc1ea8d7f007201aa896c3d500d544ae2088464a25335046838d3d214a43fe0f190fea24f014c09d512582f635b46b481e304ee0972891c0d1017a030c20580a71a3613fc68f50b180ca423c150844704b208147fe8195017a033c0648051009a34448878d168a7f0dbc207438d840a01948478ffd088e065402982a1016e1aac3b2874b0d521dc435b838d223a14fc1c6911d040a01948478ffd088e065402982a1016e1a9c3be86e5065e448c12e82712161448e1028065211e3ff4223819500a60a8405b86a50ef61a3c12c80cf0192077c0028217043a0cfc1ed806ca16342c41c6911d065e0814032908f1ffa111c0ca8053054202dc35587650e261a943bd868f04b202f40678d8f9a4e0f6c890833f80a60874122833f1b1d349e1028065211e3ff4223819500a60a8405b86ab0eca1c4c353877d0d7e1a943bd868f04b202f40679121043a01b40018035007205846b48d271a19448616d83510691443e02980b70d561d9438986a70efa1b94352877b0d1e00ec1e7806d043a085c0ef825d21b7436c1a450b1871a4474197820500ca423c7fe8447032a014c15080b70d4e1df439686e50d7e02f406181ad035e42c488f8ddb1a9e37ac1b481070b9a058413083fd02ee09c420880910156347a858c1af035a0e3488e832f040a01948478ffd088e065402982a1016e1a9c3be86bf21620144027911f2193353c69b8d1f020e05fc0b050b1835e06b41c6911d065e0814032908f1ffa111c0ca8053054202dc353877d0dca)) (q (ReplayFast.packedGroup 6 0x56c4e34b778cda19ac5bb41c1811a019433680d701c6036407281c104de008406a844b1b7a09f468e5027806a025a5cac66b0cda41bc5ca4b8d9bce19ac33685571aee15145c64fc189f613f46f54dd5886e014c1b58dd49f5f014c6eac3d507690596029877f1b420a740b28d8c9b0b038c06c8d1282bf057c05b4d738e6e119a69bc2291f7906de336808b04de00840db4bd39a360a1c13a90ec836f19bc336808b04d606dc06a4b8187662b86253814a8e93014c0ef800503ca01b48808d9a8d9305dc06080c702f205ec69a8faf1a35081601180d4836f03cc1454165816e088c01c815f8d5242340364065840a057c06c80e500ca34246b18fc3223901960af80e501b2034433681b7035e059421086c90e9201946e782af9bd60cbc7e040658e921b240af80d901ca03440b284210cd619b40328b85171619d41574a63894e04ea032c74901a2057c07281650d92036421081b7035e06b43138631065e35146e485cd00ca132483b8dcc80cb06dc068806502be038c07281650e920cbc06c84211b92173468a8dcb211e42dc36480bd0aa2300423d847f084e18346e283e71ba11d26068806502ca423c0648dab078a01940af908f036e369c0d78db30cea06b46a081070d9202cc0ca8053094e149c3a487710d6e04ea364c15f01b203940688165084206dc0d781ad00ca423c313866b0cda18c429f838d0d920cbc5318deb0cea2b842648de909522e02570c165036e06bc068806502be038c06c80e50a7e10845318deb0cea346c6f38dbb211e0e3419780bd0cd619b42a88b7708f611fc213860d1baa0f9c6f64a6382ca06dc0d78065211e0e3429f88b5865e19b42e688b482cb06dc0d781ad02be039406c8065211e189c335866d0c620ea4266816513da2f4c1978b851716173433a8a6315c2353a5e9c6310c4e0ea42668dcf1a8a372c68a84ad1f860abc63f49ed8c62189c1d484cd0cd6369c6a08db3095a19d464141658c6206dc0d78627035a0ea4266815f01ca0364032908f03821b244f6832f15c205945314ae18d062a0e68f8fc31be11a0e335866d0d05298e88f8dea82cb0194847815f01b203940db81af038227b419781ad0d92041c05882051ffa0dac27f85cd02ca36324f6cdcf1b96345427f90f08d932f4c6838fc31a9907066d98d111b5e13fc7e18dac836f057c07080d91a1603946bc8fc31aee01948478d6d0b9a19b46b881b7065e0da45c28d7307e6109c5be41b782be038406c8d0b01ca35e47e18d7700ca423c6b685cd016208147fe8d7113da0cbc6bd81b51a76041c6b4816580a600e40f18ae104c5057e10281b702be357c7c0911c82bf06dc1028065211e3ff40ca805302be07040d681af1a42298c05b86a70d561df43b286bf0dca1cb43a586c902c605946c246c98d923e0469b8b6f020e059c1978dc90b9a2a0a69bcda7214235045ed8db28d9335246d58dc7020e098619781668383057c1028065211e3ff40ca80530cd619b481381b51a4207043648f8104c2059435f877d0d4e42c405b416582c60594083832f1a89098603281b71a4208148478ffd032a014c6938d37016d07060af81b701a219ac336826103822e3c7c090b195b242961978b8b0be22e125c7cd75200210f40bd8420838305dc1308065036e409c69081b502be08148478ffd032a014c05b86a50d4e1dec3be868f0d7e1b943968b8f1f022dbc0838167065e35c46e481c1222640be003806a96df35146a58b6f22252e3e6e3832f171d098603281b7204e34840da908f1a4e0982813c0651a4201940db8a6302be08148478ffd032a014c05b86a70efa1cb437286bf1ffa065406880bd204e05940b18011205e0cbc6e38f8122263722817c6ab0eca1d2c353877d0e5a369c8508d6d1b660fec33a84110a4614ec2a2847b1b5d409e05e80c302ee363c8138dc71ae23e040bc817b1b9234bc68a85cd009a0ffc20880a6a04f19ac336832f171e2e2c5c28f811fdf19d487b4d8f8cd6369c6a3cdb31a6719d448e42598d5e02da0afc1b7040a01948478ffd032a014c0af81ad035e14fc690838d14c60cbc05b86a70d561df43b286bf0e2609647c08bd30a0e041c0b04bd39a9e13fc6a54259a11e0e341978def1bc5057e0db8065032a09640da85071a42057c6a386c91f022b64197864d17a6014c85a46c9836a06dc1028065211e3ff40ca80531aea352469981070d91351e8478d269a430a6c84782a11b4d057e2838259036a06dc1028065211e3ff40ca8053016e1a9c3be86bf0dca34cc7c08d3702be058400781071ffe098a0afc2590a0e34dc35487710d6e1a943bd86c70a2a0654335815f065e34846b84d378d521dc435b910c9a6735246d58dc7020e3fba693c4432141345e1508d46971f05dc6ba817902f634cc68c90a521fe361a130c20500ca423c7fe819500a602dc35487710d6e43ca12cc065036e298c847838d040a3ff40ca80530a7e0cbc14c80b704c21a9c3be86bf0dca0584001800f04ba098c13882591bc63e0487b4259840a01948478ffd032a014c05b86ad0e9a1d9c35587650e261a943bd868f04b202f4067861f0c5e19ac337866d0cea0d2c1a882db05c20874122833f0bf601b42bd85f70b222e3a531c4491bc6110c5e8426182ee019484781b7071a14fc14c832f040a3ff40ca8053016e1a9c355877d0eca) (q (ReplayFast.packedGroup 6 0x108413a80968dd30f8423246c9811a103c1b78023081619bc1528205216a03520acc257011a0704229840f06de3e0433580650a6a102c20883650a72129c32682990102068402980b70d4a1dec39b86a90ee21c8c3608dd300761a9c3be86810d3614ec0f28749002a35240ac84b9213e37841f584648d83014c4e583b307b20f3c6ec854b1bad095e326832f03420704040806500a619ac36484350a7214d4253853b1b62095c6ee8061206a352c083813b0d6a1ae435b877b0eca1dc436386e90d82058480f843d1bce3d046bb81c502f60d5c68d8dbb010e0a94880501f853218cc313866b0cda366c18d81e504c617c457c42578c9a1b2419783f704ad37a61ab8b6c9b630ea480046c98c9a0a640d081c101020194029866b016e1aa43b886b70d9213f46ee903508aa43bc6a54b77a0ce35323a4c1a101022dda364c64d053202040d08053016e1aa43b887230d4e1df419781c100ca19ac27e86c90a7214d42538d290e920eca694c3d907aa37a42a58de68e931afc04080110a0e0582364c64d053202040d08053016e1a9c3be86e509fa34a402f86a50ef61cdc347832f0382034c2278de707aa1d2412e82710d9236ec300850508cd1b261ea80c101a602040d08053016e1aac3b287130d521dc439186a70efa1afc352877b0e6e1a3c3648faf0b0644841228dec8d930304069808100a6001c008806d02c208740bb86c905be35dc2fd8f751b2f14ec2354d298752193414c80810342014c27e8d9b20de07941158fbc9397014c33583d50766272c232464d83420704040866d0c9a02347c084530816103c208802f06de365c6d8877f04de09b41518271088e36646dc8dd3087a08a401d8421203e34a26d8c3f1088e42826cbc66b00ca114c29c84a7011a103c1b78365005e3e04029866d1b621dfc13785f3054602dc35487710e46365c6be8d989b2f014c1d983bb079e16246cb4db188a60234207836507e2014c8508db10e461dc43b5c6a9054202da326c1a103820194335876b088e400421e84431a4e018481a8de701161dfc3268f41211235dc8438dbb054644023b5c2a103420704040806500a619ac05b86a50d521aac3bd87710eca1cdc39186b70e261dac8478dad221e36ac81a845521de3502887d08f00a619ac1b58db1089e443c6d78da50c020f5423589cb076536c603280530cd614e429a84a707660f641ea8db0a21f0a941b5908f0542014c33580c1089e36bc1ea8dd50766160c2538db50a5e091429d846b0bf6179c171835106991dae150808103420704032866b223a0fcc3b584fd1bba40d422a910f1a95448e03280530cd6366481a84551a7e43be87785389b3f014c09f8d429afb022c35487710db61a943bd86f10542014c3368db9045234a469bc27104da077c1034d29854219ac15882b506ae18046ba8f411bbd1dae15080810342014c05b86a90ee21b6c1d486d11b3641bc6dd822904151b460408053016e1aa43b8872300ca19ac1b58d0d1b26041406985390a6a129c1d983d907aa07fe6cf854b1b39041604586a70efa1a04352877b0da21a3c04080530cda09ac1378271003600ac0ef8d7d007208cc00a81ff00da041418083d9079e34a46cf876b1b2d34361b5808b00a602dc35487710e460194335866d0b1237541dd84a70a72034c227826f1b7a077c69b43f38116020402980b70382019433682a304fa09ac13782710042077c686910107e63772880c66b08aa14e429a80d5096e03fc07d855a87e71a9c3be86810d4a1dec34d808100a6361c68c803907e534360408053016e1a9c3be86810d4a1dec34d8d0d0072447c6cd8d0f06d6440288fc0530b12088c7de4d0d8d4e1df434086a50ef61a6c04080531b1234341b5803522034404049511d854202040d08053016e1aa43b8872300ca19ac6d68d91223a36ac81a8455221e350288ec06500a619ac1b58589077637542538daf089e14e2887c539020e129c8424fc1889e152c29a4df784522d4a6edc293053a364a6d8cdaf0a9636c25bbc1072109070627d8fc10382373c541ca83010206841978b76950703640728a8296ef0a6c6ed8f811bc6111c0468053016e1a943bd869b16ee37046fb8b9d1be23f0c2258d311a3d2e76335866f0cda11643008613173a17b45cb4df7855a08cc6c64b779f02376c6f184470536014c05b86a50ef61aa43b887230db6443c02f86ab0eca1c4c353877d0dca1cdc03282a5040a37c45bb8faf0b0637dc122821703be098c2f6834e96ef0a6c046836500261034131841116ee1784233510f8536378c029909b1b41070627d8fc11f02378c223808d010236cc3bf8da1053e16240e08dcf0342443a0e0c4fb1b663f0407181c105463702887c08d0efe36846ed8f811bc6443c15682291b81376e7c08de3079e0f546ed84071be1443e7c08de3011a01941518165040a0f546f8510d8c1a37da884cda10cda378c813c589172109f6151827c87e7409c04983f32203056400a4d3184ea34c2858d0b10c0217d487fc08d00a60f5487685df21fd43b61ea808d00a643b287fc46b08ce145c20883b306ca1032879c66b21e3177c60d50ed9f5e0ee41b2851722561032698cd31204d08160468204a1930dbc85ac0f10865081622580ff040a103a858c05307aa023428e8519076611941b28411081941de2f085e720a6) (ReplayFast.packedGroup 6 0xf542f585f302a2373c6ca81a30b1202dc6518c9d0d4a1aa42f0877b0ee21cdc391846b0a362dd20a8c5eb0be60f5421c808f0102054c03280530c66189c0d080b70d4e1aa4355877d0ee21d9435f87230e962dd4253840101f62e74046840f004600b406a82a302a229425cec6a90ee21c8c353877d0e5a0ea421c808f01022e747d7906f0b120fec6f9d113082e37666c8827d1a1d2e76335836b075e37ac3f1c6751945100621c83d50d521dc439186a70efa1cb4352877b0e6e1a3c047866b08020234205840f08220d9423390651f5d10061ea84390752023c0408b9d1f5e41bc2c484011b4235ac2ef87e2973b014c8174b7587520ecc1dc836506d62e4c83745eb87aa10e4047808100a619ac2f58dcf1b2a068c2f98589016e328c64e86a50d5217843bd87710e6e1c8c235851b077127be4f78d148bd70f5421c808100ca014c0d085f3016e17ac25381c10102068402980b70d561d943a586a70efa1afc06980c7011e054c3368a5102ca09bc2568d3d03be447c69f45eb8d521dc439186a50ef61a3c1ea8439080b014c2f5433f8056052a0e0c0cd029f18cc3138313029d056606686330c4e05640a8c31302a105660d080d3018e0204336802b02020424137816702c60cbc892408f8382056404780e101ca365a047c08f16ea423c19f81591b8e36dc7c090e515b21012047c08f16ea0194364815915b22e726ebc107224d2dd619f81591b8e2dd47c08ad8973b34842024b758be6101619f81c10cd601940478539094e0564040805307e7371c81a8d45020e067c841433f838219ac032808f0a72129c29a81590102014c19f83f3088e36dc2028d97052a0f640cb86af816e1a94354877b0ee21a3c39185eb80d6001c1d944059b96152c6e643f3867e07043358065011e14d429d8539094e0564040805308720f54202908f1b4e36dc14d860108d61cec39e87710e2e1c8c35783b9016e05745ce433f875207043358065011e14d429c81590102014c6ec86c90bd635d480083f3053620a405b8dc90b9a0cfa414c1971ae10cfe1b582a500be129c03280530d4a1a9c354877b0efa1dc4347872d0e460ff41d9841107b60f3c19f82170036009c0178db101fe156c6eb84e7074117ae6ec8065011e1b240ac8dc900a6023c0e0866b00ca14e425385350a7637641ea8439010219b41b583b30e3e1c8c3bd87710e6e1aa42358465082e0fd42f580b702ba2dd22f5d08f0cd60a6c2f58d11105203c46d84dd9811e05640e0808100a6111c20285f303fe1c8c3b886a9016e065c6cbcd711aeb19ac7a08dca83ff111c1d4866b00ca14e4253853500a607fc1b2836b172641bc69483b89727023420741ff888e19ac0328539094e14d402983b307760f642c481fe880b056420285891b291016029808f038219ac0328539094e14d429d815907aa35d4202844701022e4c223905307723d442354405888e0ea435286a90ef61dc439b872308ca0ecc1dc841106ca10148374d7587aa05640478447038219ac03285350a7614e4253808100a60dac1d9871f0e461dec3b887370d5211ac23283f516fe2e4e0ae80b7053e36525bfc5fb0cd619b45cd85e716f5023e0ac81c108aa371c0ac81c1089e023c6e54b7d8d521dc439186a50ef61cdc1ea80530cd60dac6ea83b30b12129c6c9852f0c02365a047c1590382114c6e48b7f011e0f545be4b7f8382114c0ac8dc9086a02040e0808f0536014c0ae80b70d521dc439186a50ef61cdc1ea866b06d637541d984a70a5e14ec23585e721e52df633685cd16e9023e0ac83f30382113c337808f0c260f542298455086a034c06381530cda1a7c13582710da205745bd8589173a364a5bdc66d20a62e4a368cb7b0102014c3688dbb1b3608a4300906c96f70a5414f8d928d3f014c0318da51b2208a42c48ffa811f056404783f3a11e369a047c1590382114c22783f31b92023c4f781591a29023e337808f082e10bc335866d16fa2dfc2f68b7a87e705640e08435010205740ad869f04ae0fcc4f7c27d1b4d0fce0e08453086a34441f98d0e8d3f070422984351b5a366c1f9c29f07e5095e01a836b082e025434f869d0ee21df43918739139505660e080650c66189c335866d02b2035c07080e301b203944bd8979065e27bc04382570c9a36c42108df31e8235dc6ba90351bb137ce28a86330c4e19b46f390671bb30c6c5b9c5cd15e9193622784551bbd095e0e0815901c2036407289ef010e038c4bd8979065e035c032866b0cda193429a8db104ae3f0c2058d791b3a108c2a685890d822dca6d8c05f054a0352326c1c108a619324f7c66b1a3a3d0468542578cd619b412b8f411aee35ac2e6902684af379c2e6825692f719ac6b78f411b7925e633586e91e8235b413e8d0a8dd3347413e8dae8c9b056407280d901c60704336844f1bce36f468e827d1b5e0cbc2e6825716ea038c0728dbd0cda019c1ed89ef048a37ca12bc66d204e36720acc64d065e095c0ac86e90382114c33580650a6a0234229840b1f02054c335866d087a10846ef808f1e8211cc5c7818f12f241dc4bd46e9888e0562360c3d9079e37620acc1c10cd6019412b84530a6a14ec29c84a7011a103c1b78365081610447c0864d053206840408053016e1a94354877b0ee21a6c39b87230d6e1b046e9803b02b2448c3648db90dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x20402980b70d4a1dec347909d0102014c05b86ab0eca1d2c04786750a7b14f42914b778342068c6e7407180a601c245cd00b016d059614b8fb882a3023c032815102ca372c07f8b77086a2b6440b88b896ef05440b28dcb01fe023c040806500a619ac5bb8dcf1b2e113c0cb85390be6205c25380b71b8e1aa481a87711a8a1adc6eb4b7782a205946e580ff011e0204032805303462ddc2f980b70d4e1df435f872d102e371c0308f811b922f1406a82a31b4e173488983ff0022144c0b14bc58116446440e48179b2a19ac33685891026205c64e8b83194603542f082a3193e369c15f825b14ed2dde0a881651b963654047808100a619ac225844d1b92371c2f9836b0b1202dc64e8ca30d5217843b88c9f0e4618341da83db1ba105960a8808f00ca18cc313866b02ca2ddc2238b8f206a0c6c5a685f1168d2e3e21a866b00ca14d404781532002377c7e184071e82152c0c78dd3171e37841f2898a96ef10d4224844708862f4484f416583420544040805302ca2f142f980b70d521dc439186b703fe448c0b28151178a0684040805300ca023c2f980b70d521dc439181ff0d4a1dec363868f0cd614d429d8539094e145431986270e922ddc7a08d87206a0c6c69d90cd0389361e85c8d86978b023c335866d018e034c22784530c9a36746f38589193a2e0c65185cd0686178488e8bc5193e207e167826a82cb054404780650cd619b40b28d8b1b42367433a80ff1716207c41080d5065e42fa6c5c1a10102014c0a881650be602dc35587650e96023c335866d1b163e047a8832f170a3fbc5c54f5180c201947a88faf9be236cc07f89ca9ea301840d0808f1beb3fec25383c49be719ac6014d8b811e0194335866d213e16244098c9d1706328c19786750bc236cc8448c9e82cb06840a8808100a617cc05b86a50ef61a3c0b28b9d089a367485c8d8a82cb06840408053016e1aac3b2874b011e19ac0b28b759b4219d47fd83f399460eb460141658342020402980b70d521dc436d80d3018e023c335866d0b122e0c651832f0cea36cc820820c82a310f40b28d9502a2023c040806500a619ac5ba85390a6a129c29d85f307e619ac1ea83bf0b121c7c6518c9d0ef6178439b846a96eb023c040845508a6371c6e4858906d637548178a518e4210063be872c82cb10f40d0815108b2023c040806500a619ac0b285390a6a129c2f980b70d4e1df435f86e50e5a10040308f81206a12dc3a48b6f0ab6447407d89cb81160a8c06a44018cd6019429c84a70102068402980b70d521dc439183bf0d4e1df439686a50ef61cdc34785350a7636643a48d49097237841f58465082210046ee85eb811a102a200c08f0102100420b91131a3209f46d543bf80a60f545ba416583420544047808100a6115422985f3016e1a9435386a90ef61df43b887370e5a1c8c0b28d991b360dac6f989ca82cb02040d08053016e1a9c3be872d0dca1a943bd869b08a6115406980c7011e19b40b283d51bba17ac1ff83fb0b9a001c52841658102068402980b70d4e1df439686e50d4a1dec347845508a6023c0b28ddd0bd610041fd433f8b122e0a0b2c0810342014c05b86a90ee21c8c2c482ad1baa088c6c44151811e0204029815102ca3d446fa8dcf1b2a371c0d180611f0237242f980b70d4a1a9c354877b0efa1dc4347872d0d6e40bc1b28011067e0fac1df8dcd094e12f409d8d449ea310ec21b87f89beb06840b28151011e020403280530cd619b42f980b70d561d943a5909f00c237d46d0867517162084291832f0a8a36446b582a301f603526facf810102068402980b70d4e1df4396808f0cd619b46fa8f5120ce1aac3b2874b0d4e1df439681a1011e02048294f5180c20d941e04df58d4e1df435f86a50ef61a3c0d0808f0102014c7d78df5065e059c0018f509beb3e04353877d0e5a023c040866b203e37d284fc66b0cda378c33a8ca3171632a440f85df065e32b46d5908985460b42843c053016e1a943bd868f00da00147de42d18cda022c13582d101a941de07d81d682cb0544047808100a6031c069843502ca373c6e381a31f0237242f980b70d4a1a9c3bd877d0d361cb4817800720ee369c20ac5cd082a0ffa83bc66d04fa09ac68a8271082e025a817d11307f6369c20b827d1a290cfe029800721ba01b20b2c43502a2023c040806500a619ac33681a10be602dc35386ab0efa1d9435f872d0e962e747c0902f02ca0cfc8299067865e444c5c586751bd5414e22c866b0cde37d433a852308ba0fec61b90a104fa10ba6facdeb1b660fec13e84171a3d0cfe0a88053011e10d404081a10be602dc5ce80650d4e1df435f86ab0eca1d2c7c0902f02ca0fac06683650022059c197833f094e0f0a19fc1a1086a034c06680c70cda1d247fd8d4f1b6637d413784bd067d40be0d08435010236846cd8ffb094e2f6c0e08d3e82cb3e04353877d0e5a023c3358faf02ca407e33a8c0282cb068421a80c7011e02040b28deb222636ca7fdc6750a4d3ebe352877b0d1e014c0038f51845601b25cec0d3018e023c335866d1bc6366433a8b8b1952328c19785df1b5632b413582cb1b0e088c5134a519b5609f41358d1904e2025a2f5c29d0182031c04084110826105c6e98d1904fa013c6d5910301511006029800700da088c6c34151811e0204029866b0872) (ReplayFast.packedGroup 6 0x2dd2082c0d3089604141b58d9a8d93095c414808100a617cc05b86a90ee21b6c3f4866d0452367c04586c90bf634dc83646c9811e19ac2c486c9067d367e1d490989a4334841374d878cd619bc6ce86130b121b2464f4d7585720c4c8664d2183be361a3f4c25702a236f404080531b6e068415080b70d521aac3b887650d6e1d2c3f48db9089a01846db81a1011e367c6fa8dc08fd305446db81a10102014c15080b70d521dc439186a70efa1cb412b8dbd011e01943358d21211e36943f4826107b22a0c7e08dbe9a4336f4690844f03fd095e21e808f08b2054433786131aea095a6c3c08100a602dc35487710db608a41034b7d8cd6180433a8cac84af11640a8866f0c26095c047808100a619ac6db8db916fa068415080b70d521dc435b8de11b3e370433a8d871be5367e032866b0a7213142538d9e9be706840408053054202dc356874d0ece1aac3b2874b011e19d429185f708c637ca6f0c15101161dfc6c982a10342023c04080530cd619b4069845504de36046e081df044619d47de8d879952177c65646c9a0b6327212bc45902a219bc309808f04ae423c6ba8b7c84af11640a8866f0c26095c047808100a617cc6c386c9016d361e22c866f0c26019433586a90ee21c8c1df84a70a7234846bac601067d34863358db71b263704570c6750b12328a3f4c08100a6054488580b70d521dc439186a70efa1afc12a808f00ca19b485b87e902ce0404008810707662b846a1425788b20544047866f04ae423c3098b7d1a4206845bb8da708a618046e485cd19493486047815104ae423c22c866f0c262df468b83d50102014c05b86a50ef61cdc3008b8788d6142c2334b7d8cd619b485b8b85171620762f08b868da337042568d4284af11640a8808f0cde184c12b86c983420cfc3008db6867f19ac6568ca50bda327a12bc1510be6095c12a808100a602dc1d484590cde184c1ea808f0da20cfc3648da11b2a114c1978b7d20de2dea19fc66d1b2642dc19f46d182a217cc04782610d92124c6ca46c9810208a42c4908684c3124c6db425782a2034c063866d02a611641ea826104d609bc138802f0752020402980b70d4a1dec39b82570d921b4422b46c987aa1034208869f8c02119a130c3a90cde184c34f42579b2636040f0911e82a3023c032866b02a2017c1528257086a10f4221826101fe035441085f1103909863648de684af095c1308829834220a46ba8b7684c3098412b8151054a423c02f808f01020194029864d1a4202dc35487710d6e362c6f084931b0d362e6e580ff040a3d4406a4d878cd6369c6d7867501fe208406a464d8c9a10543498493055d1a4e6e5844d1b8d124e335866d092510566d7844d1b55098612b8151054a423c047808100ca014c33586931a2e02dc353877d0e5a3fbc20a8261150614d43648d871bae34a220ac08100a605448478d1708291a4e12b8151211e020402986931a2e02dc6c58dcb089e373a6c5c6a70efa1cb412b8151211e023c0408d8b1506113c2298dd71bcd1a4e12b8151054a423c047808100ca014c68b80b70d4e1df439686931fdf369c6e582051bae3722349c08100a6105605b808f0cd619b420a8493865e19d45c544158d561d943a586a70efa1cb412b8151054a423c047808100ca36bc33a82050a4636b41b5850b07f5095e0a882a500be023c04080650cd619b434984150342067c41480fb16ee351406a8539098a021c04687eb1b8e34546e4815504ad10563498151054a017c047808100ca014c2498d21016e1aa43b886b7082a37846e78dc71f0244047a8cbc51b913786152908f00be023c032866b0cda0abc29c86c91bc20cbc5c287eb0b9a44046ee4de1894e014c6d584c521a23502157c66d1bc636cc7c082ae882b020402981510926348405b86a70efa1cb4847808f1bc21052249c69302a2423c047808100ca014c1ea84931a2e02dc353877d0e5a09846d38dd70d923722130c6a90ee21c8c353877d0e5a1afc0a8908f011e020403280530cd62a0c29c84a70d920ecc6c3801104c12a0e04780811b662a0c6eb8dea89271a4c0a882a5211e017c047808100a6345c05b86a70efa1cb46f08da71bae372404684929bc31a4c0a882a500be023c032866b1bc203ec06a86751041378635587650e960544847808f0cd619b433a8b8b0a460cbc2a28d6c96132c240e24dd786d6444a5e8cca91922146c63f46938d262f440d08b7708aa371a5e8c69302a2423c68b808f0102014c05b86a70efa1cb45e884159b4e371c7c084151b912f460a8908f1a2e020402980b70d561d943a586a70efa1afc34980c1011e0194335866d17a22f6c6e9c32f17072e145c585ed17052f6e6d984551b552f46847805f010219ac33686751ff62e2c29184a7065e14ec2a290a117b635b46a0814b03ae040483a469382a2423c047808100a619b41ea8bd1034220a45bb8da708a637241b585cd205e2e1439781550ee2095c4d986931a2a0624697803700d52f460a8908f1a2e023c0408053016e2f44353877d0e5a374c6e784531b920dac8174dd382a2423c68b808100a602dc35587650e261a9c3be86e50d7e1a943bd868f17a20f5406082a5011e362c19781670006003c036825d043a436a6c5d08f1b66114c6c3c6ab0eca1c4c35487710e461a943bd8737211e443c6d64bd187aa)) (q (ReplayFast.packedGroup 6 0x14f47db8829019a19b4063806502ea00ac06987e892f30c5456d48298cda034c063806502ea00ac13781011f6e019c19886330c4e0c6c414845312f2289e0d28d4b13db17346a049798542019c1988979103a1624845497981ca10d406980c700a619ac0478d9b03fe352c0f2808312f120a67db86330c4e0c6c1d4866d01a6031c0328175005609bc1508101005a0f540728459086a019c19880530c62041422b84cd081a1044512882913da020c05b86a50ef61cdc23384650bbe19ac651851b18f9289603381050542014c3358db31b42353c041858903ca25e68038b6090530a8407280670662014c3f1881d010602dc35286a90ef61dc439b872321fd20762c48d908fc719ac33fc67516c114f6072843500ce0cc402982a10cfe423c7fe90af08a604146b280b70cea1a9435486ab0ef61dc43b287370e461d2c87f853c8cff019c15083d501ca10d4198866b1aaa162433f90af08a6359440d87e28cff019c029827d1aa63424111867e9037019c6aa858907520a840728459086a014c335810508ae359433a8825016e1a94354877b0ee21cdc39190ec90273edc3f5c17500561fa63198627062a086a374c29d1b2114860448fd502ea007c085852101a91b5e033806501c203640728d791a3a3fac6b146c9895a04ea290c0f101f6064a1ffc3b304c33f84347415180ce01943368d5b1b4e02240a8425780ce01943368d5f02a236aa0ffc06700ca19b46b08dad02a340e40ba4105834a06a46a78fb71ac9023e02980850dae3752033c10501ca038c070808f04ae019c4bd82611b81019e12b8065011e041407180d901ca05440ff805f054a08141ff8d8b1b921a4c2e68067144a09146e885831939019e047810504ae0ffc072806503fe0a9407180d902a2081403343ff80ca023c08280e301b203940a881ff054a081412b80d70cda0cbc5c287eb1b62113c24990f683ff095c032808f020a038c06c80e502a2035c33581ff1a2a021c7e18dc90b9a32a440d82a9089a03541ff8a25058632942f38c9c87ff095c047810501c6036407281511a2a3f0c033cdc90b9a019c60042a99b2a371c2c48c9c83ff023c12b832f03fd095e047810501c60394070866b04ae25ec6db8d331b81095e047810501b20394070866b12f227bc12b908f1a8d095e08280d91bb20384072897900ca023c06b86330c4e19ac12b82a9213e01847d78675104203541ff8a2708430b04189816687ff0414047866b00ce300a154c66b0b12204c65186751f5d095e047810501c6036407281510cd611345ce8589193a328c5ff85e10cea0f6c886833e82a319ac3368dbd1b96374c3744105820a023c335866d02a24294082844904ae2b646e78f81088e2e3a12ecb9906ba059e8668b0282a3041412b8151011e019431986270cd611248198167088e110c693808b0efe1fe47a08b8f06c243a47c09035063637240dbc3571605059e082844904ae37c42238443171e3e046f341058fd2095c0a8808f010201940298829020a423c87280b70d4e1df435f86e50e5a06dc15481671b96371c7c08dc9178a173488983ff0022004c208816304be05dc13882751a2a03cc05541678c9a439441480810cda0cbc5c28167001e041c12e827508422dbc24985cd055e40d46ee42a9836e095c414808100a61fa40a88105211e439405b86a70efa1cb4352877b0d36023c1548dcb1bae37240468fc3089634c468a42a9836e095c414808100a61fa40a88105211e439405b86a90ee21c8c353877d0e5a1afc04780650cd619b41978b851716059c00882a90a42124c2f68a830776129c29c45218cda023c197866b1716113c33a8a82855319ac3368b8b170a19bc309881c836f095c414808100a61fa40a88105211e439405b86a50ef61bc40478da721ca19ac1ae8353047a2f1c5e585e10571041612b88290fd2023c04080530be602dc35286a70d521dec3be87710de21afc372872d0db604140db82a91b96371c7c08dc922260da47a38dc48553023c12b82550c9a17cc41480810cda0cbc5c28167001e097413a84212116023c197866d0cd62e2c02982291a4240fa0dbc10504ae20a404080530be602dc35587650e961a9c3be872d0d4a1dec34787e902a2023c03282a91b96371c3498d951b4e01847c081b70452372405f8f471b8a00ec1b4806d07f60f9420883c51b9a11ec25384b70a7614846e742a9820a095c414808100a617cc05b86ab0eca1d2c35487710d6e023c1548d9922463674030844d1bea3682154c10504ae20a404080530be602dc352877b0de21fa40a8808f0cd619b41148b750552022c36488b90196034c5c18d211952177c8368271078200bc1364d218cda17b42f38b8506860ae25c1c2290d4a1dec37886330c4e19ac6be8de30cea32a42ef8d74855304143f4825702a2023c032866b055242846d5864d07e2018488e82af0cea208406a80fd06c2434c6b64b758cd619bc30988b920ca0cfa364c08b0fd219b4690410584ae20a404080530be602dc35487710db61fa408286c9065e36541148589207d1b2604781ff8cd619b45c141058be6095c41487e9011e0204029866b0cda04146ca8da70452022c2c48c9d1f7a328c0ef85e104da09c48364105811e054412b8d871052020402985f3016e1aac3b2874b0d521dc439187e90cd61b246c8810503fe) (q (ReplayFast.packedGroup 6 0x95e0ff908f0a7a19b4044806502ea040410285211f6e0a84029808504ae110c05b425780ce0cc484780530d521dc435b85cd212907fe0ff820500ce0194335866f0be6095c7db83bf034a066c0828d431a9634ec7a08feb0c2635342178d070c02105c47743bf840a07fc2f982570a423edc1df87eb20610efe2f9820503fe095c3f184430e660214336808900ca05d408085211f6e014c05b86a50d521dec3b8868f0d6e0efc40690fb215201a2406c08500a602dc35487710db61a943bd86f104e2019c1988229056a177c10543bf80a604e46a1425780ce01946ac8d611abe3554042844304ae069408290351a71095e0718053016e1a943bd868f01c6019c85c8d5283ff0814033833103fe423c29e8fb70a42289c29e866d011201940ba810b05420ea480080530cd60efc12b8dad1a6a020c01b80b70d4a1dec347806b07aa34a4409853484af19b4044806502ea04047db82a100ce0cc4029866b010a27b405b86a90ee21adc12b8a630a71095e1508053010a02dc352877b0d1e019c198866d011201940ba810b089e173412b43bf8a7a19b4044806502ea04047db83a92002019c1988053077e021405b86a90ee21adc4f685cd00a61b246d943bf80a636b46a58deb010612b484143479b7617346d241ff8752081403385f3068e3edc0ff81050fd220a440941ff840a17cc1a3866d011201940ba8101005618cc3138fb7063614841d490010cd618c40ff83bf0a7214d4265854b113a0f546948d9d010a34343f143bf8be608141a380891f6e1484336806502ea00ac08081ff07524004029880d016e1aa43b886b7077e08142f983471f6e2034336808900ca05d408085210752400451e8a24901b18c431383a9099a02146a58deb20de12b44064a3d8452014c2c488b8944b36ec6a186d1010a42120ffc66d01a609bc0ff434787524004033866b0cde35646b08d550b1228940cd81051aa23d043098d6316f618041a38cd4944b162404280671ab208a4071805311712096045806700a619b4069826f03be3ef410481050d120f5440948239bee35223f5cd9b1bee352a3f4c06700ca189c3358631034a066c0828d3b0a7214d436bc54d0995148603280e101c640dc6c243bf9a7e420409d42d1a21643946d242578dae014c6958daf006e44b2102c06706620194029866d040a356c33b808902ea42cc016825701060a6c2e68dc91f02103c6e384350896114c36b8dcb1b9e0f540d38a9284af08140a882a31b4d0816032866f04ae0b4484782a50a42081429e8459011a102c20790c91b610b4612b806700ca19b41df82d1011a3e042078d5f005a05d2168c3bf0be6095c033833100ca19b4168808902ea148400f802d05461fa42e683c11bb91fa67db8dad1a8206943f1c66d011201940ba81011f6e019c1988053010a110c2e68d4102721ae43b286ab016e038406c8d6d1fd63442168c06706620194029866b0cda357c6aa8d610a7a01840428443011609f4151826b05a244046a98d0901aa04146b281e10446036416486751f7a177c51e43bf8be6095c033806500a619ac33683bf0a72129c3f183f1011a103c017802d06ca3e846aa906b088e0eec393874d0dbe2d4403380532136355a3f1c2570cd601941df8539094e14d41d485f300ce0cc431986270c621f8c7db85210636132c151854b113a0f5469485cd1b5d1f8e1d4900100ce014c6aa8d610b120dac1dd8d530e4e0784111874d0dbe08221dfc5f304ae019c03280530cd604141df83f1011a103c016836506de3e846ae8d6520d60f3c2238675076a209439187710d5202dc06c86d71f8634221dfc6270752095c033833100ca18cc3358631077e1fac7db85210636133415187e30b9a41bc6f58d4b0cea1fa23f5c06700ca19ac6b18d551aca14f407f86750b12022c151882301a90efe1d4900100ce04142f982570662019402986330c4e19b407287eb01123edc0ba85210636040415187e3144a020c05b86a90ee21c8c1df84ad1ffd1fae07283a92002019c6aa8d610b12023a290c66d0a4114f6033911684af095c29e80d3019a423c1028fb70cda031c03287ea840b019c19880651ac60814857453d80ce095c409810501a6031c19880650cda17cc29e8a831f6e05d4015810104de10542e68b6f1f0208146ef4b6f83fe1b5c2268ddc9507358c2268d5e9027034c063806706620194336844f08a6358c6f381750b9a00ac1378dae8a7b189c1d4825701a6019c032866b0c6214f41028d631b3a37c42c48fb70cea353426687e9895a321a29ec067020a17cc06980c70662019431986270cda14f47db8175063600ac080826f03fe038406c87e30b9a35dc7f58d1a8fc736cc40e87e28a7b10d406980c700ce0cc43368d551ac242bc042827d04de354c68481df01b2447a12bc0d3019a031c03380650cda14f412b810515060a8440987e89507019c29e8257020a17cc541425781a60334063806706620194880845304ae17346ee4a8381ca10d406980c700ca014c33687e91f6e05d4015810104de07fc1f88f8121423524041901683ff10d4033833100a607fc04180b70d521dc435b85cd0272352a0ffc43501a6031c02981ff010a02dc80690948fd3039421a80d3018e019c19880530cda357c7c090af1ac209f413580851aa6342413880b70072105c82b80968a7b) (ReplayFast.packedGroup 6 0x13f45a2406580ca445c1df814f01ee08140329117029e102c81a83a9077e03dc02e84151b9235c429f8bc50b9a03548288159136605ec68a4415a06a0ea488b88b5218a1fe2205c3bf01ee102c102c20501ee0174319862706260524012801901aa0b047d1440b877e03dc336840b1b9236546e388170b12173420a440b81ee0174336832f0816366c6ee858916f61fb406a82c300f5102e19780f700ba19ac33682af0a6a14e425c855b07fe17345c88de51b32160c6d142af865e19ac33685cd173619d4884414f818201941df82af029e102c22a844d097a154c834440b877e053c060805d0c66189c335866d08163d042948f5b03b641347d1831304920b542108dc91b360cbc6f28af2884310846ca8dcb1ba237942e685fd19991086336832f0b9a2dfc5cb42af80ca10d40338ffd055e40d422790430842366c6ee8105016e1aa43b886db2135108603283bf055e40d4060866d116a36546e385890b9a0aa420acb9102b641444e3440f865e3cc2157c40b075211341578dc91bd60cbc33a8b8c855f155c2078dcf09fa0aba207c4ff0c9a124c6b885450b9a3242205c40b1b9237ac19786751729102e2058dcf065e1734884440b89fe124c2e682a887ff09243068fab0b890efe01b866d19da33cc67c832f0b9a2e147a59035204e33da102d0511ebd053e02e814e82a3011c7ac41059bce03a46bb406580ba019c7fe80370cd633bc6d68d571b2203dc02b844300ca04140a880b7040a40d47a085391b5636bc253836b103a037c1dd8d110e4e011c7d2874d043a1b7c83d8d7e840b00dc67780f71aae36b46d3805d0cd636cc33a84ff1042035403d86330c4e10820a8cdad0886364402b866b0d521aac3b887650e461d2c10281511b65081601b8cef1b5a110c6ab8da70cea13fc291853b20d1041601b8cef1b5a110c6c8805700ba019c31986270cd619bc08280b7040a14547a08bdb1b5e207406f8d11008e3e9412483130c1e36d4198c5fd16bd081601b8cef01ee36b402e8db309fe07041d4864d01be418a0e0cdab103a40ea082c03719de110c6c8805701ee369c02e86a90d561dc43b287230e9604145ed836b103a0eec25380750032052a082c4430cea13fc29384a7038101966d684431b22015c01b8cef01ee355c02e80671ffa35b40328105016e036c688808701aa056602380f700ba414403b82bb20a904162218d9100ae19ac35487710e4604140a8d0350a7236ac253836b103a0eea082cdb309fe363a032cd6d1b5a110c6c8805700ce019405b80e91b5e1054227881d207636ca032c4431b22015c01b8cef01ee1aa43b8872300ca36cc5ed844f06d620746d783b507920f4c6d48db500fb012c124807c80cb1aac3b2874b0d4e1df435f84431b4e19d427f80650a4d019e0338299052e3652033c6e91b4d01962538158806f019c03280530cda081401b8d5b1b6e19dc0448fb702ea1484015802d020204146e48f81081e10346e380d3086a112c229841102a209bc68b8dcf0106069c34180b6820b019c01b8331020a095e6ca81ffa11e4462082c08500ce00dc33b8d5b0cda02240328175021634bc7ea8177040a14848598db720e21a443be869d020a069c0cc8dcf1ae2365c7f58d15082e0252082c205006e36dc03386771ab619b4044806502ea042c697852120e21a3c3bd86b50d4a0a44042810100a619ac05b813b086a110425385391b9d00de102806700ca014c33581ff011a3e0412b805f211e0b4401b80af016a066c08284530a7214d45c9840b0fd2129c1b2836f08223edc25c8d591abe3544360854f0766358c38f8f4f0a7900de7c0808d07e2019c03280530c4e19ac337866d0c6200dc8188d5f2142038c7db8175010600b4207840d086a112c2298411016e377c30987f9099a1a943008b7d0cea1dec64487370a2e11a201bcf81011a019402986270cda18c41ff83bf1faa05d4290802d0202042c207840d086a112c2298411099a00dc34180b7010601fc6a08db31a223fac405468380a61a94354877b0ee21cdc35b853d1a9a1b246f8453d87aa1a7a01bc17700ce0cc43358dc11a861b446968da51b7a19d4341803701060f5412d8fdb14e6028c68943bf80ce0194029866b1ab234e47fe80e3088e02dc35286a90d5a1dec3b8874d0e6e1c8c3b383bf17260d941b78d5d079e0ecc25384ad0a7235921ffc06700ca014c7db8d591ffa038c22380b70d4a1aa4356877b0ee21d3439b87230ece0efc5c9802d06ca0dbc6ae83cf17010efe03384471ab2038c337844b08a6358c3098d6521622df212bc1ff1f020814033806500a619ac12b80af016a0414229853917261fa4253836506de3edc25c8d5d1ab2357c6aa86c1007608a41ff806c84af08146ed81ff1f020fc403382572062357c6cc80e31f6e208a12bc20503fe3e0404680650c66189c335866d0c62095c7db8175063600b420788290896114c6a68df1099a19d42568b3e84af376c1f8806700a635646aa906b088e038c11490cf04ae2e4c1b78d5d079e421c344800b0411095e033844707e241ac6aa844b08a620946b1881b102907fe033833103fe423c29e8fb7144e07fc847853d0cda02240328175020208142908fb700ce0cc41a382a100a619ac12b8d4b1b5a020c1df80b7087a11242f88de71bd63d041b090e906ae23421dfc0532011)))) (q (q (ReplayFast.packedGroup 6 0xbc3488dd11e7e16141128dcb01be3ef2064c09700ca36546e4803719e605041d480bd019218cc31385cd02ba0c6c0e081af222a0cc402383bf1ba216145ae43319a2a063c0bd896c855f372c6e4866f1a2a10bc0c7841702f6266a0e0c53f168d05766ca803719e60ea405e81ad036a14fc21082491ba2161464e4159803601da04bc14100ca033c06180370c66189c336809719f2366c0ac831b038236b4137802f0d2237b479f858502ba0cc46f341c18cd619b41978af915ea17b45794159812e01940d681b5173235dc6f5867502b20cbc6d6827d1a36063c0bd835f08290566335866d15f1025e3368065019e030c04b826f005e050406880c90781025e0328097035e18cc31381c1063602f4064833f1f8a18cc313831b0cda063c0ac832f0b9a0cd41af8b6c82b334446b6817b09fa259204bc6330c4e070418d8141075201940ca80cf018619b40ac827d04d609bc138802f012e3cfc01b866b1e960aa68758cfe812f020404b86910d6905661c6815882bb19b46d68d8904d6089416782cb13ca279a0a7c66d15ea2bbc1fa8ae8828302040328195208640042f981411b9236546e38a5706d616240a78d45020e05742e689ef1b0600fc00a86810efa1a9c39080b7207a036c530415d829e18cc313831b1b2a371c2c48b5c829f36546e38589026e06b48838d7109fe0aa42e68da713de09f40bd818f136105063138065019e030c319866b0cda050483782af20de19ac0d681b51bd619d45ca8ca3065e056c6d689c904fa063a0a0c14100ca189c05e80c90c66070418d815d035e053c13e818f006e149c2908d9919da160c1ff8da28a43149c29083ff1bc9149e3368af3168a056c4b54521806e33dc6708ce90b1205ec4b5415d8c66189c0e0831b0282019405e80c902ba0ffc29341c18c4e019431981ad06260d7c27e81668283189c03280cf018618cc335866d028241bc0e082af86362bcc5ae8b61065e0d0c2f08dad160e207c5af41c19bce19ac0d681b51aee155c6f585450cea32da0a0c0650c4e18cc0a0831b038206bc157827d029f19b40a7832f16e50cfe01b838d19dd0abe337842f031e0abc6ce8d0f1ad6105c0bd8960855f19bc217864d0a510706319862702820c6c33782af0a7a07020a0c0650be6400482180810c66189c0d681b5055e0704189835f02ce13fc6c68df11af609f40a08d1e838307046d94141882e037c01f905880cb00dc335866f0cda0194045827d054609bc010833f1ab635846738d551a1203dc06a81410752440433f8691150635942178d67082e19d42c28c4682830194045866d054609bc0108037067e339c07b80d51aaa35846ad827d0c66189c335866f1abe16240a0831b0a522d842178675089e359219fc66d00ca022c151826f004200dc337852119e603dc06a86830752440433f86910a7e1a4c3078dd10bfa0cfa341c06504aa14844f78d83007e365402b8ad91b9202042f9866d01160a8c13781df1b8e0dac2c481411a8a041c0cf80150d021df43538721016e40f406f80db1b2e373a290c0810cda019404582a304de0084135827104fa18cc313866b0cde068429083a9220219fc341814106361a4430786b51bda366c6f387f90bfa161433a8cd48d6b19bc307842f0cd614a45b185ed0bbe2d9a348c0f70042006c1df4683806e025c67c467f81fe113406a4097806e110c6768057012d1486336806501160a8c137802104fa18cc313866f02820c6c290840b085e19fc8378b450a0a2c8a33fc66f0a7b09f4217827d04aa19ac294864d1bb214f46ce45298a522d12326c66b0b12377c68c853d882e2c942f68b268a532d741fa8b228a4318cc3138141063619ac290906f0cfe37aa290c66d00ca022c151826f004209f413582710102068429080f70c4e035422b83ff028218cc18d85278a4e36646d08da309fe160c5a2452789fa37945a24521a002410c01b8cf9012e102c0ae44158cd619b44b8895b06862572205c0ff040b113c06a41418cda019404582a3028209ba0aec0370cd633b467b8f4b15c233fa0a0c02b004218cc31383130291025e01b8ced19f633ac670829d007e105c06f8067a17a025a032c66d00ca445c0d0819f16ee37246ca8da71a8a40d42e68dc7055216240ae8b9080cb019c01b86330c4e019418d9117040a10542058cf31b9236546a280f70b9a0502210c03719e60ea4030853f00ee0124023904d214626ca0a0c10700ae00dc67983a900c219ac3368af5168e056c29f896d08aa14e482684a702821ae43b286dd1f72087403b440b8c66189c18d80670cd619b4197840b1b36352c02b81e5020e2be457a86750bda37ac10684550a721b7c253874d0d760502205c6330c4e102a20ac2050c66189c032831b082a37246ca8dc70b1217345ae44158c4e081488b863300ca0c6c336832f082a41bc5794415840a445c319862700ca102e18d838d865e0e321dfc24900ed0e363368b72840b445c319862700ca0c6c03380370cd633bc6d38dad1b22350402d80f700ae041c221814f0752056422a8539094e1d240a086b90eca1b741028f411ada036c688804700ee08746bf81e1040d081633584550a7212dc29a803719de016c3378daf0ab6037c6888087220208147ce842a840b011c04380f70152029c15d818916c905663358db3071a43aa0a7cdab103a) (ReplayFast.packedGroup 6 0x11c0828db7211e369c6e4866f0b9a360c142827304622752082c03700f233ca076c04703720194847861f0c4e19ac33780ed020a0cbc0ad8151048e198c1ae8285038205047a08617038619b41a988b0838719b46e1834712f617f45cb41c18cda36ec0e18d88828318cc30f8307065e07040a0866d1b1a070e1a9827314a907066e0814189fe05020adc105065e03b40238065211e017c31986270cda05440ad82af062a07040e142af9ebe41347d1415b81da0d720a8c0ed008e0194847803719e233e4335866f07523d043098414820b019484780ed05a206840238ffd006e19bc6778da51b5a041410e835d050a0d4c0a88d1120e6037438c8a5d0faa0fdc7da4105808e00dc032908f19de03d402f8fd700ca423c0768da5008e0d4c1ae8dad0cd619bc688815b1b663d043098daf085e180420b8bb081db019402380ed00f20cbc01b866d1e6233e203cc243054a017c082807883ab06b406a41418cda2dac5c4831f152103b603282a5008e423c02f803719de090c07681058036085a076c037211e33bc03cc24301f6403a023c065211e017c01b866f020a01e46798dc91b6e369c2e680ed01f204f403b8049008e413414290732146254a09ed08f1b4e36dc01b8cf30cde091c3088dd11b060a142ff8273150903b603c8dc900ca423c6d381050b9a35c46db83610cde184c6e5860106b22f5a03cc10506c20194847803700f233e40768d7680f301940828361027a01e40ea832f028203e402f807483ab03e40d08361211e0b447fe805f0cde36946b6844301ce0d5c0ea804700ee087412386111b6a17fc3fb90d683ab35b40c7833f1a21056e33584ff071901e6032810506c204f4847805f03aa0cbc0a084431f520194847810506c20754197866f0cda10bc03c87e70fde0fd43f2407980ca423c082836100f208740ea832f03420b447fe815b0b9a2dfa03cc065020a0d8409e908f03aa0cbc0a0805f00f1075633786131b4a35b46d783570c0213f45e4415b82b605746b780dd1a15057607380db1a25056e05b86a50ef61a6c0ad8d6f1b02344c0bd803f04ee024a0add07320d90506337866d0092011c826804b214610c44ba897707ea25ca09ed08f006e0cc4678410580ca017c01b82a5020a33cc121813d020a3724032908f1b4e173401b8cf301ee090c6b8805f1fae0aba082c065054a017c01b814119f2090c082813d842e006c7a14105827a05040ea803719f20194121908f1b5a068468b82a51ffa056c6f38105087a02dc181815c83ab015402c8d4b03aa37720aec0f704860a9435386ab0efa1d9437287131a46057486c430380be0c0a0a0c065028203dc12182a502b10ffe306815a82b3017c0ac82168607077c10b415d865e03dc12181a1054a0b3c890415b81ee090c152835f05c5050684780370cda103c677413d80ca423c7fe805f006e2ddc09e8cf31b92369c6b88dcf048603dc22084ff1a2e173440c84211b8e375c396877d0d4e02dc06d8fd71a2904f6032908f0cd619b409e8d771bd636b4197867506be0d545b8413d80ca423c1af813d1af636cc197835502b904f627f84930cd635b433a83551795019631986270cd619bc03281411ab6356409e815b1e82184c189835d0a41056e0a080651ab6356431986270cd6359433a835d07fd04f60a08d5500ae358404280651ab6376c6ac813d0cda35440cd835701ce445c0458443016e1a943bd86f102b63ed487a82710bbe09b40ef8fbc83ab06d481a415b843e354a0a0c065006e05046798dc902b60c0c0d781d4860700dc679861f0c66373c27f902b1b060c1c69783031111149e0258f3c82b705046ca80651b6e0a4402b80810cd635c40cb80e715b202dc352877b0d8e1bc40ad8359044e0ae42fd86011b963d3412ec53b0389056e6b88197010236dc0738d9500ae0a4456c80b70d4a1dec37883611b92373c27f815b1b0607841ac8fbd0572177c5e3415b843e360a0a0c065006e05040ad81af04ba33e40eac35d01ea016c82781d48a430d4c585870d0cd61784587414f8cd6053c1a18b26882b00dc3368cef19f60cbc2e6878482b7019431986270cd6056c12e8dbb1bd619d41ffc31306a62c3a1d4c03719de3d2c2498cfe82b701941ae414180ca376c0d080810c66189c335866d06c2050406180cf04ba366c6dd8d7700ae0d5c073815b1bd606d418d870d15ca2c3c19785f10bc236b488d9004838719b41a390b7218d057633685cd16d9050603283611bb6068401b825d19f2366c6dd8d7700ae0d5c0a0815b1bd61ac46dd8d7701ce02043358d1b031e0cd40bd80d3130a260c29a85f10a76070a0adc03719f2016c335866d0cea2f2c5b8815b130a41347d4818e828335dc01b8cf906c203b60a0804701da057212ec06509fa09721c6c67517950cfe0bd84fd12f9083602b820c866b022c337866d051609aa198c0370cda33bc67485cd065e37a20e0c35315c9057601b874719f105066d68dbb0cde19b45e940c98d5602da04bc43720fd019601b866d00ca030c06780bd01a2065404b8d5b1ac2339c6aa808500ae0a7488b827d04d609bc2218d531a1209c400d803f0192019c06f80db1ac63d846a840c9806e339c20884171ac63d0c165847c812f01940ca80cf018600dc33680810282025c6798d9500ae295c2f98ad90192369c4f7826f1b06)) (q (ReplayFast.packedGroup 6 0x85602f821487f3023420443f7811a103210dc05f0435086602f8218842f017c10b426f811609ba133c08b04cd09a6045826884d7022c13543f581163ce2136c08b04d90f1e335867c878b19ac33c43398cda0ce21e1c66b0cf50f0632084a0829301740a4407b80b601ea053c087014d029604380a48157021c055414d80ba05320a5c05d02950ea631f8578871b18fc2c0434f8c7e15f21a3c63f0afd0cfe32084a48677190424f43378c82128a184c64306110c2e321830a866b18f433143318c7a199a183c66d06750c0e336833682df02240b7416d811205b20b9c08902e50bae03083c285a301841e242af87e200f2154c6431ed50a1e1ba8f6684fb012c7ac425780be3cba01bc03719fd07fe01b8cfc838700dc67d41c1806e33e20dbc03719e9061e01b8cf082eb00dc6774171806e33aa0b3c03719d1057601b8ce082b700dc68041538dc6097a0a7c5d70ce105068018068827b06b402e8fd2823b01740d68148820b176c14240ed8526039c1ab82b081bb407437240db8342015c7bc40b7803e00b41e040978a9a076203bc061078d01d6114911080cf1d3438a4047853a015c0d090df008e3ee2032c29d03420cbc7dc834f008f1b6c3b8871080871c5c39a403d8c66189c337866d008e3edc032835d062a22a401e8dc91b760d4c5728043211e36b412d828500e9010e0238fb700ca19b401e8d4b1b7637241a981a5011242b40218d7703563f540ba8183020234d47fb8d88808700f40328dbb215a366c1ae86330c4e011c7db83150cd6352c6e48353161e19b457287df034a015414988a901ce010c6d6873304e217c480940439f72096c7bd403d808e18cc3138fb7062a22a403381ff008e010c0d58feb00ce34547ea81831a5e00f40a9867700aa01946db866d011205d40158177010a365411380771b4e33243994077852203747dc82750d4501d6335866d149a292c1a18a5280cf011c31986271f6e0c54454806506ba010c04b81ab1fd619bc03b81048087011c31986271f6e0c54454806506ba01d410e80431ae236dc12b835902a619dc0cc8055010a22a4336829116062b941fb901304e2096c3998da6808701d410e804700ca021431986271f6e0c54454835d0cde059c1fb83f50086423c168828501b603b47d080cf023a019c6b48d6d06a609cc5264067834a015416886330c4e3edc18a88a906ba019c0c380b6823b19b46b7813d1b4903b60d282d10c66189c7db831511520d74080810b01da02dc6b48d2506a63fda05bc1a500aa02da076c1a51ade36040a08d2c81b702147db8d3b1a8607041ab81708087011c032804300e902de33680e706ae3ed405b8ae50d52096c3b88d2b0d6e036a03bc42f0a4e10c203ac04700ca01d4023814f00b603b405e807681db011c0a7805b011219b47ea817502163e940c940758c66189c7db831506ba022401b8cf319e206dc149835302b6279c3bf822719d9010e1b08fb701da18cc313831b036e021410e8153023a376c0b383f707f20fd40e081a50086033c05e815d1ade35ac6b490291f9a1b7c3a686ad0d0e02dc06e9105020601d20aec1a51bb63edc0768067030e070c0738357016e3ed435282710ef641543638177037d019e0ae833500ce0d5c8398fb480cf344c6c08da504ee00fc03340439f6e03b46ed81c1011219b40ba8101021609f46b58d691a4a07840218207002a2b7c36f427d8cda02240ba810b1faa05dc0d28ddb1f6e03b40e180e706ae3f720e1c0ed1b2634b46c081e11fa2036a0e0cfb71a76350c69e819b01ce0d5c7da827104e61ccc6a041b7810a08740a9811d1f6e022401b86330c4e33cc6788ce5012e0a4c02a81a506c22f54674815b06ae1ccc3bf827106363ed41fb81b6812f02140d58fd5030605dc7f58fb7006e19ac6788ce521263384671829300aa069401e81c101261a743be86a7012e02dc67d84411e8233fa0e0c03704e209d43998cee82e3423c4f687f482b702147db803719e22f546728ce900aa06941ab815b19c6040c0b881b319fe110480b4171806e3edc6728055010a19ac7ea8177037e1b2c36687710eca1adc355813b016e129c21a84410a7233fa0adc03719de33c43378187021633841438fa104ea29740d984f919fd036e081813880cb011c0a9806502b60874175824301b5056e032805f008e3edc04486330c4e19b40ad81ab02ea00ac4bc415b80ca423c02f80471f6e18cc313866f06be0c540b888a915b60a2406d801b01e201da06dc065211e036a03ac043002901960238fb70c66189c18d8065115206ac044866d02ea00ac0ad80db0032007c07d807482b719b45a84105820a059a06dc03719f217346774065808e3edc07681530c66189c18d88a9006e019433b8cf31b9236546b88199010a056c10e82491b0637440f0911904aa27bc06d85f315b216147de415b806e056c6794065808e3edc31986270636019407b814f0e8d056e0a780f700e5053e02480890cda2a1a09ec355027905061aa8ff6827b2b9412d8a4c820b0fd40a78afc81db015402b8d3e80cb22a404480370cd619b46768cf919d2015c14e80850336110c2e68cef0e6609f4151826f04e233ac670802b01b600fc0338fa107ea06cc154404780ca423c88b8065211e011c0768dc91b4e04140a085cd027905465218a7b063e29720a0c0ed00ca) (q (ReplayFast.packedGroup 6 0x7943494297852e417238cc2230e310abe2ea8670838319441984023819a016c0118b93055e07025c2ce510832381a5c1cb8307d60fb47914b839e3a0fbc78f4b818e4a41247b6904b001204ea5bfc3cd1c892df62ed80a308652dee1a18f968f5f07f42b842618026001413047a58ca20cd23cec7af0f3a135c3d24b77841a3f3c09d47a98f5e14043d44b758caa0cd25b9c5d90fd71fac7bf4b718bae1e0a5b7c12f06151e4e3c98b6d80be01741884b6b849201ea5b2c24300e6006c10a44058d2a1c941ea84048e93066c3a44b6386a6089c15c4b5d8d0e08225a8c2f706712c9e25e814a964b0784591c29f04111ab6356873a961f012c7d64afd8e3a1cba57ccf691ee12bd64238833063e20ba577c0d10182076a574c1e704fe1082572c65907892b861a9823f05712b7e0d482a11bdd2b6e0cf810702752b6602a81a70fad2a4e086801b05e604b2548c29704192a1e3218f3494f7074c53d4a85831e064c0858f9e9507052c18d4a7b88ea155a539c88d1082046c47c4a6380ba052c01280d494c3017c10b802701a9295e336867094ab19243304a538912196c31d4a4b870e28f62af856a944f19641e14a25870a16942b54a1d8c8e1982500c2f502460c224f7c5d90ce127b6043808b0bb20a224f2c60906b9275632883c293931eac28b87b28fd30b7c1b144eb89d61fa23c3c7870a0e1eaa4e3c6371efd1bfe2c086fe92ef021c0448976930b139c3ef498384ee09cc746497b9d0609d476a49798abe15b24bbc1d1031d25d63c3879102361e8a4b9c03500d11d3621f874c92e311fc217496d810e02240c7417f82fe3a024aec2a703ce085a4adcfcb0271254e2e886708153013c05441ef943a283c1c28a0083db07b40f7863a9173153429b48b588860dac2c483ba90530214220861e904b0a740d4904a9047150429248218c1a113423e481f8b4a1684609481d8b2a166c2c78c0c8ec7139c24487628adf157c2b7481b882e104c73647418e820eca40cc0fd01de39ca049cfb1012517d62e685f48207040c0838e5e902f0a3c15880dd19b5205614781e304e6097a409c4470b060ed20acc0d301820562406c6010571202e25b87f988aa0b42172c199203204fa12ac25506050b7617280bf05b91fde17b83028feb028c0c9476f8aba15b209ac6550edd04c609a801902611fbe31a83a8874f18ac7c8439f873e00741d347ed809e108c1b783a08fd718dc1a347e98ca63e423f3c34306651f961cb83368fc7196c18a47df89120f023c2c397068d1e0e32186708eff07441af477d8ac600c23bdc63f029d1dde0938336839f158c2b080308393073c0e480d48ee304a4184476f8b760cd23b6c2cf06c11da631f86708ecf04a41854765858e0d723b1c12907811d7e02b872720923efc825800b04111d7604284430c3d1d5e02780a68eab17ac83e8b928e9f1d540cf874e8eab1d5475781a71d7d1d560d281a103523ac23a7c1a303423ad23a6c36b07b609861da826100d908160d780fd04091d2e02a84ad0cf63dbc09d474985260d5c1a4474585260d5c3eb806706911d06130806a823b044408e473d8bb610c232bc657078901f607b807c8e6b042c0d5818302d91a9e13981e30d4d0de6253852485033fe40c4804d05023e64374437786f20ddc31d47338e520eca396c0f70d111cae06d8fcf040d1c8e2268f708e3f122419d414186aa050238cc1e121723f24103471785de3dfa38ac6090ce11c4e34c857908d51c360da81488e0f005c0394705843a01ca0eac05d03a9182e305867082c30cbc0d081608e070a0433846e9825e04d40868f7e8dcb03dc3a346e3894e052a36fc5d30ce11aa622a84c505a1059635481648db714a436e46d38bf61712368c4c500ed181e30386708d9b0db41d046c987d601c2360c63d0ce11afe256813a8d73187c6b946b7894e14c235ac36d00ed1ab6846806c8d570d9c1da46a98dba14a419246a7851e41e412f4373a11a01c20a9c08304e6078c0a9437186e60dc431d46a580d23f2c24f452b8cae14ac1e146a381fa11ea18cc14b0cb60c4a188c3110c5a0c6234ed04507691a6e32f832882a70a3c0a9469380ae3ef2348c05711711a260248746811f10fc047468780b21a22032c05700c91a160418d228d070a4c87a4681810a375a33fc29d0e9119f602c909a8cf7110481e467980fe3f6a33bc58b1ef90efe03083be8cdf018433f46678332449a332c3eb1ee501b6029806c80d3014c034406f80a601ba035c05300d505860408160840f015c103425f8106097a0b1c08102c50ede02c83b6876b01641da409380fe024a1fec08507f90ece02c83b2877701641dd43b980b20ee2104c0570411082e02b820a8277015409d413f80aa04fa09cc05502710fee04283fa812b01fc04a42638106098a331c7770ea919363b887028c3f1dec87e461b8ef61d8a2f9c77b0e5517c63a787408b031db43ab44a38f06128a2bfc7170ed115f638b875e8af71c5c3a245798e2e1cf229fc74d0eb914f63a687068a6b1d943a545298eca1c12290c7650d9912963be86d289471dbc30d40158d0a00520a0c0e100a60502250c32f03420a641a4416580ae059224fc10700aa3fb2249c05f15b5120632986648843022c240441580c23cea207c0f91e89103607e8f54815b021c05640a9810e02a2204c63f0af5) (ReplayFast.packedGroup 6 0x14c44b681b304f536363b48db91b7a0cec19b81212182229418dc2f70cb2363418d4dbd8ed236ee31583c49b2f18e43158d969b731da451388a49aab35543b44da79b4e244a4a9c63f12a536de285889e9b6b18fc33682fd0ac618ea6d9c055204936be0c183389b5b118c5f047698ed236846d5c5011b53142c47547698ed2368462147698ed2244a698c62b09320cc261ec6350ac61584698833695f3158c57c4769987a1da46d085e10a0a30fa6d3c50511d930f66488da118791bbe24484e9067509ee0678f8a84ab1bbc12a827a9a8b1fdc32d8d449b4b0bdc32c8d9698c335b46304da18c7e36826b6c5090a02315a630cd6d18c135be6b78c3d1921368e1b783f6987b141461e4da18bae295a6cfc04d014935be28585011861323e2868d6e9877367c61d85050bda323a6cfc50b0a0236762f68c2e987717b461d49d383fa07e44e94d9b9b3614142808c409b3732542858c348c3318641824d9983060d7a6cbcd450605365664d85011961364e0268d9181e202926c7c51d0a3232124e0cd8f192a141c4e04d8f8a0214344db4aad955a14145644d8d99120c0a4abc5a5171525564aa89570a0e2b224aac5010a1a2552621cc430a02142c61b4d8b863e226a621cc430a0a325a6c4c5010a162eb26c3cba11b0b1694271856d13a33cdc330497f83fa27424bec97d0a0225fa6c1c6411b03174c52b4d7f8b7a0e3261cc563081126ee1bf8119066d267e4dd899f0a1627024ddc5130a1a31024cbc9bb0a1614344cb49bb9872144c4dd4d7d98aa14146114d7b8ba20dee1bd83f6934b2cac2808b2c9347268c28085071349268e628850d134535e62828c269aef316c2808c62955314145544d758a06329a6b9c5d30d811da62e887689ae307f40fc89cc935b14444d64c2d8a06143c6164be787160e1c5f34d6f8a0226ca6b6c5030a1232424d6c5030a1226b26b5c5ed194135a628188889acf16945514d658a12140c64a4d638a1e30d26b0c5030a1e14246154d5f8a06142464b4d5d8a062b424f1c32313c5356e287899a8a7f14fc3934d5985ee1fdc32a8c890625355e32a83129aab18ac1e1477d871a10241cd877c9aa70b541ae4d518b7a185a6a7c211062132ee2848cba9a9b35143fb4d4b8caa26526a4c4730aa5351e239860e9a8b32246794a4b8b4a292a0dec1bd1115260618f89809a4f18b419a49958b820cd21bdc37b06de0d1a4c8c9951a4e264428589a49a4f14342898c20932b143c284851113292a266938a889a871bfc1824d418b1e29524fbc32113ed28be18f8a2e9a7f0b2c1424d3d8c962f0250cc31d143127ce19089f29a77112c3094baf863e2eba5fbc4d509c22fda517c31d145d34e6225847e9a6f16c42cd8a309a6b184c16585c69a6304840184d138b42169455247dd9726112c219477787321dda3ecc7d91a261f72697c0d1029134b6151826e950b07445424d2b805a007409949d9864627624fec31f064227f256eca5515b934a618f88be9a4f0c7c57f4d25863e2f2a691c31f11951da633687689a430c7c5e34d1f862a05be0d8811102dd347607e847e9a3716fc1c64d17858e0a2a639c4cf1f2531ae6358c72996703fc1714c6b8bce31aa636c5e10bda32ca33bc5e10bda31b2332c6770cc9345607586b888df11bc3094d13863e1f82638c5df18e12b1e50e86610c962b1a60ccc111831344609b84b0979b0c7c5e642e580aa0b92687c5a314953436167835c9a17079c153826e97f3046c0de8ea289a3137426f84d117f1342626e84d111ad1016072840496c70a4c5b14ae184562d4a4c1c29315c125ee4c1897a901b03ac406482580ae2092411c43b1045341e0738fe88e97069c3a5472b853a1caa03ac29100e9339607c8688811f03940474b8f88b233925b2c2a516c92dfe1ed8b7e971b2e345c74a538c82294a40fc58f103d208607f8820917306bc45c4d01834a04e2342c2990d091a0e07386828d0310fc340467d853619f233dc0590cf519e601a867899ff06b40a543bf81ee0efa67ec0d119f72e4c01e43f5854e0fd267ccef91dea0f3c7194cf78b122d7267ac62d067133ce17b83128d5f192c33040018d5e0004006874099e30bc419c4cef81e602aa5aec26116b933b60f08221040d2a460f28a9082ff140c0bf4993863e21f20bfc5110a1e264a0bcc17902fe3aea675c83919d3140c673c50f11d520e647a85071071165e2d185970b563312672c3d51735338e60890f1182d30462f385e1182116662cc85950b5a281a2ccca0d0b3230525c1c59511bd19de5c18676971722ec18f88808ccb2e0c72b86651cb52e0e5c58b8299c30e2c1c389fe8b1b16342d185a118292076607881d1815024e01a809299ab3f3c09f4ccd83c20a741034cc986da1052644c1e70841321e14e869081270364049806898fb03d403d4c4781c201a2606c04507be15a41c74bdb85b60abc1714141833605025ebc6290c4218bc31a82451f360a9410b4bd583c2081c1018bd3894a1b625e2c04f01492ec60258746973b03dc5b54b238b122c8a0c0c54b0a6105e60c081791cfd1afe0d386be97372e6c1f083e71e3d2e6e78783ed1e252e661d48b978c6a0cda5cac4f709ea122419b4b7f87a62dfa5c8c5d70b852e3e5c78f1107de3c4a5c7c3e507ce3c8a5c6c3cf07b60f6478d4b8b87b20f541ed8f289713)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24046ba86631202140c6b58cae8ae324042818571195d1d662818a5c8e7f13ac05d46638a5602ea12ac255167117c62828b1c84ab2ad412a858084f705a413d45819236140c48045718bc232aa12ac255092f1dfc05d425584aa140c47e85030cda35cc48185e11ab22cca12ac66d1ae6095463f8a79178e315c652848518020e1c2d185710232125c39f85810f5e3dfc566457194f215c40fe83091599095612a85e10cda35cc48c42558cda35cc6418ca914fa31745e58cad090a300c1c38d0f0eb2198c2f88497023209540fe830915a130d60608538956b2ad459c4b499692140c6bc4b499ac6316a59ccb390a062d1e28288e89673339c47a4ab59f1e2ad42818b390cb22cd259ccd4d16692ad62088ca7078a187461a85df194129de0b4833888eb11d423680d482a318e467a40bb82a202ec48f81511b6921b667a833682a321b40a882f7114921b60a8886d05ee22a2436c15105ee18b417386391b3229dc55a886d099e138c1e0833b02320dfc438856f83fa350c2b7486d878a21b42808b4d0c8e2d2255ac15105ee3632553cc591a5d2a0e5538a25156929de0a882f114df14044444a4f8a02246a0a8ca4f1a8a05444524a4f82a222943cec7f7191205ac3ce4a2382d60c0c19c8c8902d22a0a32bc391066d05462808d9902a2138c46c4151922e05446a28a4f02a2288c32b8d9918ca2d32527cd6d1111288e0a88a231a8a2d1a511c1511a8a366453786471ada288c527855f03fa361458a4a23956e137c56684d99ace28743ba875314962a8a0a8c1511b3235b44448b3909b2288c53c8c9d03fa15742c78d411e6e15b2511c6470642288c65f81fd0bda29da511c58f0b42288c6a98c9e98cb191c5278b4983fa32fc2d08b491b0636da59ccd9909b235b46cc8889167229f46548c8303fa192c65f858f19452ce66b68d991112369459c8b47149e07f465f858f168905466b68c6502a236f40fe8d251b32191c18f8bc70abe361a692cdbd1b7636646d28d249b7b35b46de8acd0bda2b2a6decdbb1ada36945684dbb9b3235b45454da79b7e22526ccc50118ca246a6b6c7711b712ce63258b3889b313644824d5f8672060c1844a6f94de3102634c31f15a12b0e18f8ac2965b174c2194a6f817629bc5968da5169d2f365e68ad2965b02ec5378c52955732c42848c6894df29bc5558b2d1a8a2d02596ca6f155635145964a8b96060c7c5454c559692360458f4c359956360461a4aab94de35146c64a6f9b4a29bc5558b418a062d02555ca6f1b4a2cb2537c5091b4a0aa45558c99165235b432584d914de07f465f85010b1e3152537c50114dd2aae6328aaa997f198479b8978991b140c4614c6d8a063232632cd99124236646d38d990cda35cc7c78c2694eb357c6324a7194ea140c5384c2798da309c65f4db98a02142447a497f83f225fa6d4c501159a17845674d998a0236646d44db5817636b628089149b43140443a4d999b3219b46b985011232366e28085e1122d36667c78d309b1b14244d24d898a0214245374d618a32146c4824d318a0224723d4c5090f51314e2848c5299eb1ddc1c88cf49933142464c4c538a02314a64cc501156d15c664c8a79194a15c4331825486e30dc41d14cb786ee01da642c5dd0ce12b2656488d4989b313446d4c63818214da62cc4530bd5314622585ea989b134c4834ac989ae23ca55ccab90a062b22620c5010a123172613c5df196d02ee05d8da117c1308661085090a16309a610cc630a1e31021fcc45307f1307e2e8838c97c335845f04bed803600bc1d04be197c2142c2808c1e97c330842828c5095bb137c27088da955b2e2c4724851863e0c8442844dd924a239426e8900953f0c7443349f59b7e21ea13dc0c304f5278e18f832113e925c6043808d0172031c4b847a98a023162268c7a909a2235c48047a9953e278c3d44aab8a02316a065c0cb1b712a7e6268c6309b62fb24f1c4d509c22fca4eac08906711ea660384d319091e96323864916c11e765a881690ed3052c188465189c6220205dc0bb03830bc43b840bb9b4202ec0e040cb819609a20e0c1c1155915d64f18a9e860f287456e41c18a16140455540bb8f520e741ca83970cda1da431f83070ca219c42bb8575038234c431d849d09d236d417f80bb1ed23d744ea43078ed2195c6dd87a50f520e541cb866d0ed2254c1ce863f09ea36246c686710aee2f843ce8d9906720c1c0458cf497c313d423c8d9b0a1614046d68c3317c216ac7944dbb8ed2195c18d88a49b1b36ec1e047a58f521da431f866d1b1a19c42bb87a491af136427188d69b5b142c2808dad186525b605c80c303b625b26dcccf5006205ae0b5833886372d440b5831a9b2f236c26d890686372d4418d8169029536363d48397063e366a05dcc3d03260634054816b017600c267ac2fd05fe00c261ec089010e06423d4c7690cae33d46c68f630f5236f46da8db9066e049c09080c708a611547b48c3d06f936366de8da10ed2365c6c683371b82366419c8d558c5a0f1267ac76913aa1da46aa8cf49a5f3e042f58d2f099937066e08d8899eb33d41e14d559aaa0cdc0c18da11b1a370c1af8d889b871da46cb8dc186a236fe6c588ac8fbb1f742184d978c7e19b417b865916a20c0c0b48dbf04d2365c0f64dbf8636034c5138dbb0a6212e419d4db99eba) (ReplayFast.packedGroup 6 0x233a183c32310950c0e191884c85ff287c18e8ac085fb0d0c57b410f8caa0bf2086c10d021e18ea17ec2fb062509ee18e88d083b715d457141c18b32282c609859d183906160ed818a830728bc4fb8bce82d32b5c4ee83231535008624b80cb099e02ec01082f70306174c239855b02d2154a0c1c0cb099e00840c182fd038209ec0c28891063e2ef426d8ba684f7032c267802103823e4c49e41c18196133c010818305fa2b940e0818504f50bf632082f70cda122432d8a5306760e44181427b84f60bf418f8ac509b62a9217ec31f0bc2225a13dc27b0bc22ea426d8bbe84f72eac26d8bc08383008413d81c1128109ee0108ae50dde070663980ca830b0bdc3b8418380423514065802115ca06140c188ff09aa24442f0890c830b133c7c985808043032c26780bb0042174c2398d810ab6154c312816986720614217875508063d92010c02102d207041d3425590e6138443841698042032c0b4825511fa1384470425591fe138418d416982d20e9a0e4c02514f105a61788771017614ac0a8c16902a1060e5fb8bef09b6313a0b4c50311aa136c479415182a2138426a8bf082a3312c26d8bea804305a46d380bb0cda1b0401080cb099e05442758183017619b436084eb09b1060e31c82fd05fe1ddc19d8391084a3da42a9827b0a71054605d84eb019622842818b1509a62412010c02104aa21e2010c169019609542678a7d004218e417383c106761f8408c837f02a2209c2b787da82d30c1c06581690e7e24f418380cb038205a439f857082d3133c0c180bb039211b417883390aaa05a429c431b91c6178447343078382160412ac0cb099e3d5a0e4c0bb0ab6060e1788d5e8197125c065416b89961c3426340cb82d60bdc065861d1b160bdc43d416b863607240c1825502d6032c30e852d06e20c1a296c79d03050c6e06581831b4a362a183c6411b02255c1838d210a0a2eba183c3070eea1d4c2af897903fa14b42f6875883070954320816b1b02032c30e831b120621ec1b885650c8a2b1c3ba87530672060c19f837f147a21b2322c5a50c890dc632080bb1b0219b44c284890cb6049c1b8833a8c8b19046c08644920702ec273864510da169456387750ea6157c5418a250bda2aba322caa30a0a2a8218dcda510f50c1e50e8661063e34f20b5c255060e032c0e4891702d60c6c0b58d2301950c6e18f886f06362342183c0cb02d60c7c481416b8392032c30e825502d6245c448855f1a261914244833b06fe15ac79b83068c8b344c56387750ea628f41bf86450675245e320866d00423212481c5a50b422ea23cecd8b01951d665328a2514d514b65368a2514cd0e9e6c5887a839302ec12a84e70f3a05ae065865d0c3a27d2065c61d02d6072431682f70195072612a8641017614b46c0816b0cda07244c28489024e0cec1d3865b06e10e9e30e866d04aa190429680bb1b0207244c2812702d6122419d8da70ca60dc20e4c2550c8214b46c08265039205ac29682550eb20e9a436cab10a0a2b323accdaf0acb02ec2aa855b04f611c429c43038aca07b4181452d8a5a24f40e4852d12821bbe2f089448c8b18ac511452d82d611d405d866d0d8217740b58255067214b44c286ef030610942ad452d8176095433686c102d617740e484d9867213640b4853908da156c0c183a7874e0f020b5c2550c8202ec276816b1b02099648d850511e105ae12a86410cda32142968255017613b40b582f70fc219120b5c0bb04aa139c0b58339060605a4644814b06220992296c255017613b430e852d01760954276833909ce04840b4814b0606322430e83111b4d14b617b8da684cb095405d84ed0c3a369a0e4c61d1f1e36946d340cb9f22369a010c0bb13aa29dc181802104ca0f14315833b0eee0e4406540218042072226cc4d90306155223ac62d1f21072623a85530ab614b40e4466386da0baa322c639187a21b230ec1c104a917c62c88cd289b30cfc212855280430084134431b83fa191c65f4255892e136418d82f705e2297412a44d984aa0c6c17882f715110c6e18d88fd0a06245a18dc5f10a06198c12a8645063617c430e8c69063e1362331c5f10eb20954322831b0be218742818a99179607f43238663197d18763218d8119d117c618d864504aa240c5458a5b04aa17c430e831f155118766c0861d1a99296e4818bbb152e296c32381fd197e16945cf4a8b9512240e47a86431b022d1a18dc64504aa240c6d2831b14bb140c54549039b4a0954322831b151117c618f8ab686370c6c2f885030c8617ec2878c548be30c6c3218d810be22caa331c5a51741191612a8f7f0c8a198c4818a5d063e140c5674a5d956a240e5db85031205198e32282551efe198c52e8abb063e17846ae4a5d957a178456146639206140c3318bb48c8b3dfc12a864514ba0c7c6d28a8e94bb369458546459efe09543228a8d14b92aee281831f15992a3655d831f1b4a2a3255dc31f0a06177c5654a5d957a0c7c2ef8aba8c8b09542d08f7f157e140c54c8bc714ba07f465f864516052afe2d08a97176a296c0fe8cbf15fe19163228d4c957b0c7c55e4ab5863e2afa481cbcb178e17845e448ff91fe17844814663976e17845dd431b817614ac18d42558cc6095253ecb350a062d2a53cc017026630f2331c2f70cc6140c451466385ee228212ac2550e7e)) (q (ReplayFast.packedGroup 6 0x2024282880095771c5c3ca4ab782960c520abc58b07b62e6a0aac15502ae3f7a4b8c5d712e12ad63ca858b16ea1efa559ce630ad239b2383c0b90e0d2ac62e68e208efb175c3be4aaf8bae0ea2554c397172e1e124e8c9d114792a362d28a8c954b26e42868c9692fb25f4286850717852a8e2ec839d068d29fe2b18784937b323c4de850719211f6631f87d8945315140ce81c493bb143c46a49d393ba2b4c0fb8a4483eb274c53f81f514512a860fb8a40953f0c8442e47578642217a2b5cfc70ad51c6e7f0871a884f109c3ab44c78436092a128c2c304220942236c4c708da249a536c0eb14d90b26164828a896f12dc1434a9b863e231254cc5d908112a5e1cb833a952b014c02a80591c152a0e53e823315052a3e1b483fd15fa0e3a546ca4b09c2274251dc98509ce014419d4a37853a082a519c271065a099a518c44719ed199e22682d08b5f170433445ad84860d6a0bdce751d4205ec75145a19cda3994737844703c20d9c1e586668b3316642d685a11466165451845a18b1e168451b45ad8b3a169c2d68cc28b3316645068a350b4628ea2ccc599183a16a466545998b5e16623ffc5cd0ffd2a2e06a8027042929f601c8a7c80d700e40354a898df20ac2541d0cb056129f6119806894f319c4212860b01fe11f253bc0bd01a211f253ac083010239f2536c2951f66203240bc1e304e6205a535ce691cc6054c7334a6783322c2409c4a5d81060a3c1398fb494b703e403d4a3f83ce0a9c10a4a2f854a0b8a0c3c111030d28962c28b250dc215f42da4a238ebe0ed4349c00d00261a4a4f9c5d113e517e622485f8943f1ac41254a1982120532233c43708cd282e6938f7e93fb17442b249f782523e5236dcccd0db60c9a4f9c2d50b7a18424f1c5bf16ea278612b824c93bf06ac0b6469f81d61a7a0afc05302bd27662098c0c93ab022c15380d4938f10fc1b583b28c3b03e42a5861c935b038c03649a381b200d43524983888e07843334979879e3c624abc5d5059e18424a2c5d9172e0d1a406c2951019245e4d689a29227176468d47858bae1e12486c5d91871241e02a90168e8b066c3a2474180aa2e0234ec2930fae1be44c146678b121a74591440587c200ec0354011880a0f547b686670022000c3a048d1859a0af406a47d98bb2295a1cdc05107410bd617a8308830b0a2c14482bd04dd008e2e880230b7a15942e880230b7a1fb46a380230fda0e6c2e885bd187223440c2839710e60ea431a833702421f843ec80308fc3021c0468430830b008c3f688d10fb217440c28d7f00450afe5c68e470fc2396a0c2c0230fda23441cd85d10b7a30e41c989070c5218d40c284f7057e134429782eb155a14b42638f2b1e4224341e985271e4d209e3a38252857f209c15f84c9828a132c43684c8857f086c15f82d7049924460a2831691fb174447e490d9e563c841ed8e58920f174401188fd8b7a10220c2c03106e2022404380b9018606121cdc5d1073635fa468c5bd0ba218fc16a8f830ce2185c1d4841d00791fb631f85d10fd9226618f87908fb32db43ec48738ac20e541d4485183a205f23f6cd7b0ab51f96281850f10051f6e2e8839d1afd1d56204873f8c6e18a418a42bf8e8e093a0b4c1d1032502a61a18898804702a42e8816900460aa47bf82f3057d123e0d58f9e86e3014409941839b1e060c64a4307891e0df2111cedd1cb6088c77642bf85120a2c15f826e82d305a43b3802380460bfe1b888d110a20c1a0edc50910ad05a63f28023015205a40ed85d108e610bc21983930fda2e4a0edc02303b60bfc47e887283b7076c39f87db0a1e1d5247ec50f14322aca439c50f17651d564f98a9482d3008c0b4887300461d540b447e784b61f9a3f6c1751a7509e61ca848b066d09de046890684eb09d47778e8f04ee3b5a13ac27504e609e474542759d0a09d4769437b889e14da16dc2a304d509563388cd1031d05d60698174830f06c40a5417581820b6a011c77f004618fc2e886710c5e1e140aec37b0079008e05485d10c7e1fb452b86710c5e0d1c01181cd09ee01ec0ff815d02e2095413c8277030e05d4162826a8047008c0c78193011223f40858051007a241e1b780309207240c44b47ed859e0a2a3f2c5d10c7e19c4318c6331efd02a605487ed0c7e1744338863106be00f40c487e51af5240e19088688fdb174431f86710c5e0d1c3f6803c91ff173412f48fd805e00ac67e8f9e91e704a419b86390611235e05e8c34815302a42e887eb03b60dc43ed88d190a221fa439c50905fd21b622a8f70909f0cbc427484b83fe1e0a18cc3190621209e06780d31ee2411a3f0c3cd1c991f6e18f832313c217b44ef42fd85fa2c323d2c34315cd1e761b6870c8eb3235c6cb47558a121cfe4f189d9152d15d66208a748acb271c20440a98aea15941b78423015203045c9470d85e60bd4018464585f21912377c4b50c75095612a84dc8c8b0bec018461d889e11ea26fc8d509be236a2bac0a31b4615922b8c1ff0ce115962e8863f0ab5060e28d8c8082d3060c0b4455b807a19c20edc1db13fa28fc18e8bdc8aab196c24882fb0c75154e799803102420f0217fc2ff177114b64688945063e225a26cc34315d913563d2866089a7323445f44c79ac2244c28e8906892f3424564446d923a145c488400180b200021b8c895153e) (ReplayFast.packedGroup 6 0xf7c0428807171103762078e631cd60a4c0d683451cf21e7c07a805b01aa27541088e67023a09cc0f18e5f0566037434241b9881e39ac1a28e790f3e03d472e857d1cee06bc0dc84551cea36c4734854f06a61a6a2a7c40f00b603d40d783451cf21e7c06a8db11cd20a34735864d0dea1c047f9870f035e06941a9834d101a04fc3398e73094e153c29b457d881e39ac72e81a5054219d463e82430afa39a438083530e1e0d322bec40f1cd60d1473c82431cd20d4c2f4869b1ce9103e13e83451cf239942c28c7d043a39b4207857d1cea0f8c32f85b90eb63f9c2d9ca371cd515f62078e6d068a39e4732858518fa08747318ab3144a2c941ef86e11ce615f42a885b30cba2e52207ce6d068a39e4732858518fa08742fd85fd1ce6398c5598b250dc21ca42be85b71cea15442078e6f079a0d9c40945b787c6197c2db4a259cc62acc512434597420d147374ba181ea2e84732824717532cd400e8072974f00743a34ba181ea398c63e821d1cd6333484b86f5049239a41a9880d1ce611345cfcab50e8d2e6e2ff853e93b30f9c38ecf7106da39b22f4c1a505260d4c38e8df901c62b8411e8e652042019c37c834d06920ac415c832d04e20fd473380830bd2408a38ec1a501ea06e413e874700f639dc7368e63003a1c743888b9a8e3b087480a90970e3a2e7c66684a71cca0a1c20a82471ce239cc73c836913b12e7e0d2813e97370a4c1a990e6972f2b4c23e400f834a01545bb904b210a425c007820c96ef00240058b76971b0a341528e6503ca2b6e1068fcf15b52e263008d14939f0a0c1398233139d2e062fd860116db11fc7394b69853239aa5a9cd051a0610dc21c843b1ce239bc73b84c1050d2d2e2628e76968f129c14f8cd5167333b47314b3582b23dc2595c05b01ee0352578c3d507b239cc2a58e74959b066c149861e8533020c14c904a938f0dd420a46b794fa398a0dcc27d0a9a202c7378d0501ea06e47398af1068a39e20dcc61d1ea635cc5ca416f80b210dc04280e902de0f241e88b2b1cda39d473b807d1cd22ccc0cb904b0c3e412484b86b6832f06540cc81971cba397c25c8111029505be07481b900b210dc0428b9d1cd22ccc4e3904b0332065c72e8e5f032605ba4f8c19b1cd5271e73182ab212e06e456683590462206e1ad89f08d6f398c4058e6f10362b3429d8b0f00f639b405e80c107921adc4e3481b9cc610dc39b8acd161e39b440d83c908c92b3610e824715992cae04283d31cf20f24736807d1cd22ccc2da8e6101d210e402c819d0fae3efc5954b33851a0a3c1488e671cca079c123821696570f2473683d31cf2012c7d6821d048e2c565668e62961b0d640e240eb9cd208cc0758295159e18044ae82b504e6399a585c0c1161300bc7b84b07880e39c2581c13f15fb0694735434595fa0d147344afd849231f21a2c0f5176239b41a28e63043e3994123807a843f087c36b85890e4e3efc59246ed973a39a21a2c0f5094e1bb472e834517620d9c73646ed895a2bf473b8b9d089e39a43768e72868b03d40d6814b00323cf40398e73068a09247344afd894e12ac2568e751cee2bde2a68f5c95e703940364af184fa39b41b385fd1cc608e429f4acd9cca2b1e6668e6a8de703ac301846a8ddb09f4736836707f239e41a28c7c8b6b0f541e48df904fa39b21a2cac7159a37e215bc5cd051e020c40a82730dda41842bf86f3217617d41a282b68a7f160c7368ab3079a204c29f85b495db020c5c44ae7832a06740cc8e771cba113c2a584b90a612b8e10f8e6295bb03ac14f822915af0f545184ad3883a39b2568cf811ce12b2e0428437210d01d603a8e5c95932d4c72e46b99cbe0684735469f801a0a5430080eb0872016412c86b90af22b221fcc23f0b060f4c30080eb08720fe41da90490d3d0fe630080eb07a610e41fc869f8e762b2a1fcc0130c020a5407583f9056a09c42c1909704123994731861b84e6322473343f98b060f4c14a860101d610e437a86f10df6412430d857910260ee42fb869f08d60d941b5851b082239c41fc8e76959f39a4566c0eb043a0f5430084391cc600e403686990af22b2e34f8ac98a1611aa563c2950c02087407582471cca398c2c48983164a0f2484b8e6d0dea09f415c83591cc12b161108e628daf16241b384470775133636b84cc95872b0c72383d51e2d2b0e1e483cf1ca9137626e84df89be2b7427188f68c77175469f44c3960a0d0c57844bb960e0d0c57944b3897612cc31d44c18982130c7cd40a9815222ba17ec2fd16d12b0632287e2957f23c4441831f11791ab640d8ea688331ab475484191ce51ab620d84131ce1119e07286ad08cd27ee1aa89fa957b0664255813e957710e42a483d108d52ad600e8f708e73112430f44018826119c2e6873908020ff2233c41308cd27e6025807293af257414445f5853617d244cc8991d9e09047084899846e08e471640a98152226a413c9d71ae227e2408c3d507923922404c5110a26308a400c2d504a51f860948c3c82f7175c3f0417982f205ea3f0c3970fc11e7e4008ab50f7a16ac3cf48058bb2345a401c809100a140440148098a0a142c408480195762ad43cd889910022ad42c588090172005c413489990022ad416a88098f16169c3da4801818e00a431f85d110011e6e44c879a900333ec33847e58fca))) (q (q (ReplayFast.packedGroup 6 0x3992076c0ed1cd50ec60ca8138867b39ac19e8e7902aa39940ca80d1017a0a741d88e5d036206d40d68e5f1cee398404080e10a7a39a4306835508421b1c0e2853b08fd10860aa8e6500ae0654210453d876239740d68e6101c206c472f8081036a39dc0aa8e65032a034405e822906ae14f40e2853b08fe0554732829d00ae06542fd86830e721bc229ec3b11cba06b473080e10362397c04081b51cee0554732829d00ae065436384218c3e062e222818b1cdd0ec60aa8e65053a065421083b11cc20384570442182aa399435d8fbf045605547328ccd1cc50cf60aa8e65045e0cf40708e61035a06ac72e8e5f1cd60ec43958f6d000a1a5429e433d867a0554732822f032a1084737858707b6288c220c29d1cd510867c08e7102aa399411784411cee0cf42a390f90841151e04281551cca42344128e6a8a7f07b4137433d82aa399411780b3088239dc222833d1cdd11060aa8e65032a06d472e90c31cd50cf605981551cca0654735818b1cee06d48618e5c831711045684155867a065429f8ff302aa39a412282431cf237e42be8053031639dc84683b11cc203842a38e5d0362397c04083ff0892412a0aac15501c7039c07182699cc201e46fc415582aa0d4c73541558a7e3fcc19e819504d21bd437b908d0a42062c6fc8079048e398473c81c50ad2055473745698a7601e473082ab032a034405e8e6b06b616dc73b85450ad239cc2fd847e8b6f06d40d98e5d020634022b4c059088a1e6434e415582aa03440678b09043509a62db8e6b05260ac413880cf04d2398a29fc33d032a1a3c36386f1031637e403c82431cc239a41ac80e7038a14ec2db833d048e39e41218e6900f2398429f854f8d0639aa29fc0d1017a17ec3018b6c875f0a5429f418b867a0ebc73c8245031639a21d7c5b71cc600e429e418b81c61ada0aac1551bf20cf42db8e6300720ebc73482451cf214f40c5868e8a7b01a403780e507ce0f6c73983f59cda3d1c737418b9cd6055419e8e63075e39a41228e791bf200e42db81951fe60ec473080e106aa151c6238e5d0d2a051c2908529038a1a6c194853b03150ec60d681ab0a9e39721d7c1551bf200e42db819501c601a4347870f1cd607c6071835305262a0c1a4827104e60eba0aac33d0b6e01e4123824302aa39741ad81f0875f399c19683f483e301e47308e6906b239e40ca81f1094e04fc35d853d065223242cd88ba83e301e47308e6906b203440f88e5f03660d6c73b88c103f712b41688e6e83e301e4730835901ce041c24f8a670d7614ec29e83290d36062e32e84f51ce9055619e8f9500f239841218e6906b2039c73185b7032a03446828d0303620d6c186830f028e39ac72f818b0f2e21fc4608833196e1e6446482931cde0ec41d790130e8a07c40fd8154867b0cf42dc8df8895319d4434433d8bd20cf40d68e6101c2014c0da8e771cd616dc0ca80690d2a42342908529095228fc7338449053112a619e81ad1cc206d473b8e6b0b6e06540a3885906aa0ca419281c50602146c5138902867b16e472e85b7032a37e419e80e10ad212a409f8f6d0d2a17a4034433d819e085c7308e6b0356397c2db81e903ce0cf473345699bf215a42f485b701c2065430d80690012256a30dc0530b6e065407083ff1fe112a66fc85b71cea12a473b81b3035e397c73080e10d4a17a601c8e628b6f16dc10e85b9817a01ea11fc23f1cd116de1a28df88b47033c10b457d836a06bc72e85471cc10cf619e884e8ad3111c22484431cde39dc25b8e7085cb0b94041895d1ccd153e24f8e5e84d309cc73381e704d1151e6fc80e10a8e397c0d983ff048239ac73b867501c20654810806721a9151e6fc8e63007208ec352453f8bfe0ae2210cf471cd90ffe1508e6a87571ad4736437b80e637e21a2c2371cc50ace07d81d484fb10e401c83ed15e61a642bc80e50bfa2e1a0dfc0e5145106e673683670a7d04de12182471cd20fe473c411d87a61bca06ec0dd1ce603d603c8e61033210e40748355023a04dc80a86cb01e904de03c8e610332016409c80090542032208ec0791cc203a40cc852101eb151c0e240ed83c2088414e82070dba425c7b6904b001204e206ec0791cc20d540cc80dd1cca0784110829d040e1cac36e8e5f1eda438409f834d094e12b43398e770366152c1bd40dd81f201e47308355026e03747368fa7043a090c1238e6906b603b407a81eb0e7e293413984211ccd03b60738355033209c407686f70a42071428681be81eb039c73c821d06aa066402c80f5023a2c1457d85a30b4a1a0c19485290ded0476073821d06aa066409b811d1cce0fd419682f70e920c5438890e10caa193437b83290d0616542cb8ba4823b01641398a5d14b20eac52f40f5881232242e884251cce11f421a8a5c81bb03e403c8e6106aa04dc1bf80dd1f2a1cfc07a824707fe39a41ad8231023a0d1c2ec861b139904767348231104e257414140f586fe01e473083551cf20d3c11c83cd0ad228142d68ba281bb01e45b28e6906b608c44f38afb048e0f3473c407984fa103c63e80791cde03741a28e79048639a47368367173501e603c80dd868a39e411c8e6280f3103c06e80791cd103761a28e79037209f473585ff01ea31f41a980dc81eb39e42ff8293055639b421a8455089a114473b8e730c2a39c421684190352) (ReplayFast.packedGroup 6 0x1624643426782221ae20f5c4c50829044e0898e6a837710fc0d0cb931ce1045e7b28e708227044472f81a10226040400f80250056004408b80d701d20354739844d089e112c7378e771ce219d427f81bb0e621a041338e66837703a4739844f1cee112c73884ff01661b0c29a81630a4605dc29d81bb1eea398208bc1111cbe06840f58e6500ae02041ff81170fae03248258fbf0a6a412414e84a7061e39bc2c483bb00260832187c4a70222397c0d0802d098a12f473b8e750cea208c3918e72853b044472f808107fe06840f58e6500ae045c3eb8fbf005a0a742c482eb1cdd0a760f58e650226044401582671522399a08bc1130222112422384431cee39bc7388117050d099e19c826e83d707ac737829d1cd6051418781111cbe007c012801104ce035c07480d51ce6112c2278e711cee0f0c27f867507e6320a133c02b042e07ac73781111cbe39ac10e8059034202041ff801f004a00ac00884470fae032403386f90d8614d41568e73077e035440c80ff1cc239a468383550e9209c4250832d04ce399a1dfce73088e0684080844b089e39c473b84ff0cea2f640b142ad888e087409b8df9159e0f5412282ad0693160c73c41eb8222397c14e8e6b061e0514016828700ee39c422a8e77078613fc69941e985f6044419c41e78692341468184c11cee07a40f584b31cea079c017801b1ee2399c14d808301d203042288e710b9a0ec46fc824700e50ec62a0843d00a60fac602852b19c6306c600846b0a3e1a2a1a4c02f05d50cf614f84ad0b122b6a161c43d088e110c7398e6f1ce20234337429d8056086a0a0c6950a4206941aa81410a1a0712134c43d0ed5097e11489ac846b1e7c73c407d81d2399473781e116461b842bc80791cc2168455d86010bfa39a403e8e78844b03fc5b541fb8dc23f9c394868f076a001c037406b80d6077e0d48e6a836b39e413e8e6280d70f54074844700b20a6c041861f0d1e01aa0d7c1af08a639c46ea87290d320f54074806b80d6398a0d9c29b11fd06be0748011035e37e41ea85891cca0a94122895d14c2085c16f8e631cce114c0ef8271007239c414d85cd04be1b9c846823700d906be008807904923984383816f1ce2114c6d885891cc9039e0ca8e6f00f2398422780f9035e39d40cb854b08fe06d43068e631cd208c403c8e610c1a39a40738295088e398c2fd80f900b2016c00881b31cca2754733808304e641b20d9c60d1cd20a5473180f9036506d622780f9035e39d42a5847f032a39bc03c8e6100b6004473c879f01aa160c0da8e691b620b141618e651cd608b44fd41b5889e03e40d78e750a9611fc30e85d3055618420d7c44f032a39bc0d78e7907ae06d47348e791cde17fc0fd8fa71cc608d40dc41fb9cf239bc2c18e6900b603e4008824d13aa399c1418e6304e629920dac05b089e03e40088e790f3e035473780791cc236c47328e6b0b12037450382c106aa2e920d7c0f9089e065473780111cc606bc734824900fa1c1c7368db106ce0f2c7328ac5130506be73180f9089e06547378b33035e3e9c10e82471cca06ce03c8e6106b207840738b230dba425c29086f505722e0429d8e6b033607120d7c2ab1cc6065473780791cc239b41e5835904621684123881a832b21b400e81951cf23cf400e83bf1cd201e473080e706ea39c4042836d1cda39cc2168419086e202c73a854907ba11943fd8737159a39aa0cac86d06ea0db473681951ce610b420c83df11a5065643680f9174d0556008828d052a2cac734410399aa28da06ec2251cc5036e7df8a9081a301e47308e5d03322d1a008c15501ba036c73980111cde03441f0871c801f003c73540dd81b639cc06e84371ce210ec73b80111cde040c25b8e748207036c73980dd087639dc73581b51cba06bc73081b3020603a42a4835514cd037606d8e7301d203720c5c4bd1cb903a607280e904d1037606e81559bf2004473780d1017a2e7a06ec0111cde0554732819501a203747b88f8106da39c47368085007608ac0af40dd82aa1104732401182aa39940088e5d1cd60a7406d8e73035a398407480dd1bf20f5421c858904562d7206ec1551cca015c06d8e73002239740d68e6101d210e40d88e5f01020654735829d2096425c06e401181b639cc21c81551cca06540fd8e6101d200442568e77036639ac72f8103053a020448340dd82aa399405e807b1cc6087466640119cd6036c73981fb1cc210e407480111bf2062c73a80dd1cc507ee06d8e7308720554732840f035606bc6fc8e5f1cee39ac07284ad0cfd062e06d8e730872055473284ab0316398420781ab1bf2397c73580e50cfd062e25580db1ce60f4421c80e90a922af435e85790af6119428784e481b7055473280db1cf208b40c581551629062e0ca80d10dba3db419e8e5d031639dc09f84a703f50cf60aa8e651cd60a740d88e5f067a37e473181e10dba438436c84a501b639e403c8e61032a02f406785270e8e0d540238ab3003600cc1a48e67146608020c5c5b71cd5036e19e8df900f239840aa8e651a0a340c0c58e690522039c06d418b817a033c124860d05be3cd453b40db81b639dc0c584210102002472f81b11cba14f41d840db81b606d472e40db8366397c73581551cca036c29ecfcf02aa2ce473244219cc605547328057032a1f5c7df815519da)) (q (ReplayFast.packedGroup 6 0xeca0dac0e90d9607120c0c43900b22ccc03c8e6101d2000400883c906ce052c73184a707661c9c8248fbf20960d641188ced0fe61f242d68e64828310e41e486aa827f39bc03c8e61026e39942c48e63164a425c37a813e826f04dc03d8fad017e006c10b413f86b2203209dc19d1cc1019e03b8e77087603a4731803900ce1144738813b1cf20fb411d85fd00da119c34786991cda3fcc2bc836d08d6150473a82eb094e12f472e81a7027d04ee12281e7042d019e088801100cd01de008845500ee0a940888067822e019c11a407788aa39a409d8077094e131472e81eb0d1e3fcc581413b901639d41f580e906ca0db41ba8e6d1ce210dc09d821d12ba399c300840082770db4736803b06ea39c44058e7507d618042334117802236c4088ce63007203ec73080ff1ce6014c06b80bf13e2044411b8e7900d20914846821712ba2d4c5b48e66822303fc73980fb1cc2398c06b800104760fb403886950a4214a40888e5d1cd60d5434d81bf022739d48608e768223035c07f8e7307da398c11d807101f6398401c81411cd5040e11480e306e50406300846a81b739740d28ac881a30f641f283f4816f034473240b380720a540718a3100da3994347805f2122004414a88151462399c4ea8e6480eb01d46fc409794f239b2033c24514c101963068245196639ac1a890e680c7000400886e2803f1e7c0718e6901d239cc0088063000619bc73780b31cd6090400f8e6500be019c2058e77078e12a200fc24107b6161c0fd8a36800737e40718e6901660a941518e651cce16141178297000639bc1ed81fa800737e40718e69054a399411785850546399c14b86dd21c239ac00180010022052c2628e770cea2b7c032832d003d000e72e80e31cd20a94732822f0b0a0a8c73382971fce1a3c36e8f6d1cd603a473980af02063404253800300de0f9c6648e6c801f004406b80e91ce61e7c0718e690cde0354737844b001e0dac73840678f3e038c73480e91ce6035c10e8011054a090c6d8866f1cc637e42258e6f007239c41ed836b001e1ca434c806e803f3e7c72f400f87b6204a000c02d016e39bc00084350375000606d80671cee007c0888e5d0002399404b83ff016e003c73740db803e000473280b71cde044472e83ff01b6003e2c4800e81b7007c0008e65016e39bc0888e5d020202bc0718e69054604ec73386bb0b12036a00fc0671cee02dc73781111cba004425384ab1cea007c07480971ce6034c0c0401f8222397457e80011cca02dc73781111cba01541ff8589003e412c84b820d03c2398a00fc0671cee00b404281168003019c73b8001054e399c04183ff054a39a407181111cba015473581a50c3e1b1c06981010022007c7308357210a0694253825d0a61007e00081111cba034c0338e77016e39bc00f84a709562bdc73a401f80020a9473480e30222397473581a5054e399c04183ff02024212000c001003e37e405b8e6f0056085c10e8acf048a06d200fc0b71cde00ac09b82168003019c73b8097016e39bc0888e5d003e00940088e73040a113c73080d5033203e46fc8001094e12ac0c08e74800302dc73781111cba0ffc0809085000202141e78e71080e39b204bc01f004a004406b80e901aa113c73940678226399405b8e6f0056019c0718e69054a025c2c18e79048a085a033ce6b016e39bc08081111cba1afc80a81131cca069c25680671cbe045402a83ff0056421414c8e67054e086c18a87e30cb219d44074113855a39a405b8e6f0b12044c0888e5d034e12b41ff8101012e2ddc8424113816e39bc0888e5d02020a8c73381130d7d0ab607181111cba069c05b8e6f095a0ffc133c58915c60582131c1a715c105863af86930775019e0338e6901c60582033c26301a602dc73780671cca16240888e5d00220a8c73381e5171a0cf425384ab02c239dc73a80e9030239ca131c0b71cde019c7328589012e058605b8e6f088e044472e819f07fe02040808906812f02dc73781111cba040400f80250022035c07480d51ce6113c2258e770e9639c2033c0b71cde044472e8101003e0094015801100ce035c07480e31ce639a41528db10816085c2258e77048a39c473c85830e95019e04b8161054e0a947338e6b00ce39a20b0c081022239740cf83ff00aa025c0648f6d016e39bc080802b0022085c15690850d7e39cc25384ab1cee39d42278180812f02dc2238e6e80cf02dc73781111cba02040cf810107fe42142558e75095a39dc02a87d700ce42ec7f28161065e12840bb874506a2025c730425f889a39ca05bc0b708aa39dc0888e5d086a069c2268e7301d204041ff84511ce2021448341eb81c6101438e41a18452097c002820682273f3c548411182221b6408981eb1cd20a9473282a31cce0c3c33e8e6e8223044472f811303d639a473582a31cce0cbc1528e6503ca034c1ff802d20c2098c2e681a083d707ac732837b1bf208f40888e5f022639ac1538e67065e0d4c133437b8222397c08981eb1cca39ac1538e67065e02fc00c87051cd601e4730835704cf038c40b8e6283d7044c05f801903d60874114837a83d7038c0f58e770892099c0888e5f01020ffc1878e6f0b121a42187c11301a602da14ec03b0e3907ae016829d087a111c73981eb1cdd0a760718e6b04ce044472f80810226034c01686d11cde) (q (ReplayFast.packedGroup 6 0x2c622c83e10832119c1b48af30bbe1a3c2f983fc815f012c6fc801f1cc600e40078e65043a14cc73683e115e61a3c7f38ac680b72c9c72e401f801e39940018e79003e16247378f8100b639cc30688211e8e1cf416e405b803e3414681805b05462f6a03ec3eb0a821c4c579405b81d2000c73c801f001e39942c48e6f1f0239c42218085053e012c6fc8e6703ca173402d8e6d06da14cc175886d02ea39dc13881b307621bac73a8ad90315016e2e68459088600ec1f0841906d22a3c20085670da5007e0078e65000639e402d85fb0c1a0b141678e73053e162473780e900220b0c1a8804b1bf2014c00f8f8108aa39c473b80851cd619d40d480c904b243842bf834b0bea0cb416d8e6680b7003c73280031cf2016c16f80d3054616247338e6f0a6639b42e485c51ee23e047c783651ce201f473988210bae10c203ec443009637e407483e119c6100202dc00f1cca0af402d80798b1239ba02dc00f1cca016c73980111f02007c22a8e771ce210dc04280e906a2012c6fc8053053e39ac33a81a921c5007e030801f01a9016e00885891cde1134337801f80523dc2007c0031cf20914152895d001e39cc30682df051217642e2400f800639e4122895d1cce00441528a61003e39bc0258df907aa01ac73b84531ce217340258df91cc6091411b8a088007012c6fc879f0006003c7328117003e160c737401f854a012c6fc806704bd003e2c280038006012c6fc80611cde0f6c3fe4003809637e4120879f009637e400880031cca045c1528e63003e003c737866f00ce39ca00fc04b003e37e202bcf9b042d003e0258df900721d34738844b04fa39ca001c79f009637e4008829f001e272c06a8e6700060a5c7f3868f00b639bc223805680b7012c6fc89d9009637e414e806c801f0a7c3cf804b1bf200440698435001e015c737866f08aa11447398e771ce20fb40ef8aca80af0f6c5ae400f809637e400787271f7e082a02acb4b1cb9012e0258e7900ae160c73785851cca015402d80bf1616085a02dc04b1cf2015402b85831cde16145d48e6480b309cc15a405780b239cc0258e7900ae39bc02a8fa71cda0f3402a804b1cf2398c11c8a0680b3015c737804b1cf20fe473480f70bfa01544fc8e63047206e202bc057009639e402c805501ba0564732405980f2398422a8e77089a39cc2a280550aae28aa02bc04b1cf2015c11f8057009639e43cf801101ee36c406e8e6480af012c73c879f0022015c73280591cd203dc6d8405980f23984735819b06ae016c739843d00b1016e02a8a5a80b3012c73c85ff0556015473986150fa21f3c5364057809639e403c8e611cd6016473485ff00ae1a0a02cc1951cee39ac33a80791cc20674224804b1cf21e7c0aa805b002203dc4e58e67052e2bb436e86e101d214d42bf8e730bee17e42fd85cd08fe39c429d8379138d015e37a90970b6501560258e7900f2398410e80551cd2090c7318e6500ae02c405780e91ce6161459286dd21c239ac1aa834d0cea06ea02bc0551cd2090c7328441009639e43cf801100aa39a402c8b2b086a090c73280571cc6087403c8e610b0a2c9484b80b72096067473b844f032e1154739807d1ce902de73c8e650b0a1eda02cc0551cd2090c732821d009639e403c8e61051a0a8c7358e670b0a066c576843d089206ec7394055809639e42ff879f00b6015473980f90022016422680d5051a038c155821d00f2398473180b71cca27541ad8e6705060d640df808304e61a9c3ea906d0bde297a05bc04b1cf217fc14680791cc216140f08209212e1bd42a7407b808e397a02cce6f00b2012c1a440599cde0154739821d00f61edc02c407b888a06ea02cc0791cc239ac1ab805901c6012c73c8acd0de20eba02ac21d00f239841ac807b1cba066402a80b71cdd01560258e790c06038c03c8e6100aa071436786f90a9d015603c8e610a8a015205bc07b1cba03d4735407b80f239841ac804b1cf2180c10e811313e239ac149868303021bec73785790872047202ac1951ced012e03c8e6102de397402a8199009639cc074807b043a09241238e691cca398c599835919da1b7484b8fbf1eda148437a813903ce0ae4004845b0fad01ee03d8e69016e39bc0258e73026e3994571813e816f012c739843d00f639a459980e900f239840b78e5d033201541ac81951cee15140f386c70c3e0024533407b81ee01ea025c6ed02de397403c8e6101ce39dc2248e6303320154071804b016e091c0768e64816f05bc07c8073003a105459a80b680972ccc071816f1cba01e473080e71cee11240cc8e6f1e7a12b402587411cda1b5c732824705c905be0da84a702de39cc73181dd1cea12f45ce8a5b0a4e39bc73482471cda087c73241dd82de39cc0da80e71cee11240df84a700f239842a182251cd2079c36381dd0a4a19d473541e781c62c320dfc0791cc206740ddc0e71ced05be03c8e6113e205bc37641b5800200440a5416f82262ccc03c8e6102de39bc1ac81819cc203a422c80010022052c25e84c51cee156421d87b10f5a3f620b7c0791cc205bc7388001030239b402d804b04ee10e402c80e9002234146818359036a0f4473a8b0f0296398c10e84bf096a29740f68e66836b044c34f81b4822701e473080010a8a152408941b580f239841ac8001087200440da90490dc6) (ReplayFast.packedGroup 6 0xeaa01dce6b0016016473781a503520152005c0651ce6016c001800f1cca0a440258df90452038c0358e6d00760f84033815f0d1e002c7f3820680d70164737836d00b239bc7b88e6b0006003c732829101c6012c6fc805300b239bc2288e7108aa39dc41486f100ca39cc3008b6280cf00ec1f08af280cb016473780670006003c732829101c601947388085009637e4029805b00b239bc1148f471cda00ec7f840679cd606940d48e5d0d5239da032c05900bf3e04737405b8006003c732829101c6012c6fc822900b6036c735405b80b239bc0008011029613142248e7680b300040088059016a016a02cc00f1cca01647398589009637e400182290522082c7f3868f0dc215fc394805f01c62d741ec8e7500020044034800715ce0eec73084a7029639740d38e77089e103445c85fb0ce617da02fc0010022016e02d86e300ca10fc2228e7100be39da032c003001e399414880e304cd017e02c8e73089e012c6fc805f079e2bc4569847a80bf000c0078e650522012c6fc822901c628c202dc003001e3994025807480b3000c0078e6500962b746fc400f809637e400180e300b60a341538e671cd6017c739800f1cde0f5402c40638096018c6fc400f80be003c739405980b2398a031c01f0d2e0d4c37c880c80b3020c0298039046609cc0f1806d0d1e1a5c84886f9102a336c02c82b10682178c30f405f80b60a9c7338e6b0006017c7378f811ce2173473380e3009637e4731823306a6054a02fc063160e016c1538e670b9a111c73580d30006038c155804b1bf2014c02f8e6314d60adc05983570bf601e4730406380b639ac1538e67051a000c0258df91cda00ec1e7806301c6012c6fc821d00da398c34b835304e62a22031c04b1bf239b41e7805b054e399c00182ab139e398a02fc04b047a37e202dc05f0006012c6fc801100b639cc80d8e7100ca39bc11e806280cb016c739805f0022113406a80290e45018e02d8e7300be000c00880631cee113c4ea8e670b9a01942278003009637e423f8af10166398a032ce6701c617ec3538e6280c7000c0ef829501c6012c6fc80530eba017634786b680b7003c73780030556012c6fc8e63007208cc00f86970df203aa02cc28f00b1003e00180e3009637e4000801100ee398c73b8039046610ec14a860100fa077c73a8f811ce20214811805a8007012c6fc8e6900ba000c739800f1cca0a94033400f809637e41158e63000639cc734800f00c61a3c7f38b2480c7012c6fc80e92171000e734805d00c2003c0018e79009637e40088d051a06183422689cb08fe399c14d80651cca0794031821d0412398c7f380390d1e311c73085511cea01bc1f2809680c700440018e7900ba11340328e6500c601844e58e6703ca183400782dd04e201ac36c906103662b42035c04b00d637e2032c245054a2982031c0031cf2183402e844d08fe05a46818d05015e004403089cb1cce2084208800f00c60b7c03d841f084a39c473684430b9a0da41fe872f212e2a42031c35100220874160866f0112397c0238e6a80bb003c0018e79009637e46828d031cde018c02e860d00ca023c732829f08fa11fc0578169016e032416f8e63043a00e40f0808b041201e47f38e610d1e311a064c411088e012c6fc82a31cce01ec20f84251ce239b42e683cf07fa29441da407b8546399c7358351009637e400080111a06295c0b6822b00f502de1b58367172e39c2057cf3508f9023e00180631cf2004402f8245054a2a2c6d889cb0fee02240468e671cbe39c42e687f1065e39aa032c0031cf2017430680651cca09145174065800639e402e860d00c639bc0258df900ca39c40478e6d079e39bc0018e7900c6017430680651ce2023c7368367158a022a047c41d08f90196737800300ba111c73c860d00c6003c0258df906d601940708e6100f20ed4390808b20c2087417182dd054609c473381e50365022e4c18e6280f3012c6fc83d908fe154473a4065810a000c02e829f1cde111c73c860d00c6003c0258df9158a2d741ec847f1cea2bc42a88e771cc20674348405d80c639bc00780111ce6019473880791cce022c4e58db11cca017472e804b1bf22bf4220808e80f301947388e6f009637e473983d500c6004403c8e650ffe36c203cc00f009637e46ea87271f7e01ae115829680cb39cc0318011011a36c47328e6f009637e414f822b009637e40748ad680c7012c6fc8345086a39bc0258df9001e018c73980e907aa1a1c1308d051a062c8c73280651ce2114c73b806b1cce2ba433840659cde012c6fc80631ce6000c73c8d051a060fc422b8715035d018e001800f00f210d406980cd018e39e40258df900221834205844b05be39dc73885e90c1a018c7328e63164a2f4c057406386d6018c1dd872521c2077c1ff806480c712b403140af84e2341459281e10db2080483085670b9606cc360827f1ccd01e606980cd018e39e40258df9002208741228e631cca00e459286e11fce1ca4347801f1ce6102c2258e771ce219ec45a806380c6397200fc3d515e5003e0078e6500f2000c73c801f1ce6183422688211e8e199c23f8f81086213ac5c8401f809637e400f8e63007208740078e6501d202bc21a845508a239dc738829f016239b41b682eb016e0fac73a84bd04c6397205bc08501d2012c6fc81df02bd))))) (q (q (q (ReplayFast.packedGroup 6 0x20c184423b8b4e163c50340ab81e202aa0c0c18117bd06a63c981a882c31e4c0b040638f26018a03ac79300e900363c9800c839f1e4c0e742398f26234211ac7930aa508ce3c9870c845f1e4c32242298f263e22113c7930ef908963c98f8681ab1e4c06a40318f2600c2065c2af0195087e5a8818706290836288850f130d082e2e98f76841326242838bea840f19ac0f2420184022352102c63d1e69016628180588403140c46c41fb8bb6028c1444193891e064a0fac5d7086507c61c8833a83df04240a5407d80fa38020f5c3cf1dc5079e2ec8564837304a40dc877083cb174c3c141e382520cfa02dc0a300b5077e2ec86c083bb1214327855d070e15aa0e2c2271c2906fe0df81c5198a16a460a41c58b3e164c60741bf941a28d42c88a388223044472b89791e3d06ee76f822b1c6906e631c83c082232e3c0888e4e836b175c1cb8b9883673c2c2e68ef2836307d44e94141887a11242218f248083106c02083c906ce050438d838e810302046d941af8f861f142f087c683533ccc19b41a78b7e2dd20d2c941034323340cec31f1125066e23b86128333309c65c415982b226742868c3e832f146428b8bfa832b3bdc2e68f14831707dc0fc8a488303144c287898881ff03fc23f41758eb22392057c0b1015d05ce2178bc5085505be54b86350f0905b61658c1f01e7044c079828a82d3264c45b41638a0e230a0b0c0c51581057e06c897282372404423811b112905662858513137d05260a488c682ab2334432831d1125054e239861682a3091468582828293217c18e888c827f24bc09cc139111904ee2618b5a82730c7c46341378c5a189431986390a7d045608a8172823b060c657411788c6117c61541138ba23542088c3d3102100862b380208197159c065406f8c4201ba03fc07f14e9040e2448a3a820306c47dd40fd8b7e282a079c0f3084d03d63cd87be81df05442c040ed8ac22be2075c5d91a7d03a62d28d3681cf174c23740e397e2300c28d8bfc81bb0a1c664842e807300e456183d907a20f2c7224039807203741f283dd1c95037678783eb1c8100e601c8f1080df18a431b862f00dd02ee06480ba81b7120c688804281af2d4417b8d1e81a3176c7cc40cd8a3a00da064c5db14ad02de32086de816b122c02a8656807300e478e40b38bb20b1c142408b8ada1bfc04540b18162334c2f68cd8816317842f38cce815f335c66f85df19b9014e03f80532059025e2de8a98812b125c62688f6807f127401f408f899604240b5408b85d20c1200fc66d05ee007c5a8408588ea3dfa033c1fd0ea61bf430c856c80cb0194033406180c21e7203ece45082e390a03dc07b00fa284a01fc0511a560e9201ac035007e010470b4083803600ac097407d83de01ec1c18a0480f733840f74079908623ec08d888e80ef03bc0554075839e0042038c04d014d01be1bb82ea80db1364580406b83063302032c22d1131000e001859700ca16942cd8cc280cb165c0328cca80cf226411582211c3d01962b385970be1018e0e7834e80bf0d3c31b830880bb0e6419b405b8bb60a2a02cc51113150156016801d0259012e1908892808718ac31c8314807718fc4f7403995860f84726401f8c7a19545ba8f931aae0c541ae8bd70dde061a009c489152d00462ec8346801f04ac184400d80623ccc32b400b9aca35da003c6370c520c4a002c43b01be105c27f81630d8a1b0c02186a107f6001c04a4003903a207c2c68c1c800339ac1508001088639c4223805e8003000c06b804b1bf2000473287191cc5000600080051cd100060258df9000208cc7314001809637e42f48000801302fc10d40018002397473581a5009637e4029800301ae3fc47318e6b009637e400480011cba069400180d702723f2c53e4005801a000a000c001043a002a000c00f1cca012c6fc822b0006000407d8e6101fe39cc06b804b1bf2014c0028789211a39ac0cd82688017003c732800b1fce2b1c731400f80060004006c04b022237e2005c003009637e4000800b02223992005c68f009637e411580058006000407f8e73036a035c0258df90d9239d425e8e6f07aa01c2000c1b5000a39bc25e8e75009637e400083eb01a239ca000c1b5000a39bc2628e77097a39d40258df91cd20004732800301ae040c365873b001639cc21d85410201002e0da80051cde131473b84bd1cea39a400180fd1cc206742a181e6800b39a40008e650522012c6fc8229036a129c005868f1fc23f9c00285890412004c1db400580161a3c73480011cca0a440da84a7009637e41ec8e750b1212e40028e768017012c6fc8e690002399411481b5094e000c06b800b1cee12e473a83d900e1002e148804b1bf208a400184450016067473088190b6a007c0d080070e661b82005c00301ae16240b040019cd2000c06b804b1bf201740008e6f1cd21c3c7358e63009637e401c823d000607c44f8806310323982000c0110002052418681b50cb6000c0608d051a060ddc7b84005888a3f8400180d7009637e402983b907760f5400688190276187a001c00100220164737800b0006115473b81a71cba00ec0a5400380760194739805b00b239bc001800f1cca0a440258df9045201543478fe7040e082c00282870d6a39c40588e6c80ab00ec0328e7300b239bc0258df90006003c732822900ce) (ReplayFast.packedGroup 6 0x2272144c2890a26141c4754289907a141441b427d80ea20ba130c83b09b620d2047c08f04af0c0c44d42078b920e320dfc4f702d504861448d2d051503b60938121039d023e45481bf040e09f4047825707360d9445085df0691023e0df820704fa095c15a83a711fa18d4314826109ce2614081808f024603b215ac5bd0539095e13e8207037e050c12b87750ea60ad413b837f147a0ee21cdc4e700260d3213ec2070735095e52a88a6840f06fc12b82070a560ec42ef827c87632d7c2f68b66840f06fc1d382570ec622842878503163e081c5a285ed1699095e12b83b084fb17845b041bf91520d0432e84f3074e06fc13e82e59156177c453427d828619742de83bb0cc63c8c1b3827d07b22ca41d68b30837f050c17286610ee61d0c3ba87530682197427981bf113a22845258b3b16aa121428784af164214546a483b6837f0b9413481bf151a22821fdc5d5059606d21ecc2610a22142414e8966854b0a9410d43bb8ba23d221a6c34d12c214144b241bd837a20ba1a0c3bb04af1d9c1d341b5850a0a2c12b8a1e80eb141c44440118f0a05ec0da8aa8801f280403a80110c6e003a0dfcb5916aa177c5ab405d8c7201720b6c5bd02d903a607481be844f068c113432d8bb235fa0d1c561065900160d1800485eb088436d407593da01d2164c0510dd1041650c82f50299029e185812b05520b1c08283d9014e342c1a0409b8bb6026c16443f9809a01240a8824a814f0b1c185876702560f640a88fe3014d0fd62ed830b1efe0bcc1f986e901420fc614583f105110fce0fd805b07e30aec1374105820a342c1ec43db8c663e621eccf7f04961ac43a38283017e04da1d1c3a313350f5e1c3838511d10d061a0828287a7136c46043d19232140449143cd9092141c48e43cb8796144442243cb9352141c62b43c7954a140428389c2878325b41bb43bf8a021eaa1ddc8a30a0e20c21dcc9690a0e2d0a1dbcb2f0a122d3a1dac29506150176179829500ba08ca1d9cefd02ca3bb21d8c9a50a122d021d7cc5318bd0eae1d189b30a0a266a1d1c5070a2630c21cdc8310a1a22921c7c91f0a1a2102149c29311f10ab61568a1b0a16283a1bdc37b1ab626a21bdc5110a2630921bcc5e1198d089625d8b60838f0d741af81c704490b9632482e486ef3dfc185812504650da64628509117d0d6e1ad89ab0a1e26821adc5110a2630a215ac8a10a2220c211fc2f3047d09861308b1d0a26258a130c5110a1e25820a1c14306b60da20a1c14300ae22720a1c1430b36169402b865d06ce2d520c0c63b059627820a1c181056a1e7c2c582610ba221cc0a182331efd0b963258b3c84c3166c2d289288303166c172818104c2269a172c2e5122d0ad61ad82b506d10dce1cb8c1e86d70b2c308416d8baa05b21b4c057162e165458c43678c7e17447bb802286cb2cc4288896a86b7166c02b88a686b30d644ce850513690d66289850718650d5e46b855686ab3dfc1a9c39505e60a520abc15716fe39041ef8e4a869b144c2838b1e869708cc14a8308869314444b7434585160d063588252867b0304170432f9b1229c2196c393155d09464ae8250821b0434097405795ca015a182c49105710ade31f85d71eed0ac6163905e80af015c2d58b8280af015c49a859b11c506d62b085630529001e55780070369042606780bd05bd001e3148637062a04240a580cf000d094610b82a5050905fe694888480af0ac42e8858b00ae183a0a1c019056d015e158805702fe11dc23883050ba2162c43987db0f3e30e4018874704a2050c3aa42518f3e162c128430f8a0e144c617430d84220352182c05708e619741588023060a0c3428989ff0b3a2f92186c9470b3a263a0c0c1810b362022128c25101a905fe15880570cba008c172817e860b16c42cd894d0a262852172c58b053905fe0c0817f0b3635f2171ce9f1cb23ae44d18ec4800f158c10b800685870c8c41540578562174402b82b50b1630e43cf82ef1e9210241848561052a0e6a15ac2b1058627cc5c582b1058627cc15a42b98cb6132215bc79f0b160e34204839d039d0ad62cd8079911e0c7c46440578562162c2e88565056217442c582c3056e197401182b50572354c3ac81310a5e015c03c859b17150b76587838c85870b0c2ce85b111bd0b0e429859b10c10ae61cb87ef152d0ade32e82b50562008c1588013122d0ad632e82b10ba2162c27b8397075218bc2e88f9885630ac4494859b11b9032e33680ca856316942c788de84c3143c4cc423b9f0a15520c3c1870621015e2368eaa8087010c02b40e981d208ec074826114090abe0e3835e855b14242878a10854f25fc4ed42a3817a318a150c75711190a7e26d8858852b04ac14a421f85ee087a14ec5d31a8d0a6608183a30e3d0a5e28e8b7a852b048c01842938a22140c4d7429193022562134c8e3182209a2147c1d3041b0b4c1b14181841a060213ec95f0a222c4a0a9c5d302a509de273871e84e7038c28c851d17e509a612f88e684130b1c50f8d1680b30164104426795f61e9458d41ed83da09b2131c31d110109862ce8c0a84bf2b9444e425d84ba2634280898a84bb143446d425984b2144c2868be284b32634285898680fb01f45c28413083638120c9c1930321092620180fe848f13b47ab4243849e1b9412640f1850a0a2407882e2847f)) (q (ReplayFast.packedGroup 6 0x13b431685c3002231641e1838d075501fe0568045003a3dfc023830b0256103c31c87170f2a0bcc1a586370c5a0df43fc83c3115210b41c6404586ba04447bf86330f061c5c022860900ca2132022cf7f0c5a0f140238035003a3dfc31c833b01be13b431b863306160d7c1408045069e01fa022c035003a3dfc31c833b09da172c0088359008e00d438b82a906be074c16f80d3003a3dfc31c833b09da172c00885eb0ace0a3408882f304da0c044548115074e020c082804504422f5208ac1972021044600e8f7f0c661e0c185812b0c6e1c5c02380ad016e0d7416a8245069e05d444e40b787fa0d72056c01d006a3dfc31c80df067501f603e88a880ff16640ad87830bba10b4143805981ca09a201ac01d0c861c5c7bf830b0c660bcc3ca812b069600d405b8059093a0db444e878313ca1994305819480b33dfc00e80350c720cec7bf863309ea282c4f286c0806b00747bf82f3061604ac02387170f2a0d2c319803506a60e4403f40359efe18e400e833b003a3dfc179830b0256011c38b82a90f2a0d2c13686370c6618e41a88643060213d432e8a0b0ce208fc01a821d01fa103c1ae82450bba10b408a828704ba055c0af832b05ea016471c83c91c6d00d67bf86390c6e0074179830b0256011c38b82a90f2a0d2c27a86430c6619c411f865d04da0d4418083ff04e61774056856705a2086412c815702be0cac088822103c200d410186d50a520c9a13ac4170d6509ce00e84f5141600442e2423f88f20edc20f844d06f906561b18f750d45057e0af815682eb08fc20b41658cce107c1be40e382ca05d2053c0b9018a0b7a023c01d06a2190c18080a714021c5c7bf82a90616343431982f30432038c338803b0b8a282c03280e9113a08ac1ae827f076612741a8827f06be277c2a880e5050e218c0ca81b308360f847748ec3008e3bea071cf7f05e60c2c09587170f2a0d2c13980850b92079c071889d0cc60e4423c866484e7003c27a85c51415097e42e82418a02216a11fc28701c908ae14f8866842b0c6c1cd40e38cd203a4071816504e5038e12f817501c614bc795417d88ba118c47741658eb2102a0a1cc1717ea14745ff40779056144442b401d803a01dc0a1817d02a740ac1854143880a01de00e8d5305520d7400e8717047e08ac505816512ae01dc4fe814280ef09b407784f30926085411e815300ee09d41a44165855200741158a0b01de13cc12041438456282c38b801d01de13cc44e814302ca1994331822300f6174c30742239e363c5c1f68e4682cb07fc0b24143844616a40a1892e848308fc3b6826d0e2e09045058351060201941d9814310cd08ae115808501de00740f5c35d03fe07aa115c01d13ca08aa120c49306c10146028810c845713cc2108f7e82cb190c305415f8456059419285290d2a057c74383e11d1107ae304878282af055c0f5401d8796190c00e8f7f061618cc31686370092043200ec2c9003901061d0847906da199200ec2410082197407784f3028609a472d8f1b057e0f847948415005a00745b742739cb63c6c15f83e10cce3ca2120c041045a0c2c7bf86e90c5a01443f585d7078a0e3211ec0bf019e075a116c65d0b8506ee22680fe81f725042ef893680830104026c3d91201010602684050082282a03ec07d083608b4082407d848208ac0dd85cd1dcd010602680410b8901a611e823704563b2a020c56706a23dfc1798717009a0864042862d0c6618e418582a90c860c041af835d050203ec1d784f10dd20b7c0f68b710aa20074019805101a60bac5c9806900821074082807d01060bd411089ff079238e2034c19700d209ca020ce191bf6384470e8e170b1201021d3ce1b0b9a384a195ce191c3a0f2470b41eb83d638aa139ca030a0a27fa0cbc23704563b242e68ecc81c709cc0718197181107ae71283c91c4d055e0ab83e107aa3b820abc1eb1dc904467008e070792380a082cab11c5101667158e0f086e38ca026c059009a282a072c157022101360428427009a037e2a8835e810738c42e68e42809b109c147830b0d120d4410e8301009a1934195407f8bba1e0a026c351084e0c2c04180fd051e1ba438b835d048a0b04082801d05d62a5400b8f7f0c66013401983a7055209b4219853b043a0c041af81cb0a9a1cd406a87830e9e10d42ee841100fe01a619585290d2a01a40af80e51d3a0f3c74c407f80fe1cec21c80df1bf637f417a8dfe887333e47078e2b086f011c71e40df81be412c2f28468886703f421783a5005a2dba217c0510615109e2788084884318cc360441d9ca21734719441b9ca6173471a44178bba364421644138e8e04ac185440f9ff20834052440d893a0ad61c882b48817249426b890e880f188c19d839100ba3dfa202d0ab061510062eb8f9887ff034c0608f750fd10ff62498f7f15260c2a1fcc5110a0620f21ecc5110a0626da1dcc45d18910ede07f8d1d06c50ec6405837c801f2dcc24e800e875f2dcc164c2c906150e9e163830b05520fe4374439b9832306a1c6c39b061e0e342f6850713410e6e2828513137217b44d8430f861e26621c6cd9d186d0d96441850511110d261a485130a0a25421a4c94f0a0e29a21a0c94b0a0e2882181c3af18a631b213cca410a122912007c9ed001e0c2413c839d04650ad602e8308811f023c1a088a109c2) (q (ReplayFast.packedGroup 6 0x3c2ab8c590761003e33380a6801300241df87b2801300240078f7f05e20fd44c8400f80123dfc319863905e218b400e83fb061604ac00780e51f22017a007c00906163dfc1798295025618cc31c82f10c5a00741fd8011001e127405684e904ba0194297846d01523c3478183e11c7d01967bf863907f618dc23c80650bb606d2056cf7f00bf0bcc0564009922e017c008808f001216bc4e040bf927a17b449b40098022017c047830b1efe127431689950012012435880f901ed00267bf862d132a0c2c24e82f30c6604ac0088643017e002404780f7965a267a05fc6070c16094a02fc2a900223dfc316805f017d039631c8353067502fe7c880a5811e02ba02fcf7f140218dc185812b0022023c24e80a5009202fc3c2805f0b7e267a05fc6b10c66190c31c862d03da004407b82f3017e086c12185c309d20a8c054805d08da25ec77840a5861612747bf82f314020ed4008808f014a017c2df80ae814b039412e40099b260294004824a81cb00441858f7f093a0bcc09580ff049602b410d84e9017e034c23f82d101c903fe0088639093a0bcc31b812b00ca039405684e905a2034c19e406588f206ec03280fe803b190c02486b101ee02fc00e410589e213dc329899481cb02a401a40d9913e142c45240b785c2131a056c5c30222090a053cc5106f901f61fc883880e3177c1bc406b997e1dbc499406588060df2030c18300d6047428b8c8a80bb368443b40498e8e0124185401d8a7e0a0a008c011061640ac1b180110e5a0c2a008c71700221dfc318801c80a308e41ae401d803a0d7201cc8d511a60e2c46e401d8f2a004400e86430ece0c2c7bf8377023e18e4316803900a20ef40e3405998ce0e0c6224051837e1c5419a403980223dfc3168767078a00ce01985750bc23182019c7a903310046318871706ba004400e803305aa13ac4a985c700b22132019c35d00ba00ec0088f7f0c5a0d7c31c801d061604f426682a90e6a017454382cd00e2190c01c863709d6172c2cc805900c20434028807b00663a6c7608eb71c920364352406189ce09dc1b6829880bb0d741858f7f0c8600e4316863901821e5431b8011003a0d7c09e84cd00c209dc55a810c80730d7416382c10616364c7bf82f300220a3c3ca862d0c720074295835f027a072c26680d50cde3e041de8061076a00e421683590bc20d6a01cc42d06f500463188011003a120448b40118e2e245c01c81e500ca3e043ca801d06163dfc008812b00c201741de83b7085610b42ed827480cb00e40f28795080e103400e84891efe004431b805d113a170c1be835d0492039201cc7170072007424089908073264400e848900ca0d7401c82c10f2a0aac03e8f7f014e18b4030858b0676133c1e28259015e13543bc868d02b2181423181170a0e20fa032c99100720d74160807d00ca029e7bf824f05e6086a032c01d09121e542e1830b1efe0d54095862d0c6e08cc0828306807300e44c840599efe0194179849280730c2c03e85c906ba048c01c81e7014e3dfc1a9805e807301f42e4835d07fa11e400e85991efe18b41798795113a0a54032805906da00e405b8f1880b31724091848902d6127402f805880fb1c5c056807c80c310bc030407d86ba0b5416782c505b21e5406a83fd06be06ac67885eb04d61e0c304807d10990456283885a820b2a9c01683f68183034c06082de810719943668083020a0fbc1f183e91c8903be4e28507193500d60778035079e0f8478340ef9e0238dc1ea8efe81bf10643568ea480b3171c23c80588107041404183e507ba395a041ce4907d63c6201cc03908ba118c50b4039945a117c508401d861600e400e8125205642ac1068746807300743bf801d00721d9c2784039810a00e2020c7e102520ad201cc01d0082020c06f877f0616047c01c8971044d00e601c842f003a06e4041871701de07fc02083a5113a0db433284250f05010601c801d0372020c06f87170efe10bc020889c82230a9412940838072037c00e877f010604441c9897106ed020e00e8039010615dc3bf80e31095020e0dc839e807300740f181571f1a13440ff811516e2037c134801d03c6055c7c684d101be00e47bf862d0ff20f0c0414157803a1dfc00e81e309a207fc06f847916e2045600e877f003a078c07780df022a055c082826882af045400e81e301de037c1db844d057e09a208ac01d03c6037c116800a8223037c2e14105844604141ef83e11cb5041672a83e71e5103a660e8be908c2301a06fc01d01be1d9c07440df81be007408286691f2216ec313862d1ae60c24094839e820b00740dc801d06ce037c077839f03fe079206fc0df003a23cc074c77f09e1037e00e80df0cd223cc07781ff0f06174c1b387171efe227417982bf0cce088c400807b00ca124c30a40df803a23cc3bf809503d5018e47188d308c2236a02fc05f0256018a05bc9eb070a27a201ace39079238f200ec01d006a104c20282d3150102b67ba835e810714bc03f846d1e4d01fe0be892308be23b2023c1cb06c5011628088d8806b007402387171efe0c2c3ca863305e604ac3c1834b006a0e441a985dd1aa60aa438b830b003a011c3ca8f7f006a0d4c24e8085113a0bcc1368351060202dc2e38065045603a41d94035806a00747bf80450222092c03f86330f06093c30486390676) (ReplayFast.packedGroup 6 0x11202ec5010a1a20f2022c05d008a027443b84e310e1011602e80ad013a07f42678057008a1d643ef8119124202dc2af808b11650116271804480bb017403a88890a02222a03ac32104bd017604e805d00ea023c00a8d531b52044456a408f80ae28743b987430eea1d4c323865d03fa0574065876f08da036c4854075923a1404493406d80da0c844aa4015811e005403a800502c60472047c01500ea00141918115023901d600a800513ee134c19188570a06216a010c65d15ea144402a817e802b008432e801502c62bd2010c31f0cba005403a8af4802b00840bf801519190086076801502b619744c2827702320dfc46180210a0a2afa010c09d10de023c010887f11620ba42b740ed8cba03b400a887f013a21bc02b815911821dd435741598ea6015c0fe876f00f1032e3a9806713761eba00ac01502fe0c7c6b44015813a0c7c435815b00ae197400a852b04ee14b41bf808f147a22241b2875100421e0438481690fce13ec5bd40158cba03b418f88870c96190404e886b0f1a1e3c02b865d0cc21dd43b9870b0ec21e043a18889090e032c296808502d2023c0ac855f197e096c5c583890702128c0f985cf05da13e427e801509620ccc7b68d0081970c7c4448887052e21f40658111034105763a980670f5e04641bf8b950fbd056e078805901e20c7c53741598cc21dd43a989d10f5e22420a9c501054d027638b809d02a60b1c09e8d0d00962b940abc5e71205054e1ae809c827b2184190888e8207179c296409d81fa197417f81030baa0daa00cc09d0031048e177802501862ada081c5670cba171c081813d1a1a175432e85670246001432e82cb0baa2afc142828b0d62092c287908f1f3205fa0a1c22f0625040e3b28005020605060a080f08207040c002865d0c8204f4105814282a300c411781450fc505362858abe828714b403c85ed011d0506284817e827b19742b385c2820719740028103157d04ee236852f1e421624775413792fa0c7c4aa412d85f2083c189410b81461fd4085818e814b00440968d53014904b617288a88257326455c4129885a062419b410b82160dc2092c5450361048e2398d35053901b61a0850d00d9047e08f85010a0e26fa08fcc930a1a26d2076c0ed155904761618832822f144c57a403987ae00e2088c5e7111d04360168304820f122c0f84007872e001a040c19f010104163818a8481ff02ac677861481fb03fc03c40f98bbe023e6918890803b03e404c808f003a197403c80fd01ff06842ef80ff1195040e28580f081ff0c7c0ce85df112103f657280228127024c12840f98132007432e80f795ea144c55f40f19536222a076c4db07a60c7c44340e98c6a03b419b40e59a1604dc137802b063102660478ae5013202f66218c3b1add006600c8127032502663bf8098816f19b417b8d4d016e18a45294099813202f467540d9835a0c42067c2f9042d026604c8358817b17440ae8f9880ab2614081848909ce015415c812c816f0bdc3fb8c890081012e0258864811f023c06c40ad8ca2222a047c34d0efe023a052c84d064221ea04cc0990746177c18740998a2614144d885df1365024e4ae821301e1021632c821e80ff095c456406d8a022522032c4ed1f25018e4e2850d196100160028d551efd001638b800480b31404461405380fe018a024c2d7033501060c38338806b24e449f85df128500be48a85071081007638b8011011d003e43a85071059002669c8430800b00240028f7f0c661d9c31689950022190c03240058552002400280e906ed00161858f7f0082002405284eb009204a4016814d01fa00bc0088177043a18cc173862d0d820cd42c5800f07e602147cf8099016e034c14682d10a721d3c00e803506de10a42128215017a033c0a080050a06014c4828e93095a39ea01ac6370c72059408b40059c7638247068e3d1bfe041c002401d815a04ec112806d03ba099a007c041014a18b419a8f91001218cc36086370c7213ac024812901fa00440bb821d073e007407f85dd001e06242a6827102a2092c13f803501f201644ee8b1080b30e7c067805901263a441f08e94806b00d447080e5028617b44734059873e38bc71d8e370b9a2f9c02c40498092054c672835681d31ef43e085e70f710106154800900220f04020810d03020044004810d01d2008c44e8041011e0bf4017826d01ee0dbc3b38aab023a047c2c881b3197503de008808f11e60eec07b889d05fa2aac08e8387023e164478240f7820a16ba020c10d002200242e0808f022203dc020800a823f142465a40f7821a0024008808f0b8203da08ecc7518de17b463d41118012043400885bd0b82044404788f318410436004810d023a00244798032823b010401940cf819e19dc635407180e224aa08bc0350429043600480a501fa0434088c767073d029600880a4821b00244798be081ff02b42878503175a2de41a18c3681f302341ba837681ef23cc00540e98b5e2654316830902520412072ce3f0cf23a5a036c06d167d033e63c8c7118ed02f671f8f0907aa3c32056cb3715fe0d0c57540a99e5a03a2042c0cf017a02da032c6df00c900263ca800880cb023c5a4400980fa0024042801100120c2c7bf863905e60a540f880648013002400884ed011e029e423850712350196047826480bf211c28988f0803b)))) (q (q (ReplayFast.packedGroup 6 0x23c025808d811a032c0168023019e04dc05340cf9aa6032e04783d0817f137427b890103b22bd40988bf9119d029e01680a71249023e572808f01aa249a05ec00d054102de461831f1111029e0168a4e811f2b946cd8d30811b1404006891480f700346ca406f80de198c1d44059819e215a016c02d00ea02b4280805880ef15cc0744075834e019e0068dad123d01260068d4b026a0522020c50d010100b601681351a962b947c98b75001a01041b186090c1a2e7406984e9060501060168041001a04d418140419f2613a46a5835d058a00aa016c35f0092019c02082af005a18f40e6835d018236c46ab8633029e2f82033c049005a02f2024c02d011d010605f802d9f260104274802c80870034181404196ea0d741228036807f04040f7818c806f01241af4029871e003638b800c801f41dc1ae400d801a00a417f800f006e1dfc053403985ee1fdc4ae8040806f01d4014c0370186009432a802905de00e42758ab6807300e401280171f2a04bc008896c8073120432a8122805300dc05c800d002e01cc06280c30052009432a8567007200fc275814b1f2213b41d287a300ee019c1c381b7008501de01f86551f2200dc4bb84ed00f900fe01b8017007e00e400680b900e603140138b7500ee085c01a860d011a159c00b8029074a021c21687e480ef00dc0468567007e005c01483a5010e02e4063847f085a009409981c912ea037c3d0403f8072003401b80b9002e01cc06280270caa2dd401f8217062600d431986091f3100fe01b80c71f2602e42b3808d010e022423f8787031e064401f849b0252200a01cc037001a1e2a01bc0370caa3e4427683350c7a003401c80cb0e2e01f403d81d120be1db45ce86090ce201dc0b8407b80b2140c067407781b2140c03d4039806e19547c884ed066a18f4006856700ee032c38b80db01ca140c01c905f01b22e7430480b681cb0164281885681b719547c884ed001a215a067c885063a22fa03dc1f9154100e632a8f9109da0cd431e801f055e417c5428105173a028c03d839f036d00de38b8037007200340568ae51a1a00340568923019e03446b785e11885034600f80da819f26f42f083c6806f00dc01c8501001a343402cc05910b500de32a80371f210166444831d118500de01b805880bb2154441831d117901662808ae5123900de01b8501019e016444440379b720f4401c805d09d2003400f86730a0214bc00c8fad1b56034401b85e117a10206040882a81c321a413d889680b30c7402c40dd8a5e00da06dc2af00b607ec15e80e481b30a9c4bf81f7148500e638b803881ab178449040cf801a090205dc0bb06d20c7409540bb83b602b201cc00d007202b405d8059063a29ba05dc039001a0904056c85d118a0c74445408190660c74417406784c622ea022c3150626168c0f74009801211e201cc0111f262dd431e800d0ace356405682af15ca032c067836304520b6c5ce86090c1a10d40698481008a03540b8823b1ae63e7c1cf80d900723b1c70b8ed11d7a3acc070829b010101162b3800d1f262dd41b18b9d0c12183431e80d3090235641578351001e02ec0b8823b1ae63e7c1cf807b00ce3af425e80451d65034e278852f1f32059c0e18171024a00da067cb7501962b940068f9318fa033c24080d301aa05c46b980d906ba0b1402140d981aa12f41ae860d00cd03560fb81f904f1034e0678481001a31f405d81711ae60ab2067cf9316ea003463e84f101a6033c0c581f703f2291c2f6889081a713c463e80bb019f05c44f28f98819700342b380bf8b8a2dd205ec48106be0abc0e680688177159c0a981b08087195431e8043062102de0b88670815b0034047c35d06be195411e8f7505660c54067831080c3051c188402b8caa00ac10b804981b20122015c02b05f202b201ac03500c101a61ae8049018236c2033c567073e00e4033820080c301a40e28e10806b08c411082371c450036007800d0f7e19541e2803480bf0bec488400389ba13dc001405789e23e4a022c3291fea127a019c52f00c211e402280e309ea3c9a006c08f001a003c019877f00f9012608787688067002c016cd4b15ca00ca006c08f001a019400780490eca00b2024c005015100b63bf805f15ca02ec16a84730ba60124023805702e6034c5c9802d016d02ee57280ae813f0c34126400d95ca02fc6a5800d137a0f1c2f0811e801b02fc05e8655025a3e4c32080bb001a123424c849b013d003604780bf017a1ddc1ae82af090219540968b75048a00340f78310801b043c00640bf811e003c05f409f8352027c0c940bf9aa602ba05bc14b0a7229ec6a780d48007000c2e18eac815b33fc18a40a98efe0152047c08f1f1e023c01acd4b006a02a42f085e7126502a649d85ed1269023e572808e813b03ec49e408f801e001405f852c8117041c11a8399024e0cfa03ac00f149e2492035c28701ba10c2033ced91db60f54195405781ce0352022c0a9197a0ee460e401592ee1e1a007c0150022003c03e80150efe0112007c015008a003c3bf805504c2141c48284db11b1003e0338015008a027402b877f001d015e02b8a1d0eea1d4c323877f04fa07f4035406795ca011400a877f0799011600a801115ca011426f80450256011404e8057065e15d450e87750ea6019c3d7849511ea140447b404595ca) (ReplayFast.packedGroup 6 0x4e31f85d914ae417c0e882af057a00fc0108317068e2fb410b400b800e0194001800b00aa0202005c007001200042ec80030016004c00c400b8bb201940058bed0033094401b400b8076275c01b4009800e000c000800d029200245728b751f2618f427589310b8a24242ea876d0a9a31f433880cd1229001e005800300ce00042ec82dd121a006417f8d0d000e00ac00e84f709ba043401881a308f2014c04181c11e51002e001801915ca019c00580230b9100660038481000602ec003800b090200040688be0800f006400180ad05fe1954033801b0662142c02e800709e1006e001801905fe012432a800100ce176400580bb00ee2a8c00d83950126050a00dc0130caa17644a283db008900660338019003e000c0008be100721344277801b1f5a07fc3bd401f80ce002c00c8ae50046038c27a846d0a5e007c23c80531e4d007e53f808a8033000457280670bb2002c0018f93007213c400c8fad08da007a010c5db0146095200fc0dd1f31002e001800b008202b2005c0011a1a002a007c0af0096055c09e400b803e002c0148001005e00840008003005217640168061001e0d7a019c56102a1007e010800b000200a4001801f0b9213dc0868226803f17647c9801f00660be4009803b13ae355a01dc423007a0812019c01b0bb2094403080470062073c1c98033060e12f4188403388060142017cbed002500b64ae8217057a0a12015c5c9121a1764103840904a2013c3148cf30241006e2ec801b01420612010c00b000200a42ec80030c7e13c404a8f930b920b742b8400b800200a4001800b090200762ec85c9121a21cc00e8031028a011c0b08216803b17641ce8206802717642b183468017000c005806d1381002e1af8003047a00aa004c2a1125d000e00680031a960024005885106ce04fa005c0010006352c006816d001500260018d4b00120d9c0018d4b0039002e005813e8013000400185d50596004c006800b001200b45e640098006352c00483670006352c006892e8013000400185d505960024009c0f3065900260018d4b001a018a001c0010012004c158800309d60694001800909d600040198013056200bc31f85d90075004e004800300160084009800b000600242758abf09d6045a009c0330016000c00484eb00262bd428889008067000c00484eb003b002c006813e801300040048033003a010c051880501f9010e0048001000600cc02b80fc80670034496800d15ca01c2004c0010086016400481a7029a2492004c0010006010c02c809b00be01a426e84f70066043402d8009044e0aec1228aef03aa0c42034c7850c5e100202fc1a70085016605985d90412083c10887d904dd015e2ec82090422083c059865b01ae09ba021c00d001604fc00184810085002605185db02162df404d8008808f196c02f40038002000c2ea82cb008e16f41a24047808e003409c80031a1a0002023c0031a960004023836702d9011e02380031a960004006813f0596352c006905f01dd011e02380030002025c2b1832d0baa0b2c145804f0ac200c42de824d01d6342c0f4873e808f000c6a5807a805b143414840038006069c00085d90c7e00b401781a500773ddc081402f80f224da016c5d9005d000e001800d001604fc03288f9185a0034005813f0caa04b431e80010bb6032401680a307e100b6005800d000604fc032829280171d94000400380ce000c00e80750139000e03a800100ce176400180a303f6201403584f501c605bc0058659010a04b41f8400b801600ec03c908f0275000e01680290006069c07b402d80060004014802d09ea038c0b78141006704c40ec8925023602fc75181bd153900b632a85bf12260cc41cb84f08007000c00082c715ca00b4059809913c600ca016c003001a265a001c02d0002176c001802f8c7e02cc104908f0ce1000e02b8131001a29cc001402d80020b1c01480b302de278c27a4001800200b432e802f157e141405b402f800200b40068139056e00bc000800d005a04e432e8023000200b40d08001005a03e403c402f805a000432e8af50a0e02da016c02d0efe0a24016877f005e01f42eb8397016a1f745548d930d6500be016877f001a00ba000c02d00d2011c00082ff048e0164037850f00b901be03482b7011901a6023808d00020bfc070813502aa179c02640558a220162026c86111920c744474047805a1dfc5728047009a0d7c016808d00aa1fb40e98473072e07d46cf8aa880ab02bc023c02d15ca1dfc023802d00ca33aa023c02d011a04d4000804706c613ac08480c10a7229ec0344047826a13ac0e581d300d10006037802d0a56023404785bd00de00b40d380470046015414e8000811f02340d3808e8027139c0094001957e21e457a813102360002037c08d034e16040468047005a019404f85bd0ba20dcc037890f155a21e449b8abf075a2b940118af501fe024468c8952813f027c016808d00ca0adc132409f805a0194047c047016214b2046c08d001a23e42818914811b00340168065125d011e016808f05aa011c04685bd022611c423b809e811f023457281a7015d0236016877f005a02340068292811b003403280ee8003024400090a70156094a016c0a7005a023454f888a811b00b405380cf01e100b657280a7011e023405e802d004601b4053408f814e)) (q (ReplayFast.packedGroup 3 0x17b43e9400985be00d2003c00115ca001c00480a912ee01f2004c0010006009400b800b001204ca005cae50006069c00089f30012137427b8c3d018602e4043808903ae05e40d7400982f6200a003c0010006069c10e8015002e02e43a380c5018e030c5318087011213d429b80e305c627243d34003800200343da40018e2e001c0018001001218fc2ec800b09d60bfc007890d1a1a09440158047006600c41d4836f0ab5003e275801280170004001800b16ea0bfc5728d0d001d002e000800300160bfc009cd0d0b91002e00080090bb218fc00380030caa019409a800b03be3ddc3178633002601340aa85e701c1) (q (ReplayFast.packedGroup 2 0x445640038cba000c00080a48007000c002800100fd000e4fa80018e2e001c00080f50092000c02681550bbe1eea001c0010006069c07a40078022000400380090f161efc19087908013000405c8017000e01cc0448b510006021c013813515ca00242ec8184801302e406380c50186298400487cd0f96) (ReplayFast.packedGroup 0 0x8003000900067c78001115e229c2f688a8800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34746 : (runProg 6 (evenMask 217) (s34746,get4 s34746 0) p34746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h27 h28 h46 h55 h64 h76 h82 h94 h95 h100 h109 h115 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s34746 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4516,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z5128 u100 100),Z887,Z887⟩,⟨Z1897,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1897,Z1897⟩,⟨(R u55 Z2888 55),Z6723,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5299 u117 117),Z1118,Z1118⟩,⟨(R Z2082 u100 100),(R Z5794 u109 109),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3319,Z6942,Z3319,Z3319⟩⟩,⟨⟨Z387,(R (R Z4866 u12 12) u76 76),Z387,Z387⟩,⟨Z1288,(R Z5434 u27 27),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6024,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3581,(R Z7771 u95 95),Z3581,Z3581⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨Z1715,Z5558,Z1715,Z1715⟩,⟨(R Z2612 u82 82),(R Z6360 u82 82),(R Z2612 u82 82),(R Z2612 u82 82)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4648 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z972 28),(R Z5165 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1954,Z5710,Z1954,Z1954⟩,⟨(R u121 Z2951 121),Z6806,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,(R (R (R Z4803 u12 12) u27 27) u76 76),Z292,Z292⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5352 u100 100),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R Z2185 u110 110),(R (R Z5830 u109 109) u115 115),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3376,Z7064,Z3376,Z3376⟩⟩,⟨⟨Z473,(R (R (R Z4885 u12 12) u76 76) u117 117),Z473,Z473⟩,⟨(R u28 Z1409 28),(R Z5458 u27 27),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2423,Z6104,Z2423,Z2423⟩,⟨Z3644,Z7827,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),Z5011,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),(R (R Z5590 u100 100) u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2677,Z6440,Z2677,Z2677⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4745 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z990 28),Z5198,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1992 7),Z5736,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6856,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4829 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1213,Z5380,Z1213,Z1213⟩,⟨Z2226,Z5852,Z2226,Z2226⟩,⟨Z3445,Z7375,Z3445,Z3445⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4901 u12 12) u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1556,(R (R Z5481 u27 27) u109 109),Z1556,Z1556⟩,⟨Z2459,Z6188,Z2459,Z2459⟩,Z3713⟩,⟨⟨(R Z780 u12 12),Z5040,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5624,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2710,Z6524,Z2710,Z2710⟩,(R (R Z4048 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4763 u12 12) u76 76) u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z5243 u117 117),Z1047,Z1047⟩,⟨Z2044,(R Z5770 u117 117),Z2044,Z2044⟩,⟨(R (R Z3092 u58 58) u64 64),Z6886,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1232,(R Z5414 u117 117),Z1232,Z1232⟩,⟨Z2256,Z5956,Z2256,Z2256⟩,⟨Z3506,Z7605,Z3506,Z3506⟩⟩,⟨⟨Z620,(R Z4955 u27 27),Z620,Z620⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5502 u27 27) u115 115),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2541 121),Z6272,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩,⟨⟨(R u1 Z814 1),(R Z5084 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R (R Z5655 u100 100) u109 109),Z1831,Z1831⟩,⟨(R u55 Z2827 55),Z6640,(R u55 Z2827 55),(R u55 Z2827 55)⟩,(R Z4362 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4560 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R Z5134 u100 100) u117 117),Z940,Z940⟩,⟨(R Z1920 u117 117),(R Z5692 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2917,(R Z6755 u95 95),Z2917,Z2917⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5317 u27 27),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u121 Z2112 121),Z5815,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,Z6977,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4870 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5439 u27 27) u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6040,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3589,(R Z7779 u95 95),Z3589,Z3589⟩⟩,⟨⟨Z689,(R Z4992 u100 100),Z689,Z689⟩,⟨Z1728,(R Z5564 u109 109),Z1728,Z1728⟩,⟨(R u55 Z2632 55),(R Z6380 u82 82),(R u55 Z2632 55),(R u55 Z2632 55)⟩,(R (R Z3979 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4720 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,Z5172,Z976,Z976⟩,⟨Z1969,Z5716,Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6812,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R (R (R (R Z4809 u12 12) u27 27) u76 76) u117 117),Z296,Z296⟩,⟨(R (R Z1177 u95 95) u119 119),Z5363,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z2196,(R (R Z5834 u109 109) u117 117),Z2196,Z2196⟩,⟨Z3385,Z7158,Z3385,Z3385⟩⟩,⟨⟨Z485,(R (R (R Z4889 u12 12) u76 76) u115 115),Z485,Z485⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5464 u27 27),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2432,Z6120,Z2432,Z2432⟩,⟨Z3651,Z7844,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z5017 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5595 u100 100),Z1765,Z1765⟩,⟨Z2682,Z6464,Z2682,Z2682⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4750 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1015,Z5207,Z1015,Z1015⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5750,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u57 Z3020 57),Z6861,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4833 u12 12) u76 76) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1220,(R Z5390 u109 109),Z1220,Z1220⟩,⟨Z2238,(R Z5859 u117 117),Z2238,Z2238⟩,⟨Z3470,(R Z7489 u82 82),Z3470,Z3470⟩⟩,⟨⟨(R Z540 u76 76),(R Z4913 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1574 u27 27),(R (R Z5485 u27 27) u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2472,Z6208,Z2472,Z2472⟩,Z3753⟩,⟨⟨Z788,(R Z5050 u115 115),Z788,Z788⟩,⟨Z1819,(R Z5629 u109 109),Z1819,Z1819⟩,⟨(R (R Z2717 u100 100) u115 115),(R Z6580 u95 95),(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,(R Z4143 u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4767 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1072 u117 117),(R Z5260 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2054,Z5777,Z2054,Z2054⟩,⟨(R (R Z3123 u92 92) u128 128),Z6890,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4849 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R Z5420 u27 27),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2271,Z5972,Z2271,Z2271⟩,⟨Z3522,Z7625,Z3522,Z3522⟩⟩,⟨⟨Z628,(R Z4960 u27 27),Z628,Z628⟩,⟨(R u1 Z1666 1),(R Z5508 u27 27),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R Z6296 u82 82),Z2576,Z2576⟩,Z3825⟩,⟨⟨(R u65 Z851 65),(R Z5091 u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,(R Z5661 u100 100),Z1835,Z1835⟩,⟨(R u55 Z2833 55),Z6660,(R u55 Z2833 55),(R u55 Z2833 55)⟩,(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4624 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z948,Z5141,Z948,Z948⟩,⟨Z1924,(R (R (R Z5698 u100 100) u115 115) u117 117),Z1924,Z1924⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z6793 u82 82),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨Z267,(R (R (R Z4795 u12 12) u76 76) u117 117),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5332 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,(R Z7001 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4875 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5443 u27 27) u100 100),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6056,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3609,Z7799,Z3609,Z3609⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5002,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1743,(R (R Z5577 u115 115) u117 117),Z1743,Z1743⟩,⟨Z2669,Z6404,Z2669,Z2669⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4736 u12 12) u27 27) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z981 28),(R Z5178 u115 115),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1975 u110 110),(R (R Z5728 u109 109) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2959 121),Z6821,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4813 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R Z5369 u117 117),Z1203,Z1203⟩,⟨Z2212,Z5841,Z2212,Z2212⟩,⟨Z3412,Z7185,Z3412,Z3412⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4893 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5468 u27 27) u115 115),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u109 109),Z6140,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3666⟩,⟨⟨(R u71 Z742 71),(R (R Z5031 u109 109) u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,Z5605,Z1782,Z1782⟩,⟨Z2686,Z6480,Z2686,Z2686⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4755 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1021 u92 92),(R (R Z5218 u27 27) u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2016 71),(R Z5761 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z6869,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4837 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,(R Z5396 u109 109),Z1224,Z1224⟩,⟨Z2243,(R (R Z5865 u115 115) u117 117),Z2243,Z2243⟩,⟨Z3488,(R Z7504 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z545,(R Z4929 u109 109),Z545,Z545⟩,⟨Z1606,(R (R Z5490 u27 27) u117 117),Z1606,Z1606⟩,⟨Z2498,Z6236,Z2498,Z2498⟩,Z3775⟩,⟨⟨Z800,(R Z5065 u109 109),Z800,Z800⟩,⟨Z1823,(R Z5639 u117 117),Z1823,Z1823⟩,⟨(R u126 Z2809 126),(R Z6596 u95 95),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4179⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨Z2064,(R Z5782 u115 115),Z2064,Z2064⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6895,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4857 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),(R Z5425 u27 27),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5988,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3545,(R Z7657 u95 95),Z3545,Z3545⟩⟩,⟨⟨(R Z649 u109 109),(R Z4965 u27 27),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1694 65),Z5520,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6316 u95 95),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3854⟩,⟨⟨Z869,(R Z5115 u100 100),Z869,Z869⟩,⟨Z1871,(R (R Z5672 u100 100) u109 109),Z1871,Z1871⟩,⟨(R u55 Z2839 55),Z6680,(R u55 Z2839 55),(R u55 Z2839 55)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4633 u109 109) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u115 115),Z5146,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1931,(R (R Z5702 u100 100) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z6799 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z288,(R (R (R Z4799 u12 12) u27 27) u76 76),Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5344 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,(R (R Z5824 u109 109) u117 117),Z2164,Z2164⟩,⟨Z3359,Z7011,Z3359,Z3359⟩⟩,⟨⟨Z440,(R (R (R Z4880 u12 12) u76 76) u109 109),Z440,Z440⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5451 u27 27) u100 100),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2404,Z6076,Z2404,Z2404⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R Z5007 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R Z5582 u117 117),Z1756,Z1756⟩,⟨Z2673,Z6424,Z2673,Z2673⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4741 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z985 28),(R Z5185 u115 115),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1984 7),Z5732,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6849 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4825 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1207,Z5375,Z1207,Z1207⟩,⟨Z2222,(R Z5847 u117 117),Z2222,Z2222⟩,⟨Z3427,Z7287,Z3427,Z3427⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z4897 u12 12) u76 76) u115 115),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5473 u27 27) u109 109),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2453 u109 109),Z6172,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3690⟩,⟨⟨Z758,(R Z5035 u109 109),Z758,Z758⟩,⟨Z1790,Z5615,Z1790,Z1790⟩,⟨Z2691,Z6508,Z2691,Z2691⟩,(R (R (R Z4032 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4759 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,(R Z5235 u100 100),Z1027,Z1027⟩,⟨Z2030,(R Z5765 u109 109),Z2030,Z2030⟩,⟨(R u121 Z3057 121),Z6878,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,(R Z5404 u117 117),Z1228,Z1228⟩,⟨Z2248,(R Z5869 u117 117),Z2248,Z2248⟩,⟨Z3500,(R Z7539 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z606,Z4946,Z606,Z606⟩,⟨(R u28 Z1623 28),(R Z5496 u27 27),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2505 u128 128),Z6252,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3782⟩,⟨⟨(R Z807 u76 76),Z5078,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1827,(R Z5649 u117 117),Z1827,Z1827⟩,⟨(R u126 Z2816 126),Z6616,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4254 u27 27)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4782 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1088,(R (R Z5288 u109 109) u117 117),Z1088,Z1088⟩,⟨(R Z2077 u100 100),Z5787,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z3259 u95 95) u119 119) u128 128),Z6899,(R (R (R Z3259 u95 95) u119 119) u128 128),(R (R (R Z3259 u95 95) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4862 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R Z5430 u27 27),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2297 46),Z6008,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3550,Z7668,Z3550,Z3550⟩⟩,⟨⟨Z653,Z4976,Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5534 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2607,Z6332,Z2607,Z2607⟩,Z3862⟩,⟨⟨Z879,Z5121,Z879,Z879⟩,⟨Z1888,(R Z5678 u100 100),Z1888,Z1888⟩,⟨(R u55 Z2851 55),Z6713,(R u55 Z2851 55),(R u55 Z2851 55)⟩,Z4467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4524 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z888,(R (R Z5130 u100 100) u109 109),Z888,Z888⟩,⟨Z1898,(R (R Z5686 u100 100) u109 109),Z1898,Z1898⟩,⟨Z2897,Z6724,Z2897,Z2897⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4788 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5303 u115 115) u117 117),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2083,(R Z5795 u109 109),Z2083,Z2083⟩,⟨Z3322,(R (R Z6950 u82 82) u95 95),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4867 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1302 28),(R (R Z5435 u27 27) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6030,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3583,(R Z7773 u95 95),Z3583,Z3583⟩⟩,⟨⟨Z679,(R Z4987 u117 117),Z679,Z679⟩,⟨Z1723,(R (R Z5561 u109 109) u115 115),Z1723,Z1723⟩,⟨(R u55 Z2619 55),(R (R Z6368 u82 82) u95 95),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4706 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5167 u109 109) u115 115),Z973,Z973⟩,⟨Z1957,(R Z5712 u115 115),Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z6807,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,(R (R (R (R Z4805 u12 12) u27 27) u76 76) u109 109),Z293,Z293⟩,⟨(R u71 Z1158 71),(R (R Z5355 u100 100) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u110 110),(R (R Z5831 u109 109) u115 115),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3378,Z7078,Z3378,Z3378⟩⟩,⟨⟨Z476,(R (R Z4886 u12 12) u76 76),Z476,Z476⟩,⟨(R u28 Z1412 28),(R (R Z5459 u27 27) u115 115),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2425,Z6108,Z2425,Z2425⟩,⟨Z3645,Z7828,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R Z5013 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1761 u100 100),(R Z5592 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2678,Z6444,Z2678,Z2678⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4746 u12 12) u76 76) u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1002,(R Z5200 u109 109),Z1002,Z1002⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5737,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6857,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1215,Z5381,Z1215,Z1215⟩,⟨Z2232,(R Z5854 u115 115),Z2232,Z2232⟩,⟨Z3446,Z7390,Z3446,Z3446⟩⟩,⟨⟨Z531,(R (R Z4902 u12 12) u76 76),Z531,Z531⟩,⟨Z1557,(R (R Z5482 u27 27) u109 109),Z1557,Z1557⟩,⟨Z2461,Z6192,Z2461,Z2461⟩,Z3716⟩,⟨⟨Z782,Z5041,Z782,Z782⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5625 u109 109),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R Z2713 u100 100) u115 115),Z6528,(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4764 u12 12) u76 76) u117 117),Z141,Z141⟩,⟨Z1049,Z5246,Z1049,Z1049⟩,⟨Z2047,Z5772,Z2047,Z2047⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6887 u82 82),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1233,Z5417,Z1233,Z1233⟩,⟨Z2259,Z5960,Z2259,Z2259⟩,⟨Z3517,Z7607,Z3517,Z3517⟩⟩,⟨⟨Z621,(R Z4956 u27 27),Z621,Z621⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5503 u27 27) u117 117),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6276,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3818⟩,⟨⟨(R u1 Z817 1),Z5087,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,(R Z5656 u100 100),Z1832,Z1832⟩,⟨(R u55 Z2828 55),Z6644,(R u55 Z2828 55),(R u55 Z2828 55)⟩,(R Z4367 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4595,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u27 27),(R Z5135 u100 100),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5693 u100 100) u115 115),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2920,Z6757,Z2920,Z2920⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4792 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5319 u27 27) u109 109),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u121 Z2117 121),Z5816,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z6978,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4871 u12 12) u76 76) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R Z5440 u27 27),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6044,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3591,(R Z7785 u95 95),Z3591,Z3591⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4994 u100 100) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,(R Z5565 u109 109),Z1729,Z1729⟩,⟨Z2666,(R Z6384 u82 82),Z2666,Z2666⟩,(R (R Z3980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4733 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z978 28),(R Z5173 u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1971 u110 110),(R Z5725 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2956 121),Z6813,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R (R (R Z4810 u12 12) u27 27) u76 76),Z297,Z297⟩,⟨Z1182,(R Z5365 u109 109),Z1182,Z1182⟩,⟨Z2198,(R Z5835 u109 109),Z2198,Z2198⟩,⟨Z3386,Z7167,Z3386,Z3386⟩⟩,⟨⟨Z486,(R (R (R Z4890 u12 12) u76 76) u117 117),Z486,Z486⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5465 u27 27) u109 109),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2433,Z6124,Z2433,Z2433⟩,⟨Z3661,Z7849,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z733 71),Z5020,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,(R Z5597 u100 100),Z1771,Z1771⟩,⟨Z2683,Z6468,Z2683,Z2683⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4752 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z5208 u27 27),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u71 Z2007 71),(R Z5753 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z6864,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1221,(R (R Z5392 u109 109) u115 115),Z1221,Z1221⟩,⟨Z2239,Z5860,Z2239,Z2239⟩,⟨Z3471,(R Z7490 u82 82),Z3471,Z3471⟩⟩,⟨⟨(R Z541 u76 76),Z4914,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1577,(R (R Z5486 u27 27) u109 109),Z1577,Z1577⟩,⟨Z2485,Z6212,Z2485,Z2485⟩,Z3754⟩,⟨⟨Z794,(R Z5053 u117 117),Z794,Z794⟩,⟨Z1820,(R Z5631 u109 109),Z1820,Z1820⟩,⟨(R Z2718 u100 100),(R Z6584 u95 95),(R Z2718 u100 100),(R Z2718 u100 100)⟩,(R Z4172 u115 115)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4768 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1073 u117 117),(R Z5263 u115 115),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2055,(R (R Z5779 u115 115) u117 117),Z2055,Z2055⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6892 u95 95),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),(R Z5421 u27 27),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2274,(R Z5976 u82 82),Z2274,Z2274⟩,⟨Z3524,Z7627,Z3524,Z3524⟩⟩,⟨⟨Z631,(R (R Z4961 u27 27) u115 115),Z631,Z631⟩,⟨(R u1 Z1672 1),(R Z5513 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6300,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R u65 Z853 65),(R Z5096 u27 27),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R (R Z5664 u100 100) u109 109),Z1836,Z1836⟩,⟨(R u55 Z2834 55),Z6664,(R u55 Z2834 55),(R u55 Z2834 55)⟩,(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4630 u109 109) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,Z5142,Z954,Z954⟩,⟨Z1925,(R (R Z5699 u100 100) u115 115),Z1925,Z1925⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z6794 u82 82),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4796 u12 12) u76 76),Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5336 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z5820 u109 109),Z2136,Z2136⟩,⟨Z3353,(R Z7002 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5444 u27 27) u100 100),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6060,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3610,Z7801,Z3610,Z3610⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5004 u109 109),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1744,(R Z5578 u115 115),Z1744,Z1744⟩,⟨Z2670,Z6408,Z2670,Z2670⟩,(R (R (R Z3990 u12 12) u27 27) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4738 u12 12) u76 76),Z35,Z35⟩,⟨Z982,Z5180,Z982,Z982⟩,⟨(R Z1976 u110 110),(R Z5729 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2960 121),Z6824,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4819 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1204,Z5371,Z1204,Z1204⟩,⟨Z2217,(R Z5844 u115 115),Z2217,Z2217⟩,⟨Z3413,(R Z7207 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4894 u12 12) u76 76) u115 115) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5470 u27 27),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2450 u109 109),Z6144,(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3668⟩,⟨⟨(R u71 Z746 71),(R (R Z5032 u109 109) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z5606,Z1787,Z1787⟩,⟨Z2688,Z6484,Z2688,Z2688⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z5221 u27 27),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u71 Z2018 71),(R Z5762 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),Z6872,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1225,Z5397,Z1225,Z1225⟩,⟨Z2244,(R Z5866 u115 115),Z2244,Z2244⟩,⟨Z3489,(R Z7508 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z599,(R Z4933 u117 117),Z599,Z599⟩,⟨(R u28 Z1611 28),(R Z5493 u27 27),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6240 u82 82),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3776⟩,⟨⟨Z804,Z5066,Z804,Z804⟩,⟨Z1824,(R (R Z5643 u115 115) u117 117),Z1824,Z1824⟩,⟨(R u126 Z2812 126),Z6604,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4188⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4774 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1077,Z5284,Z1077,Z1077⟩,⟨Z2070,(R Z5783 u117 117),Z2070,Z2070⟩,⟨Z3211,Z6896,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4859 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R (R Z5426 u27 27) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5996 u95 95),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3546,(R Z7658 u95 95),Z3546,Z3546⟩⟩,⟨⟨(R Z650 u109 109),Z4968,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1695 65),(R (R Z5527 u100 100) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,Z6320,Z2589,Z2589⟩,Z3858⟩,⟨⟨Z871,Z5116,Z871,Z871⟩,⟨Z1876,(R Z5673 u100 100),Z1876,Z1876⟩,⟨(R u55 Z2842 55),Z6684,(R u55 Z2842 55),(R u55 Z2842 55)⟩,(R Z4423 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4634 u109 109) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u115 115),Z5150,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1937,(R (R Z5704 u100 100) u117 117),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6800 u82 82),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z289,(R (R (R Z4800 u12 12) u27 27) u76 76),Z289,Z289⟩,⟨(R u55 (R u7 Z1145 7) 55),Z5345,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2166,(R Z5826 u109 109),Z2166,Z2166⟩,⟨Z3372,Z7014,Z3372,Z3372⟩⟩,⟨⟨Z459,(R (R (R Z4881 u12 12) u76 76) u109 109),Z459,Z459⟩,⟨(R Z1393 u95 95),(R (R Z5453 u27 27) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2407,Z6080,Z2407,Z2407⟩,⟨Z3632,Z7813,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z713 7),(R Z5008 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R Z5583 u117 117),Z1757,Z1757⟩,⟨Z2674,Z6428,Z2674,Z2674⟩,(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4742 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z5190,Z986,Z986⟩,⟨(R u7 Z1986 7),(R Z5733 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R Z6850 u95 95),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1209,(R Z5377 u115 115),Z1209,Z1209⟩,⟨Z2223,(R Z5848 u117 117),Z2223,Z2223⟩,⟨Z3428,Z7303,Z3428,Z3428⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4898 u12 12) u76 76) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5475 u27 27),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2454,Z6176,Z2454,Z2454⟩,Z3691⟩,⟨⟨Z773,Z5036,Z773,Z773⟩,⟨Z1791,Z5616,Z1791,Z1791⟩,⟨Z2703,Z6512,Z2703,Z2703⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z5237,Z1032,Z1032⟩,⟨Z2038,(R Z5766 u109 109),Z2038,Z2038⟩,⟨(R u121 Z3060 121),Z6879,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1229,(R (R Z5408 u115 115) u117 117),Z1229,Z1229⟩,⟨Z2250,(R Z5870 u117 117),Z2250,Z2250⟩,⟨Z3501,(R Z7541 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z609,(R Z4952 u27 27),Z609,Z609⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5498 u27 27),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6260 u95 95),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3793⟩,⟨⟨(R Z809 u76 76),(R Z5080 u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1828,Z5651,Z1828,Z1828⟩,⟨(R u126 Z2818 126),Z6620,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4308⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4784 u12 12) u27 27) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5290 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z5788,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6908 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4863 u12 12) u76 76) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R (R Z5431 u27 27) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2299 46),Z6012,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3551,Z7680,Z3551,Z3551⟩⟩,⟨⟨Z654,Z4978,Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5537 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u82 82),Z6340,(R Z2608 u82 82),(R Z2608 u82 82)⟩,Z3866⟩,⟨⟨Z881,(R Z5122 u115 115),Z881,Z881⟩,⟨Z1893,(R Z5679 u100 100),Z1893,Z1893⟩,⟨Z2878,(R Z6717 u82 82),Z2878,Z2878⟩,(R Z4469 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4528,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z5132 u100 100),Z917,Z917⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5689 u100 100) u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6725,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4789 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5307 u117 117),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R Z6955 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5437 u27 27),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6032,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3585,(R Z7774 u95 95),Z3585,Z3585⟩⟩,⟨⟨Z680,Z4990,Z680,Z680⟩,⟨Z1724,(R (R Z5562 u109 109) u117 117),Z1724,Z1724⟩,⟨(R u55 Z2620 55),(R Z6372 u82 82),(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4707 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,(R (R Z5168 u109 109) u117 117),Z974,Z974⟩,⟨Z1962,(R Z5713 u117 117),Z1962,Z1962⟩,⟨(R u121 Z2953 121),Z6810,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,(R (R (R Z4806 u12 12) u27 27) u76 76),Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z5360 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u110 110),(R (R Z5832 u109 109) u117 117),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3382,Z7146,Z3382,Z3382⟩⟩,⟨⟨Z483,(R (R Z4887 u12 12) u76 76),Z483,Z483⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R (R Z5460 u27 27) u117 117),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2426,Z6112,Z2426,Z2426⟩,⟨Z3647,Z7834,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),(R (R Z5593 u100 100) u115 115),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2680,Z6452,Z2680,Z2680⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,Z5201,Z1003,Z1003⟩,⟨(R u7 Z1995 7),(R Z5739 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z6858,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4831 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1217,Z5387,Z1217,Z1217⟩,⟨Z2233,(R Z5855 u115 115),Z2233,Z2233⟩,⟨Z3449,Z7392,Z3449,Z3449⟩⟩,⟨⟨Z535,(R (R Z4903 u12 12) u76 76),Z535,Z535⟩,⟨Z1563,(R (R (R Z5483 u27 27) u109 109) u115 115),Z1563,Z1563⟩,⟨Z2463,(R Z6200 u95 95),Z2463,Z2463⟩,Z3732⟩,⟨⟨(R Z783 u12 12),Z5045,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5627 u109 109) u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R Z2715 u100 100) u115 115),(R Z6572 u95 95),(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩,Z4112⟩⟩,⟨⟨⟨Z157,(R (R Z4765 u12 12) u76 76),Z157,Z157⟩,⟨Z1060,(R (R Z5253 u100 100) u115 115),Z1060,Z1060⟩,⟨Z2052,Z5773,Z2052,Z2052⟩,⟨(R (R Z3120 u92 92) u128 128),Z6888,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1234,(R Z5418 u27 27),Z1234,Z1234⟩,⟨(R Z2264 u12 12),Z5964,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3519,Z7613,Z3519,Z3519⟩⟩,⟨⟨Z623,(R (R Z4958 u27 27) u109 109),Z623,Z623⟩,⟨Z1659,(R (R Z5505 u27 27) u117 117),Z1659,Z1659⟩,⟨(R (R Z2556 u115 115) u117 117),Z6284,(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5088 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R (R Z5658 u100 100) u115 115),Z1833,Z1833⟩,⟨(R u55 Z2829 55),Z6648,(R u55 Z2829 55),(R u55 Z2829 55)⟩,Z4377⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4603 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z943 u27 27),(R Z5136 u100 100),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5695 u100 100),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2923,(R Z6770 u95 95),Z2923,Z2923⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4793 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z5323 u27 27) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5817 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,(R Z6983 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4873 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5441 u27 27),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6048 u82 82),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3596,(R Z7788 u95 95),Z3596,Z3596⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4995 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1734,Z5571,Z1734,Z1734⟩,⟨Z2667,(R Z6392 u82 82),Z2667,Z2667⟩,(R (R Z3985 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4734 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z979 28),Z5175,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1972 u110 110),(R Z5726 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2957 121),Z6816,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,(R (R (R Z4811 u12 12) u27 27) u76 76),Z298,Z298⟩,⟨Z1195,Z5366,Z1195,Z1195⟩,⟨Z2207,(R Z5836 u109 109),Z2207,Z2207⟩,⟨Z3388,Z7168,Z3388,Z3388⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4891 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1447,(R Z5466 u27 27),Z1447,Z1447⟩,⟨Z2435,Z6128,Z2435,Z2435⟩,Z3663⟩,⟨⟨(R u71 Z736 71),(R Z5029 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R Z5600 u109 109),Z1773,Z1773⟩,⟨Z2684,Z6472,Z2684,Z2684⟩,(R (R Z4021 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4753 u12 12) u27 27) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z5209 u27 27),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u71 Z2010 71),Z5754,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3030 57),Z6865,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4835 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,(R (R Z5393 u109 109) u117 117),Z1222,Z1222⟩,⟨Z2241,(R (R Z5863 u115 115) u117 117),Z2241,Z2241⟩,⟨Z3472,(R Z7495 u82 82),Z3472,Z3472⟩⟩,⟨⟨(R Z543 u76 76),(R Z4916 u115 115),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1578 u27 27),(R (R Z5487 u27 27) u109 109),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2487,Z6216,Z2487,Z2487⟩,Z3756⟩,⟨⟨Z798,Z5060,Z798,Z798⟩,⟨Z1821,Z5632,Z1821,Z1821⟩,⟨(R u55 Z2735 55),(R Z6588 u95 95),(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R Z4176 u117 117)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4769 u12 12) u27 27) u76 76),Z164,Z164⟩,⟨(R Z1074 u117 117),Z5267,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2058,(R Z5780 u115 115),Z2058,Z2058⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6893,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4852 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),(R Z5422 u27 27),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2280,Z5980,Z2280,Z2280⟩,⟨Z3525,Z7628,Z3525,Z3525⟩⟩,⟨⟨Z646,(R (R Z4962 u27 27) u117 117),Z646,Z646⟩,⟨(R u65 Z1689 65),(R Z5517 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6304,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R Z5101 u27 27),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,(R Z5665 u100 100),Z1837,Z1837⟩,⟨(R u55 Z2836 55),Z6668,(R u55 Z2836 55),(R u55 Z2836 55)⟩,(R Z4404 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4631 u109 109) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,(R Z5143 u115 115),Z964,Z964⟩,⟨(R u46 Z1926 46),(R (R Z5700 u100 100) u115 115),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2929 u119 119) u128 128),(R Z6795 u82 82),(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4797 u12 12) u76 76),Z269,Z269⟩,⟨(R u55 (R u7 Z1139 7) 55),Z5341,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u46 Z2154 46),(R Z5821 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3355,(R Z7004 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R (R Z5446 u27 27) u100 100) u109 109),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2401,(R Z6068 u95 95),Z2401,Z2401⟩,⟨Z3611,Z7806,Z3611,Z3611⟩⟩,⟨⟨Z705,Z5005,Z705,Z705⟩,⟨Z1746,(R Z5580 u115 115),Z1746,Z1746⟩,⟨Z2671,(R Z6416 u95 95),Z2671,Z2671⟩,(R (R (R Z3992 u12 12) u27 27) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,Z5181,Z983,Z983⟩,⟨Z1977,(R Z5730 u109 109),Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6827,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,Z5372,Z1205,Z1205⟩,⟨Z2219,(R Z5845 u115 115),Z2219,Z2219⟩,⟨Z3422,(R Z7262 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4895 u12 12) u76 76) u115 115),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5471 u27 27),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2451 u109 109),Z6148,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3670⟩,⟨⟨(R u71 Z749 71),(R Z5033 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5613 u117 117),Z1788,Z1788⟩,⟨Z2689,Z6488,Z2689,Z2689⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4757 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5222,Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R (R Z5763 u109 109) u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),Z6874,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1226,Z5400,Z1226,Z1226⟩,⟨Z2245,(R Z5867 u115 115),Z2245,Z2245⟩,⟨Z3493,(R (R Z7513 u82 82) u95 95),Z3493,Z3493⟩⟩,⟨⟨Z602,(R Z4944 u109 109),Z602,Z602⟩,⟨(R u28 Z1612 28),(R (R Z5494 u27 27) u115 115),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6244,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3778⟩,⟨⟨(R Z805 u76 76),(R Z5069 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1825,(R Z5644 u115 115),Z1825,Z1825⟩,⟨(R u126 Z2813 126),Z6608,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4201⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4776 u12 12) u76 76) u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1079,(R Z5285 u109 109),Z1079,Z1079⟩,⟨Z2071,(R Z5784 u117 117),Z2071,Z2071⟩,⟨(R u55 Z3231 55),Z6897,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),(R (R Z5427 u27 27) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6000,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3547,Z7662,Z3547,Z3547⟩⟩,⟨⟨(R Z651 u109 109),(R Z4971 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1698 65),(R (R Z5528 u100 100) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2592,Z6324,Z2592,Z2592⟩,Z3859⟩,⟨⟨Z875,Z5117,Z875,Z875⟩,⟨Z1879,(R (R Z5675 u100 100) u115 115),Z1879,Z1879⟩,⟨(R u55 Z2849 55),Z6692,(R u55 Z2849 55),(R u55 Z2849 55)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4636 u109 109) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z5151,Z970,Z970⟩,⟨Z1951,(R Z5705 u100 100),Z1951,Z1951⟩,⟨(R u121 Z2949 121),(R Z6801 u82 82),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R (R (R (R Z4801 u12 12) u27 27) u76 76) u100 100),Z290,Z290⟩,⟨(R u7 Z1146 7),Z5350,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,(R (R (R Z5828 u109 109) u115 115) u117 117),Z2177,Z2177⟩,⟨Z3373,Z7017,Z3373,Z3373⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4882 u12 12) u76 76) u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1405 28),(R Z5454 u27 27),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2413,Z6084,Z2413,Z2413⟩,⟨Z3635,Z7823,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z714 7),Z5009,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z5585,Z1758,Z1758⟩,⟨Z2675,Z6432,Z2675,Z2675⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z987 28),Z5191,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5734 u117 117),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6851 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4827 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5378 u117 117),Z1210,Z1210⟩,⟨Z2224,Z5850,Z2224,Z2224⟩,⟨Z3430,(R Z7312 u82 82),Z3430,Z3430⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1498 u94 94),(R (R Z5476 u27 27) u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2456 46),(R Z6180 u82 82),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3696⟩,⟨⟨Z774,(R Z5038 u117 117),Z774,Z774⟩,⟨Z1802,(R Z5621 u117 117),Z1802,Z1802⟩,⟨Z2705,Z6516,Z2705,Z2705⟩,(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4761 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5239 u109 109),Z1044,Z1044⟩,⟨Z2041,(R Z5767 u109 109),Z2041,Z2041⟩,⟨Z3071,Z6884,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1230,(R Z5411 u115 115),Z1230,Z1230⟩,⟨Z2253,(R Z5871 u117 117),Z2253,Z2253⟩,⟨Z3503,(R Z7562 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z615,(R Z4953 u27 27),Z615,Z615⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R Z5499 u27 27) u115 115) u117 117),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u57 Z2509 57),Z6264,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3799⟩,⟨⟨(R Z810 u76 76),Z5081,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1829,Z5652,Z1829,Z1829⟩,⟨(R Z2821 u117 117),Z6632,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4318 u27 27)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4785 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1105,(R Z5291 u109 109),Z1105,Z1105⟩,⟨(R Z2079 u100 100),(R (R Z5791 u109 109) u115 115),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R Z3261 u95 95) u119 119) u128 128),Z6920,(R (R (R Z3261 u95 95) u119 119) u128 128),(R (R (R Z3261 u95 95) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R Z5432 u27 27),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2304 46),Z6016,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3564,Z7683,Z3564,Z3564⟩⟩,⟨⟨(R u46 Z656 46),(R Z4983 u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1706,(R Z5538 u117 117),Z1706,Z1706⟩,⟨(R Z2610 u82 82),(R Z6352 u82 82),(R Z2610 u82 82),(R Z2610 u82 82)⟩,Z3868⟩,⟨⟨Z882,Z5126,Z882,Z882⟩,⟨Z1894,(R (R Z5680 u100 100) u109 109),Z1894,Z1894⟩,⟨(R u55 Z2884 55),Z6718,(R u55 Z2884 55),(R u55 Z2884 55)⟩,(R (R Z4494 u100 100) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4541,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u27 27),(R (R Z5133 u100 100) u115 115),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1919 u109 109),(R Z5691 u100 100),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2916,Z6726,Z2916,Z2916⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4790 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5309 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5810 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z6974,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4869 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R Z5438 u27 27) u115 115),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6036,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3586,(R Z7777 u95 95),Z3586,Z3586⟩⟩,⟨⟨Z683,(R Z4991 u100 100),Z683,Z683⟩,⟨Z1726,(R Z5563 u109 109),Z1726,Z1726⟩,⟨Z2623,(R Z6376 u82 82),Z2623,Z2623⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4716 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z975 28),(R Z5171 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R u121 Z2954 121),Z6811,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,(R (R (R (R Z4808 u12 12) u27 27) u76 76) u115 115),Z295,Z295⟩,⟨(R u71 Z1167 71),(R Z5362 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R (R Z5833 u109 109) u117 117),Z2189,Z2189⟩,⟨Z3384,Z7147,Z3384,Z3384⟩⟩,⟨⟨Z484,(R (R Z4888 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 (R Z1416 u27 27) 28),(R Z5463 u27 27),(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨Z2427,(R Z6116 u82 82),Z2427,Z2427⟩,⟨Z3649,Z7843,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z5016 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u100 100),(R (R Z5594 u100 100) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2681,(R Z6460 u95 95),Z2681,Z2681⟩,(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4749 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,(R Z5203 u115 115),Z1006,Z1006⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5746 u115 115),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u57 Z3019 57),Z6859,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4832 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1219,Z5389,Z1219,Z1219⟩,⟨Z2236,(R Z5856 u115 115),Z2236,Z2236⟩,⟨Z3469,(R Z7403 u82 82),Z3469,Z3469⟩⟩,⟨⟨Z538,(R Z4909 u100 100),Z538,Z538⟩,⟨Z1569,(R (R (R Z5484 u27 27) u109 109) u117 117),Z1569,Z1569⟩,⟨(R u46 Z2469 46),Z6204,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3750⟩,⟨⟨Z787,(R (R Z5047 u115 115) u117 117),Z787,Z787⟩,⟨(R Z1817 u115 115),(R (R Z5628 u109 109) u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2716 u100 100) u115 115),(R Z6576 u95 95),(R (R Z2716 u100 100) u115 115),(R (R Z2716 u100 100) u115 115)⟩,Z4120⟩⟩,⟨⟨⟨Z160,(R (R Z4766 u12 12) u76 76),Z160,Z160⟩,⟨Z1070,(R Z5257 u100 100),Z1070,Z1070⟩,⟨Z2053,(R Z5775 u117 117),Z2053,Z2053⟩,⟨(R Z3121 u92 92),Z6889,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R (R Z5419 u27 27) u100 100),Z1235,Z1235⟩,⟨Z2269,Z5968,Z2269,Z2269⟩,⟨Z3521,Z7621,Z3521,Z3521⟩⟩,⟨⟨Z625,(R Z4959 u27 27),Z625,Z625⟩,⟨(R u1 Z1663 1),(R Z5507 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6288,Z2560,Z2560⟩,Z3824⟩,⟨⟨(R u65 Z849 65),(R Z5089 u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R (R Z5659 u100 100) u117 117),Z1834,Z1834⟩,⟨(R u55 Z2830 55),Z6656,(R u55 Z2830 55),(R u55 Z2830 55)⟩,(R Z4389 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,Z5138,Z945,Z945⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5696 u100 100),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2925 u119 119) u128 128),Z6774,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨Z247,(R (R (R Z4794 u12 12) u76 76) u115 115),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5324 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R (R Z5818 u109 109) u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4874 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R Z5442 u27 27),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6052,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3606,Z7798,Z3606,Z3606⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4997 u100 100) u115 115),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1735,Z5576,Z1735,Z1735⟩,⟨Z2668,(R Z6396 u82 82),Z2668,Z2668⟩,(R (R Z3987 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4735 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z5176,Z980,Z980⟩,⟨(R Z1974 u110 110),(R (R Z5727 u109 109) u115 115),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2958 121),(R Z6820 u95 95),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4812 u12 12) u27 27) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,(R Z5368 u115 115),Z1197,Z1197⟩,⟨Z2210,(R Z5837 u109 109),Z2210,Z2210⟩,⟨Z3390,(R Z7179 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4892 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z5467 u27 27),Z1461,Z1461⟩,⟨(R Z2448 u109 109),(R Z6136 u95 95),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3665⟩,⟨⟨(R u71 Z740 71),(R Z5030 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,(R Z5604 u117 117),Z1779,Z1779⟩,⟨Z2685,Z6476,Z2685,Z2685⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4754 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5214 u27 27) u109 109),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u71 Z2012 71),(R Z5757 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z6867,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4836 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,(R Z5394 u109 109),Z1223,Z1223⟩,⟨Z2242,(R (R Z5864 u115 115) u117 117),Z2242,Z2242⟩,⟨Z3473,(R Z7499 u82 82),Z3473,Z3473⟩⟩,⟨⟨(R Z544 u76 76),Z4926,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1579 u27 27),(R Z5488 u27 27),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2489,Z6224,Z2489,Z2489⟩,Z3763⟩,⟨⟨Z799,(R Z5061 u100 100),Z799,Z799⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6592 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4177⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4771 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1075 u117 117),(R Z5269 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2059,(R Z5781 u115 115),Z2059,Z2059⟩,⟨(R u126 Z3197 126),Z6894,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4856 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),(R (R Z5423 u27 27) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2289 u100 100),Z5984,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3530,Z7639,Z3530,Z3530⟩⟩,⟨⟨(R Z647 u109 109),(R Z4963 u27 27),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1692 65),Z5518,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6308,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R u65 Z856 65),(R Z5111 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,(R (R Z5668 u100 100) u117 117),Z1838,Z1838⟩,⟨(R u55 Z2837 55),Z6676,(R u55 Z2837 55),(R u55 Z2837 55)⟩,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4632 u109 109) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u115 115),Z5145,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1928,(R (R Z5701 u100 100) u115 115),Z1928,Z1928⟩,⟨(R Z2930 u128 128),(R Z6798 u82 82),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z270,(R (R Z4798 u12 12) u76 76),Z270,Z270⟩,⟨(R u7 Z1141 7),Z5342,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),(R Z5822 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3357,(R Z7006 u95 95),Z3357,Z3357⟩⟩,⟨⟨Z436,(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),Z436,Z436⟩,⟨(R Z1391 u92 92),(R (R (R Z5449 u27 27) u100 100) u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2402,Z6072,Z2402,Z2402⟩,⟨Z3613,Z7808,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),Z5006,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,(R Z5581 u117 117),Z1755,Z1755⟩,⟨Z2672,Z6420,Z2672,Z2672⟩,(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4740 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z984 28),(R Z5184 u115 115),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),(R Z5731 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6848 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4824 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R Z5374 u109 109),Z1206,Z1206⟩,⟨Z2220,(R Z5846 u115 115),Z2220,Z2220⟩,⟨Z3425,Z7270,Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R (R Z4896 u12 12) u76 76) u115 115),Z493,Z493⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5472 u27 27),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2452,Z6160,Z2452,Z2452⟩,Z3689⟩,⟨⟨(R Z754 u95 95),(R Z5034 u109 109),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1789,Z5614,Z1789,Z1789⟩,⟨Z2690,(R Z6500 u95 95),Z2690,Z2690⟩,(R (R (R Z4031 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4758 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R Z5231 u117 117),Z1025,Z1025⟩,⟨(R Z2024 u119 119),(R (R Z5764 u109 109) u117 117),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u121 Z3056 121),Z6876,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z334,(R (R (R Z4840 u12 12) u76 76) u100 100),Z334,Z334⟩,⟨Z1227,Z5401,Z1227,Z1227⟩,⟨Z2247,(R Z5868 u115 115),Z2247,Z2247⟩,⟨Z3498,(R Z7518 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z605,Z4945,Z605,Z605⟩,⟨Z1614,(R (R Z5495 u27 27) u117 117),Z1614,Z1614⟩,⟨(R (R Z2504 u110 110) u128 128),Z6248,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3780⟩,⟨⟨(R Z806 u76 76),Z5075,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1826,(R Z5647 u117 117),Z1826,Z1826⟩,⟨(R u126 Z2815 126),Z6612,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4777 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1082,(R (R Z5287 u109 109) u115 115),Z1082,Z1082⟩,⟨Z2076,(R Z5785 u117 117),Z2076,Z2076⟩,⟨(R (R Z3234 u61 61) u64 64),Z6898,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4861 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R Z5429 u27 27),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6004,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3548,Z7665,Z3548,Z3548⟩⟩,⟨⟨Z652,(R Z4975 u117 117),Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5531 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z6328,Z2598,Z2598⟩,Z3861⟩,⟨⟨Z877,Z5120,Z877,Z877⟩,⟨Z1885,(R (R Z5676 u100 100) u117 117),Z1885,Z1885⟩,⟨(R u55 Z2850 55),Z6704,(R u55 Z2850 55),(R u55 Z2850 55)⟩,Z4457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4646 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z5155,Z971,Z971⟩,⟨Z1953,(R Z5709 u109 109),Z1953,Z1953⟩,⟨(R u121 Z2950 121),(R Z6804 u82 82),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,(R (R (R Z4802 u12 12) u27 27) u76 76),Z291,Z291⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5351,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R Z2183 u110 110),(R (R Z5829 u109 109) u115 115),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩,⟨⟨Z472,(R (R Z4883 u12 12) u76 76),Z472,Z472⟩,⟨(R u28 Z1407 28),(R (R Z5456 u27 27) u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2417,Z6092,Z2417,Z2417⟩,⟨Z3642,Z7825,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u100 100),(R Z5588 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2676,Z6436,Z2676,Z2676⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4744 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z988 28),Z5192,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1990 7),Z5735,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6853 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4828 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z5379,Z1212,Z1212⟩,⟨Z2225,Z5851,Z2225,Z2225⟩,⟨Z3443,(R Z7367 u95 95),Z3443,Z3443⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R (R Z4900 u12 12) u76 76) u117 117),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1555,(R Z5480 u27 27),Z1555,Z1555⟩,⟨(R u46 Z2458 46),Z6184,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3712⟩,⟨⟨(R Z779 u12 12),Z5039,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1813 u100 100),Z5622,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2707,Z6520,Z2707,Z2707⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4762 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5242 u115 115),Z1046,Z1046⟩,⟨Z2042,Z5768,Z2042,Z2042⟩,⟨(R u28 Z3091 28),Z6885,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4844 u12 12) u76 76) u100 100) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1231,(R Z5413 u117 117),Z1231,Z1231⟩,⟨Z2254,Z5872,Z2254,Z2254⟩,⟨Z3505,Z7576,Z3505,Z3505⟩⟩,⟨⟨Z618,(R (R Z4954 u27 27) u100 100),Z618,Z618⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z5500 u27 27) u115 115),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u57 Z2512 57),Z6268,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3800⟩,⟨⟨Z811,(R Z5083 u115 115),Z811,Z811⟩,⟨Z1830,(R Z5653 u100 100),Z1830,Z1830⟩,⟨(R u55 Z2826 55),Z6636,(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z4319 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4786 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,Z5292,Z1106,Z1106⟩,⟨(R Z2081 u100 100),(R (R Z5792 u109 109) u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3318,Z6928,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4865 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R Z5433 u27 27),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z6020,Z2310,Z2310⟩,⟨Z3568,(R Z7769 u95 95),Z3568,Z3568⟩⟩,⟨⟨Z657,Z4984,Z657,Z657⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨(R Z2611 u82 82),(R Z6356 u82 82),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3875⟩,⟨⟨Z885,(R Z5127 u100 100),Z885,Z885⟩,⟨Z1895,(R (R (R Z5682 u100 100) u109 109) u115 115),Z1895,Z1895⟩,⟨(R u55 Z2885 55),(R Z6722 u95 95),(R u55 Z2885 55),(R u55 Z2885 55)⟩,(R (R Z4500 u100 100) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34746 ok34746)
