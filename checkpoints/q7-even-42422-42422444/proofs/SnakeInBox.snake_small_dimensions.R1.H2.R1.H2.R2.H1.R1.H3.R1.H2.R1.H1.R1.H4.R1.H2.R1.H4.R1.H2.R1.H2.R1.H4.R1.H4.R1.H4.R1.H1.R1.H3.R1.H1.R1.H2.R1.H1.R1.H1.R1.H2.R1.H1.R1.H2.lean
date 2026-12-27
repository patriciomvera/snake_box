import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29965 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 10847144912193109426215) (lf 1053968763756265512) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 58829979623499) (lf 1130522262853320712) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943843) (lf 8191210134026410508308) (lf 16040943843) (lf 16040943843))) (node (node (lf 80999653353768227677749252) (lf 98967589650476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 918833288486420532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 137999447556128) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 882795693897973796) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 14362329174) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813353) (lf 1035930177333149754) (lf 31339772813353) (lf 31339772813353)) (node (lf 50033349713947) (lf 6124985639985762959368) (lf 50033349713947) (lf 50033349713947)) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 963856090620674076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412128323) (lf 981902372954128470) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442787) (lf 7010429357724455305228) (lf 15772442787) (lf 15772442787)) (lf 3506485))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 819749696624312364) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996941) (lf 1103503963892465676) (lf 5167996941) (lf 5167996941)) (node (lf 62129856929895) (lf 8191183113528157863958) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385035) (lf 128654940913716) (lf 385035) (lf 385035)) (node (lf 12148170915) (lf 9150611980239078457396) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 1130507971215212582) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 7453313359374526644262) (lf 7986667575) (lf 7986667575))) (node (node (lf 1252047979033059346) (lf 128658296356966) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105015911276699) (lf 1080973869248675912) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 720650714149552136) (lf 14832853205) (lf 14832853205)) (lf 3260687)) (node (node (lf 1297089471455658000) (lf 1053928083168247836) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 117111478853765) (lf 1117012562409160794) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820014244) (lf 720652910891106316) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 1106016) (lf 9463472261) (lf 9463472261)) (node (lf 12483657890) (lf 963864884700430380) (lf 12483657890) (lf 12483657890)) (node (lf 778319) (lf 1130493676490096662) (lf 778319) (lf 778319)) (node (lf 132507192058063) (lf 6493992592248802672672) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473609) (lf 126456320278586) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 954863183003811894) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 1130514569493037112) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905573990584) (lf 1071947978162110502) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10404369013426299748362) (lf 85768349745180) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 69823216705591) (lf 954875279644983372) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668993614) (lf 747672311913824264) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3244315)) (node (node (lf 15235080355) (lf 1035926877187244072) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347394) (lf 126452293746784) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1108016365720846502) (lf 6051207677487115059220) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490125))) (node (node (node (lf 1188972292932182020) (lf 117658213859356) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 103915728511141) (lf 1053936879261270060) (lf 103915728511141) (lf 103915728511141)) (node (lf 7584096329) (lf 1130511268944838682) (lf 7584096329) (lf 7584096329)) (node (lf 16175169712) (lf 747687702794911780) (lf 16175169712) (lf 16175169712))) (node (node (lf 10134659219) (lf 13691240524) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 8634112154473037873206) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 1130525565817438282) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884494345342271550) (lf 972878681561825336) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18143888236557) (lf 819740900531290140) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222612656) (lf 1117004866230616140) (lf 104466222612656) (lf 104466222612656)) (node (lf 794713) (lf 909801896486158344) (lf 794713) (lf 794713)) (lf 3375401)) (node (node (lf 125906229502117) (lf 963886874261880872) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 1080992561886003306) (lf 7047028805) (lf 7047028805)) (node (lf 57731139051561) (lf 738671707447132180) (lf 57731139051561) (lf 57731139051561)) (lf 3342681)))) (node (node (node (node (lf 155659) (lf 3178857) (lf 155659) (lf 155659)) (node (lf 126455045701766) (lf 1080992560946429992) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416455883) (lf 1103463281961631756) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177963) (lf 999880488116797460) (lf 16175177963) (lf 16175177963))) (node (node (lf 81000834017453136196747268) (lf 125355869110316) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686289) (lf 954862085505450036) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 1103483074781839396) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 8191327236412815376420) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 128657491050586) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405189058262908968) (lf 918844281589432392) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 122610379350219) (lf 666607518621007880) (lf 122610379350219) (lf 122610379350219)) (lf 3260681)) (node (node (lf 12819112095) (lf 1035913683048071196) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 1026938369496318038) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 7969660049559096819724) (lf 57731139018789) (lf 57731139018789)) (lf 3424567))) (node (node (node (lf 873787397950718084) (lf 3473779) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57728185999397) (lf 8412553061706957799468) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793849541) (lf 1130488178797658132) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856897103) (lf 855766399552307222) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1302673) (lf 112162400469046) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1035926878798266420) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1130522264866586662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 8781478932684030279718) (lf 16577781975) (lf 16577781975))) (node (node (lf 819742003734659206) (lf 136355146301546) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548475) (lf 8855464086054305038408) (lf 1548475) (lf 1548475)) (node (lf 14832803997) (lf 738665110377365512) (lf 14832803997) (lf 14832803997)) (lf 3195157)) (node (node (lf 88521290514576) (lf 810742494416699432) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840311429) (lf 8855473103149164445786) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 738667311682322444) (lf 57731273252903) (lf 57731273252903)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 126450682626059) (lf 10000375941) (lf 10000375941)) (node (lf 15704998050) (lf 981879283209945132) (lf 15704998050) (lf 15704998050)) (node (lf 7449731147) (lf 1130507970141470742) (lf 7449731147) (lf 7449731147)) (node (lf 131957436268750) (lf 6494001599448057430048) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 401425) (lf 116561655005256) (lf 401425) (lf 401425)) (node (lf 9002857885867424645268) (lf 981884780768084022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 1130511271360757822) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056429) (lf 8191327243009885143088) (lf 2056429) (lf 2056429))) (node (node (lf 102814874558611) (lf 6641602571436743295004) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 1026932871938179148) (lf 12819325111) (lf 12819325111)) (node (lf 122610177982670) (lf 792708305905909768) (lf 122610177982670) (lf 122610177982670)) (lf 3522845)) (node (node (lf 55528894275619) (lf 918834384642424872) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 1117024657037197408) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 693635711173345300) (lf 57731273498665) (lf 57731273498665)) (lf 3244369))) (node (node (node (lf 1188989886728896521) (lf 126454307012636) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 130303739076749) (lf 8412535051706494795828) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473472877428752) (lf 137999044902938) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 811059) (lf 8781397866791225835556) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1053942376819408950) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987481672) (lf 1130534363252768862) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 991345) (lf 104460584534078) (lf 991345) (lf 991345))) (node (node (lf 1279038238836817932) (lf 900805693824106524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103366442483872) (lf 981901273442500692) (lf 103366442483872) (lf 103366442483872)) (node (lf 7181475939) (lf 1071931485487415304) (lf 7181475939) (lf 7181475939)) (lf 3457325)) (node (node (lf 1026919682631049378) (lf 117654187327528) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047159881) (lf 1130484879457419272) (lf 7047159881) (lf 7047159881)) (node (lf 66527500509225) (lf 6494001592850987663380) (lf 66527500509225) (lf 66527500509225)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 136347898544168) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314768067) (lf 1103469879031496716) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177957) (lf 7010501420816051503126) (lf 16175177957) (lf 16175177957))) (node (node (lf 112710479093893) (lf 11543756844) (lf 112710479093893) (lf 112710479093893)) (node (lf 131953275011216) (lf 1026919677798645812) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531270608053633044) (lf 1130514568150859812) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007269) (lf 6789194543922755797030) (lf 2007269) (lf 2007269))) (node (node (lf 954862087519248530) (lf 15435874400) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622837) (lf 954873080621727816) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 675614715594063880) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 14966579355) (lf 85770363469852) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 117656200675414) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603336999258325028) (lf 6051225687487578062860) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 918828888426643500) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 1103486372243030036) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833839) (lf 7231844337501482516506) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695903) (lf 12214599734) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 1116991672091082804) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1130507971886301232) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032793) (lf 7969876236634862157862) (lf 8121032793) (lf 8121032793))) (node (node (lf 7896026205551422750854) (lf 16644030584) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548469) (lf 8855473093253559795784) (lf 1548469) (lf 1548469)) (node (lf 53332690034775) (lf 8781388844198808289288) (lf 53332690034775) (lf 53332690034775)) (lf 3162391)) (node (node (lf 3422871587) (lf 918828887084204072) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 1080983765792981082) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 7231952416195958210572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 136348502524000) (lf 13221666949) (lf 13221666949)) (node (lf 164929764360204) (lf 1035922479141093420) (lf 164929764360204) (lf 164929764360204)) (node (lf 14966972619) (lf 137998776467478) (lf 14966972619) (lf 14966972619)) (node (lf 7584211049) (lf 828750299346173984) (lf 7584211049) (lf 7584211049))) (node (node (lf 10805715081) (lf 136352864600136) (lf 10805715081) (lf 10805715081)) (node (lf 31339772698647) (lf 981884782781349942) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 138001460822078) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 855785091249979448) (lf 1941725) (lf 1941725))) (node (node (lf 120409073868947) (lf 774704906270769180) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819341489) (lf 112158642536524) (lf 12819341489) (lf 12819341489)) (node (lf 122609909481630) (lf 828737102924939272) (lf 122609909481630) (lf 122609909481630)) (lf 3277089)) (node (node (lf 55528894341157) (lf 100064014286888) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 9150621013826612281444) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 6125039689778361270292) (lf 66527500755017) (lf 66527500755017)) (lf 3424597))) (node (node (node (lf 109960357789828) (lf 11543085096) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449485359) (lf 7822320306140008218676) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1130494776672829472) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 792723701350400036) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 14228111444) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 918836587021303866) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026697) (lf 5903588682303826657288) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162371) (lf 999906876395864132) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 918820092333621276) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1080980466318442580) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1071931485487693832) (lf 15504023779) (lf 15504023779)) (lf 3244337)) (node (node (lf 1026919682631049348) (lf 125351037239336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502109321) (lf 1130491476527284232) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487591464) (lf 7969741118750436147220) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 7527082324569524437036) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173263995074) (lf 1130500272888872972) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906676909) (lf 8191102048734865047574) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 117659824472116) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187619) (lf 1116991671688233012) (lf 3557187619) (lf 3557187619)) (node (lf 121510330785989) (lf 1130534359360454692) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 792724800862027814) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1032288) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 963880279876485192) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 693629116385280008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326221)) (node (node (lf 8191210140627843104918) (lf 8634112140179386712092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 1026940568519573594) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260036) (lf 7969687071156861091852) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 89464347826477860678565896) (lf 954857685445673004) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1062970472097415308) (lf 1130525562193559572) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110621361578709332299202606) (lf 747682207518474266) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214731789) (lf 131953610063926) (lf 2214731789) (lf 2214731789)) (node (lf 11363446580124630417428) (lf 918834385984782390) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 65426780905495) (lf 138000521297968) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905708437720) (lf 909818391173873702) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 50031738707987) (lf 900805692213231644) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685058205) (lf 9150666034429723279432) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451415) (lf 7231871349203642138632) (lf 69825364451415) (lf 69825364451415)) (lf 3293463)) (node (node (lf 12013838499) (lf 94566456066088) (lf 12013838499) (lf 12013838499)) (node (lf 47833655337027) (lf 1117018059967332448) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108016365720846502) (lf 8191237151226128269324) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342667))) (node (node (node (lf 1368199) (lf 94568469331996) (lf 1368199) (lf 1368199)) (node (lf 11611185293) (lf 9150611975841031946284) (lf 11611185293) (lf 11611185293)) (node (lf 7583948873) (lf 1130494776270176282) (lf 7583948873) (lf 7583948873)) (node (lf 132507192107185) (lf 6494001601647080685604) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 125358016593996) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 100064014630966) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 138002265882694) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523735135) (lf 8781532985775163473976) (lf 8523735135) (lf 8523735135))) (node (node (lf 981886983818403986) (lf 8412526031313100505116) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819243169) (lf 8855473095452583051340) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 882780298453483528) (lf 53332690018337) (lf 53332690018337)) (lf 3162407)) (node (node (lf 99517413499043) (lf 1080973869248479272) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745223) (lf 9150666049822886068324) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454227529) (lf 6125057704176870785044) (lf 62129454227529) (lf 62129454227529)) (lf 3359063))) (node (node (node (lf 221195) (lf 15301640232) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 918833286473154612) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 137999447277600) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 7969849213937586257956) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931262867980292) (lf 126458199326806) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 1116994970223116346) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006221000) (lf 630578721601978376) (lf 136354006221000) (lf 136354006221000)) (node (lf 3252619) (lf 130849266532422) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682637) (lf 8855392004271011168284) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 1035944470984310868) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 6051198665889813790732) (lf 15772475619) (lf 15772475619)) (lf 3375413)) (node (node (lf 56628540153895) (lf 1035953265466703912) (lf 56628540153895) (lf 56628540153895)) (node (lf 118760746287240) (lf 1130504670667014152) (lf 118760746287240) (lf 118760746287240)) (node (lf 199018987479114) (lf 792714905257377812) (lf 199018987479114) (lf 199018987479114)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 10847144912193109418018) (lf 1080990361923141672) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99739700883462732043010058) (lf 1130525561388253192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 909808495569223700) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000833945388945089052676) (lf 100067101294636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 954862083492184116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 1130534359092019232) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 972867685371658276) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 14630518874) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 8855491099955487916090) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275530) (lf 6493920521460625080328) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178761)) (node (node (lf 8117414157133615890572) (lf 8486484144393913319452) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 8412697199984778100822) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 7231790286609372577804) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 8412535047308448284716) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 1130525561656688652) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 828744801788035094) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647215) (lf 131953475846196) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 1026919679543509044) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1130511269750145062) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 7969822193439333613606) (lf 16712130791) (lf 16712130791))) (node (node (lf 152837888065559) (lf 131956831289446) (lf 152837888065559) (lf 152837888065559)) (node (lf 12819325083) (lf 1117002666804510792) (lf 12819325083) (lf 12819325083)) (node (lf 14832853197) (lf 6125057697579801018376) (lf 14832853197) (lf 14832853197)) (lf 3293455)) (node (node (lf 158336117121040) (lf 9150666010240467468316) (lf 158336117121040) (lf 158336117121040)) (node (lf 125907571875973) (lf 119855223930970) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 7969714092754625363980) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 786443) (lf 10000343173) (lf 10000343173)) (node (lf 15704883362) (lf 8412679162496524402732) (lf 15704883362) (lf 15704883362)) (node (lf 909391) (lf 1130494776001740822) (lf 909391) (lf 909391)) (node (lf 131407411994831) (lf 7969732118148251156512) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 139273) (lf 128655343566906) (lf 139273) (lf 139273)) (node (lf 9002857885867424759972) (lf 954863185017077814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 1130525564609478712) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056427) (lf 828759095439196208) (lf 2056427) (lf 2056427))) (node (node (lf 87421711769747) (lf 1026906483658653724) (lf 87421711769747) (lf 87421711769747)) (node (lf 1432179320012849198) (lf 963882476886474828) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 12913288357382577635406) (lf 8781397851398063046664) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3277083)) (node (node (lf 1466531) (lf 1080962874132037672) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 1080992560946430048) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129454243941) (lf 6051225691885624573972) (lf 62129454243941) (lf 62129454243941)) (lf 3539277))) (node (node (node (lf 1188989885118226436) (lf 119857237147676) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 97318390243469) (lf 1116987274044571692) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510157841) (lf 137999044624410) (lf 6510157841) (lf 6510157841)) (node (lf 974931) (lf 7969741127546529169444) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 8855473083357955145782) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 1130534361910591562) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040505) (lf 999900279326097464) (lf 1040505) (lf 1040505))) (node (node (lf 15944730714125) (lf 8486322014807327686684) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222612640) (lf 963886874932985940) (lf 104466222612640) (lf 104466222612640)) (node (lf 6510288929) (lf 972852292208869384) (lf 6510288929) (lf 6510288929)) (lf 3408169)) (node (node (lf 125905692565637) (lf 116554675683368) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899512329) (lf 1117021358905032810) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642313) (lf 7969732111551181389844) (lf 66528037642313) (lf 66528037642313)) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 128651317035048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 1130484879725854732) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726117) (lf 6125057705276382412822) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 963869282746941492) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 1130504672546062372) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 972867686445547556) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283269) (lf 131956025983066) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 8486421118188385828936) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 6051207670890045292552) (lf 122610379350171) (lf 122610379350171)) (lf 3293449)) (node (node (lf 14966595743) (lf 1053928081825988636) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 1035945568885276758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339076) (lf 8191020978444014092300) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3277113))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 900814489917128748) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 1103469879568367636) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 82470351978518) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695889) (lf 116560447045686) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1053941277307781172) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834291348) (lf 1130525563401519142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 8191210143922015158310) (lf 16577781943) (lf 16577781943))) (node (node (lf 963857191810515078) (lf 15704506474) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685107381) (lf 9150611991234194735176) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 7969732104954111623176) (lf 14832738461) (lf 14832738461)) (lf 3227925)) (node (node (lf 1335331) (lf 819749693805658152) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 1035947769519194202) (lf 125908377182341) (lf 125908377182341)) (node (lf 65428391780423) (lf 6789149493632830849036) (lf 65428391780423) (lf 65428391780423)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 119855828156506) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8634058105779951190060) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 137998776188950) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235982) (lf 6789149504627947126816) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9731940489) (lf 117661166649416) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 8486484158687564480566) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101206) (lf 138001460543550) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2056413) (lf 972874283515314224) (lf 2056413) (lf 2056413))) (node (node (lf 120407060603027) (lf 774704904257503260) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 1035940071327137868) (lf 12819325087) (lf 12819325087)) (node (lf 1004422578034032798) (lf 7969786148149640167432) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178785)) (node (node (lf 29140078370853) (lf 100062001020968) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 131949851967584) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 7969687075554907602964) (lf 66528037642343) (lf 66528037642343)) (lf 3260753))) (node (node (node (lf 79174032212100) (lf 131951865233436) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488437388) (lf 8486322028001467220020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716473472877395984) (lf 1130534358689366042) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 679987) (lf 6789194542823244169252) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 128657088397396) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1080963974583681078) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 138004682096744) (lf 119311441764553) (lf 119311441764553)) (node (lf 991329) (lf 972885277557702724) (lf 991329) (lf 991329))) (node (node (lf 1279039888305586188) (lf 8486403079600620503068) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 1026937269984690260) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 8191327221019652587528) (lf 6778806339) (lf 6778806339)) (lf 3522861)) (node (node (lf 1026915284114751620) (lf 117656200593448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286921) (lf 1130485978969063432) (lf 5973286921) (lf 5973286921)) (node (lf 108807751488355205487820872) (lf 6789149498030877360148) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162463)))) (node (node (node (node (lf 548899) (lf 3506539) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 6715425585324827770924) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300482) (lf 1130491476795719692) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175177933) (lf 7969732112650693017622) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 1035926877187604532) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 1103503965503078436) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007253) (lf 7010555472807673069606) (lf 2007253) (lf 2007253))) (node (node (lf 954862087049461892) (lf 15704342624) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136351858475188) (lf 8043744296414825070664) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610245001371) (lf 675614717875765256) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 12819095703) (lf 8486529180390187106332) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 1026938371241181270) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727093284) (lf 6125012663782550487052) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244351))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 8855355984270085161004) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793800333) (lf 1130507970007253012) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567834702) (lf 720660607472500762) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 113260302041222) (lf 125356540198966) (lf 113260302041222) (lf 113260302041222)) (node (lf 31339638464533) (lf 8486340043499488362550) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 138000521019440) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032761) (lf 972868784883286054) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269787) (lf 774704900767809564) (lf 1269787) (lf 1269787)) (node (lf 1548461) (lf 9150620998433449492552) (lf 1548461) (lf 1548461)) (node (lf 69825498701915) (lf 6494001586253917896712) (lf 69825498701915) (lf 69825498701915)) (lf 3211543)) (node (node (lf 6644097059) (lf 954857684640038952) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 1035953265466703968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 7453313345080875483148) (lf 131407143526567) (lf 131407143526567)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 9060728928) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 1053936877919010860) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714443) (lf 1130534358420930582) (lf 16040714443) (lf 16040714443)) (node (lf 7584210993) (lf 87967910117408) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879456905) (lf 13422805064) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 1026920777310273590) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1130534361105285182) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941693) (lf 7453367412465659838520) (lf 1941693) (lf 1941693))) (node (node (lf 837756402579759250) (lf 6715425576528734748700) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819341473) (lf 8855464088253328293964) (lf 12819341473) (lf 12819341473)) (node (lf 1004422578034032798) (lf 828737105206640648) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326241)) (node (node (lf 88253503491431971867082756) (lf 109957605818408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 1035953267077333092) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 7231844334202947633172) (lf 66527500754985) (lf 66527500754985)) (lf 3473749))) (node (node (node (lf 109960827576454) (lf 12080021544) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243495) (lf 900818887963639860) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1130500274231050272) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7010591500505180471332) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 119861129461846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 7896161328929044070458) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374647496) (lf 6051162634893771505672) (lf 119311374647496) (lf 119311374647496)) (node (lf 3187075) (lf 118754235842630) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 8633995046589074866204) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 1117009263874277460) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 5534689831825006821388) (lf 15772459235) (lf 15772459235)) (lf 3260721)) (node (node (lf 1368103) (lf 126450683084840) (lf 1368103) (lf 1368103)) (node (lf 14497161412) (lf 1130493675550572552) (lf 14497161412) (lf 14497161412)) (node (lf 1925227) (lf 8191102047635353419796) (lf 1925227) (lf 1925227)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 810742497369554988) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398212802) (lf 1130507969470382092) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906480301) (lf 747680008495218710) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828892453732493) (lf 12080382004) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3959873587) (lf 98964503003188) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 1130500274633703462) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800631) (lf 7010591501604692099110) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (node (lf 172627285393434) (lf 981894676372734024) (lf 172627285393434) (lf 172627285393434)) (node (lf 9224371956933029609626) (lf 6051252706886319079432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162383)) (node (node (lf 1318945) (lf 8855473069064303984668) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1035947767908532314) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260004) (lf 6051252709085342334988) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 12550774947) (lf 8412670155297269645356) (lf 12550774947) (lf 12550774947)) (node (lf 1695823) (lf 1130534358286712852) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 828747000811290650) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473613) (lf 12214845494) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 8486421108292781178934) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 1130534360165761072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437688) (lf 8191327237512327004198) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10404224881745549475850) (lf 918820090991149084) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12684992669) (lf 1080973870188331080) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664186958) (lf 747672309632122888) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3326231)) (node (node (lf 15235063971) (lf 819754091852234792) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 125352782102624) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857387704486) (lf 882782499758440460) (lf 130857387704486) (lf 130857387704486)) (lf 3375437))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 1026915281496997932) (lf 15906218149) (lf 15906218149)) (node (lf 6510190665) (lf 1130500273828397082) (lf 6510190665) (lf 6510190665)) (node (lf 16175186156) (lf 6789149506826970382372) (lf 16175186156) (lf 16175186156))) (node (node (lf 1543675923) (lf 126457528238156) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 138003608223814) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523735103) (lf 999900278654812216) (lf 8523735103) (lf 8523735103))) (node (node (lf 981886983952621714) (lf 8486313007608072929308) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685090993) (lf 1035940072937799756) (lf 12685090993) (lf 12685090993)) (node (lf 794719) (lf 7969876220142187741192) (lf 794719) (lf 794719)) (lf 3227943)) (node (node (lf 125905692565667) (lf 1117002666804314152) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 1080989263351119972) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227497) (lf 6789140490831622602772) (lf 62129454227497) (lf 62129454227497)) (lf 3490135))) (node (node (node (lf 614411) (lf 16107044904) (lf 614411) (lf 614411)) (node (lf 26941189365801) (lf 8412634130898297126964) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 1130514567882424352) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 7453367401470543560740) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 128657222615126) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 102263037886522) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006204616) (lf 5682263782215928414216) (lf 136354006204616) (lf 136354006204616)) (node (lf 3285391) (lf 999917871512141912) (lf 3285391) (lf 3285391))) (node (node (lf 6936696433977169445004) (lf 9150539909450900865052) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 1053958869493825620) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (lf 3391797)) (node (node (lf 10846928735012546469922) (lf 1080989262411497512) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1663051) (lf 1130507969201946632) (lf 1663051) (lf 1663051)) (node (lf 199018786078794) (lf 7231952420594004721684) (lf 199018786078794) (lf 199018786078794)) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 1117019159478976552) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 137997836943368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772442827) (lf 8191327227616722354196) (lf 15772442827) (lf 15772442827))) (node (node (lf 81000834017446539126980612) (lf 116559775957036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 8412670159695316156468) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 1130494776941264932) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 90166933372964) (lf 2056371) (lf 2056371))) (node (node (lf 99516339626117) (lf 125358956118106) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136297) (lf 1053944575842664506) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275482) (lf 7969660047360073564168) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211529)) (node (node (lf 10805829787) (lf 981870489130188828) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 8486484176279750525014) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 666609715362562060) (lf 1876069) (lf 1876069)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 8855256905078282829868) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167947789) (lf 1130534357749841932) (lf 5167947789) (lf 5167947789)) (node (lf 62129856929871) (lf 8781478923887937257494) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1216014783430656010) (lf 136351522422836) (lf 1216014783430656010) (lf 1216014783430656010)) (node (lf 12550856883) (lf 8634112153373526245428) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406036) (lf 137999849930790) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130775) (lf 8191183122324250886182) (lf 16712130775) (lf 16712130775))) (node (node (lf 1252047979033059346) (lf 15436071014) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12550824091) (lf 109959619280968) (lf 12550824091) (lf 12550824091)) (node (lf 14832853149) (lf 6493992579054663139336) (lf 14832853149) (lf 14832853149)) (lf 3326223)) (node (node (lf 10805829789) (lf 1080949680932519964) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 1026940570264436826) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 6125057699778824273932) (lf 61029942616135) (lf 61029942616135)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 1106046) (lf 11074084997) (lf 11074084997)) (node (lf 15704998060) (lf 8634040091381441675308) (lf 15704998060) (lf 15704998060)) (node (lf 5302214727) (lf 1130500273559961622) (lf 5302214727) (lf 5302214727)) (node (lf 131957436268774) (lf 8191093047033168429088) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3288604689) (lf 12483280954) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 963870382258569270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568621101266) (lf 138001058168888) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056411) (lf 855780693203468336) (lf 2056411) (lf 2056411))) (node (node (lf 102815008792731) (lf 1080949679992406044) (lf 102815008792731) (lf 102815008792731)) (node (lf 1432213954964701230) (lf 963882478899740748) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 122610245099727) (lf 6789194527430081380360) (lf 122610245099727) (lf 122610245099727)) (lf 3326235)) (node (node (lf 1859747) (lf 1116991671687872552) (lf 1859747) (lf 1859747)) (node (lf 12027736550504854519879) (lf 1117021358502264928) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 66527500755045) (lf 6125012668180596998164) (lf 66527500755045) (lf 66527500755045)) (lf 3178833))) (node (node (node (lf 9740205152083120300036) (lf 10469769244) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 130304007577765) (lf 7527091336166825705524) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644405983100600336) (lf 1130514567479771162) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 974899) (lf 8191102056431446442020) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 14227865684) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1035927978309894198) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210438565960) (lf 134705073422430) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1040497) (lf 8781650079365475319864) (lf 1040497) (lf 1040497))) (node (node (lf 18143888187405) (lf 819740902544556060) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222547104) (lf 8855401042256591503444) (lf 104466222547104) (lf 104466222547104)) (node (lf 794657) (lf 999873890375745544) (lf 794657) (lf 794657)) (lf 3457321)) (node (node (lf 125906229436549) (lf 1026937269984591912) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 1117024657439916144) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 8191093040436098662420) (lf 66528037642281) (lf 66528037642281)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 1117024657037197352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 1130485979237498892) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726093) (lf 6493992586751244533782) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479126669) (lf 128654404042796) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 981883681256456244) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522516036) (lf 1130507971080994852) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9224480056518695862450) (lf 999889284209819684) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810733704834072708) (lf 14630764634) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 918844283602698312) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733373595) (lf 6124994647185017716744) (lf 121510733373595) (lf 121510733373595)) (lf 3326217)) (node (node (lf 10671579287) (lf 1080949679992864796) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 1080981565830070358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339044) (lf 666609717644263436) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 8633977040986658373676) (lf 31339370061833) (lf 31339370061833)) (node (lf 112713566560397) (lf 1103473178103300116) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 6051252716781923729434) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302663) (lf 117659958689846) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 9150666023434607001652) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 137999850209318) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 855775195645329446) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 136355548954736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685107373) (lf 1026930674659786824) (lf 12685107373) (lf 12685107373)) (node (lf 995415378645057692) (lf 8191093033839028895752) (lf 995415378645057692) (lf 995415378645057692)) (lf 3277077)) (node (node (lf 2617548835) (lf 837764092583575592) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 8855491117547673960538) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 747674510937079820) (lf 61029808136231) (lf 61029808136231)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 125353386082400) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 981879285223211052) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1130514567211335702) (lf 7449731143) (lf 7449731143)) (node (lf 131407344877774) (lf 747685506053357600) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10805715085) (lf 13422559304) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 8634058111277509328950) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951382) (lf 1130514569895690302) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056381) (lf 855785088968278072) (lf 2056381) (lf 2056381))) (node (node (lf 120409073885339) (lf 8412490002516081475612) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844192414) (lf 1053954470105055308) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610177982622) (lf 792708308187611144) (lf 122610177982622) (lf 122610177982622)) (lf 3211553)) (node (node (lf 55528357437477) (lf 1026920777309929512) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 136347898544224) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243913) (lf 693635713455046676) (lf 62129454243913) (lf 62129454243913)) (lf 3342673))) (node (node (node (lf 900799099506311300) (lf 136349911810076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 819754096684089396) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1103472079396962336) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 792723699068698660) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 131955623329876) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 8486421110491804434490) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043093) (lf 5460866824533992112136) (lf 136903762043093) (lf 136903762043093)) (node (lf 925793) (lf 107759119417412) (lf 925793) (lf 925793))) (node (node (lf 88521223397525) (lf 9150485866255372320796) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 1035944469373648980) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 972852293282758664) (lf 7181492323) (lf 7181492323)) (lf 3178801)) (node (node (lf 1026919682161262724) (lf 119853210615848) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028745) (lf 1130488177992351752) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 7231871355800711905300) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211615)))) (node (node (node (node (lf 9518817198302440800260) (lf 3539307) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 57727112241189) (lf 6862999537914772619308) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228418) (lf 1130493675819008012) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175177901) (lf 6494001593950499291158) (lf 16175177901) (lf 16175177901))) (node (node (lf 774704907479523460) (lf 102266661453876) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3691421747) (lf 1053941275965521972) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1130525563267301412) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007221) (lf 792724798580326438) (lf 2007221) (lf 2007221))) (node (node (lf 7822230220957683957892) (lf 16107044960) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 963880277863219272) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 5903651732698609958920) (lf 120410684874907) (lf 120410684874907)) (lf 3260685)) (node (node (lf 14966579351) (lf 8855464061865049227292) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1035945570495938646) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497681093) (lf 7231817308207136849932) (lf 130307497681093) (lf 130307497681093)) (lf 3277119))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826477860678582308) (lf 918828890439909420) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 130305886822541) (lf 134700107087892) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 7969714100451206758426) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869924) (lf 8855274924974350483510) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 47834326425623) (lf 1130514568956166192) (lf 47834326425623) (lf 47834326425623)) (node (lf 66527500640313) (lf 999890383050162214) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50029725442067) (lf 810733698323644444) (lf 50029725442067) (lf 50029725442067)) (node (lf 1548445) (lf 1035937873914544200) (lf 1548445) (lf 1548445)) (node (lf 53332690001999) (lf 6789149491433807593480) (lf 53332690001999) (lf 53332690001999)) (lf 3227927)) (node (node (lf 11208532131) (lf 94564442800168) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1053967664244621408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 828739304229896204) (lf 135805726941351) (lf 135805726941351)) (lf 3244363))) (node (node (node (lf 1122439) (lf 126452293746699) (lf 1122439) (lf 1122439)) (node (lf 11879686309) (lf 1116987273641721900) (lf 11879686309) (lf 11879686309)) (node (lf 16040845519) (lf 1130491477735243802) (lf 16040845519) (lf 16040845519)) (node (lf 925801) (lf 972865487422292000) (lf 925801) (lf 925801))) (node (node (lf 11879587985) (lf 117661435084876) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 1035927976699232310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 1130525565414785092) (lf 66526426882133) (lf 66526426882133)) (node (lf 1810621) (lf 8191237175415384080440) (lf 1810621) (lf 1810621))) (node (node (lf 981871590655615122) (lf 8043591149838238384156) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819308721) (lf 9150611993433217990732) (lf 12819308721) (lf 12819308721)) (node (lf 6510338137) (lf 855758700689211400) (lf 6510338137) (lf 6510338137)) (lf 3178789)) (node (node (lf 88255274378863047984037892) (lf 1026930672914726952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 9150639028225121796196) (lf 7047028807) (lf 7047028807)) (node (lf 57731273269289) (lf 720657308937617428) (lf 57731273269289) (lf 57731273269289)) (lf 3490133))) (node (node (node (lf 109960827576452) (lf 14362001448) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 900818889976905780) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 1130504672277626912) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 8191183121224739258404) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 14362083414) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 954865382027067450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221012) (lf 6124949611188743929864) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195139) (lf 122052770775110) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 918820094346887196) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 116556689047636) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 5682263784414951669772) (lf 15369789635) (lf 15369789635)) (lf 3309873)) (node (node (lf 30239321546787) (lf 128649974775848) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490487432) (lf 1130494775062216712) (lf 13490487432) (lf 13490487432)) (node (lf 1630363545429098570) (lf 747678908983590932) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 8412526040109193527340) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 137998105100300) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 792716002487304214) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828892453707908) (lf 125356405981236) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 8486529193584326639668) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237781) (lf 1103483074916057126) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 7231952430489609371686) (lf 7986798679) (lf 7986798679))) (node (node (lf 152835740327954) (lf 131956697071716) (lf 152835740327954) (lf 152835740327954)) (node (lf 12819341499) (lf 981894678385999944) (lf 12819341499) (lf 12819341499)) (node (lf 9224362949183415074970) (lf 6125039683181291503624) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211535)) (node (node (lf 158331889221648) (lf 1035913684658733084) (lf 158331889221648) (lf 158331889221648)) (node (lf 112713432342661) (lf 1053962166686449754) (lf 112713432342661) (lf 112713432342661)) (node (lf 1099004218327990436) (lf 6125039685380314759180) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3178881) (lf 4630683653) (lf 4630683653)) (node (lf 15772115117) (lf 8855392013067104190508) (lf 15772115117) (lf 15772115117)) (node (lf 647243) (lf 1130488178931875862) (lf 647243) (lf 647243)) (node (lf 132507192090855) (lf 84669375234074) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 139277) (lf 116560715481146) (lf 139277) (lf 139277)) (node (lf 1387139475112755220) (lf 8855355989767643299894) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653084887) (lf 1130507972423172152) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521802424) (lf 972868785957175334) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404368996933625331722) (lf 954848888546983964) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564735) (lf 1117002667207360584) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756520526) (lf 7969741112153366380552) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3162395)) (node (node (lf 1368227) (lf 900818886352863272) (lf 1368227) (lf 1368227)) (node (lf 56630687883331) (lf 1053968763756265568) (lf 56630687883331) (lf 56630687883331)) (node (lf 135255434215590) (lf 76972793839628) (lf 135255434215590) (lf 135255434215590)) (lf 3440973))) (node (node (node (lf 40134925950981) (lf 102265050841116) (lf 40134925950981) (lf 40134925950981)) (node (lf 12684992653) (lf 1035922480751755308) (lf 12684992653) (lf 12684992653)) (node (lf 7583932489) (lf 1130504671874973722) (lf 7583932489) (lf 7583932489)) (node (lf 132507124990128) (lf 7010510435711887654948) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812111379) (lf 131955086458956) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 8855464076158700388406) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 16845176902) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523604031) (lf 101162049650744) (lf 8523604031) (lf 8523604031))) (node (node (lf 1286173) (lf 9150395794262824747036) (lf 1286173) (lf 1286173)) (node (lf 12685025441) (lf 9150639015030982262860) (lf 12685025441) (lf 12685025441)) (node (lf 6510338081) (lf 8191237149027105013768) (lf 6510338081) (lf 6510338081)) (lf 3260711)) (node (node (lf 125906229436579) (lf 109959619084328) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 1117018060370149476) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 7010501419716539875348) (lf 66527500738633) (lf 66527500738633)) (lf 3178841))) (node (node (node (lf 1155085) (lf 16643981352) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 8486421107193269551156) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698602707) (lf 1130525562998865952) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 7969876235535350530084) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645083369476) (lf 131955757547606) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 8634112156672061128762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 5903624711100845686792) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1071975465952804952) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 954848891365916700) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 1080980467258097748) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331)) (lf 3424565)) (node (node (lf 10847144907794660253730) (lf 1117018059967332392) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 50032947060803) (lf 137997836664840) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098570) (lf 828743699994705940) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 100066766635142) (lf 126452293746728) (lf 100066766635142) (lf 100066766635142)) (node (lf 99740291233317385788735498) (lf 1130534357481406472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498250) (lf 972858890352525332) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 81000834017453136398098442) (lf 11543511084) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11216124826914660876304) (lf 8486457135990288580660) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1744981) (lf 1130500274499485732) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 8191264186018032074788) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 126458467762266) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279119913) (lf 1080966173606936634) (lf 66524279119913) (lf 66524279119913)) (node (lf 1558295504352788506) (lf 8191020976244990836744) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227913)) (node (node (lf 10805829783) (lf 1026906483659112476) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 8855419057754612645974) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264581) (lf 7453151215494289850380) (lf 57731139264581) (lf 57731139264581)) (lf 3408183))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 31338833158153) (lf 819749698637578284) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495237412451287052) (lf 1130485979774369812) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574823) (lf 8191210135125922136086) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187975) (lf 12080627764) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 9150620987438333214772) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 1130514568285077542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 828753597881057318) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782210711) (lf 131957099724906) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150620029082) (lf 8486529204579442917448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 6789140484234552836104) (lf 14832804045) (lf 14832804045)) (lf 3178773)) (node (node (lf 10805813393) (lf 1116978477951549468) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289221) (lf 8634112174264247173210) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 8191093036038052151308) (lf 61029942616103) (lf 61029942616103)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 1032203) (lf 13221568645) (lf 13221568645)) (node (lf 128655344107682) (lf 963864886713696300) (lf 128655344107682) (lf 128655344107682)) (node (lf 6375989323) (lf 1130504671606538262) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317913796814) (lf 738678306798600224) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 270353) (lf 112163608428616) (lf 270353) (lf 270353)) (node (lf 9002857884217955877012) (lf 963870384271835190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917878962176150) (lf 1130534360702631992) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056379) (lf 999895880608301104) (lf 2056379) (lf 2056379))) (node (node (lf 120407194837147) (lf 85770363011100) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432213954964668462) (lf 981896875395989580) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 122610245099679) (lf 7010555456314998652936) (lf 122610245099679) (lf 122610245099679)) (lf 3490077)) (node (node (lf 1351717) (lf 98964502642728) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511682) (lf 128651317035104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273498697) (lf 7231817312605183361044) (lf 57731273498697) (lf 57731273498697)) (lf 3211601))) (node (node (node (lf 1188989886728839172) (lf 125354795368476) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 130304007577741) (lf 819754094670823476) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716463577138528272) (lf 1130525562596212762) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 811091) (lf 747687705076613156) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 8855491097756464660534) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987498056) (lf 138003608305758) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1040481) (lf 1071957873766760504) (lf 1040481) (lf 1040481))) (node (node (lf 1279039888305635348) (lf 837755299040804892) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104465954111648) (lf 963886876946251860) (lf 104465954111648) (lf 104465954111648)) (node (lf 6913040483) (lf 74773770584072) (lf 6913040483) (lf 6913040483)) (lf 3375405)) (node (node (lf 810742502000967812) (lf 116556688949288) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 1130480481410842632) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 738671709728833556) (lf 62129453998121) (lf 62129453998121)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 131949851967528) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314800843) (lf 1130488178260787212) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726061) (lf 6789140491931134230550) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552868493) (lf 136350985551916) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 8634058110177997701172) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257522515988) (lf 137999715713060) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2040053) (lf 1071946878650482724) (lf 2040053) (lf 2040053))) (node (node (lf 954848892909928580) (lf 15301640288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 954873078608461896) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 6493929528659879837704) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 12819095707) (lf 1116978477548699676) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 1117010363385905238) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134550210374361710628) (lf 8781316788803793485836) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 900814491930394668) (lf 57728186064937) (lf 57728186064937)) (node (lf 121509793849485) (lf 1130494775867523092) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324327) (lf 6125039693076896153626) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695879) (lf 119858981978166) (lf 1695879) (lf 1695879)) (node (lf 6863008549520194945170) (lf 1080962875072053300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 1130534359494672422) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 882796791127900198) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419851398) (lf 16107159664) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107357) (lf 8634112164368642523208) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 738665112659066888) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 3422855203) (lf 900814488306286632) (lf 3422855203) (lf 3422855203)) (node (lf 7822338331541218279556) (lf 1053962168028708954) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 792710507210866700) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 126450683084811) (lf 11074183301) (lf 11074183301)) (node (lf 164929965760548) (lf 1026915279752134700) (lf 164929965760548) (lf 164929965760548)) (node (lf 7449862223) (lf 1130525562327777302) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 792721502327144480) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 131954818023496) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 8855419040162426601526) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 1130525565012131902) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 8191210153817619808312) (lf 2007277) (lf 2007277))) (node (node (lf 120409073901723) (lf 8486276978811053899804) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341497) (lf 1117004865827766348) (lf 12819341497) (lf 12819341497)) (node (lf 122610177917086) (lf 7010591485112017682440) (lf 122610177917086) (lf 122610177917086)) (lf 3244321)) (node (node (lf 55528894308389) (lf 1035927976698888232) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259987013) (lf 8855473108646722584676) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243881) (lf 6051252713483388846100) (lf 62129454243881) (lf 62129454243881)) (lf 3375445))) (node (node (node (lf 900799099506311300) (lf 10470015004) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 837768493180338228) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1130493677161185312) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 7969786163542802956324) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 136353669906516) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 8633995063081749282874) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043081) (lf 5682227753418909384712) (lf 136903762043081) (lf 136903762043081)) (node (lf 1729451534196801632) (lf 972885278631592004) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 88521223397517) (lf 900805695837372444) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1053958868151566420) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 999873891047030792) (lf 6913024035) (lf 6913024035)) (lf 3211569)) (node (node (lf 8412526040113556504708) (lf 119855223881768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 1103469878763061256) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751456828358694338600) (lf 747678906701889556) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 7379508371979579588652) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173398221003) (lf 1130494775330652172) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906676941) (lf 6789149499130388987926) (lf 15906676941) (lf 15906676941))) (node (node (lf 918820095555379332) (lf 109963242962996) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3959857203) (lf 1080962874132398132) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 137999715991588) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 7969786164642314584102) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248516) (lf 16643981408) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 172627486793778) (lf 9150548940839411433544) (lf 172627486793778) (lf 172627486793778)) (node (lf 9224371956933029675210) (lf 693629114103578632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453)) (node (node (lf 14966841503) (lf 1026906485403975708) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1080981566769725526) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 693631313126834188) (lf 130307497435301) (lf 130307497435301)) (lf 3309887))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826474012186542088) (lf 7896161321232462676012) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1062970472097464460) (lf 1103503964429336596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110621361578709332567638062) (lf 6789149501329412243482) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1140957193) (lf 128655075131446) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869908) (lf 900819987475267638) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232641372183) (lf 1130525564072607792) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 91266445000742) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738724379) (lf 837755296490520604) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 1053952272424058952) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 7010510420318724866056) (lf 69825498701911) (lf 69825498701911)) (lf 3277079)) (node (node (lf 1351843) (lf 1035922479140667432) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167501956) (lf 1080989262411497568) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135255904018658) (lf 8781478918390379118604) (lf 135255904018658) (lf 135255904018658)) (lf 3260747))) (node (node (node (lf 1237127) (lf 136348502573176) (lf 1237127) (lf 1237127)) (node (lf 11879686285) (lf 94566456492076) (lf 11879686285) (lf 11879686285)) (node (lf 6510207049) (lf 1130493676758532122) (lf 6510207049) (lf 6510207049)) (node (lf 7584161841) (lf 999887085186564128) (lf 7584161841) (lf 7584161841))) (node (node (lf 792721505079361672) (lf 13690994764) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091763) (lf 1053942375477149750) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348809) (lf 1130534361507938372) (lf 53332287348809) (lf 53332287348809)) (node (lf 1126034063100707004) (lf 882806689014251576) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 981886983952629915) (lf 810733701276532764) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819308705) (lf 1026932873683042380) (lf 12819308705) (lf 12819308705)) (node (lf 6510338137) (lf 855758702970912776) (lf 6510338137) (lf 6510338137)) (lf 3195173)) (node (node (lf 88255274414891845003001860) (lf 1035937872303685672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528713) (lf 1053967665586847844) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642341) (lf 7969714097152671875092) (lf 66528037642341) (lf 66528037642341)) (lf 3539285))) (node (node (node (lf 106507) (lf 786472) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 7822338320538517733428) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 1130507970812559392) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 828752498369429540) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 125358687682646) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 1080966172667281466) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117012018962530504) (lf 630578719320277000) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227907) (lf 1071978764487606342) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638221) (lf 954848889352650780) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235326147) (lf 1026937271729553492) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 5903624713299868942348) (lf 15369789603) (lf 15369789603)) (lf 3326257)) (node (node (lf 30239724216359) (lf 8456503336) (lf 30239724216359) (lf 30239724216359)) (node (lf 14497161352) (lf 1130500272620437512) (lf 14497161352) (lf 14497161352)) (node (lf 199018987479138) (lf 7969786154746709934100) (lf 199018987479138) (lf 199018987479138)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 810742499382820908) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167996997) (lf 1130514566540247052) (lf 5167996997) (lf 5167996997)) (node (lf 1957999) (lf 8191147084731138834454) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 126455917625396) (lf 385041) (lf 385041)) (node (lf 12550840499) (lf 8855464075059188760628) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 1130504672680280102) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 828753595599355942) (lf 7986798647) (lf 7986798647))) (node (node (lf 152837887811602) (lf 15301853284) (lf 152837887811602) (lf 152837887811602)) (node (lf 12819325107) (lf 1026930672914923592) (lf 12819325107) (lf 12819325107)) (node (lf 9224371956382669815962) (lf 720650711867850760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244303)) (node (node (lf 1297089471455658000) (lf 8855491083462813499420) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 125908377215173) (lf 1080983764853325914) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 7231844329804901122060) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 1105960) (lf 4630814725) (lf 4630814725)) (node (lf 15772115107) (lf 954857687458938924) (lf 15772115107) (lf 15772115107)) (node (lf 647239) (lf 1130491477466808342) (lf 647239) (lf 647239)) (node (lf 132507192090831) (lf 6125057710773940551712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731785) (lf 12483035194) (lf 2214731785) (lf 2214731785)) (node (lf 101716973740197) (lf 918834387998048310) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 138001057890360) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 999890383721447462) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404369013426366930954) (lf 981870486713860124) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 34638576148527) (lf 954875277631717452) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932669026382) (lf 8191102041038283653128) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3195163)) (node (node (lf 12013854883) (lf 1026919677798285352) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512367419458) (lf 1117019159478976608) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135255904018598) (lf 972854492306014220) (lf 135255904018598) (lf 135255904018598)) (lf 3457357))) (node (node (node (lf 40134926016521) (lf 109961632350236) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906218125) (lf 9150638997438796218412) (lf 15906218125) (lf 15906218125)) (node (lf 7584096333) (lf 1130507970409906202) (lf 7584096333) (lf 7584096333)) (node (lf 16175186096) (lf 7231871364596804927524) (lf 16175186096) (lf 16175186096))) (node (node (lf 1812127763) (lf 136353133035596) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 1026920779055136822) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 138004682096710) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 1071957873766481976) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236565) (lf 810733703289798684) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416589985) (lf 1053954471447314508) (lf 12416589985) (lf 12416589985)) (node (lf 6510338081) (lf 882780300735184904) (lf 6510338081) (lf 6510338081)) (lf 3309863)) (node (node (lf 99517413499013) (lf 112158642372648) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973286981) (lf 9150666050922397696102) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 7231862348601457147924) (lf 66527500738601) (lf 66527500738601)) (lf 3227993))) (node (node (node (lf 42334217805837) (lf 1032232) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 9150503893848021368884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 134700912672800) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 8191237164420267802660) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 8855473085556978401338) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 6051198663690790535176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 1071978764487688286) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 963856088607408156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55530236715075) (lf 1117009264277127252) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442819) (lf 6789068428839538032652) (lf 15772442819) (lf 15772442819)) (lf 3473717)) (node (node (lf 10847144912192706764834) (lf 125352782102568) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 58829040083011) (lf 1130514566271811592) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411962059) (lf 828743702276407316) (lf 131407411962059) (lf 131407411962059)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p29965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x321281ac0cb206941ae0718fb6a0d302a47c8506780aa1b24361806b015641963308648a0c71b0c322864d0c9e10ec7f95061832e153a82fc6c70d8609141258fdaa0bb20bc3ad505b818202ec5f35057841e08645f950518e9e406e41787068df31b1c37c82dd83260b741a646f99fc2406c82886f8a0371b1c361807918b2063c80d5051816a03045fa805520ad1be67f08c431fbe416c13880a50e3e1be439a90510d8a047c2568549195612dc652505b889a329282cc0a51ffa049282bc0c101762fd47d28c16a0a3036406f9050a0ab0324052505390721e3266ec5a70b5a3372828cfb718b1413e058834ca09b03140608bf095cf1b0c5748ae70c4e2b82825c6c70d0a19e40c4835705f20d32824cca70b5a3362823c8350e21411662c90438b5a318a820c58d1f5719b47d587f8a07f189c3108baea07b012c04a4ffb9ff61d6a81dc623175540e60528083206f1c6c419870ea06b010404a50338c46267257ec6c70d862c043118afca0631b34365902f8082010c0c046f3805a1bf403281fd0e06004c37987a507813fbe224844d19b11bfe3d780a50dfe1c9237ec7590ebe1bcc37e87030f5a3fba816c71f014940ae052871b0e3e1bcc37c87030f523fbe7f78064a05302941e0871f204f20bc3d4502584b20912811c75f0fe61eb27cbcf9705014086379871b0149407e2288552a03b0dc425b83c6a0373df480cc0230491405e36386c3202b07ec809c1ab049140466638c72a01f248c497862f124d40367eb8f9ea0170184001811c9fe73fcc0524ff788863fda804c6f90e6a0472803c08104fe1c4441a876ea00b12b42a45003808601aa800c04300d93fe67fc80a49fff20bc39a4ffd8e6a3fee417871e9ff31c8479d811c9fef09c40648ff5814a194c7f9c72305063fc637e87749fdf001c1e04fed90661cc27f5c0611f2b02947ca87029fd31b341b44fe7896e04927f2c05905b6081a3a1c81b0e853f8e36680cd06d13f8636386c31fb93f7e36386c305663f760de82489fb3095c7cf4fd182ba0672159cfd919320acc7e88caf1fba084c7ef4fdd85663e7c7ee825719753f7e60380411e493f766578f9f04961b1c361824900463edc63580791fba03247ed4fdd8d8e1b0c124801f1fa210ec7c780b3032e33a27edc26d1f313f6615982591f3d3ec67d88758998f05bc7df4c3b90661d6239fc8350e7d0ace7cf8fd70d8e1b0c12a82490032008c0de8caf1f6e32647cf8fd706b21b34342867106aa331c1618211184a320c36686cb18d605fc0b089350566043461d4fd78d9a1b247eac6c70d863f527e8cf9f0d9a1b2436386c305123f447eac26b1fa706dc1244fd19f3e0a2465d8f8b0156092c36686c50d86023c06680cb082e0da46038ce305b601ec657826d04323e4a7e7c43d19c53f2e20e86c5085a337c66b836d07963f2c7e38ce89f9b20cc3d24fcb887e029438d871f0de61be43e287a908ca14c41df4fc9906a1c727e3c4510a9d3f1638e80a48f6f1d0c40d87b69f871d2c0cf4fa99f521c8a7e0cf950e953efe36386c502ad3ef6363834c9f771a1433c805700b20be47c64fb9819601aa7dbc18f1ef91bee070812888b30864062819d0e961d3c3a886f30df21bec38d87070ee60294034845905093ed639b881b0eb93ece08e80610e623ec641987029f5f1d347d6c8350e513eae41c88229f5307ec7d3c6fd0ebd3e96020806a9f471d7c05286fd0e453e8636386c51f353e7e36386c3048907c6362854e83d307a400c81f09f3b0fc40384f9b81d2056a7ccc27f1f2f02943b68f9590661c6a7c9c0c904fe1db4379871b014a10fc66f4f91809202527c7c44b19bd3e3636380ad06993e2e3638f8981520d327c3c0591f0b06d4103407180aa01c27c1c49f02253e0600d802703cd3dfe068806a9efb1b1c362815a9ef71a0433c85b887331a4c1cc852709453dc67b8878c838306fc0e0868c9ef31a3c27886b88ef720dc3bd4f778d3a0eec25d4f758d4e1a3c18786bc9ee706ec014478590721e127b8c8390ef13dbe238848e904f209c33647d190621f423f1c68f0d751c0638087e30a053db602781ea9ed71a3c35186bb06aa197a7b4c7cf1ecf20e43f14f658d1e1ae27b1c66d0fca20c441347d990721f627b0c6c7064e0aac1214f5f949e1b9c52d477d90621df27aec28f01653d6e23985049eb31a043398f0c9eaf0cd436b4f558d22166436884a29ea711bc2464f51836e090a7a7c05501a601aa7a6c0e102193d2e7a083d51ac53d26086802303d93d1e3ac88330ed93d1619986d69e8702ac05881a89e830fa41e98d6680db0154068806c9e7f001c001843f07a612cc1df811f1e7b1eac79dc81b0e6d3ce6195829f05853cde0c5854e9e6b02bc01441bb837206ec3464f338d4a1522798c2c102193cbe32d8f2d88aa02ca795c18b0a951afe35186be9e5303440c381a89e4f0344792c05500d53c8e0688f2180aa0fc403647eb90661faa78fc0e1021d1b0634786c09e3b0154069806e9e37119478cc7a5099720cc3e244c7899619f42634f1797fe13fc601454d831606a22a4c54d0162152278ac1e503ba00a2789c61b0d0619d4788c52b06761b5a787c6830cea3c3619a8f0b8a561b5a3fdc8370ff53c2607881549e0f1a1c33e82070b793c1623c847b005108360de820c9e0714c4780c4730a05) (ReplayFast.packedGroup 6 0xac01680310066306c6468cc9012a025c65c824b085a4274666821904da10f47cc50af87fe317c06f819b0232066405f86c500c61c0c4198731215d42de36186c7202542ce859874ea16b0f5c66550b3905e1cd4857d005023d42ae01690aaa01702fc1ff80b10d86084c0d68c6f201609d43f98c6b0ebe42ba858c0bf043209b463750af83fe42b62d1864ca157058404050a7a11e326283bc0bf18de018413680311fb2321a1ffc3ff032241dc7f08caaa0ef0ffc0c2818f01621b1436186c71fc241dc6508c7120de05c47cf82490496008c01381b702b2106c642815d194e01ec85388350e22020460b8fd9193609bc854c2231f31429e3a6819c82e300b40178c1702e230ba826c0c30149304e2ae846a87ff06140c8818f1f420ffc6098c3f1892313c05f82732142413485380a50e3e20bc3ad90170426423c620504d831e061464bc6cd06c9304e0c2805b1826325c05f904d18e5325e6098c97213708641098c86992f0ffc64b8fb384e631be80587f30ebe07ec00780051f65304e1ff86c30d8e31bc64b82731826402c3f9875f2029402e38587392015304e0c280bf016e3f646094ffb889e3e3a7e8cffb0401325e1ff8fa1031e1a1433c81f305fa06140c886c50d8e41d463b8ccf017e018438187070e1220cc417881b0e621d3c7e8811d02462b4406c8537192d3f463a887370d8a1b1c08e812301b214c464bc15902ba067a637c2130442423c64b4795814a0d1c390881b0f2930ce8478c6e87ff063c1ff82d318663f061108cd0984f02947e081a287ff06140c786cd06ca3e8484d8c0d005a064462790a1031e31241398185187e02fc85380a50e3a20d437a871b10661d2c381870f026619c436286c700c207d41ff8fd102b10ffe7d08185187e02c436286c3004a0364071841b002a309c62683ff02ca020a84dcfa10322313c850818f189209cc0c28c3f017e429c052871b10661d2c3818171184e00bc03082131882426c65c50a780ee42967ec8c0ca143112c6254c33830a063c36286c30d8e0b4c83a8c77017e01843818705106620d438d87310e2230cc050826d19623e7c7ec82490496306c011808102ba0562619c18f0322333c8508c3301b6047c851c4b7199542860c7818518ee02fc0c88ccf02e2306c03b909f8882029284eccb105a6311284dc15d030a3e840ce8c3e9fa71b1c83d4fc9802a02947e486f4990f1b0c3638fd3190d423e0db908ea133015c0ca84bf0255425e20d8cb48f4320bc3d050958f321eba81bd0370149424e0258259212306dc0f344cb814a11ac265871a8e5300bc05f815f00c61ca407c5077817e02dc6389077182d423e36186c704aa091a846d0510339421e6388c17210702fc0ce802d21061d427f2c1b51fc941e605b9078a107018c40d8708a0f302040319067a0361c4a81ec0df0239141623985310a09249e2988bba91431b0c36382488f1b1b8c495467186321e34338483b817e067408e86bb9ffe1d3a338c6790ce21b0c49586e30d750bde18c90870d9a0bdc62d883b11422fb4116821918ba316416d836491430bdc62d88a118521b24361906718d61974329892690772284614883b17da3e1602a80431efd20ee17b8c5b1076421a17bc8a118520bdc494c05521050bde8438bed05ee0d547c242f786321a1433c86c312520bdc18788c29253421c4948319210e0b7c7c24fbd8f9a3e363cc87189f0b31741198c689973033c131903c97ab0d6462d4aa58dc62aaa494cc59044231a2450c31911421e36187878c918741f449548a1863203d446190870ce219e43618c5d11420c1c35dc6bb1251228636188a091871b34338868506160b123b2c77f10421d923c7d07917c51e260c1815886331e243c78318907708c4634478f8d8622dc1a0892a8f131b1c36188c286331b0c36388c30d8622dc18c86cd0ce21b1434286c70f1e20ec62f8cbd06c606143c4815b01c60b12484c189069920ee7c68fbd031e064c62e8c3d05a23e1462c478f8d8e1e3c1a6878f031e065c4848c668f1f1e3c18c8c5f154a32c41af8bd50d8a1b1c0ad883b02ad2f560c88909199d20ee36686cb0046005c071883b03cd2a9636686c50d861b1c13c8365030a2a3e80c815a9077098c0c1478f86221e3684686c320f90c6684386cd0ce21a1418c82c3058e1e34835835518ae316c1128c688f1b1a143668671058e421c36286c718be323407181591efa041405680a900d62fec1158cd086330c643c4d0870d860c0445046e18dce2a5218cd08d0d360a6c84386710d021b2436186e30dc20c643c6878f107220c43bc8789056a0b540e78215041e20ec2cd8bd4907719c433c86bb19a20d5465c46e1a11a1a6c14d90870d0219e436183190f1e1e44418879b0f1220ec16a81f303f22a3c55286e10c3e16e2547c6c50d862a3c2998a94a11b1b0c49549098d8a1b0c49589090a66244a843c6c3210e282a845c7230149422662f8fa118913f5e1ac8fd6988f311c7d08c5ca10f1b9c4fa5085852e0ada841c0d3200542063278644a0ff0a5c15a507d8dc624a283dc18f069941e63758bc6a0ef06146634fa1831a3e820b8c6c50d8e05c283ac6c50d8e00b40178c1b186605c6071817102b11ca639488350e093c5e78b8beca0e711542a7507186e20052833c04320cd41be2258ca485bb1b1c16e506d8446)) (q (ReplayFast.packedGroup 6 0x336a2a1c1f5030e064c3668365089e030c1ff854318b20ffc36186c704923f6484781ab181e315c03b8213208618922a1c44f018607d40c38193015a1b0c3638079014a1c7c390882f10361d6c3f886f90e4631c463b8c7b18661b7c27f82490426150c0119017095a0b2c0964723889e030c03c80a50df21c8440d87f10e3620cc38781f503261b0c36387310dbe1c8c27f82451fb2092c8558c1e8e6301e436186c7048a3f6412590ab18351c8e2ae853e8e2f1c5460a46f981621b1436186718d8e116620d8027049107d61a381f507fe1b0c3638c3d1886313c03c90b7214209240db8c41042619c4629827508b2189406080b7214a3112338c1f507fe30f41a38c4f01621b1436186c70492009c20d8c4d09fe310c0db8c410426428485b80790c9a168c061862504e631248258c3f0aba27b2312cfa303f90d1e0fa819518860d1c1108c50868f07d40ca8c43216e065c624827301621b0c1a381fd0b46193462984598b5a312a1a3c19703161b341b281f50ebe1fcc38b83ff032a30f403c818b187e02fc36186c7048a3f6412590ab181907d63428679023207d422c8671067a0b4c17e875d0c4a1be439180b70e620d1c65b87739fb2308a1a3c0df05a609cc36186c7202a1b143af875b0fe620bc39c8793024a0d1c29b853915911c8e169875d1f651be60fa84590ce20b4c3ae862504e6030437c87230e621dcc674473185a61d7439886248ee701e413980b10d8a1b0c3638249048a009c125841b1f321124670472384e60b4c3ae80c10df2189403c87230dbe113c3ca47238d861b1c8058f928df302c4361864d0c92168c32786f90401189613983ff0c4a405c3af87f30e461c2c1ff8c69018611041f680a5000201923aec21304321d746198c728ebb084c10c821d190e0d7c8478c8a8ce311643388fc107fe19c462f81f518ee116408c86850cf20bf441287370ee60b4465e83ff18be01e485b86c30d8e0d7c84e80c104da1d74669844f20163e623aec26d01621b0c32686490b46193c0fe86f99e8e0a12338c11903ea209439b845901621b0c82586f90eba09b413a8c730ce2320a3aec3ff18aa01e405886c30d8e1d741688c7506aa31cc06088371906193432485a30c9e0a143b8882f0eb6404c0fe483798e6113c82f48258316065c63b4775906e20943364773a16e037c3b981fb0ebe1fcc39c90a302491dce05886cb0d8a1b2436186c704da32c41248fd9004e306c20d8437199a10844e4475da02e1d7c3f9873920791cde667904b18f91cc616982730316037c3628549095a049439b881b0eba405c37cc22119011896633818b18a911660fa8c71031632ac8378119209632841ff8c5900f202c436186c708b232bc324864f048a092c1458c9b018209bc7f9445983ea31c40c58cab0232412c65086df04ee41bc342867905fa0ffc62c807901621b1436186c70492091401381b70496106c6428ca709fe2b441678c9f06be326c06090a883eb0ffc05886cd0d961b1436186c7033618940cb81f518b232ac22c8355193e09247ec908f004e305c0bf8c85083605841138ca709fe24fa338c6c70c9218a6145824488b318940fa819b01621b243618c9b1fd2419437c41f5832e02fc1ff80b10d8a1b0c3388acf0e621d3c3a8882f10361bdc38387350eb61c843b9845900c208640fb81f518b632dc03c80df014a0054223836b212d116605f80010006047c22c821903ee427c65b445988b232dc25b8cb288b300b40028001005602fc136862902ba1162398cacf032e02fc0d1819d02ba1dd439887371066206c381876d0e421d7484d806100560004002802d0c52157465b4629816202a4361826d04fe0a1405281fd0496193c31480950c9230923bac0bf03462b3c0cb83ff0d8a1dd410c8c5b196e037c08f85310a6e24323bac0bf033a05740d190690d9a066c5678369032e0ffc614807901be30e408f87710eea332441787f3196e1c1c391826d00d2115c0524c2998ae319c664811f01b2036c6148f31809e3cc2834c6c7159e02fc1ff86c304261c543818707106620bc398874f0ee2068c0ce8c3918b609b413f900b8496091261cc15d032e037c0af8161023e332465b8c23187209b413f824b20d1332636285310a6e27ba567c67105a2065c05f83551986423c64587150e0e20bc3a78acd8aba068a338c3ff216219c48058c5b211e315a338d0b1017e037c81e883b0e6205740b088330e061c5464383550ce11c56109803100c119c6338908f182919c665c9077043a322a312c0bf07fe332438a90b10c4a317c65880df207a20ec398815d02c220cc85a8c1b0e06018c65c80311919189636186c7048a1c5466490b102321a1433c82fd07fe02c434086c30c4a19c462d828b0c9231ac82285c115ca188c5714625817e09cc6378213033602c436686c50d8601e406f903d10761cdc39a881b105e1c843c98365051602941a18649026e429c5668625159d1c5666483ff017e316465080df0e2a20ec60b815d02be30bc85990689993066c6648715182e3f6464b50b384963f6412c8c9b190a09bc111803104fe0184857d01b0ee11c561ff8c5900f202fc36186c702c206743a8881b0e2a0914125802d010133260cd811907fe066405f86c505a6317c06f8cc902ba42cc0ce4cc987fe0b4c62f8079017e046405490b5215e) (ReplayFast.packedGroup 6 0x1d527c1d067010932b636281d51f8d1d5609c8c830df23f843aa4ca98d8a0dc460a4ca383aa07c260ac3d7200a0efa3aacfe904ee04d43aa8079194a09dc60a80a4985f091c125827e982b1b0c363824504961c6c419876d04ee32cc10c827e8eab09dc03c80a50e3e20bc3ad86c30d8e074c6539049195a32d20e9c079014a0dc41fe8c9b0e3a20d437a871b10661d5438180790d861b1c12282490496006401181ab036e32140188223002a074c03280dd05620f6c1e88c2f19523e0c65143fd814a1c7c41787a91fdd04d603c80a50d861b1c8478fd9048a092412581ab026a336438e88350dea1c6c419870f00f2323c60e803107f904d603c80a50e3a20d437a871b10661c3c60a80311fe6329c60b837102693fce2d682130c49305638e88350dea1c6c419870f00f2324460a8371005a04d609a80809fdf16b46274fe98272320c671843d1fc232bc19e834700f2029438d88330e063f3c65d821919be3f8e1eb86c30d8e01940168031184a409464c4fcf8e3e20bc3ad8fe1195e0cf41a381d50d861b1c8538213035a09240fd801f00460b2c169812918a5320e0ea8c829f830b4c6374fa9887e10f466c4fa384de09cc64d4ce98d921b0c8324cad849208640d581fc99071b1483941f581be0b4c82c4139827207d46748cdb089a01e40618c1f199e336c1eb8c18983f01e40ea86c30d8e3f846558249069a09d40d581b7059632541098fa287fb3f6c04083fd026b04d400a4b01994a169465644699f52106a0facfe10272320c6698c1f02661b3436586c30d8e030c12481b708d20d1c1388275193632141aa8fd906b2327c60b817f18e2089c0fa44698d8a1b0c3638249004e106420e81b7048a092c33c86810b823fec03c80a50e3620cc38787c51fb63f042168fd901262c0429984691f971b0c311862715fa04dc4cc4cd39fbe334a580c6cb0d921b0c36384390cba024c7e58137160a2c043108b069f971b0c7e54cd7995e337c65d8cd7043200cc1e880649907030c7f08139067a0d1c33c86c30d8a307c34085c11ff601e436486c7014a1c6c419870f19061b7c12282490496009c0db8419083a3f3c09b8b0516021884583865d1fb23f047edc02d01093f3e20e824b014a1c6c419870f0cf21a042e086c90d86021c7e08fd9012619747e5c9a5134218844ce4fc1982e307460a8cd587ae16b4109902a990701e40ea86c50d861b1c12282490496009c0db8419193210747e58031010a3092640cce30d0219e436385c120922c0260fc4ff018604e46718ffb00f21b0c3638fe10492329c0d581b704ea324410990490c4904e636286c30272307c22984170836336c20e836b06e633541e8843f01861b0c324864d0c9e168c2338f191845313e21e837118470f5c1e04c1f8272338466d837107ae307c66786c7018601e43618fe1049232ac0d581b7192a084c01880650e0620cc3788015026a308a60fc13919b60f5c21e80c300f2306636186c71fc2092465581b704e6320c64a4ad1818202dc60c493799020292338c7c508cd0b767ae83551f7504e609c867109fe01e40ea86c50d921b0c16e8649126e106c0108f5d0cc124de36186c7018611047f08245194e0a2c65a87378432417a16ec07902661b3436586c30d8e10ec2298ccd01863f841248ca7036e3244109905f196a3f641ac8c1f18f605fc0b08936827304dc09c82dd15a2313c0ea86c71f82333c1a682cb10763f8439b4fa9804202ca568c6c90d862b443628453082e1b2c20d8373087200847d44ad18ce213fc16e8139026e07543638ad1199a0d34165883b18f63f8482546718d861b1c3388f8f803e092216ec139026e075436380571f1e3f0466782dd069a0bac6558fb3998608740ea86cb0d8a1b2436180c318463ecc6704c23887a0fec03c81330d9a1b2c364905f196e3f641ac8c23086e05fc210893a9f8301e436186c71fc23d1c1248cab19c206ac0db8273192a00c4061843d014a1c7441a86f520e2336a7d9c453082e106c059864906e60a3c7f184389f1f015c33884ff026e11047c74fa983aa192405980cf0cc13e8e7d480a49f1f3d1c03c81330d9a1b2c36486c30d8e33347f0824505ba030c653824b198208747ed8cb51fb20a2c1ac817f086e25144a0845f127519c627f867119b23d1e36386c30492009c3628453083519c6338844b09fe01e40ea86cb0d8a1b243618c8b08a6105c20d8373087232f606680b299171b0c3638fe10186322a338c44b09fe01e436286c3197a114c3384cc9804e228265ec6c30d8e31ec05f8fe1191709241eb8ca7036e09cc6488c83814a084c0188c818e3e31ce80d8064987333a425b8c529853001c03147258e4a0292568cc4f09fe3132567c82f0ded27262208cda83ab3f840ea4837896e047a412c03100c51e5606f811e8ebf1574265475d904a333c0c48c7c8e63406c3e447238062088c03046f99fde3f3a2a1cccf032a31220eac1d501620ffe361864d0d0219e42de41f582c215744a041d583ea064c0ea8347868e09d413b8ca0868f32bc1398cd283ab030c1a383ff0d861b1c2a18caf18d633a47c78079014a1c6c41987030eaa092412281ab036e092c64c82130062189403281d50b8e33aa2a1c0c3068e150c65583ff18ce01e405886c50d861b1c1248027035606dc20d8c9519c2084c22486250b5a))) (q (q (ReplayFast.packedGroup 6 0xb740ea8c9b196a321c1b880310426019438188330f4a0efc25684b702563112577c6c30d8e09141258453014a1c7c41787a90eb62bbc8318f990b4608646278ca695df0754363834d0596326c6438213202d0ef622a83d700f20ef460c8cce877b114c1eb82dd00f21b0c3638249036e0ef46508cb1191a09b410c8031126d0ef61eb82dd00f21b0c7d180a50e360ef441985a30f8a191432789ed8ab611aa3d9c6bb03450b767f082dc8e2f00bc03143bd8e3e20bc3d48c4f18462bbc66642dd83aa0b740f8c43b087e07c44e442dd8e2e0ef40ea8359026a1b1436181f10f6631c4655855d17462e7416e8649173e188c7ef47b383aa0cf436187b319a60b7432447af8e361c7c419882f0e061d6c4f647178f5e0ef438b8fdf194a1b1c0ea8355069a0b2c03c8275014a1c6c38f8833105e1c0c3ad8cbf13db0874030800503f51ece13a8079014a1c7c417875b13da1ecc60f49ed83aa1b1c1a682cb06aa0d6463a821d03f606b461947b380f209d4052871b10661d2c56647af8e2e0f5c1de8fdf06b21ebc6388fd9182e058484347af83aa0ef4363834d05960d5403c82750b5a1dcc110821d19891dce7e880a48e2f0ef41ac845506aa04d4362871719b6329463c87b3197d1c5e1de835908aa04d43628717195631c42ae89028e2f11541de83551f760d6438b8c7d1f6605843b94717877a0d642298355026a1b143d7871718f633043d9c55d043a27b238bc3710e2e313a3d7c6c30d8e168c31486448e2f04d403c87a50f4e20cc41a87030f66100c210908f1fb21c5a1dec3bd1f8e1ebc65083bd03aa1b142a7813500f211542288ccb19a633342d68371160a313a4f7c8350f651ebe3d7843b087e110c1ff8cde8f5f0ef40ea86c50f5e153a425c3d718291ebe1de807908aa11441a380a50e3e20bc3d487af194a32a465347af80f2029438e88350f661c6c419870f08a204d436186c70f5e0f5c60e8cd88f5f01e4052871d106a1ecc38d88330e06115422881351096336460d87af0805212e03c80a50e3e20bc3d48fcf0b5a423c8158c4f042632421dec3bd199627bc1de813503aa0ffc36286810cf21b0c66d8cdf0b821b7c5d58baf109618845d88cd18d861b1c1228c8f851a02ca614c0d5035127be1de8ccb077a04d461481350d8a336c6528cdf0dbe423c647821313dd30a621d80790d861b1c2298cd9194a09cc052871b0e3a20cc41a870f0f66307660d8403000e3f641228c1d0496021260dc4211fb230723d7c00700ca084c8478c8e877b04d403c86c50d0219e4361843f07ae1ebc1ff83470b820ef46678ca119a616b40528bab174e1c6c38f8623106620bc3e287a908d614dc60a43bd8f5e0ffc1a383d7087e01e40ea86c50d86029438f882f0f52305460d80d508d21c7c41787a90e3a20d43d986790d02170421f813500f20ef46118c29209216b4201842119173f6460b4c298e3e20bc3d4843f026a19e434085c1077a308c65785a919d50ef63628371077a338467186df1755306e21f83d707fe1c7c41787a90e3a20d43d9871b10661f1438181350d8a1b0c7e78c1b082e106c20e836b08ce40fc6114c1b87ae10fc09a80791852308c82485ad080e32ac6388621182530561df83c506d60dc43aa904919c51ebe1eb843f026a01e436286810cf21b0c3d78ccf1942305466983470b8216b40528bab174e1c6c38f8623106620bc3e287a908d614dc1e24c15887e04d403c8453199a0dc45828c4f0b523342582c7a7106a1ecc201842116073f6460d47af87ae10fc03c87af068e029458284ad182a02bc0ea8b02982b01e436186c7187230648478249096e31040d58ff318852c1638f882f0f521c6c419870307ae10fc50447af815e10fc03c81d50d861b1c3d784ad160a02941398cab096e0924621802302552c163d784ad182a114c21f81d50e3e20bc3d48aef18462c1405786850cf204bc1af82f48f5f114c1eb843f00f21b0c3638ce7014a09cc64583711fb209141df8c1704961ebc2108f8d1fb5339e38f882f0f522bbc1df4c1588a610fc09a80790d961b143648c15014a09cc6458cab18e23f642ae8437182e10845a34c1588a602bc1eb843f03aa1c7c41787a915de0efc61184ad16062c1658285a9195612dc6214b0599ce12dc6284b0382561b0c363901895df01e41b88c8a826b030c09a4139814a3ff408f413582721b140ea81350a9d28260318007077d1d5636286c3083504d63aa81390d0219e436486c308aa334c5778135196619747f08653194a170410c8a03940628243178a0e826b3f8409c8aef0eaa11546698451087604d46524aff9402280c3118a0695fb2bf4582862716052bbe7f0813908aa2bbc3aa8cd308a210ec36186c7048a092c0e94afd8d8e2bf457f41d395e201e40e98cb5194e08643298f9695e309c413a8c9a95df3f843aa813908aa334c22886810cf2170460a8aef20161b2c364807d084210dc5764aef8d861b1c824824515fa0a2c57f4aed8d861b1c5778af10c5e2bb260ac139087601e409b8ffb182a402e7ec8755027211546698451087604d460b4ffb8eaa04e422a8cd308a210ec653813584ea04d260ac02d06e210840418713105e1ea460a4fef80b202ca3aac0c30ea93fa61f184649f8f1b140ea843b0a9d32b682881a283eb01e40fa4c158d8a30523aac139195a) (ReplayFast.packedGroup 6 0x19e434085c10d9a1b2c3628187032a338436f8c81175604dc4ce8fd902fd02b639680b107fe0d1c33c86810b821be403c86cd0d961a1436186c70eb20bf4056818b0e0e423c7ec8245049205fc12581ab1092258c6528c4318e2322c642837101be058401b80b9002a1e94040496385a6312c61f8c41181a16b405c8c51042a1892424c84916023374424c6c50d8e2acc565813712c51c1e33c86810b821b3436586c50d8e32bc6298cdf05a633ac2d48ab3159604dc7ec817f12c502b639680b107fe02a405686c30d8e1c1c39a82488c530bf462682d315c22b94311862915c51d6639680b107fe1b0c363819510921c1a396c72d026a2a3c5f6472d8e5a04d45478bfa8e5b01e43ac86c70d8609141258fd9211e2a3c39649c993922b9c317862115d51cb609a872d17fd2a3e36386c310932124124472d826a301c224872c93931b143618acb15c2100455d484981a61cda383c6790d02170409a86c517ea301c5fe8f170e0e300a3acc6c70d86092409a884901561d6439b8bec8eb3212405586c70d86092409a87590e6e2fea424c6c70d86092400f8cd10c911d6603c86c30d8e09141258fd9211e3ea43ac83ff01561ebe36386c30e6e09223d4c0150f4b2b3c3894759826a1cb45ff4737803e1cd600c806a8e5b04d45fa8bf317ce09cc379c037084202f481b808483e304d40638bf080eb011c03a41d580823ee20b8c81b0e5904d60618fe1175207c40ea8171026a1a0433c8c5918c6316c10c8f471fbe170422685ad1092417a0eac171026a075434286790d8e0d341aa82cb05f204647d08c4718b2318c10e83d700d21c0c4198759202e09d47a38c6a83e33f840b886850cf207c43798fa10e6e1bfe7e9835505f11bce06080bf02e204d45ea8c5483e3075436286c30d8e07c454780a1026a319462c826d18b6423c7ec8f9f18ae303c12580310e2a10847c141f183aa1b1436186c7151e07c21fec6c3049107c60f8813518b6319462c83fd0876111c6518c6687fb086409a8c6500f6417a0f8c171026a075434286790d8e0d341aa82cb05f204647d08c4718ca316403d87af03e202920b8c9c91fc205c20e9c65308cd05c63798fa3026a05c46598c63194a03047d082190f5105c6379817117523e8c7a3813518b631640608219026a31ac226904515a231620b8cfe10de61bfc1fe834718321cdc7d081710f4a32ca0b8c6ff068e1bcc1fe8c19087a3e7c125807b0d8a1b1c0ea815b01b23efc0ae87371f42029438d871f106620bc38787030e6a2c140e981710102305c030825920d9074e03d81d2960b31145828c9a87fb3f8437f83470de62ea41fe41d38496074a1fec6f9026a31ac6328c5900f604d462d80c107f92b4636186c7049206ac0fe83d70df91ea67e08c4a8f4b329c62682191f811cde0ea80bf0182404456846ff8dfe1bcc67446ff8de6075436286c30d8e2a3c09a80c3087602ac62d8c6518c609bc03d87370dfe107420f84210b463184607804d0132092c83146f393923f843d286f303aa2eb460c47a58de61b140ea854f0cf21e9434085c1068e1bcc09a81d50d8a1b0c60d841b004a0dac1b98f7d18c231ac633904507a2113436f83c110aa1ea4417871f2099306e3d283470de607545d680c30df204d46358c5918ca16b437f4bad8d9a1b2c36286c71759212e05282070e3e0b2c80446f38de6212a60cc13518c51bce3d281d50d8a1b0c3638a8f0de52ea636386c30d8a07545474b0585a60472379cfe1026a31ac13b83d7018610ec62c85ad026a423c7ec8c57181e084c37947a5826a075436686cb0d8a1b1c06187a518be3efc0ad801d01c62ea409a908918be41d421d845308aa33346678ccb06e22c123d2c7a518361b0c60c864898371e941ff4c1980b207547ae47a590963f8422987a503aa1b1436186c7151e04d421d80c318b209cc37f85a918d12eb67df815b003a038c5d4c0b3019e03540c14b0587ae12dc578c063077e2bbe7e68702939304d40ea86c50d861b1c5478c5e909704d40ea86c50d861b1c5478c628f4b04d40ea86c50d861b1c5478c648e6f01ec1eb86c30dfe02942d1871b0c8a20cc32786708dff01ec37f8c4e826b030c09a43bd8e7e1e9a16ec43b19d10ace052871b10661db436186c70c4a06ac6174135826a10fc22189c91906337a0e9c2191f3104d609a8fe105ba32cc03c8737194904d616e81350d8a1a0433c86c90d860ef432e81d31fc20acc2e08af1050e326c2d6903b174d074e7f082dd077a074c09a8079068e029433c86810b820d1c364865d07ae0754362871b0e3e20cc41787030f521d6c42584ad0aa61e945788c3900ae2bba578c653050d2bbe25681d5195e30e410c8065000a07ec165812e8f4b19e434085c10d8a32c464d8cbb196e1c1e36f85ad17550ef616e8ce903a73f840e942878d8a1b0c5d88bad0c5e2ea20e9c2dd050e074c1a38af10565074e36486cd05ba1b0c3638287048a09240db826b0496009c03c80a50e3620cc38187c5077a1c1c0e98caf04323f8a383c3d70d8a1b0c20c841d085a119c3298cd6877b326c6438cd519750a1e22a82dd00f20ef41438cab196e09b457742878d8e0ef422983d705ba01e43618249048a008c0db824b15de2c141368ca7190a00c411180650e061c1c419882f0f4a1dc46278287182b168c8404b05815e)) (q (ReplayFast.packedGroup 6 0x41e2410c04f1e91207e21f8c22903b01dc7ed481b87d63d0209dc0790275021603b8084811301dc044413d80f204f20a0c0790281020603b8080880b01ec202413f80f204fa201c07b0805020e03b8082810f01dc043440780f6101a35cc68f0d71205e02b9002900b20c441347fd906220123fbc8310ff9005641780148fbf20bc3ef472b905e1caa378c8330de11ec641988168f3720cc3d847918f361e423c1c79b0f051dae3cd876a8e931e6c3a447e98fee1fa23edc7f70fb51f563fb87d48f831fdc3e047478fee1d1a408c8211021201e41088068f7f20843df47ff90421ffa37bc8390ded203641c880c8f331e6440f47f58f321fd23f0c7990fc11f363cc87cc8f471e643d147f38fe62072405c7f310151fc640d87f08f17206c3c5475190361d4237ac8350de91e7e41a879e8eaf20d43ab46ef907a1bba336c82d0cd920a6415866c904720a433646f7904619b200ac6f700291bd637a80148de31bc400a46bf8d1e1afa2cdc6910b350b1e34a82c6840f0164103420b80b2082a104c05904110c9e3638326894b1a4c25245198d8a146228dc6c50a351476362851c8a2f1b1428b412980ae04a2097c057025d04c602b813080e70154039412d80ae04b2095c0570255166634885988b431a442d0459d8d2216722cfc6910b3d12ae34984aa894f1a4c25344a38d26128a254c6930951181e361860680df015403742c58d2a0b12164c69505910b0e34a82c28d7b1a3c35e451f8d8a147a056c3fb015925ce3518f6492c71a5479c4947808a3c7249fc0471e45083602c820c826b04d4603493b826a300a450c1351801212609a8bfe8f7304d45fe47a5826a2fe23cbc13517ed1e4e09a8bf28f1304d45f44769826a2fb23aec13518091c6e02b871a8eb7061c37dc0570df51d6603c80dd02be04ea2bfc57f00511cf630686d68e6b1dfc396c8210ed11c8630486608e3f185c36b417b866a05ea35cc4ef0d711c7624588aa8d731a9435c471b80823dfa35dc6bb03391c1e169903c8dff1bb40d146f39ffe1e4a1ffc54f0aa211f428e42f78fe61e5a143c2d118dd02b603586850cf202b47d086fe815b01ac1ac86cd0d961b0c36383ff069a02c47ec8f9f02fe0a2c3248fdf1ef602b414382f6815b01ac1ff86c7069a02c43618f9f051619247bd8fdf0d8a1c1c03586c707fe0d3405886c31f3e0a2c3248fdf0d9a1b2c1ac8fd902fe423c0cb819306aa10040568f7b15da27243798c59187a0b4462e46f3826e1c6a1ffc06b07fe3eec37980d30e591c6e27f84011956330c64a821112750a1e36286c3050e1c6c361813713423f2c4cf471b8d861b1c57e4287975e0a1c3138ba68e231e643dc4707850e188c3ac46f380d619e434283ff05f2064c7dd8359026a1b3436586c517da2fe45f88bf5211e3f647cf8bf302fe2f9c379828b051208440b080b3128e24fc4a28f170c46115460346f380d60d6409a8bf117da1b3436586c90d8605fc5f38161086e10844b943ff86aa01aa18cc8330e7902b636586c9086d01ae03580ad026a1b143638319030a056c00e80171efe2ffc5fd807b030a3efc0b6815d198e04d45fb905b17ce2fa4137803507fe020438888350e3a1bca1ffc24b1f3d0c66366806b06c907c606d811c814b00941da406b9fc21b1436380ad014a06140ad8017003a03547d086850cf20bf409a81f100d62fea0f8c6c50d8e06140ad8017003a0354663813306323e8403581350d961b143648bf517fe2fac16988af080210dc45440a5815a029409a81f117f5029605680a503e3034c02a86cd0d961b14363806b1f4a005c0218788814b3e8409a8bf517fe2fac13982d300f61b0c36381f1087a029438f882f0eb60ffc809820287ff04d460285a917f90b760c380b285670f5481440ad9fc202b41ff81350eba2fb2056c0ad07fe04d43ae8bfa83ab0154022806e815b01e40568fa305660ffc0ea8ca7196a338c22180c90ca6029438d88330eda32d409a8bff050a150c1078c9083ab02b415983ff1f4601e416e84490e421c1c02a81d50a86034402a86cd0d921b0c36387348e0f04d436186c717ea032405286531fee1c6c1258833048e1db40db905705090b7609a8c07197632bc2a1843d0e0e0b74612475d81a21eba396c72d00d51cd61358735048d1d663108baa8e0f326405d824d0e0d1c8609a8bf701a21c84396c01911411c8609a8f2517ed1c1e6578c99041e3e6216ec6c30d8e091412582591f26083c64c42b38d921b3405686c30d8e091412481b704d6007c00c8fa300f20b743838fb90d8e1b0c12481b7048a092c09a8bf50192415c1598c151f2d1c1e09a8fb917ed1be639080a48de710f482a4629808201547dc4543808a3c9a1ffcc97015b1b0c363872d015a317c6328c5900f609cc1ff8c6b211e3f64122844918ae303c12586f287ff31641398c6500f602c436186c70c9a31a42d1843d211e3f641248c57181e06ac10a80bd0c490d1e0228f4e815b01e439680b107fe1be41a380ad199a32846698ccb216e0dc42d685431892037c581908f191a00dc00a86f5106a1c743d380a5203a02e43ae4543994202c41ff8cd3199616b433c86810b821b3436586c50232061c2a18c7709fe2c0c7ec816102fe260a056c6790e5a02c41ff86810b821a1436186c7015a329c67190490c5202c41ff8ce32092) (ReplayFast.packedGroup 6 0x352a140d0af05013bfe14a81cf0ace333434f8faa824b080c7da81249cd70cd40d44845908a3bd42d38ef6908b16a42d68efe9083210437388449a9b083c6a649c586762712692c21b1a4937e619483649a07149436b4cb19bf2340c1108de88fb708641098e6a8eaf18640f08cb1058517be2b885bc83ff1a743ed8f7683af06b43d387ad0eae3e9c40581d703fe0c0c2f750899e4a421e00c820694131c243d583d71411420630186050b6d1bf637e81fca0f7092412182a520f30cb4193507786da0f341df507584ea07f2838c113021a41be29484a298e7119463987c8a09301048244f9d808e3e72836c7a10f6941a6055864ca0cb10b4831c3730825417e06e81630279416e13880bb20591446288815aa0af07041034f0b865e3c2a82ac4ff0281414606f8124a09b11fc1bd868ca09701441d883b5093e0fda824c0cb00dd411622985ff06f61052821c8110be91f9e40887e6a08320343bc503f913a219c07b88e69b8337846f184b31b8140ee36383290dad40de356868ca057010c038502989e20e62332c5690b15198e33186651fa5409623e84cca047199c2448590a03b15c42cc50178f82200265dc59b0b32014c65d50158a66140a809c6210ada17d2808c391074600a2052c0170149402e026809ca01334d474e83d11d3d32ce2b4858d1966200a72ec2cf1cb9401e19882c2a00713bc7d94eab8d461f8a713cecf1c4e0b4475546efa0421bba7fec6a50fc53fee3ea88289fef184436b4ff38ffe1dfa7f4c295056d3f8e6e781611af13f861a683649fbf15a42c64fdb89da3f663528f649fa7123c7e8c2b71f9f1e0c3eb4fcb8ffe162a7e3c1cd199931862228c60994b1a546524fbf8faa123a7ddc47d0a393ee6016806320ce20727d9c6a50d79368e0b18da29f6306f41044fa9809a02627d2c1c31f4707143464fa1836a08227cbc5ad07893e4e29181169f1b01ec22390209f0708c410b8ea69eff0b9c0944f7d819e095c04c4f7b831e0c8c0a94f5981aa3d260c480b29e8f03547a0c18b01653ce612a8f23836e090210bc2171a9a087474c4f1d9b6a00d46ff4217845e085c1168d40966317742eb8b308b97172c2e885c516513c5e37486e31675325e23e8c9699d715a42c84ce98842107c6c14c5d887e0f5c62e83c499cf00b4210808299c70f5c1e24ce189fe100a66fc04f02253376398846699b7419c0404ba7807a2e9a66cc0db01be35d266bc053005133562bd86ab0d19334e055864899a311342d283c0955b0c8c1204aa184ce2a7e0678098938b14ac04981829387270c54f89c50bb62a8254fc5e50bae26fa4e1caad1386177c54f4ccf89a23aea666c5670b19332e23784d1091d331e2b39040822f11f428c4111822e005c0884cc588ee128a42ac6090dad213e42a86e7109d330e33c8f6499831fdc4074c998c2219820edc57703b6166a1dbcc99084d0eb61d6801b076d32fe026842d19770dcc1d74cb79eca32d633d859a99671e0c15a4cb18d12167a3dfc7bf084d32be2908477094932ae23b84a899531a1c2cd859900a60dd41d74ca788ea1292652c3310dad328e19882c48ecf20343b34ca1874a167a64dc525192d326640687ba992f053428c4c95873e3d52648c5770051323623887e50fa2123a645c79f0f8d321e2bb85750051321619686d6990703dc0b44c8185160d9263ec5730b3531ee145865c98f30a5c18d4c778fd2141a63ac5690bf5141e238850698e30c8c83d4c6f8f5a409c7d3902d001607f2635c07b08924082634c01703cd319e291851c97f306745fc808098cb013404b4c63a08e1e9a630c37107ba317e1e08c5d95de019262dc4b710563cf4092434384de0d0a62cc033018208c41f3806498af15e43034c55a1160bdc1a14c5380660f441e08aef00c531460208096989b151423e8516989706340748152989314447844c4780a607ac0f4802702120ed2622c0ab0c9615e432446358ca2169431a4c43859e0472620c081187f2fe40cf4c3d81de0a7c0a94c39831a04a2619c0e3030a05b40a94c2f83d207ac15082c4984b02f401c8425010916060a9815701e2145a2bfc5810afd308e27e8548983f1b4c32d4c1d8a521b5a60dc33905850d761ae86d68e2b06b438a8fb103f5306614e82c2982f11048104c1580460432609c35b0dad303e01683e3084a018c606d0670105301e0ca8128980b005c79242dd8ae6166202bc05705b9300e0cb8f2c9803158c2324bff86da0efa5fec63f01652fee02983ae97f3411c3a64bf795960eca5fac2d120792fce22a864a97e30fac2b1806917db41440cf4beb863204f218bc297062d2fa6212808297cf158c0cf4bd5804e0ec25d6c68f0dad2ea68108fc28ce340843384ba7891603ea582c31506992c0e29386d6956703041f58ab29603194c1424afd8b522bb61b683c095cf41743e44ae18f8a1192568c39b0c2e3d642cc47db8fb620a2567d08d00c505de0bb81790dad2b2e1bb83750d192aee0258269086a0262559c6530886119a547c7850ef127260218f24933b0cd40bf483384da083c05d8037049a20ca4c1c2fb0255212e0228f2485f71ab417a42f385e619fc17d483d840220e681183c086131ad4184483580b2212a419c077200d20c60618fe8905f1104609482d84de0a120fac27303e920ae223901c8e530374394482780ee)))) (q (q (q (ReplayFast.packedGroup 6 0x114c20d8373015d43f635284c4a1f343e432d50fb8faa200287cc45308b140560e282489f1f0dec1b9859898ef31dc40941c5838a06dc2cd4f71831a03a40aa4f699e063da46654c8d88a6192263fc4dd191a31fa3f3c7e718fd3bde29c8ef69e973ed410385ba9e271a8c2db4ef787763bda672c0f710dd31fe238901498db00a41568c2b89021a3240dcf4b103517f62fe858a984314e45c54bc39e4a0fd258bc0c90ce119be33786d688170a2c330401f8816007a57cc0190225102e2058f8f01260cec2048b17034a2be258bcf8f01260cec291817f0676051c57cc249016606dc61049c398f23dc483f45fd998217ea205c523029a3c4c28c43138ada18bc2fe401f803e148c28c86750a461b147a242fd80a610e212ec3031fd1007e00f825d0a461b1420589c308122c5c87d8fdd189604cc1fd82fd17860c4c6158bb70ad217ec40a879118f22bec3718af8976f2eec3728bb698572f1c3718bc497871b1429188538d1e3d1218dcbc70dca2f0a17eca6f15222a542b485fb102a1e4418d82930536299c17e86a72201102e29186c5065a1b5c11d8151065a007c12e85230812102c21c885321fa00a40298c21851209aa608c0f710c9214e3478852873b4294249401f873a007a49ec6a509e50c4e5f7828b1279007e2048b1721f6148c3628b1718960ccc36b868f0cee19bc124801f037a02cc17e818506260d8a49ec33312792fbe00c8248962f02a4124802302a5270e3488f449347038c08a497b89ba137c2688b1692f3137426888ca927b09ac2f2c1b703d90e7612e85230812102c362832d02a208ec36b884121fa00a401580b50d221a3c20e824b087201440298047073a09ac06a828d0c9231fc4e18c11010a1c4c80d8c2113462fbc49e897b0bca25e25f7c16517de31b411583ed00cd268e3478c7f0ce619bc07b8c2b0b6e268a615c6910d1e43544ca49a3966243444d14c21986e15746154c11984215746084c7f98fe1574672425d8812095c12e808f21f144165b986e316e943e687d90f8a2071b8c4c85101953243fe3718a9aa1fb053c05950fb9ef6063c00e80b2a1f30d940c281a898e7030c6394f8380b63e0a620c0b918812fc60618bf081fb00f407e4a098186282287bc0d100e50a1e10e8286a0b701dc82d4b0181922c02858c0bf033d31760618c5c8c6b113431a50a981ba42c2719c03721511f6e10e87da9a9b38cc6a64f97889a3e5a598c5c516612fa605e8be8a1eb062c2a850dd8c261982607c0bd181d20be063882e905b03144164827805a209a7e3c5211f8d06fe0df90dc9cc310f47304935832224d2859c035216502be29580aea1e7061c09550f18b86333264bc525192d30e60748c3898fb184463e481d816e20720abc6c50d8e056401286c302ae02c420d818f00d50ff6363801f07f914460c885109893064462450ef8c2a182430990eda1ca0264875c019048543a62d686fca1cf01e463c50e58156090c0138414a1c70944213876b0f8543860e882509f8f053485a47fb8cfa3d923b1c5c91f8d08de11b8ccd0ff61d8a07ec48b01f9437e011801703d9437616c820aa1b7408400683bea1b315cc305859aa1a70a7c195832698bf0db41e1464788a6180c32346fd98be1bf20fdc1ad042207ea830c45520c138d602781149b470e246754d999b32368c71a4b378bb2434a2f1c5d90b9a178c5e84b3587ae3682597cb2f166a188459b4b2f8c4e188c5974f4b83663d2a86bc2551ea1206e0d9881b1ad906ce1eb81b2a1ab434c59585e513a9434e2f385e313f943462e185d90bae2cca2e5cb2b0b962c9a4a6c02d129914460788510a19f01540658f2c8d77037c0b080b90d7531460658c50a19b010c78f50cb836e07aa85ac4770a3141c62be80289cc30dbc20f840299b706f41214c4384e60b343b9494d816e336c03049499cc2086485a4943807e0f842c4838c8d771aec621493588a2144c2a74757866e1d5a499c933126a25240e7894c926b072c0e68958926724cc4a181d11269413600d8373209a0a7483850c9836a082a265c26f0192195c26550c7809a025283ac5ad20e9431629384a8a18705bc04b50c188e2123285fc4fd0a9542f62898154a177079c2cf50b9806a2fe60b280b917f136660b2815f1b3136861f18da0a16f148c21b50b5842639b2859c1650172020a653c529194d42c601a816301f542be7b2867d094942ae2cc8687095142a61268084907f088441f501d8c224072853c53d0fea1cea852c7d70f060af22a0c73b0fea15027e0c0c1043209b481081390e06000c0304d4d9a9a3bac1f78eec9a9b0f946a64e3387a20f741ed8eee8e2b084c38a4d979b2e358a056c0ad109136861f68eec9b2f356c1e78d6c9a9b0f9c779485390a21b8c42941b387d60fb477941b1836606c437b4d158ae2166a67ecd4d1a8116fe1398fc0869f0d3c36b45bb8b7e19ec2dd4cfb99f638cc0b18da099f705940af8d96881b103430340af8c36024c21c4021815e00848504cf186e2100a677ccef19fa33b40b08cfa99df33bc67881631a2933be0b2815f19dd428e0e88592a143184c304841498bf004c0028c5ea13f18442cc509d8ace162a84dc33305160da284bcc630105423e23286ed08cd3ed6353830f0fc53dde30c86d69d2b12cc7054c5386da314a730ce6104463a526a5c20f0426) (ReplayFast.packedGroup 6 0x20346d185f5039a187c2dd89c70db236e41b99087076925661658a7b12b201fc0f489bf022240fc6bc8d8d0456089410a8ced1afa35ec147908892b7184430a89a712a6263c4af895b132f0c4c40787f7132d263e1c4807f084e1ef43dd87f7101a368c0e689c7062627024a9c61314f10ede4ae814f0c2a184c128861107f60edc4c78a6514d2254c1c4807f084e1ef43fb8da3039a26ea4c7c14f0c2a1b445f780210d9e17e635586c71e6a14548758fa5160e00a21dbc95d029e185430982510c220fec2fc8a6514d229ac536895307120edc189495d829e185450d42518da209422fcc14f0c2a0fec152898f1e6a0d240a68cdb0bf2203c40987f70f82269c50c895d15521b8c5534a198d4e0c3c17a495d8ada28641c4858b084e171403f895c9433184c54086e314fd269e3088a90931f184c3088f35029a263c53e8a9d1432256a1dbc07f076d263e3178afb15022a8c4af8813071201fc64248578c2a336c2dd48518ad207442fa8cc10ce9059e2d0859b075232420a7c14f02ce148c3638b3f15611efe14a82b48f1b3fcc15e414f82ce148c0a786912075053e0b38523029e1efc55287678dba263a33ac56919d60df421c865b0cc201f430f82790bea1d9c129414f82ce148c0a7878d154a269a0a7c40b02ce3204359852308122a94291903b0cea14640a788570dce214466a485790ae33567ae90dc99072ee415e46b381ee0fec37186eb177615a452b81d10cb6187c2fa880f0efa1fdc15e86b30b1932064be8523154a2a6263cc427202e164261bc38900fe1f0a61ac2bb0c3e410c3bf4c31901e1df415d4c2d839627c25e2c4cf07e52ee617f87e296f7133c4b94b6f978a17d25afc6d90be92d764a886e71295298653086e714a5295653186e714a905ae2b2816a96ab0c044ff49b5839e26d25a7c30113692d3618089b8967f0ca45d64aa58d1e40ea3e1c0f7084e1ef43e187d10e921244641846d02661462518ca350dce28c24efc58d0bbe277a541c4530cb526a6013801b190125f637590fe84a3335487590ed1ded059e0b38251135225f4373897684a3059c2058cd518f22a0c128876b96f61b9c5b7425187f62a9463a88150ed62d340e8825100fe2d043738b3e969b28fc3738a38954b2ddc3738b6a9507059c54486e71505059e2058cd518f20fec0b389a9154a2ba64d0898b8dce262a552c9a9130e31d440787f712e2265e4998da292e325d43738970930f265c373898694b3257c3738956935314943dfc14d207619d428c46dd8dd6440a0b3c40b19aa31e487590ed21ca336c1fd815d022a26a455280f702ce296428686dd1e6a297c1c487bf0dce294c0e8807f21c51efe530856100fe1efc3bf4a5f969a1b9c5af4a5986521b1c5d6903b14be3d4c5ae456194c22964574416781ee193c1fd81670a1a3cd436e8c75101e1df43fb87d116920e246d18493039e07442b089b496932afc3738ab914b228c255fca35157e29660e88295057521365a786e716c11b762af8a590dce2134527807f1b161b7436c8d811b1e0d2c22980b294b32eec52d807f0ab6362a377cbdd0dce2ee22afcb490dce2d5a0b3d03b14b219d461a8c2d186e302463a8519089601dc40a813306461d240b38c310abe02e436e82730ddd296619486c7175a40ec52c8b551ea701fc6044aa5954a1b863708aaa954b0fec5488c7510261f0453c8389084e01fc50dca1f0dce286a53cca810dce29e2548caa30dce2a424d4c3fb13522a943c64f3586520a941a48326954b1bac3718bbb18ea203c3fb8a5716a228760e88da293532a944d486e315022a8c50cc07f07120edc63a49a9943a28641c48c75101e1fdc33285df13513bde197814d0226060266ac023048532163e0842698f343ac63c802719030dec1b990ba98f310540e28f34951f0b545478fe898ef200440187830faa2f8e15d866b09212f1630f865a9563441437386eb16fd269e5f186e71789263e4d386e7131d2a6655886e715312fbe24281510a312e0e0e78ccc96fb408c2464b7187123d4a583c6c7054a335257dcc7506262a8a57bc3f3008e0fda54bc333190127e63638c84934b17a42e889f8931b18bc77b47cf8a72140a3c8c53717050c6e00d83730635116640787f70cc90c6e254823b81c6043200fc01f047614ac19d80930636116480c815b17de060218dc33b0a561b1c36b868f2202404a11dc7cf065a08ec3e783fb152e0c6c80a89a5176e31d440a8791131a1b9457d8ba3160e26424c6caf7131a2e7c583c13718f1269637386ed134a2ec45838bdb026e31dc63a47cfa1f208ee11d840b065b0cb437286e716e10cb65be86ed16e908ee11d832d0d8e102c54b87cf202732347a586e50dc62f227a5cc8d17961ba45e64c8d8dce1bb43758be48f9f0c6c1fd8bad08522f8464686e5173e263423880f70f9e123c2679111171a134c1f98b20991b0fec646831b17c22e8c4c8847101ee3d2c407877d0fa2123c2678f7515b23fa418089f69e972f2c8098f4b178144463528f75098a131c23f8481083602c40944be18dce2abe376892e86370c6c37386ed17c12a5e5578a970dca2a6a557c6e70dda2aba3e7c7d30f9e20447b385f9221f1b642814bef97de044a22cc0b108b14436012801b0225442e4088c74a213006c0f6510788de2012880d10118f5141e0998506a203)) (q (ReplayFast.packedGroup 6 0x74414a830304ba0ad20b4c5690d2640ec30986150dd62d4452b8bc100fe07442e28c79199a0df440084a90e8e03d40b4476b80a20ec2331c07f084e05a422cc37d01ea12a2149c52108ee053e029804f0951007e149876b003e1164309814f0cb6114c331841a803f1164309801e88b31e3c149814f07f6105c20c80ab08a6009c00d837906f60dcc78982a504161ef45e186db03de11643e886e716da0c4c40787f70f851f465bb8b41147e2b0c5888b7913ce0e140e881f91cbd1f0e5b58a390ec6278a22cca85150e11642e38a708f7b184432d42a58d1e1b1c15286a70d1911665448a8514ee2a1c5388313070a11623c7c29315611bbe0e589e48dc31ffc3b146db8c2a196a33ac67f0fc50a4e1498615029e184c20c8663804e090a183c94f17b90a4e0a783070cc61a3c14986db0cea262a36dc68f134219d62b086da8cc7230c183c3070d1e0a4c0a783fb0dc2158400f895d130e15a4331865b0c3e17d440788130efa1f443f486750dce252c0e8895912c2250414a86b386020ad233ac991130a19d478186b9130119d64c8898512de11c426e83870919198e4ab895f12aa1f9c5b745618d8e3c2a2abca57145e116c51a450795362a0422d8a74860f0a4c0a783070d221f0c4d48419207614ac3b343078526053c3e18767065e1b6c29586c70dae1b6c27783fb0ac2187c32e81e9060e295437781d10aae324a183c6c70dae0fec37186eb17762e8c4fb8a5703a20c1c33a8c890ff20d547b385071ec115862b08a5510a21bba2b0c6e30dd62eec4288a568aaf156c36c8bcc89df25f454c43b780a60eca149c14f0f8625743e18293029e198c4ac85570dce0edc54a80f709de2e7456b81d108e20a544fa82bb0efe1e043ff87d50ec6123c5bd8bbc8aaf0fec5d78bd7155611c407b85610ef21e047b387d50a06123c2ab8bc68cc70a4c83e82930f1d13be1fd8a4b14a63da463f8a45145a13bc8884293829e1f0c4ae814f0f861acc14986630dce03dc0ae83fb0f7a256441181e912a615a40e8898f08e2196c30f84530bea106c4078813004a006c3be87d10fd2045415d8c83091e140c6f082950d4a12bc562498f9592196c14a8c3492a72e644f8847103962b4c14a8953057625cc3c084cf1f7d208e3738a491442293c23882950d3615a4411880510221f9488785f48f7b1b9c07b8a550dde2e842b481d108e21ef41be83871646196c30f85f5101e1f445e2848e8cc7053c0ae87c30d660a4c07b83fb131e256433189970ad2074432d861f08a617d420d880f004e009400d877d03de045415d8de5052a156c56c499787f62eec5d28adf1ed211c414a8b932222133c5aa8fd28cc70fec5268a5714b6289c2388f690ad20a545239111099e2d3424786631ff5263e52a86ef03a21ef41be8387167a196c33083f508a60a3c20d801b1e491ace149814f0f861acc4aec9a91506106a3e1c14f003e105c2298c7a8527053c4be86e1003e196c36383fb0c3e114c20d837906f626a454885690bea203c40987e915321a3c4ac88a70dce299c546869b08e2140c402853905262a2c352868c8dc3053c36dca83082d097612e877e829f053c2f5c8f10dce239212ec72d1022094c2fa82790c3e197a128c4b71b1505ae0699088829f053c309861507f609440b58ae90c261b44370825d0bd630dc52f45eb8c222f5c1dbc6e71769097630a8a6082d7053c30a861304a20edc12e86db02d607441c48da31002200c3ea878317c633943738c1082d7053c30a861304a218440b5898687033f44249416b8db60edc12e814f0c2a184c12890ef0da2193c1fd80f700fe1f0c1c0838302d61b8c373895112b225742d181111b0a362c6c6844b078217ac4b8c80b0f5925763088ad317662c7c14a869b0ada0c4c35c880f220e2e224a9cad312a62eca4a8c6110ddd05ae0a786d1076e097436d83fb00fe1f0c1c180f70c222cb44a88bdd0d722eec5c98ccb0fae1d240b54951829e18444a7c6eb17751b6e0a786150c2609444b883b704ba053c30a861304a218441fd80f70db6157c2b481d1129e25443518c8303d21dfc088881116be37924a8c6e31099253e3098615129e25644a84953852a30c418949518dce2d2c5a490410625253e371861310991b6e07b86130c2218545ab81d10db62d843de8387161a1ae45a88b4519961f5c4ac8783157d1ef607b8c7719d51b6e2b483fb13be17f63fc880d18e909760a786150c2609445ae87bd129e0e242b4814f0c2a184c12883b70bfa0fec07b825d0dc61b3c4ae880f022217d430f86d90db63dac70046cf8c2a295212ec94f07f6053c36887bd07120edc07b86150c2609442fe8bef00421b3c2fc8a2704ba298c4b984cf169a256c1ce425d81ee0974885877e929f254c0a747bd8f7a053a2fec6110c2a0fec3de89530bfa253c4cb89508bfb18541fd80f70bfa1b8c3738a55131e1fe4406831314a1263e1c486151b46073c4ae880f062626da4aec77d0fa2124c24884cf0cd61b0417f82b68bfb03dc30a83fb14ba17f45318959144e25744018783169a3fa24aecda312b7073c4dc4959854a0d24353830f19b60bd22fec3890ad217142fe49538c26185451847bd8c2218547af43b7829e1854309825114b20fec0a7861521de1844309825112ba0edc4ad895912a60e242b482cb00fe109c3de87bb0fee) (ReplayFast.packedGroup 6 0x2cf43728b388bfb0c441b145f59f5643c22a2c52909490ad640082b48a073d741b4446d8af641c200fc01f0dc611b212ec37d04b911b6236891888e3014c1d8802703d511b6375801f803e245c00f84598dce24c2200cfbd08c90ffe3098560838b07fc487401f803e0714487801f038a07fe373891e803f0ffc7ed81ff12260ffc4958549065e25642a2852903fe0714363856912a625f400f8903113611c4236866b08e629045c88b4303a2100422c880f0bea1b64380447188e22ae45108ad9158a10040e885390e0111c62b4829508e220a43f488f511ae246420087ce88e31a6c3508b9087ff07fc48981c508e2261c4ab83ff03fe25644a986b9075a240c44d88e511ae10044ae81d11046295a238c1ff122625640ff895711aa0ffc4ad894f08e22ae45108a67158a2b04200838903a214e423985fd19d511c64ac81ff12ae23541ff894f12b61a6c2b4889b052a239423886f7100a1fe43f28503148228745a1450388e214e4281840111ad253e2b48a4917022da45648a8d129e1a84237897a92b72e445e38ba315362dd423985691722295c56c8b510d42074414a8fab1b45255e363832f0a5625a40ff8952929707444ad492b8a8a0ffc23b895683ff0cbc36381ff17c225f435c86e71295187618180b283ff256419786c711aa2f844be81ff0dce24ac45d86e7121a15a4453829511c22404200861c92bb11c41c4840119d61fe47b385030a5e007c1c4840103d239ea400cff319d51c060f48e868c3b1a8423989808bfb1c043fc4545865e17f21ffc9590d1e071419786c7029a149481d861d03fe1a9464b847d0a8a151c1ff895d055a04a4400494f951a28745a341ff865e05340ff824308ee1494363897d129d200635284150992006c2768800930f1a944c2c3110fc526067b18f0292b7256c50f497d8a5625a2186c6a7061a1f8a4bdc2951f5525d62998537170d25be299853711e525a63098bac92bf15a42fb495d8d8e3e8c12141ff8a4a05341978c9b0a3a07fc34c4957829a0cbc6338c9b081207fc2a84873839a21ca4aac0d1030516c60fc85b0909b07443df47d18cc20d1c1fa42a58712430487d8592838b1f4419781c5109a0a944a9c91512a31b9448c494f8032008c400484d853e21324a0c29508e23f4a0e2c1c51281252e470845b11a525061528be0927b1b9c49741c58dda1bac37388d5038a2f9246ac29f065e2136188884c902b205446444d389a62332465c0ab0aa1230e33e87e288ff11fc78a48af88aa152a42bc0ed025921467d687a6909b3d4416144d389a623d240ac4d711c5204e3f1893d0d81200608987668d670a540e586b28ffb1d9c02681808e8f40442cc42a58e8e1844152878f0b351f9e22884148fa31f443f381c519191f9e5e686e5038a2f223e8c6e31e96071630881c48f8715c42ce47c18c2234523c8c6eb10991e3e02990908ecf05f40c080cd01311d2600c8027075d138e5ba84e316211d1e2bb82428dbb245c46884dd11dd1a662288550838b071412144db9caa157477d44d589aa25ec26c88ee89ab136c26a869889b72d8c5b984db161d135626a84e116291b3e46986e311a11a6659184d3171d17f614f810906220b122fcc2ab064d136626c84e31195157e46684db11e9155e055854a85570aac15680288a0f23ec20088d48a0b141445743858d223fda18dc6910d8e0aac2bb868c86271b9c48a4303834e0d9215bc67d092a3d92152cf510b41097623684a283ff065c7b0416986e6106200fc01f12261b9c49540218c2a27e200fc01f04ba0e1420b845300421b4432d402184ba007c01083850832105c1bc85fd06f60a942298f130f7a0dcc34983fb2076128c30a84cf09e207fc1818569095203d40b486e70bf20adc3f2880f0bea0c4c36c8b9b1e022e2a15bc2950efa116415b81d1169d05a62ab81d11232234c0b4845b16b505a62b485c702d107fe54881ff0dce0c6a277c531158d0c6e58f8b89176626345cc41ff974a2e4c5e98b2d15be2eec29884730ada0a540ff43078a661e4212ec01f0a423f1c23b851906361a4c277841508a640ec42b801f08ee148428c802109de17f47e3831b082a114c3de86cf0d2640ec30a813307f6157c12e83038a0e1b9c3a4425d8a4211dc12e86e70dba1d1c4888313060e28ac1818a4084bb15a42ab869904ba25d422d896e84bb15a412e88e08d332d4412e89908abf157c4c3891f0dce293c18386988e9329cc549830315151d1e4bf8989060625a236ecb4316960c0c58446cf89e232bc1fb89290cbd1a665dd83131765198e0e889b48bfb13b487e45f995aa2b141818ab68b5f009400d810c89df0e1400f40218042007c1c28419004e105c22986db04850e1634986130a4e40ea149c53917110086277801f1f8e1d9c010801f05261a4c29086cf20750a4e00f80210a421a4c81d861521de184430984770a3224c41c2856902660fec0e8884d00fe0c1c18985f50dce187c36c8bbf1b4e0a4c0f781b50b7511663be87f7057611642c843858a421a4c4a8903a860f205440987490f82198a181c6990ad218bc18983bb0b8e203c3fe85ae804313bc00f80211f8e1b72010c01f0dc6008212ec07f03a231e41c288d282d317f42c6402188ee148428c86932076184c30880210c2a04cc5f783fb060e15a40b485f90dd62d4452b8ad900fe))) (q (q (ReplayFast.packedGroup 6 0x3542534ccfb14d130d66bc85891b0530c66928d22985b05840cf42b3817a0aca415d02707810ef641583bd20a9059e30b81669857185c2cc4c298c2a2eb230ec33b0c39309e06780969833258c4f2804f047d2f9e348869517cd301e12b903498030d1c1b44893912622ac07b885a97df06240d44be982ba2f72527c5131e55198e3318c2d149d2f9e13181e88c3b295430e4be595de2a4a5f1d04721652f7e7e6879c97bb02f45498421212d2a460618a5e88b3116448b44df89be24524acc03d1521255e4ac8957123108fe11e823f03d516c634f85b097af16642cd82bf00a607743468acb090a00a25eacea71c460b4c7684765830a30a211ac76504692f36349833b18392f260e78301052a32ca5e3c01917a92f1615082c2978718642cd4bbf81a206a25dec527074a128a5dacbaf19fa34ba5d7cbaf0432084c7384baf9cce088c74c41a18aba06825d1c6d10da605fa5d0c6930d8a148436b4a478e9e067a514c36f080a41b41c64a158082291a4d6ca29142a073c4d647558eaa0dcc0354b9d80a2128a5c8c4550c912e3e30b85a09713038c0738518970f14a42544b8182ca057c6c94b7f9d9a16a474d483d86da16a4139883c96f711348744b79816e01925bbc0c70e49157e10b855e96eb149c2554b7396e6058c0af8d9e96e736540b28e3094d329a46c24a23944635ea5b7cd891b9605846eb4b6d9b8e05846e94a699baa05846e44a239b8a05846e84a13942629a40e58a229427073c0e68a1296d717845ec4b698172059461f90b2904308c403442c1858220820e0c20d04120b840e04b639f4a09025b0c4510a26418a2c0c18f064616025afc4fd16bb11448314b5789fa05525aac26f184d1da60ab876896a30c443604b4f84e640825a6c371088a0f025a4c02d00c52d0e00b8b42968f065409741ef80a600a41cb81ee968b224403f88e0968700941d84b41804e00941578aca967f1ecc08e4b3d9c1e0b3470547a38f461c624cdc96b0bb2266a44cc89b113214dc4534b23818e2f9a588c1bd040d26a607489a8961f010c0894b0d802e01ba0ebc5a903ae0f02584cc6f07822c1e00680130c492c061158d0095f70f4c600437b86f6147428c859d15e30dcc3f3444f889e18ea574c0e102592b5e0c9812e95a703dc7f4428181820a040324acf887a119a0f7c05303dd2afe33a82c30da62afa195c32b058d0dee34385190a3a0dec3f34ac988a2104a563c53d027a1cfc3f64ac38d8618345d645b98af216e255fccb50fc50c2e198830a9563104428b430b86163062555c05313812aa62d685a71db9074e06481d2954f07041054a41805e03740af80bf027a29040314a9d883e250a54dc4b1137d2a662259076952b10fc2599076952711141b883be8ab31564858435386a61b5a548c36d079a122c1c54a8d8c061922545c52121692a268428a879f9e332a41cc44d035a20e2540c603082929fe05f8ace94fb14a47ab4a7b873e427a53cc2cf059a386253bc19720760d3253acfa520f5282621f8a0894e709c45804a718c2e3282536c197219d29ae05d8e32829714940a541db8c32076a4f2c32b13c929962908cc494c703848794a6186f241320ebc22903ad20e62d6883920e9297e1f1803300c52976030800503f9296650483d71e76047c008800315e1295e0228f7294ab0a240594a53808601ba528c64d0cb529366a68d969497111c27f8cf0949319f433f80f2948f032c04c4a458aea0e5c2cc48298a4a20a236ec6dd0b41290639f8704947f16d43464829905214746268191016528e635585bc946b10640354a31830a056a517c051022528b62bb8a18829300a40a485f8945721fc37388768fb707943ed4a278dbe39ca411c6c5054e28720a5c14b1045287623e90369437011c03849a9831a04aa4bdc5730b3626a44bd4a198c22166a4fcc03917d127d60db824693cf210405949e5853e0b124f1c9e312632464375893093c71b8c373891693bf008c63449a980a616621fec3fd02fe060c4d480e320d6014403589c186e600a24dfc0db023d26e6145826a936f033c7d485a0936b1b8c375891893671a4436b86810b351b761d785750b35137626e86e30db926a601380230d8a056c7db80b10eab1d5403542f986f2104a17ac2f905ea064c095447f8d22269c348898908fd155e05485568fb70ce43ed46998d3214720a1c14302fa061c07949a7853a40da4c1c98305e5265e3f3851c828f051c28c47db9e2a25743ed494d8d560a9c34647db81fe0b122afc94d1a4e1f6c72d44d989b2157a11ac1cb0469263e0e5907e931b0be4076868c93170f541f68d5093131ab4615498181fe00a24bdc5732122166a4aec2a1054600a2153c2a712f51976834865c929b25744a6497b855200a24bcc64d0cbd25be7628d5704323ab24aec223041e34d24adc1090591138e6a98ec304323a9a270c5291e0a00a408084a489bb137427084e289bb2cf45bf84dd1799138627084df164925664b789030a7223d240ac9791029255e486894f8a6224024a6ce910fb6351210bc217046608bc10f8d3292570394073868c923f183c36186d691ab203c74882211a8920a629285169047121428c480f843608c469a4805919e1b9446948018992301c26247e9849a2532234c45308d11f3e2e38bde8baf17742ef85d713b11c060e789b28db3) (ReplayFast.packedGroup 6 0x8a63288d8c804308a46c6400f8042363454e8d7f0452003a54ecd8d0a8635e4112835f1af9191e32b88d483af35ec0eb8d7d1b1a086c010cd8d0a8635e40108d8483af36340eb8d848043008464d8646824b0dbc54e400f8a8635e2005c2d3001240b482c905d001e080a004c0090016049258bc653162d345e21f8d8499fb35fc67dc3551b0133de6058c09004603bc67b868d13121aa41054cf7804616cc1044ceb9f9a3fb467582cb05d6048c6b94ceb841a36142d183c510fb0f746c646b59b1235fc35e86b510f91d7e220875e99af065c2a84cd5850e33361aa8d7e999717cc1244cc58ac6068a660c5a71b1932d621b8d7c9963015406980b2994309bc8104aef87ba08cc1e08aef00d1322e1198d8c94e72b2c66b472380b2302c604872300c235e401581b5006600a45658d8292e30f042d185a900da35ea4a1c0c907961f2446a86571b191eb60ca812a8edb0f2c6c180470ed91cde1e082518b523632036c737041100fe00b806c80430db4539843f12e2075c6be80c90cae00841df803f08a6361c46a8c8b153900fe068805500ae02cc6b9818b04a100862c4803f06da1e9c3cf8a9d1286361c20e90950e1a1eb44058a7300ce33b44b881d708a635f432b85ed0b5235ec02c90950e1a409c21f80c918b2008467680d101660624816826f1b01075e64d8d89127e360c1b680d114e610fc1a38d79186a00fc1af8d7f0452075c6bd8f25003208243e1887892e3326c6c4893f1b060db46c782830ca235f41a38d7912e208a41af8d7e993703442678c9b07e601ca64dc0471e4d325e064865708d529ce1eb83d3079633b4323cd89127e360a010c5a300f235d403d8d8718120a0c2d48d8f1af6114c30186471fba105c66d850d004125c62d28d83186a0f3c66889710bd91e6639286250e22004c2034777843636323b6c3c900e118e66c6828384e2194c064843f07aa18e45398231045e086c1128ced1afe35ec6bc85431fca35dc6c0828319a20dac00683710e4a132c3388d870f32157420e86351b1617cc3f342838c7229cc10d8d7b0ca60324138828304961eb43f986350be6336a31cc5a507aa09c432980c9087e1dc43b68777204e1ec43e68cd1078a18d431c81d308d60dac1b885370be610746c387e71b15324e0c9812f097e36241ec8d8c992318043264c8d8b5a0db422683c681170cec045818299130f2c1eb8d5a9907158c2aa8e449863013c0874bd7817e06725dac0a91e491c1e38388f090b3221442c80f71101051e2928146959f109420f8d86952f12cc0914a79887e158c1e9846a948f02dc7dc41158092045246ac41f159d234e06183eb08d61cc4031483b9f7a119a2dcc6a30c7a16e23dbc011077d1d863b08e771d4e084c6a947618ec2088410a8d268ec3396c1158d348e2b1c5473382331a451c5611382291a81138e17f8a791c4d085e10b88d509c51c1e67288a68a9f08541108d30897338fc1108d1a896b08ac10a8d1c847332c411c8d09043237d222bc0ef02a508e6641821b1a0107c65da81f118d230c20f8cbb5044a08ac10a8d32838321047ae41bf994a0cd4088413f827e06c646986e7119904fe30486610e0e142c09f81bf07aa06c20dfc13f07aa06fc09f83d71a2506fe30486610cb604fc2a7863f032a12fc2a841b19082182432d8661027e0f5c0d88d57051e300a0d8c6090cb618f409f83d70e0e19842a781b105a60b3c6a081bf1aa506c642086090cb618fc330863d027e3d1c1eb8d21018e10fc0d887e30d4e3d740c88d1900f2037c7fc8273041a35020d8c6090cc2196c31e813f0a9e1adc17f88410c7e1c1c7a383d71a42031c21f82790d1e06fc6a08273036234640c884570166323c0678cf9038201dc028902d1a123ffc0f841b184e601e40fa902d077612d425c905d0ee6080c0d681b10ec208e2383c13f0f6e1aee1ea83d70796357a2a7c81b01a601bc02383d507960f4c777413f9082182432d863f0cc204fc7ae445789da15420e0c6c3038215cc4bd8bd720e507061d683b306e642dc2a7413f827e1edc6b380c31b42206c304865b0c7a198434780a9032a065c0c581911c563ba471e86bb037e3adc13982d308ae1c540298e84837f1b0c34781bf092a070222bc0c31dd2394c06f807904e60b4c41d87071ff236f47ff845702c2291a41dc0a90c121b0c54b8c130866026235dc0df1ca63ba476e82cf0d7636f441d804d02ba2a5c04a47b78c1210dc330413f8c12198421b813e8a17034c03a443781a601ca09fc8410c12196c31f86611e8e18f440d83ed1a3e0f846ac813f018e152427681bf1a76322421e86031ac104fe36186090cc2196c31f863d10823d1c68f813f0d1e142c2898191191e3cbc2a880cf0d4a13b421b87e3075a15cc5eb897a8a17180c28e8fbb056e13ca09fc0c70be6126c64281bf1ac234ec21e8c8909fa1494291850b075a345c86c805319723ce41d78cf7062a0dac0b084070f6e04fa644c54f0a9241840ca8191095a355468881f51a2d3216214850916b906fe3618fa121b206fc1058bf78032009c1d941bf8d1e1a9c3f18209037e00645fb4b6f9b322dba641c221046237a2640c61b1e2131fe33f86890b6d31ee1ee8da098f33f8c6e14c779b3638b40b18dce98d30884118822b1cb11cd64c78735049d31362d48d68987f058c6ce4c378b52)) (q (ReplayFast.packedGroup 6 0x1ddc10e80131af235f467683c10792251a11fcb47013e35ec2d680e91aea01e400a908b1f4e0cf407680eb002e008c6058c0905960b8c10187730d1a06b43bb907b1af235f42b9823f1e7115e62268d8485e3092483c8242813f03b40758c0b181229d4178868d167e15e404f8fdc877b101c18a8cca802b008c00a82070c0a363c6c283bd002a028c06c800b1816302416582a918ae168c2d986430e6e36344c480ed090a35cc2a98d8b1fce1cec84a83d51a35315e00a8b3f80460822302c3bd002a008c30f82771b021814103820918ae183c1a482408c0b00540118207077a181413b8d810c3e005401182ed0b6e082253ac023040d0ef600a8023077a081a3a2d0551b0d0ef600a83bd1b1e3f7413b83491b010ef600a80d900460ef422a84531b0a362c6c3874504160b2c51f8a751ae612dc7f38f3d152529d601180150e8a082c6058c0901d203b417882eb14e928fe1eb876d19d9027e15480e905d6027a3a2c3bd1b0a114c6c3837108aa362c00a80a301b2009400b801d181630242d18d8d07aa0f043d3873f20320c5415590550e6e03c46ba474198b635ca1dec0230492007400a8025002e008c6058c0905560ef410487378b6628fa1dec025062a036400580ed090a03c42408d73083635d46c3864d0b4636141de85531b15027e83c8cda802b0074011800b1af609d41368d8f1afa005404f8243191e192204fcd7b04e6360404f8323004a007400b82ab002a09d46c780231816302430087371b16335c2408c6d098603ca39bcd7b04ea363c3018d870be609cc6c0809f064635d418a80a301b213fc82a87450e22028620383711b09027e6bd826d1afa002c00a801d0166008c1448240802b35ec1368d7d04e6360413a8d8f013e0364011800b1816302422a8d8b002a0d341ac824905960aa46bb83550c0215744c682ef167e35ca00ac2751b1e114c6c38d8506e211546c5826d1afa09cc6c080a30142036418a83231aea13fc82a87410e8a409c38884070be6435c6bc81ad002a00c4676876d0e6d317e582905498bb0d546be4c35801604aa57ec2d105a633f2102cafd040a1c0c7e68fed023a00446c28c75103d0816010820500c52bf60038003006204746bc873b1f4242542d1881f1b0908a66c282290b4a3632114cd8506da10fc1e483c1204e1f24114882e959f11440058cb107e92b3664b8d8c952f02fc03147b3801609c46588d7c840b0fb46c64127995a01a2010c0c3018e0812005cd85004235ec0058d730326360413981871aee031c0938ced07ae10fc3d986fd151b08846c64127824e2b320ebc3cb17fd049e21f800b1ae606346ba8079004235ec0c38d77018e064c6c08273205a409c0ca8d8b01620f243af864f024e362425783c51f2e168c3258d8e801710fc0108d7b03ae35dc063800b096e362c0cb81911b0235d466c827305a63462093c3c907e2363457e8d828017075c6bb80c7087e02a452c8ced001636040c78d7500f21ecc093902d204e0f141e48072824f1ecc0eb8d77001636040cb8d8b0aba10fc0638a5919da049c6c480211af602c413a826d1b1e35f454b83c907e20f146c190270f9211942358acf0c9e2a3254bc1d71aee10fc0638a59086e33b23d9c02104a235ea005c1d71aee10fc06380211af609cc128800a83af10fc0108d7b03ae06140c5818919da35d46c58d81018612dc0fa4127887e00846bd84b3024e35dc0eb8185031233b46ba8d81018607d2093c0c70ac61ecc09347c38e9e068a093c0211af62a5c09387c2959b02a403948759f4a09223e1c2d31b010f6606280c1040b35dc0078cec824f064c0c781971ae6336441b8d8a804300840de812680db12cc6c2402181520f6484483d900da35cc05482df1afe3c9402280211af101b6102806d07b108160548207003206d47928d2319d901b603680a9040a04646c685ed1afa08944258d7880db02a403643d99b1a33b41158233046235e46bf8d7d1f0e0b7c6b98c5d06be35da093c2091b1a361410382cb0b4602a409383d919da0f743e18d8b089621d46b984b71a363cf40914875830e35dc05f80690e121d4456647c3832a062c6b98c5d1aed0f666c68f251f3a01143e18c3510f1049e6c282091b1a36241ec82070596168c05481271b1606540c58d731aee31742598a971e4a1cec023909518be360a093cd85040e112c2578d1d10ea049c6b94d239af208ac6c64d1d8962082410385a3059636146c6812307b21cec84a8d1b896e0f1268cc0791ff1326e00683c718eb168c7d84c5d99da02fc62e822b1af23e1c7d082cb0b4636141ee8aef1b1606446ba903d0e763cec84a870900c6001c40f4c5d98ba0b2c5884c5d99da02fc6c283dd15de01a46c5870303223fb481e8d7495df02fc25b844b14b127b612a829092e30b2c103480b818624da098c19302611eee16d8aef1afd19562288d8a8bdb034c1048f250d5635cc6c6801b005601140238c351b0636341f0800f1aee034c6c2843f06da25c43d387ab0f3e1fc41c6841d159e42043f384191b1613f42ae84b70a79109e21f803107da019c38687cd0e16202c38187b11f9a030c32a8d8f0ca21694668846b08ce17b462e8c4f06da361c21384510f76362c406853718ea18ca32ac43f00620fb4033870d0f9a030c22a8d8b0caa27b2566c0c315992a7621e836f0809) (ReplayFast.packedGroup 6 0x35cc25680f11af600246c582d3024304846c780f308aa094400a80f11af60ef43b9412181e235ec6c280150b5a02848168773204e41743bb82031afa004c0d683c11af20f5c1a38cec81e300246c5801d1aea03c400581211b1e115467b855082430a1c6c2809f1ae6036401182ef19da0f5c59f85a3078a1eac79d820705960482177cd85013e008c1038d8d0bda0a0c6be4287813e35cc2568021002a036401180a1106907ee22a90f483eb114452740a18012362c00e8d75001601ec6c384510a26152a004cd8501b2027c6b980a11fce1cec84a80091af612dc00a802119364162050c009014235ea004c09f1ae6002416981f51b0100266c281fb1b1e16b404f8d73096e005406c8021001241620fac1f51afa027c6b982d1199907ee0fd80f3803a35d4012802300f603cc6c341fb8042027c6b98d85096e04e600a80d9027107d604f8d731b0a12dc00a80d907b207ec6c78139004601ec6c381f50403180c12441fb87b2027c6b98d85096e00542d680ed8eee03b20fac01d1aea361404f8d7301b20c541918d8105a63f9c379834282a3094407640f388a6180c1248151083503b66378b07078d00766c2809f1ae6005403c80ed1af60a1c6be81fb07b2168c00e8d8b096e112c39290951a360f1c1e4801306da18946c18219143633b200ecd85087e07d46c082871afa007400583d9040202cc04f80790266005406c8025002e3f1439f82ef05960d3418a82ab028203cc27e82f085df01e40768d7b050e35f41ec81fb0b4600543bb877283eb0a1c6be80ed1af6027c6b982d303e90a1e0768d7b013e35cc03c8d85002a03640058021040232c46768287087e35fc2278ff884030bbc6c7809f1ae601e46c280150876114c22a87251b0e362c84a840683f70bbc6c7809f1ae601e46c280151afa0f641008725212a07ec22984551b0e362c203c371096e28fc1df41fb813e35cc6048c0b001604cc52482ef1b1e35f40fd82cb01da35ec1698d81080e362c00e80b307b2005403c82011f8a1cfc06c800b20d20d3430183150e89101e00e8025002e008c648834d18da335a100c2ef1b1e361400e800b087611140598d870c0641a20fdcd85087e35f40fa8d8107b20bbc6c7809f1ae601e46c2801501b2007482c84b71b16300c5f9872120d107d61ec82ef1b1e03b46bd809f1ae601e46c280150046002c68b8fc503ea080439f89ef095a12dc18a8d8b03f609242f986031b0e0dc485f840685df00846c282ef0c7235f2177c09f1ae603b46bd8afd05dd113e1698cfa85df361422682ee81db03b459f42f18902155a177c09f1ae601e400a80d91ff1080603c801518a903b66c2843f013e04cc07680210b6635cc03c8d85002a03640128017003a008c0058c0b18121be479d80a11fce41446c584ad08aa154c242894d040d03b65248c7f0b6e1a1c07940a1804625c204fcd8505de361c1008d8f089e007400582f1016602d40508d81013e35ec0748d7500f203b400a80d9004a16b422686f9211618d43b98c6f0c4a1d0c3f98d8b05c60b2c00985f3078e18ec29c8b0502810bbe6c282011b1e027c6bd85ad0c09080607680eb18163024100857905e2190c325864f001603a40508d810402180c6c3844f003a02cc05a8d75002a0364177834d062a3d746be82850ede1cfc82a8d8b0986335a321c2010c06361c2d186051b090806227801d00160bc405980b50142360404f8d7b01da03a400a80251812193432485a30c9e36146c686051b0e0b8c20d84152142142420e8a77059610fc1ea846715ce0802302c44f003a002c17880b3016a02846c0809f1af603a46ba801501b211143028d8b0c6b01e43b98b090596324a302c0790ee61be4165874318bd113e178809f085335ec1dec6011b190c76372853e85e3008421d80a11b02027c6bd80e91aea01e400a80171816302437c908b205a1c943a187f3204e1c440fd8d8f077a36142d682f106da360c18e85f30c6a363218ec0d9004a008c1248243062a0c740a084fd0832186c21486d685e310ec05583c1103e0bc21dec0e91aea01e400a843b013e35ec37c87430e4a1c440fd8d8f205a409c05580171b0e36142d68371189e0f04178cced079201ba11fc22100d107ee21d80d9004611542298d851b16361c27f905506e20ef2050c0e91aea01e4075801500460cf40fd8021014210ec22a84530e4a36146c58d870e2213fc1b8823f080d02860fd802101d235d419e809f1af601e407680eb002a008c0058c0b181202842d18d851b1a1804178844f0be6180c6c58d87089613fc3cc46018016086c1108d7d196233b2227c2f10c021a343548550814307ec074833d01d6008c0508d870c060bc2050c1fb0142361401080e91aea01e400a80eb01da345c392871106e219340058c0b181217cc20384fd089e15e6300868c889f130c2a940a183f600840748d7500f2005401280eb01da345c3928711067a008c6c5844f1b0e13fc17885f30141113e30182e388361054291851883f700846c780e91aea027c6bd8079002a15e4816902703f612b46c28c8d1f2e360c1e48a1b10fa33b20fdc0e91aea01e400a809f1af615e484587f303f6362c66086df067a03ac07480150046113c11fc5f305e107ee04f8d7b01d235d403c80150af240b4813908b1f4e36142d6823f1afe0b34621820303f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14341a9808a800b0284032800f016a05446be80050e061c24385801d0ea23fc46bb86ff05090016050800f016a003467680610002001200ecfed002635cc007800906ae069c6bf8bf5003900160a88d7d0142004c6b9800f016a00346769021205a3fac7e0870320ba001403481fd077636120a8c065002635cc00780b5001a335467640a1801e02ac1de4065802635cc00780b5001a33b46c080a100ca35ea079c00d19da3e1c69140a1962202840798d7a824306d453940f3801a33b40098d7305960812050c0131ae6360400780b5001a33b4032ca8d0b7d004e00980651af5004e6c280131f9a080c256800d19da0f5c21f8251078901960098fcd040612b40068ced1f62168c6c28d1719c5004e007801301aa35dc10180651b1212fc6c5855d0e9602d40d140658406003c0068ced014235ec7d886a90e0602d40538009181630241f5806514be35e46c18f87036a0ba453940a18e0600346768a8d00db003c05a800d19da019e6c283d700d1004e6c28d7d00da35ec136800d19da086410184ad01421c0c7e68c3b00ce09440fe80130785019e050870300da35ec10184ad001a33b41ed8d8904a212fc0338d8a814300346768d7d00da35ec10c8203095a003c05a80a11b1612fc6c483db00d10286136800d19da0864225800f016a0542036cd7d0406003c05a800d19da002400581290d5a0b7c1748d7f045a01b4381872280db36140068ced1afa002c004812905be35fc11682eb1b0209bc10184ad001e02d47e68d8d07ba02840368d892132362c22590da8143002c004812905be080c35684ad0b46019c35a90991b15019e2258fcd001a338c676405980660f8c033400f801e3632010c3d700cd003e00785a30452003c2d48d84801f0034676800f00b220fc6bd400f801a33b4004800b181630240078221045608cc6bd8d791afe3fbc7c381b505c210ec16c802114e6360c6298d84801f003c6c7800b014235ec07980b281430284007800b1fde361463f800d19da0f740048c0b181204846bc8f87036a1aac5398d83024600cc84a870d00cd028605082299f6235ea090c00d084e33b2050c00f1b1e003467682750042361422680a081e709d40068ced087600846c280a187ba1bf2007c00d19da002c059802107da114c6c28d87189e425438680f3014231840188d791f42003c6bd40a1801a33b4110822b014235ea079c00d19da114c6c38d85189e425438684551b160fb4010800f1af616d4031800d19da00246058c09000600cc0188d831af23e1c0da8a7305960ba43a0400f801a08fc676400d81e6168c006800f05e235f2007c00d01e6168c6c282291b1e363402a800b087e0f5405984530242361c3e483711055003607985a31b0a08a46c78d8d00aa00246058c0901a635f421f83d5061235ec2da800d044a08bc6bc8d7f008a3e1c0da82d900521cdc539836b06f2360c1e08d87204e250a006c3091af636340698d7d1b0a0f5421f80f30b460154004800d192e1f2481383c102460dc46c18d87008e06f44e0400d81e608a46c783091af616cc0698d7d016a02ac2d18d851b1a003c6bb800b181630242ae8d8b001a09bc6c08b1120c20b9450e8550801b0f5421f83431f9a408400683c08687195c1ea88090dd617c2184cd851b1a0f5421f80d31afa02d405580f30b4618041368b0881e736146c68fb11af616a407980ab016a034c3008d7d04da10fc1ea8b0881e736146c68fb11af616a41148d8f001e35dc02a800b061203cc6be82870166361c21f83d508aa0dc46c583c11e3220ba079cd7b1b1a0154005821b01e602ca184cd851b1a3ec46bd85a905e2195c6be42f19b0a08a46c78d8d001e35dc02a800b050e02cc6c38021087e0f5422a83711b160f042ae90270f92119467482ef808e3c92114cd8d045216946c2428384e240b2114cd851b1a0a0c6be843705de36246c28d8d050635f41ea86510042003c6bb83f11b06048c11490271b161f2456782f085df0bbc4278d851b1a0f543288021089a003c6bb8a790f921f3481383c1078a0dc42578d871b1611443d9872485df36146c682831afa034c1ea86510042113430f800f1aee002c2dd8fef05de0c246c183f11b1229e43e4902707820f141b884af0caa361a184cd850c3e16ec1778d8d00160a0c6be80d31fde0f543288021001e35dc0918229204e362c3e4845105e323546c342ef9b1a0a0c65a428788a632c2101c009186904e60228070824710fc1e58aec8243003c6bb843f08aa362c3b6855d159903ce6c28d7b04da008421d8a3f04a22c22078c33d06cd03b616582df040a35ca036c0ed01e235fc0368d7305be0832036c7031fda0834165806d024503c66be823101da1c243c5820d05960c22076c06501433e846bc4065806202d454b80651aee088c06a8d7c813f15cc2cf401d9ef635d200ac2071b0a08241b685a31b1a008421f87ba8013361400e8d750012112c2228d8b126a361a004c0151b1e03cc0108009013e04e46b94015804200246c2809f1ae6005c00a8d7d14b23d3c67640159b0a03c46bd85ad0042002400a80ec8013008425680a1013e35cc0788d7b00120b446bf82031b02361412881210eee3172090c0f11af600746ba8015004618940d68323155a35e479c824b1f3235f2004cd85095a03c46bd80090242362a101cd85013e) (ReplayFast.packedGroup 6 0xa5c53347998c2e0e9429390aa8f1b3dbc0e390a48f170e6c61547779eca19ec2ce47738a5212aa3b7c67b0cfa13c464a4577841606d62bb81b50b351db6210881c8bd331e463b816502be36422ebc76d0bae435459485e913f51db63b68b3916d628323b6cb3721aa176c4ed47618ac6395a3a3c07f0005143e77783cb1de50be6287845105f10c862ae83208e8b10f421084651f7a02123a0c4b309623b1a39bc6211415120e242848300511c96221865308d51c8e2298a808c8f03241f086468e2b075c6318c248e2301e48104321887a031c7c68ae0831f063c19084568dff2adc56a83bb1589163e2b381cf0b1d0a4e1498bba8dfb14cc2988b188df31a4c58146f385a23972375c55509b5181e1688e288c0318044e381cd039e287a28dc047076901560c480d100aa06a21bcc86b01ee228a170c443162d0156099852501a201541bc840f0a361474601868705c2181c369860f205e3e143b346e9830e0d8a35ec4d911a11ad622990628b1f17242c746af977a1a1c53846ab83b61d1a339c67311291aa6477886d01ee2292339c85d01ee22f22b0c67f0cee1582098c0eb02611586342868b10e9054e0a9851c85cb0b942b0466d818e29e2181c335060519666348bae8cab030441041d38886074a1fec6c707f917f610c85fc8c9311146784643883e2a72184c6c306110de602a837883af10fc0eb463b816e2d2231cc02d16f118d62578a988bdb18542f642ed82e60bb216ec60b05b918960c68f9a8c1b1ab4530460580aa295a0a4c32f02910aa6154898c87fb1b341fe46018562252a2fec2791f0517c634a89a68bdb0ccc4dc422f845e203a2eec5dd1349178e5898b1d0a6e2c6a2e8d0a7137d172e19485f88b7f033463245b5819a430a076c51301d916ce0278f728b3f02e4616458d821a04440288a64802b098c00a4585809a0dcc21683b085af180c7a8406d80da0f4c644406d80da0f7c1f58d5880db01b477542278ace0b5c2e190fb044d15e630a8bcc8ac3007c30d85608aa70a3c64c454f8d4617bc7c38d148147062c0514547867630a228bc6151e8914461c48b711f961f4a045c3330115140e49c85cf12d5134e09f8a50889f16347f9844e816720a420780b30973151c0a344b58736427a240c81509a6239223fc527094511b64ef8e34889f0a5c15d444d8f1a43c2213c3110cea401a206c33106220b0c33f86bc854b073c1524407853a11fa172c60d0ac1027e305809e85bf10fc23342db80720e2c3d1808285af13445b8400d9eba0032108c2df0421053672d8e7305a6383a06bc455080e065c4ce833503062104601814d05ae3d74349869501c62c3c06b42d797e6053433986930d2a21040cb8407133a0cd40c180e308aa31c416b8a5515f22ab216bc36905b628e20a6c197080e267416b814d06990b5e4208c03032e101c4ce83350306038c83584550692144421386d70d56103434682e505ae0a7428183691722034c52a860b1f6a07a4226846d05be113a236c211089f28343718a0e889b07a422782110899113e0f482df089b1ba43728a1088531abc809414d829a4182213c45517e608b4326440d88da3114021865901ad102e21f8a58880f149483043d98ace1a7433643c3866217f20acc39b171d054e0a981590322145a1d9c051221a0eca1dec0190046043a1cec86911d203dc44f437b81ee0e721bcc0d11e910d0e5918faf174d0cae2238ce08613183c42942f181c60552176c0cd05d7012404b42e988a6419216fc761043e1c52004c0090bc60b7c2ee85d1179d0b7e2f182df17b108463b08715043a084469742e18c1a103216fc5850bc61f3a16cc023002e07aa165cc870b390a163048c7d00a60b72128c2511d823a3c1098d7084a3153c6a1822b1cd108fe11f825109721574141ce65044234b2128c4b5045608542ae8d3e847f08fc723855d1d1908fe11f82131c9a157475f423f9a4215746b7422d8d862152114c6150815089e1c4858a840b0e9c8624203867605f20fec4511e8107ee3698360837b14c45cb4151970a14dc5cd4121973e25d45d840f3830a2efa076c191203d029e40d86ce81473d0c2a840a18d223dda045c28b06c101b664483e31ac5019e39580fa80cb43641bd4061865e1b1c3498c1c802b033c02580991e1a32e2009c42d02d1003e0628282801b0cd41b2400b818e305a004c5cb1662434459c4005809a2702001c0050596000c5888d7a800b000c6bd80131ae600341028cec800700140018009001609b41398d7d1b02003c6ba83231ef6056c29283510305003e0098d7300c235fc0078015001a33b405a8bf51e761c240334061800609cc6c0826d18b9005600780ab0852003467680f301da322c6bf40058006003c0068ced01aa35f4136826f1af6360400a80f3044600146bc40158006003c06a8d7d04de36041388d8f04da35ec05180131ae600346768d8500da1c0c67584ad096e07ec6c540039a2e000a002c00f036a082435580a7001a33b40048c0b18120b9400a4003801e029c0068ced0012302c6048065000a35ec00180f305b60b941768d7f044e35e40da8015824200546c1401d853e0caa001c065000a35ec00e80131ae6003c05a800d19da3fac00180311ff235e41658f86803b003c004800b1816302403d80791b0e35d40de83231ef62ab47ee815b0c1e)) (q (ReplayFast.packedGroup 6 0xcc457682c7027240ac039830b003a02a414780d11fc10b1e576904908520cc409c8ac32056286c039830b140a0c44163809f0152034406984f709aa1b3c2eb8207187a3a2c57d8dbf1d962dbc4194afb9d660f2c7584a4d949a1b3a57cc3d71d3d15d640d857495df0cc41888368885310a45778aed209217b41988a052056007412348099012352c69582191cdd202674b88091cc52bde69583d71d052bbe09c8aed89e62d440534ae78cfe0b62570c31113c52b5e11082331d3e392c70b8aef1d49281e2d38c4c93e727cc3738a0692bf257c5964acf87d60f4c69d427f84fe34f2566cd3d07ae3aca55ac4e31c4e38841698ea494bb1cb412949fb8872105a3b8cd6d07c63bba214c429156909fe75883d11d6509b6060826d04fe1dc480d905d14b91bf6119821d07ae3ada2f1c9fb0bc61bf45924a75805e00b40014917817e068a35dca750d750e4e3738bd2840b127c1c9820491ff245c26b88fe958740ac09c82c8956f40ac09c8a1b058e1a2c2534ab1965e233a4c5c4b71dbd15ee5588b20837b1a540de44979316354c1eb8edc837b0a7c4f2857b092d04860de81208afb0c4c497457b8d1215ec2be82f585ea0b1255acab5062224b418886ed122d2ad680984f30d8125d6310903282432e345e58539024106f64ba81bd02412ac63738b3a84b7258c12d8a7c932f3b7c75485a91dcd125e24b868c8a3b0c44755447788ee265c1b9851c9557199c24845b18ada18bc2d847578d8a340a2c5c0c300c50cde0f083370eae0b0c1c883a312b909762b4858b04ba1bda102c2050589265e23b899715152a860e787be91b7244422f88da92f720541cb856a92ab01cc824902b12a91eee105801900e10406083810113a90de61bc88ec828704b409780eb0285081634582048b8b17143dd472581921c920dfc6cd037d1b66063897a8343031c0d0440b817e102a2bacf170db1059e1ca816687fb1b2c1fe43958aea0e522b0c31f0ac104c6173813082af40c400b81570d9a1b2c36386c50082010c0c042b380ee0aca306c0250c1911f622a8cd685c309c417040b388fa02ca54fc0c5194109d613a8b7a92f710fc57d47db8c1625ea2b5c7db02090dfe1bf856b0b150a8e574812d0546328a4adcef11dea0f446b743398672256a102c2a105ea08144ae4a9d8a86300254cc263153d1ba60978ad70dd12a3614a838095030a5455a45798d8e15e23d9c307052513d627a8a388cef19dc3d94a2394462e0461f8e2e82a305442998c20938f271c84f4a7d9ea2258a53cc6110d223d5a082c33918360b24082895c94ef0ce445e895d058929c605480ab034e0d3400642d985860b1416c8c30940b0a8450240a587ea0294538438181ee0e0237cc61b0df129d663d83d507c23562539cba50a622e4a538c051021d298607087ac94bf0cec0504395872a30aa495c92b021d29661d28c2a94af15d423c8f5489bf137c476487f90fe21ee372887a943b16742d0868714391aae30c86aa94ab02a41484a4f816229424c6c13914361682203c98d0aea101a406c531178107ae013801b03d5177600b809885270a4c5cc44b988fa12e22e2c5dd0b8a1774406415388ee14840a980e30a39232e05488ca947f02b48064a3987ee2bdc79242f582160bd250fcb9d09490bd6081802885530aa417a4a1d8da2128a508c0e3021d283e22f8b0a93f7178c2998539162925c6049852b02fd257e3738b1e90fb3e94123487588e621d2349c69314f920364b88b268af315e43498529065e21f23fcc7f9101a257a2c6cb890b190afe15f89fa941b01345504a0b8a5232bc252847b0301274e4ec86ed13a526f64de8421083e36c24deced3084a36ca477c03314fd06064778180935f26f40e889ae80130024770489783f237d242fc89710bd28161de82c69083210479645b3908216ca2e5c8410b951aae42086aa8167210405942cb90820b2a0fec84103f90036420800c93fb21045fe4005908200124fdc84114e5276e4208aaa93af21047a4461d908218724a6c841129927564208c8683df21040f74149908205224e0c8411381208e42088228fb721043ed44079082101a270c84109c12576420895c854f210415342ab90820aaa2fcc8410bf1059e4208166938f210480849b990823d1a4d3c8411eb126964208cbc933b2104601498d90823c52014c841005126264208f0493032104783489781ee225a2fac5670d3a17d24bfc61b10a525f619a897c8bbf0cd42958ac28b8b177c2e289d692e3174c4ea494b88e60f6204ec09d2016012425444839082120c55880288aff15fc34642ad855a0a7c086457f908215fa4a1cc39204906fe36981be91df28c40c148d1872611fa45ec841020a2602379c0e1025505360a686f3167a3842452c36d071520e61b6883891470a5415c489f9d1235ac1098eba912b3cec504487d845a007a0fbc29b03ee0cfc16a425380fe094a43ac5c91dfd21562908caa909f084c70a483f81be20aa41ac43f077d20ae27e813c905318645e648218676024c30d826a902b042419c8b87101f1a2c16242cd859e0b3470d46078c0e3ab2404c2231a791fce23b8f088f9f1a341928b628f771eec3e78bd10bc22cca3e7c5d50b922caa3ddc9db13fa171c50241378a7214cc09b897e8f671a2433f86850d16415c2de46bb966a1aec6b347a38536) (ReplayFast.packedGroup 6 0xa1430482dd02f62ab40a2800d0c7e196a16ec1a5034e0bf20f3c061050a0b740db81e7074609020f3c28500c218440db82dd0722014c556865b0c7e198428789a702f622f40f34285803e27d2030c9e30d1e21cc3088f2307fe007c03082dd050a0ebc0048f8090e700240f44831884a3c6c09147b7887a107c41842df87960b7a225cfed1f9a12dc22587b7106d096e3d9825a909f04b4097801717691d0676487411c3e12bc70e4577909e21cc440820f0aee12cc68648819a5212cc68548739292088c10c8e9490bb3a24764820f1d75213e42e84b31c1a213c687487192021b9447e461587da0f546aa41098212216a146c6150c5201cc146826a90df1fec25345f58c5217d4039486d8c2e32da42ec5771cd91a5667783d714d10afe34a82be90670e945c748158a4a0b22154c67d0551203e74f844b1d491c7e1bc87070c4e0e720b3c6910e3d040e08183cb14d100a60ed802903c6059a3a3c6c50a4625fa354c88f11be0444354809b0e8e21b238fc52b0e3d17062e089fe900b2edc37386ed17b50bf630482fc8d4f1a9c4f147fd9a5e10dc73841cd839e073450b46a78d4e2ee23fcc29d18351f3e37289148f2314cc4f547718ee221c40e7888089c31b9c383447985262442154c6870d160aa21d3c47909c20e9c08384aa8ee30744439476f97be22923afc7070dca0de217ec9fd0cb50246295809105f9120e292814b090519be33c866e804f009c8844757852e2a02248c389092111fe1d2847e88ef148423b475586022a820dfc6d5037d11e623c88d08e8b1dbc7bc473d9f3e1f3a375c0c70ebd0ace21f82b28ce7057433946bf8a5e1baa00acbe700291636290858d195d1af67f990a28d3302f43a241018d0e04045c346658c4e26821a4c3490491197619a875687470e8c1c881488beb034c13545d78daa09aa2e0c6e713e10a0e141822b042a34fa2bfc6c30afd16967ce85a48b4f3e141fb45a58daa1b4c3148438813f027c6ab4577929234ec1078d488aeb1fe47ef450f80962a6227bc20b21922f120eec1dd09ed13e6305857689ef27544e3415b8302056c3fe44d980320252081cb7316da000a045c08b02050086018802082b701340ad449d8cca4274490415b83020264054815a844f22b445588b9116a22a44598227116112665a586e716b511c6055864a88bb11741f483df07a63bb222ec50f07c20f54775440d9aae0f5c774434b955e2462171c5190a3e1b4454182e286731b0c39e430b90ca1b9c437430789ae22c217ac4730be9096e4938ba48243096c09042c98d321462149c6e7124909d61a590d284b7096c13a85c3060e29ca13ac151175614c45ca425b84b6170c149425b82a22f0211ec8870dce22420eccf8906c9041608281d903be29da004cae1001208767fe89e2840b1b2c36286c90d8601ac3aa89fa83c31e4446b41b395621914128415390ba0d0443740ad815a33ba084c1f910d1029e0f8887e803b0c2c4b1834c8013002400e8311014e13cc11e8814814f2d4400ed0130012007427c8311014e25ec40940a7814e002400e84f909e6042c188833102120ce410282c508e21a142a3410b8a5214ac1d640a7803a002427c8311102a13ca00ecb5113c50026198801d00120c4405384f9156d029e0048311014d040e46788c708be2332056c5e90426288a04fcd1305a63502004c33115860022045c575122a117446b400980121b0c00e83310d2a02b4185900705921a2c33f8689011608b417a849d0942027c10e863d0b81022e00e8331015a0b2421386cf0116127c40d408b815a002421390d90d9e175c2d3808b015b0024361801d06621a54056822d0206126425089e5058a19fc1148b62820702b400e800906621a5411682dd020613e412d84f70c7a042c36d90ca82070cc43f185a50d8102b600e833102a6014c056827500a6432a056c01d02a608f4004860f03c2040c05685d7195e13643b881b31ad908f619887e30d8219fc24f82c482a71aec4024103803a127c08181e103b2175c4ed84d91ada06cc11e81530ee1096e27c825a85eb1a5482b41bd95f234d2004c01d0662002416482f5093e06f217ac0090116103426c8a4c80130024053c4f9014d096e19884f7043a042c0ee8a5705e90026360801d066200240ee81e504b617120fdc6e713b90026198801d001207ec2e2c6bb0361136626c86bc88ff262423f427583ba096e1cb82f483f7014c24f8c2e8013002404581bd881a029a045c42709f100260de81df03b2078400e83310116002417a8373043a13e40568fb504ca432410b86bb13a5022e14586152136022c0c4865d035100260de81e1001207ec5a885c510361af43228ab11df907ee00e84f9015a2bbc7da81fb04b6242210ecb510b8a203a056c4f90d7e19e43f14009803a07840de826519723e8405686bf16a2171440d86bd0c8a00246df8d6d1d7a3bcc77e80b7043a09d2407ca650b4e1dc635e85e30a923bea35fc33109f21f8c42985a58cfe127416242f592ba0bd20dec2290b4a06f22bac45b08c223720dec1d9037a1afc2ba41bd803a0cc427c8aef0d460d847a18189134a3f5c0de82488b4b0a2c75585a48b4f1dc426cc4d911fd169627c857489ef203c25344d58dca2d921e6cd3b079a34e2214c4290b4e16a476f44299d3e169475442c7940e34ec2d28d42803b))) (q (q (ReplayFast.packedGroup 6 0x2a4c2988402801b108420d80b50496093472d8f510be610143da879b20361f1431c827d08cd002e752844108363a7c0058dab010e392c06880d51a6a3a44016800d1d4210842db869904f631ca006c0d11a6a00b406a800d0882106c05a831d08ca31cc3e3855f208e207412582d68403406c379408780ee110420d80b5010e1bac816822f1a6a034c047c0591d21021e00684410836023c69a80d31d2209bc74d86810f921f1c81389ef208e021c750837108422a4c1958403096e38dc27e8e1706461892043c0b50c060c745358e5b036e3d44100824b06461bf4043431d883a109439183731d39023e220841b016a02ac11787c90fde1194235841d084210947508e9d20c613f418e400d8882106c05a8ea9001a3a440698d35011e3a84210836b08c9023e754800d1d22034c69a80d51c96106c0478321105e0dae11787c88643003474880d31a6a110420d80b5015618ac31688311d3a08bc3e487ef08ca14fc20e84fd20c508be20d901b0c75023e7258ea900ee106c375808d8ca23a9a006c0770882106c05a82710e4a40843e2400b9d3e3a9420d80cf019a3a44725800b1d4201ec0068ea904e2194c375400d9d420dc40668e4b019e3a440658d351d4a110420d80b50c3e023c74e800d083a0234219846506421f1c13789ef1d36292c2c08e36811f110401987b7083e31cc3e487c7045e088c3d089ef071a15d432140598cae3a9a006c04d1d42033c74880cb1a6a106c02c802104b206dc8058f512196003475382170fb6195c4ec839114ed008669a855f0042396a02cc441083602d4381870d1f9a1f34627846b0b46193c238400b819e3a44220841b016a002c381870d1f9a1f3402c84650e4a0dac20e87231d51002e0678e910882106c005865a80b3106c0678e910e4a3aa422080b508d6193c0658d35103e168c238400b819a392c0658d35083602d43e490270016033c74880cb1a6a02ac1388ea90c06016420a836b215a207a02cc0cf1d2209c475480cb1a6a023c21682d71d3a157c02c46fd82c238da379c5fd0c71195632a8ea680171f243e2901b0016000403146818836196e64b8ea68b6f01dc220841b016a10842328c170f890fa61f48ea68b3337ac285c3391d41106e1e481bd1d3e0f2c50d8e9c87df0fbc753433982ba058471b80e321790bee3798e16841312fc70b41b5836a081a060c74b018233120f1c3110cde1f8a014c229005203d43cc875e836718644c681db026a00a434890d91a2a2e3c41981b30666078c104828b0c8a1c1c38f825110f506ce11480291066044430c8d15131a076c104887f036609542f385d5124509566f38d09042637d20f1c6d7086609aa0a4c2a705f504d634080290c320e545e18599073604d465c904919321e5c3ae86570af60f543dc41358d9a04d42858fd4826b1b1434086790d861d740a4841b0f72114c1ea865b0b6e2ac409a414980d628fc7c38fe50d4e1e92014c52b067618644d98395067600a40a489c501c625c20a4c093072a078c0ed83390a56186412a8691201a40541a98148867314ac348833b06711bbe2c887d515551aa6772898b1c4919ce42f88c88aef15dc404463f916222a422f88b88c7b2384497845f1231184e2898ac88c0f127c51745f992863e4a2cdc01918290b365ea82cd0c0d15ce5678acc8a2b29b406b450d82c236d227ac1a713cd134e7da89e288db15c43518f870b7906ce86c81b2846b173c13e81f9046a1aca179c2f316310aee13e82ba85e71b9c58a42bb83961cd2130c3d70709070657b83eb07a634a2032c6111f1e019420c8413033302ac05882fc80cb326436286111f1e1a4403285150332070480e857100a625347c382610c7a16ea130c41508a616ea0e0c1990a1e071c032850d126a1b1430886911f420704114865d194a0a3c81d8c1308da196c625904505e6427c65d837d068e184c35c86c1099e0aec130863e85770bcc38382bb00050e1653a80628383019428686110d2240ec0cc8fa100ca143436286110d22070460f904514f6251c32e8c13189628ac0d882f3092e1bf41c2855b013e175426943859152116c45841c180ca143436283848333184450c90450cb5019630885730b3615cc84f86c50c223e3c34885f900a61b5460f806508a62a2c28c81171976121427a86d503820d7409681988ae718447c786870ae61f9c17145f9a13e18447c780530bf23ce22adc55b0c0e087c1198d368c7f28ac2a98ab511320c042adcd4f1d360884768455391761b9c45844f58aa61a444118fb509e90aee44888e100fe26444b2855b1569098613082bb06821b9c53742bb8dce299a130c26100060aec31f86e712c201fc51042bb956a0a541a082bb0f021f542498af50a6e2bca130c6a9068219cc13046a98dce3044560463f8dce2ae2309c9310dc61aa2284c12b104604a2130c6e712cd019628982f90a12019436286110cb60e1413082d689a723041a0892488f702fc034415382a6216a118c96f08f608c41108e9288f7351c10d8d3687ff184426943a380f6111481642dd81c20a1656585b284b7034c1b3417f830605fc0718b0e83cf085441c41cd8e4225e20adca3b0dde2a12048c529195e15143b9847b02b501860e689ae801b06dc030800d0c26024486584b50ae6090a0a2c25b0f662e4a006c1b703ce432c027804b1e46) (ReplayFast.packedGroup 6 0x3dfa018c0011d4a0334725855d019602d40cf874f203600c2000c41b0182392c01b8e9d000234d40198a7f00b236ac01b81fb1d39016601b8e9d0182000469a8a910e061e6c02c8e4b000e02a40b081a71c6e3a84077815509fa3982000c0590182392c00380a9019636ac000816102ca38dc6f5845700860ab2000c0371d3a032c6d58059000e00044fc870f0632035c098818f0aae385c41f8e3681af034c060836680b300dc74e80c10836057402c80d301963a446d5842513f21c643e681d31d5214541b3405982ba00dc74e80c11c96106c4778d34806f030472580b5033634d406980cb008e3a446d58077006e3a8c74f843f040204fc1178deb02f600d402c80810e1e03c48108e9b04e2035c754422f87e240aa09fc0c11c96066c69a8047019636ac01b8ea304020fc400386890cfe106c75385bd1272140c4b585d30af610a44b6813f20d1080600380a902ba05840b28e371bd630f424f89a2806f066c69a80cb1b56001c0608e4b015200dc0ae81611c6e023e1928456806f066c69a80cb1b5603047258b230ea61f34047803706e63a7c75084210db1023e0608e4b16461d348238563033634d40658dab01a63a4405a8c410106023c21083731d4100de0658dab000e19fc3458c9d193e00dc01a8e5b1bd6039430241a782ca08020cdc0c11c96016c0038e9f045e070c0cd807b00f23a8471b80ef0009066e02d80c11c963a7c11780cf1d2210fc0d3901b0002066c74d800f08fa3aa20d3c05b0061066e02d80c11c963a7c11780cf1d2210fc54f87030061030600080ab21e9023e003824b049a396c0dc80530556090202cc0070d1219fc3458c9d04961cf2000c4ad00023a7402c8d3515221c0c043cfcd03ae3a7a02cce9f00023a740658dab0072109425681d70f4e27bc82382d68003002c00040319a6a106c31d847b1b56033c10b4001895a001c00080871d4612fc74f8e171f3a34d402c8a091c963cec01840878002133c003867f0d161324003867f0d160b9c075880080631e5471b81a7031d00060558e9b000236ac0188e4b01a226e4748826f1a6a00b47488077083602d42fe893680633a6c0cd803104b634d203fcf9d1d4500c60008dab083602d4016805900623a8a000c41b016a032c06780cd1a6a3a4472580591d4600c400080c080b309ec74f40318ac632b454b4007800e002e21f8e9e800f01fc6d5808f1d46001c69a80cd1c96158c0678e9100160164469400b810e12b418e8e9d00fe36ac0668e4b000e34d40058c9d193e00bc0188deb1cb63a7c2058e170986130416e40c1953e030218ec08f1d46001c69a807f1b560334725856315221c24170c751122d01fe18e80ab00160b8472589b91d22001c69a808f1d46106c31d8a470e1a092c12687cd1cb62acc7a88ea90c0601fc190c43d1d410c76055800b05c2392c4dc8e91000e34d4016808f1d46106c20e8421084a3a8474e8af10be60c74754844304e2194c31d87030f6218dc37388d2863b108417dc31d1d410b860038d35005a023c751800b0836158c54b87050e121c3482387510f9a167c71b82fb1d3a0c8420e842105c10c8620d80b5015242cc04184651bd610f428542fb800e34d40478ea3005a106c54b870d0f9a1c148238563001602a421289f90f6e42cc2cc4201867237aa003ce9f019636ac0688e4b011e3a8c00580b5193a080474e8047000e10742108ea106e60be45788b5d0c2613f471b816105f604f406c80df0afe385c26187ac85f7158c18c8fc2800f10fc0688e4b019636ac0478ea30016106c05486d90f921f1c81389ef208e42cc6f582d7000e0efc25684b305f50b5e0658dab01a2392c8598deb016a02a404182d702ba058427e82f185e238da100c0d11c96032c6d5841b016a109401c86d90f921f1c81387a1208e2a5445289590106385c2438deb02ba4332047c00b016a3a7c0478dab0402034c0688e911c960c8474e842500723a9c32b82df0f921f1c81389ef208e075c16b84ad09fa155a190cf9d0403023c6d58e9f087e002c0558d35045e392c4dc8e91040201fa140c4ad03ad00867488e5b0042419c53542018156002c74f808f045e392c4dc8e911a6a36ac20d8201083a002c0478dab08423a842128e9d15e20be40558e9f045e392c4dc8e91087e43d464e8c9f097a1a342ff905b1d5108be6d58d35087e106c05a822f0e9e1f241408e9d0aca11942cf841d084238dc170cb611d410b5e05a80a92166020c3248598850310fc212908e811f106c06580cf1a6a3a4432a800b1d3e032c69a80cd1c9609ec0678e9101561c2c7f8808f042e20b466b8e9a84f712b425f840b1c2d023e067808e83f7032c69a8e9f06fa033c748843f08363a9c1fa821718b21c343e681fb192d021e465800a80ff106c05a8ea70de6195c66e400b8016003674f80a901563a942ae8e4b134a36ac0688d35005a0354748841b001a3a84043841d08be109418e8e9d1d520dcc8318271082a01fc2fe828080ff109474e8e91049a01fc72d8053036e120c10b865f1289021e0068ea1015202ac2ae8e4b134a36ac03b80d51d22106c043824b049a396c16b82e11d51021e05480ab0aba392c4d28dab01a234d406a8e91083620741008712801b157472580d51d2202a405589a51b56034469a844108360dc4210800d0eda1c4c38790270f36)) (q (ReplayFast.packedGroup 6 0x1a4751804907923cfc073870301d6162c69a40eb9f0a035e0348ea300920f240008e4b018e035c40b8e9f1c2e12cc21f80e70e96068a073cfcd1fda0efc008811e81af392c0188e9d00a201241e48d3501ce03ac06b8daa81d7031c0008f9105d610742168ea1087a11943e4901b104a096472d40e79c96057469a80691d462c8c3a88e9f141212b40c940df80d23a8c02483c90002155422080e702ba037c70b88171a6a030c0758e4b0ab22fc43a7875320361f3431d882508ca36ac72d841d0a1e085a075c0010042037c70b881701c2039c0348ea30aaa14bc0188e9d00a2327464f817302da05d43ad818714c636ac71b811702260a743fc80ef080e260c48183b506a613fc2158ea081bf01a475184b10232155429780de81cf01a475185550a5e00c474e805100423c7c70b84b101bf131c47a40d78042284437e886481830b843e54031818234d40218030818301a41be804900b60fe2007c001001e09bc754899d1d35005669a8001193e406c00a4069800203040d380691c963a7454887090ea2159448b40699c96035c02483f11a6a031c1e48001193e037c38480158c7601a46d5821704222aec00a40df82ba1d445eb40d780923a7c1f88d3500a2392c06383c9004200040878a1101b2039c0708e371c2e102c25684b71d4a152427e80d70e8604f40b08dab18ca10b463340d79a6a000464f87090c7601a46d5821704223e441338014818301241e480210002035c74e805107e234d474f80c10a9a043c78f8ea501b2385c25b8895106d030669a80c31d3e05740b9816d1b5638dc016863b0e061c1418c90470106339c20e8ea106e6412c2b586070182036470b844b027a2d7c75240d781ae3e1469a40d7804200040618a910e063fb418c80d70a9a04440d48ea5030e06140c484411c2e38dc13a8e9b0f2a037c81e8711067e22fc298814081af05740b980d680930084409804881af303c6d540498092008427d40499d46008426e8fb31d461204010ce9f01e20124751848700020f4c0dc84ad08ea074c07081c30ac615547258ea52002062c079875b098634d46d581a9034200b409f815d020e3a7406b8ea1054e03ac01041d3837211d40248ea307a603c426486a50d9d070e0248ea307a603c446641b980923a8c1e980f103260bca0d0c1d7007210943b74193895e12cc7528a611c2d03c602483f7009203c41f94049890e000424f8e9d0092064c20e81a1034f272469a41a183360682024c1a7083a012404541a7893e3a740cd84870002294c69a81a180662a44382879f114a3a7a0cdc3cb1d3d012624f8e9d000210946d582ed0092426c04c419389e2078424f8e9d000210946d582ed00920bac725815d03263c9469a4193818e4234548418f8ea215940cf41498a0e23ca0a3c54912ae3a9209fc3db17ca18ea098c111021a039c251412d9a6a01e464e8c9f025a0d4c1ae8e9b1d2209bc10b880a825b000421a825f1f51049e0208030822b3a7c54983c51d420ba421440f3809205cc0048f4c81e3000417740ef9a6a00b402884ad193e0dd41bb83730be23a8474f81bd17d23d32075c05106b2052206bc4ad193a327c3068ea101972f7474f40219d3e014464e8c9f098a16cc2bf8021083a2bc2060c0e10c0d02d61258698811f137c360892c810b02f441d808280b305740b180f31c6d00de8798e1680630004792400d884a0b6a003c001180a3e7474e8e371bd6057c03c8c9d193e4264752800707923a9c74f880f018e15740608dab00820034095812d03260aa474d84cb1d220d1c6038e5b0596051c2c48144801b057c25681d70f561d440d0400780e600060068dab019634d406780011d4a00c4725855d083602d400382590abe049a003c00d1b56033c74880011d4a00c4725855d0882001c344867f0d1602d464e81c304821cf418f8e371d3601e45aa400d80023a940188e4b0aba110420d80b5006e11943e58751034201646f580311c960034054815d02c20bc201bc425006e3a7202cc0011d4a00c4725855d0882106c05a803502ca030474e80370802020a01bc00d0156107421090631d4100c606880d5042e001c01881b9015202ac4d28dab00ee034469a802d01aa3a440008ea50882106c31c880b0e0a09bc13890471d363aa42b0831f0482180c125876d1d4100c605480ab134a36ac03b80d11a6a00b406a8e9100023a94220841b016a157c72d8639101609343828271208e3aa43b682fb0109003600080070d1613f400680311c6e146436886d50a4600dc6d5816102c6392c6f580d101aa3a4402c804f00a2157c72d826b1d3a093421289b080b3001c27e800d006238dc01b8dab02c637ac0008a8b02ba1a2433f8c9d193e24aa01bc001000e1a2c27e80311516147c71b800d02ba0334725815f1bd603940248115053e25741508411049100c6006815d000e02a4047400d8002003405a841b00023a9422080311b5600dc72580d11a6a03547488059000e14f425680d71c2e03ac8794059805a1fbc3f687f12036411c3e58639010209f4235403780023a942208007016a02a42ae80591d3600dc70b80d70a7a1fd43a9819e81af000475284b71d3d0306212840113f101660008ea5006236ac0d080011d4a1574220841b016a1d2c3a987eb0f9a14fc41784650dbe193c2108ea919a6180c750403781d6) (ReplayFast.packedGroup 6 0x1246d583fb00223a8c2aa800b1bd631442168e9d16ea122c4bb4077809236ac1fd80111d461554220800b1bd60574628841d085a3a7424583df00ee11943e487df136a13a203bc0491b5605741fd8011206a01d6064806f84ae3a42008cd3501860042024c04900ce392a024c00b1bd60124034ce3702c60032024c3fb00d201240378ea480d33a8c74f83d31d3e3a8c0058deb001a05740b18e371e52385c0378ea50aaa01a2037c51308a23cda034c4b3087e112c08987dd0dc6139a033c00b1bd601560b2800c809334d405b80119d463a840058deb1a6a00bc1f585550882018c46987031f9a00840088e9d0c6a3a7a010cea108a60232008cea30aaa34d41f58441001637ac01780630e1a1f34232841d20c613f469a8ea307d6002c6f5802f00c61c0c3f585550882234c74f84af0dca14ea006c049037a012469a800d00ce014c0058deb0022036401a802108423a840db89c0809300340338053001637ac00880db1c2e037471b818d00aa00d40008ea700de3c9c1e483f11c963a8c2b180490ca2195c7548e91050e3a8405a829080930034000806700a601bc74f83f11d463c9c0248e4a80cf01540008e5b00ce092c12682911d21019e0058deb006a00340338047000201bc79383f11c963a8c2b18c4080cf01540348d35037a209a008c00b1bd600d400680111d460fa40338d350c761c147d680f90562209c12580550f1e01a61258001052201a2033c00d00223a8c03383e9001637ac01a8e9f00ea107403b80fb0e4e1cbc18c87e100fe3a94257855509c901fe1b9800b1bd6184c5ae8e3709fa417a03bce9f00223a8c033800100ee12bc2598ea51c2e11440ca89e680ef01540088067001a0dcc03a841d090e01dc753851b00fe194432b8ea91d22114c20a834721b101fe74f843f00223a8c1f480bd08d61f243ef86b109cd01de2438ea308be023a03ace9f087e0044751806707d202f40058deb006a000404187190f9a119436c85550281019e0088ea3001a02f40058deb006a0004750842101061c4c39580fb00ce34d403b83c900e901de0058deb006a3a8c7508421017a020c38c87cd087a119426880ca80cf0fac0104011801637ac01a80111a6a019c750842115f20082033c0111a6a003405e800b1bd600d403e80571d3e06f41308021104e1c0c386841d04963fb43e690831c96019c03b8ea5106e385c4d4811680ef002c05e807d00ae3a7c130870d0f9a10fc1b980e101da02ca033ce4b00ae3a7c22f807f1d4a114487a40119f3a003674e819b1d3a27e4389872b204e002c6f58035001a122400880f91d3e27e438987a1204e1c3c2128077022a0db40eb8123071a1bc434e81c90b860a646634011801637ac06d80dd1c2e38dc4d482811d3d00364fc87130e5602f401a800d002203ea02ac0bd001637ac01a81051d46015474e83df091627e400687130022019a02ac1051d46193c05e800b1bd600d403e8e9f07a610fc042841d08423a841b980491c960464642861305f22d743f38e37094a13f402a8d35023e098202ac37300aa019428d41199d3e10fc751864f00023a942aa88d305de34d2024c0bd0ac619b402487ca822b10fc08a41059d3e193c0058deb006a10fc0828e9d022b10941e58084820b041400083f100e90416327800b1bd600d469a8c0f1d3a06f431d80210e061c3420e84210f9a3a8402b8e9f00fe3a940768b5d016738dc27e811e80ff02f421f846b105e112c7258e1721e603a408c40699a6a396c748855f0fd1004e034842d000231940058ca7000201342168373076a3a8c6328fa9020a01fc7528555088202cc009909321b102ce75284ad001637ac64e84fd0972052c2e889d50a12385a03fc001085a0dcc6328b5d01661f9a034c069197e13b44f140699d3e0134216800118ca3ea41b984ad001637ac1e483f109d634d475383b5005e030c21f81db00c6001438180d91f9a058408a8e17097e052a02bc4ad000201fc1e483f11d3e34d4753863b087e1c0c7e683bf078a0044214816108a6385c25f8ea500d2015c725407f80fe04ac69a407f817a01fc74f843f001637ac01a84ad1412018c0b887430e061c147e69047077e00440b98e3702c642a404188270276121c20e824b062a1d241204069801637ac0b2855d00d105ce2568e9f00fe02f40058deb006a018c21f87031f9a0efc00881611c2e0634000817308a6279a0b9ce9f087e12b40058deb006a02f403187031f9a0f142148ea682c3282479d8001081620dc0a0ce4b027f07f4752412b800201d203fce9f07a601fc0de411f801637ac0b180dd17d61c0a08cc4251d3a10740058deb1c6e058c000845b05de34d4413824b022f061c0058001025639ac0d480170ece14940a340c5818a0672089c0db096e150441b41078c6a21445d340f3895a12dc4d48e1681e3002c6f5818b0322392c71b815f033d03be54887310f6d03ae088810f009e258a073c033152d03862288ac920ca10746d580bd08c902360468ea881bf0cdc14840d7883a10b4190846480d302dc5f6863a80931d440cf4031833e12cc073874a804318ec05b8c0c801701a475180490016158c2d38e4a8017037c75280311d3a008464e8c9f01ae038470b800b01d5038602880e11e3e1d6c53181130d5a0a743fc84c1050903ae0348ea301d612cc74f40eb9d3e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c75180011d4a019c6d5899d1d52004474f80051d420dc4753865119a2409c3e4866c80230f24824400f801e3a7c00880491d3900460078e9f1f3a0f5c69a400f801637ac75280111a6a00bc05f80630e1a1f3438183191fda406c00980051d423a7c222807b00ce36ac02680211c2e036c08e9021001e06440cb8e371d360cfc3ac40219d4a004c0338dab009a3a7c0058deb002234d401780bf00c61c0c38687cd20360654007c0051d4211141b88fcd078201ec0009021001e279c74884551d5218ac02c84668023004c008812a802700147508e9f088a0dc40098e9d00421f1c01b83c100f6031c46a8fc50c9e168c3158bf31d5100de00987a70043001475089ef18463982009ce9f000a3a8400580211bd5004674f80051d42002c6f583c900260044010c4ad097e2a4c02b8e1680270f240028ea11d3e0dc4222800b1bd600041f88d351d4e031c0178063002a1c0c3a78fcd078210a4420856501e1004674e80051d42107c06383c91d3e3a9c0088e370322004c16f87c90f8e409c4f781231cc210a427e88ae8027000432888411d5100460028ea1083e031c0058deb007a0dc4222807b01ba057c0068dab0026191c0088e911cb604942c4879d14521bc42f981ab04ae090a009c15f018e063c3e54011800a3a8420f800105be191c3278e9104c60a42002c00b1bd6004c725800500aa36aa002ce9f0026392c008841d001637ac0028e9d009638dc03c815f00d201dc01b80210002279c0cb8e9b04ee09bc7548e910c06095c26c824280ef002c6f580131c96012c71b815f00f200dc0108011085e10740028e9d000202bc0be832f00d2279c0cb8e9b04ee3aa4301824480d30f2c21f80c70ce21bb45d4404b8042000403b80378022001474e83cb087e004c72580c7083a002c6f58ea5006e15740cf846502be1f2471b902701e6075a010c011000a3a741e5843f0026392c063841d001637ac22884091d4a00dc2ae819f08ca05740af87c51c6e112c7b88e168023004c72580051d3a002c6f58001018e0044058843b08a2114c74f8ea5006e3aa41e5855d033e05740af8c51012e38dc69a80171522314c06081550e0620bc27e87eb0c4e14fa008c0051d3a00440058deb0096008425684bf1d3e385c21f83cb17fe015e79e89be80433a7c0108d35142a092c6288041087e012c0098e4b018e002c0768e37040601e4292854b082e065c74d86031efa3aa474882771fe9008621f80051d3a0db4010804b0a5e004c72580c7001637ac01e83fb1522314c3818fcd0632075c34e80ed1c6e01e406e815f0e5204f43ac86f11e0211cc14b856f1ec5012e0098e4b018e3a942ae81a3006f3a7c3a58021000a3a743a7901b152234d48138ea50026392c008800b03ae03cc2258007800e385a010c00503363a72009ce9f000a3a740258d3515221c343e687031f9a406c0618057004236ac09180371c2e43cc0098187002e38dc03c843f000a3a74000902d13ce114c754862b04e20b7c7488059883a3df201bc057006e001474e804b1a6a2a443818fed000220dc09f4037801637ac06c80db006d015e0028e9d00ae1c0c548804b1a69015e2568005010e3a72025c021024e36aa010c00b1bd6008402c800c8043008403e8d35016e34d425680051d3a00440058deb1d3e40241c287031f9a3fb45ff880f137e0822010c00b1bd600840344049879e3a9a010c0131c2e07d4752800b1bd6036c0028e9d1d3e0f2c21f8837096e1cec84a8bfe800b00440058deb000a36ac02b8e9f001a02f40b281631c9638dc49f8d35037a0e1438180131c2e112c0fa8ea4802703a4879400586e6002c6f58001002610b4026809702ba008469a802f00920f2406180630e0a3eb400283b5090e03ec06d80dd1c2e26a471b4005809a000421680971f52076c002807f20ca1494025407f80920f2401080131d3e34d40618015103210fc753804d000210b404b845108a63a940a58ea9085216ec0b4865102a217cc319404b800210b47d4804d012e0dcc041841480930134000842d012e3ea41b98c9f075e20a42c24021809a00047908011809236ac008804100963a94751800b1bd6000474f84af0042025c20e842d1d3a075c5ef89588043012c7528ea31d3e12bc407800b1bd6008471b80dd009236ac0ae81071d3a004c2168555158e13f475386b5085216ec47c401180963a941fd8010809701fc0248dab009610c42178c9d193e3d12025c00b1bd601246d5807f085a3a745ba8431083a008471b80dd0002327464f804b012a057404281771c95012e0058deb1d46122c01e83df0082012c69a8e5b15221c143cf8fad071e03f4046c1d10e0101fe228800b1bd6008471b80dd009236ac751800100fe3a74046809b0132057400d8ba708261c9c27e8bea811b002c6f5807f1d3a11440108e37009236ac7518001011a006c02084131a6a13f41f28a4103fa392a046c07f1d3a11440058deb004238dc06e80491b563a8c000809702ba2e9c3938319010a392c0bc80831056105a042c00b1bd63a8c0108e3701ba0d0a041c33b193a247a03fc0491b56000464e8fa9190a2bc4632833b123d008600080211d4a114403bc19113cd00860248dab1d460fec0058deb0aaa01dc03f816f1c96031c0cf874f0ea63ffc3e68a9b1c2e06341f4882f004200044f3407f80ee) (ReplayFast.packedGroup 6 0xbca042c0850d820cd482480b9017e40ac038835700322ab40bd408582460bcc09280850a521b440858cb717f601b2085c12305e60494042810b00d9021619a868f045a29e44aa854700da0eb43b58084824b0cd436186c50d96332420c895502922122091ccc312f9047e36589551141047613580450bc904660fc83010001045e13f83cd07ca0f6c75741158dce2b52089c6e71729041e18088a2820b03dc43041018396290a07ec1f1145503ee79c8c1921ad03ae0718c3302da03aa07cc0f901f639241128e4c81f708541078e4e81f3390471f821b1c8d03ce1ca802681e30a5454740ef9f123c92076c383036103a646286e7117d039e27b800081c304c425540dd86620c443f1822915cd036635b849681af19ec3c540cb809220cc3cc822913be3cc2064c3010469031e29483a6818b0a2c12140c383ca0772060c21904d900e601c8114817f10dc181807281771b0c3628cc9146902e609c828c816b11b43e0403f807e056201ec1d10ad20a5c83f89c3056a1dfc3bc803d0e5a204482990e1049e17dc2fd83170176058c2118277089240e2002ca03000a1cda059c5db039e164c7f982b881372c442dc403f873600fa04bc77f0ffe12740e24095812a266c4c940958b8e17344ca4091805a00cc6dd408f8666247a044c5db0b25021e041808711ea240c45f89110f460bd448a40878dda0af447e890b12461d5c3c1894a810b0cd400f809081070104453407f9c761434728407d94ba1f4a03dc21519e901e66d48dad042633e203bca271ce901d650989bb135607444e6406f8c0227fc52d81cb1545003e3b8800e80d31bdc2c3848c80cf2ba442b814280c70bfc353891910ee3aac3f186c100120cc4213898709ee244433f867b099e13c454e88f5058a239410b80f508de09e424787d30ffe1cb43e7804f038e002443b8229110e1d8c487878b03ba235c07f825310c9016652c83a50201015e353855280ab1b9c45d404d8c2a1032025c20d042d01263f186c10cf61a9425a8a5909e50106373889a807f18443e840379bca37cc1098d06806b1b9c4e54005800a280a018c20d1ccd00be09c85f4804317845e440158c8a3b9a009c189177d004621f8830801f222444e81cb10f1003635f876109b5002e0008aa9132d001e5bf8ed0800b189c3118a008003106c00080071c9605740068dab001e00140618012800b001475080111d3e2a4c84a870d0002001c725815d001a36ac007800b1bd61c5c009c71b1a6900060038e4b001e061c00081a88023001c725800f030e00040d484ad000e392c0078187193a327c09789a9055220540a3400f9d3e001c72580011c2e004400784b71d4a15340ae8629001a36aa007c011001e002c6f58e1701b600147508e9f06e211140038e4b00f6004c54980150e6627bc8238649080a13f42f980211d4a13fc71b802f02ba05bc6d5803501121bd412581ab048500be0038e4b030a0f2401f815480433a7c0028ea106e2111470b800f00260f1c00a873313de10142f985a30042115432640219d3e00147508371088a385c0078013078e005439989ef080a15b42f986490e720bdc54983c90022002c6f580db00f6000475486310b56188431781d51cb600ec37a81ab035e008471b85010eea1e1c017833d06920b5412186db15d500be74d8345062a0922010c0051d4201ec0058deb01b60dc401d86f50356001c725844513de10142f9864909fa0f2400080211d360d1418a8b0d146100861918248802b385c00589bf1bd5004e00580571bd5004670b8e9f000a3a840058deb002206f402b8a92802334d40078e171d3e12b425b8ea507ae001c725818b001637ac01780051d423a7c1b884450186018c381870d1f9a1e6c3e68b4d0c921014233862109fa22bc754400f9c2e10740028ea1000e392c0008421083e36ac74e804d0b7e3ea42da815d02f238dc03a800b1bd6036c74f80071c960014750800f0e663ffc39f83a3027a13fc752818b134a1154754827100dd003e0058deb000a3a8474f8445000e392c4df84b31d4624fc69a81bd005e04b2003c00f0022019c6d58e9f000e41240de4007800a3a841b8901b204e031c0058deb106a001c38b8d34801f003c2ae80c70f85004674f83c900ce36ac007855d018e0014750800106e2004c74e80111d4612bc41a87ab204e1d443e480371645004e0028ea106e2003c2ae80c7088e107c07784651a6a1f240039027106900461e480671b56003c2ae80c700020fc400a874f0f9200dc0cf4007801e002c25780f3096e001c751400f800a3a8421e800f1d46004c1f78d3500ce00446d54013801637ac75280131d5200040638841032238dc0af81951c2e003c751856300623a7a009c01300ce36aa009c00f1d46004c1f780111a69004e0108e9d00263a6c13b800f1d460014750807b0002031c2b18b7717521f3401bc15d01ae3192010c0051d4201ec0078ea300263a6c13b80211a6a002c6f58037002236ac05c842317c63f1201bc00f1d46004c74d80c7000a3a8403d8277004234d41b7800b1bd6122c01e902d18d61e843a5838b083a108c6d5804118a205740628f7d1d2100861f280bf1f2a039a009c00f1d463a940028ea1001637ac0008067018e158c6d5899d1d52004c69a802f01de0fac54b88d31d3a1c34329804d0f9a3a4406b8f7c8027)) (q (ReplayFast.packedGroup 6 0x8c2c68a2b00a212b47ba803712ae06c40a184d712220eec0fc8eb480bb01747ba806192e6083202ec0fd008f1b0418880230b1a28ac02884ad1eea18a44278a1b008e0bbc4b9874502160adc79380a901a611c41068069065237e419e806104d61b4425280f500ba01b40068121044a1d02036ca2b0d820c4444d81cf176d01765158f650d2e1b0418880230b1a014425682ff1eea0174641889b1162228c14a87790f0a0b544ab8845122101860118a2b00a21b041888f7500c101a63608f75041a008c515805106220d341b2833300c3003c02e8c8300be226a02ec85d1c2612dc741402380ba1484011405d8ff61b04188805d00a212b47ba8b47004228ac2518a1f094a04342cd802308ee0c244ef8061094a12b44b9820b0aee232c4e4406186121a3c1ad822d14aa0b2202ecc49143e08ec252403d80f200f467982211b4900f6115807a8067212c3bb4031842a2c02014c18b177d008636083110042020a011d00500a100863608311005200c4010808503d100860188973005200cc011802110da00f402e828f147101767ba86c1041a0d5418880511456003c25682ff14aa04bc02e8de31cf2398c70982d31125017e06488b0807b21b44b980290066008c01090dd1eea1b0418880511456003c17f803d00bb0174449813c80bb03243df84d10efe239c44286e111d100f651586c1062201740e588591bee08947034031805200cc01180211456014425686c106223dd42408031007a25cc02f8de3073a19cc1dd8e8280bf072c42c8df70446083c68287bb1be101766f18e6f10b209f41bc403d886e00ba018c139005f206c0d8402980460084017803d0e8e3d9479986c1062203cc02884ad0902186c018805d076e00a440d85e31c09017603681b0807b008c30d802f07ee00c61998051095a1b041888f750c52150c09c8347023a035c7b2402f8c360ccc0188629005e09ac0698a388063186c3a380330046008402884ad0a9232dc0184037945601442568957113d00c651586c106223dd401880371ec900c681f81cf1eca224c351839d03f2172401840378d4628ac02884ad1eea00f40e7820d028a00da01ec051095a255c6f240338046008436083110d1e0cd429582e500ba00cc4e2874701260d7c0c090df104100ce010805d0a563dd43608051095a0cd4033868f05ca177c0118a2b06220bfc019800f01d20a5c83f87790f02414c3ea90e700be11bc01e88871106222444684d10d4201a4659403d81d2071483f877920a6439c3c1829707b200f44b9892080bf239c442803d11d500ce0f480611b81008e01086c10622044402e868f0066017c0df852b01120bfc0288a2b01ea0b94030879312fa008c4a984d10659017e3478c8101262084057835f07f9008e3608311004206fc088852b0112017c1e4805d0d1e0b9407a8a2b00a20bfc661802312fe0182044c1110c523e140bf40238d1e1b041888033022214ac661897f0bbe04fc5178023048d01860e581cf0cc626b45448a3a80bf008436083110222017434780330a5601442568481076640ac450897f001e34ac73e813f07ce3a2a02ec051095a045c56884808067044466f89df21be04d464040218d820c44019805d0b36008423f804f0d5d0086360803300ba0b040a08527145601441888f750d1e06c402f81cf001e22cc199808f004204ea02fc1b10a4e04ac0e0405d8a4e42ba019c68f066a0b9401985450ee6282c21a8f0e8067014419a81030bbe05045158089006606c4010c4d7121e0084489403381120a5407a8f750d821a3c17280c70356149c02884ad066a019c08185df028204ac515831105fe228409d897d03d200cc00782950d42384c695810702361dfc3bc80e90ffe1e140fb805d123a0aec444405da0a6439c3ec805d00be17841bf825d089e164c7e489130cce0f4429a84ba80671b0418881e901ea28ac17f857b12be018401980b2811303d419a81030bbe1b042938141025628ac028831105fe3dd40a188a1027625f40f48a13057a1dfc3ff81470af6257c0198088828f22cc45b85e11fbd050e18381b082831fec1cc413f9cfa00ce3608f7502ba28ac695803314fe390c1af8b11101104f645c88b3089a22d2064c911122a0324443413b8df21a0c4509029205504c60e6887e825b1fec837411f84d205da08bc33502ce2b4408f410382ce1a0c5de40f78d7a2132028c0511fb227ac37389e880a325cc02840f18b9208da028c051017d035e199867b109e0d1c1b286ab18e22922042c0d71ec9014635c8fd91eea22b447c81f901ee08341798051022e40ac09640518d820bfc1888083010a3dd445680f71fd21dfc40387ff11f21a7c0fc80f105e617541be858f11ee014427c89010b6223ea028c6c114363dd445682f306223af40288d0107b637ba028c33d0b5e0144086890101c60d042e580e881ef23e47ba86c1115a07e404288610622020c17980f501ee238c0818f7505e608342b941039436412403984a7015203443f98102825b37c41ef8dec8257286c81584aa8253165c0f44127839e0e2415c877f0f021ffc377412588c2283a080c1cf020102160428fd905e6206c50d845c810b1ae40428870824718a4425826a821702ac14781cc810b021435c80bf92021b9c47a40859fb2021205ccc390df604a42ee817a810b021400d80711036) (ReplayFast.packedGroup 6 0xf0a022c3ff004900fe00a8a2a804b3ed464c828f0452184402287450d7200fc05a8049041a01341888427066226140f280c303c619f433f8025194615ac508804f00aa147c207806513ae0c44151802b145611e4185801500fe004c56b8c36809b08a402687db1f6a02d43088a50809b326414780b105fa013464c8a2d018901361148c99051e02c417e8f50808b06c4308898d1f6a003464c8a2b009a0d441aa87e31d56083435280450cdd013651580150c222634006804d01b21f8a026cfb504521844004805b131a003464c828f0d221adc1af805d00b213cc2fc805101620bf43de804d0d7611a41d4806b182625f4219811100be30e478484cc80bf172c34a815280a318447da80090a9e0144528405d845200243ed8c990d2218447da898d1456005402e8c1306b608a41af800d0d6e0a3c2a7820d008a13b465484cd187201542968a4f017101162798ba10936255c022895a80bb1e941aa80ba80a308a43ed4037858e00da022c04500a1016602c80ca80b7006c7c08a45072a1b7202ac2e31f1e147a028ceb504423592027c745007e14b2025c1131715012628789b6808b0f741e78d5c804300847e4404380424162016c389039e005409386690cd6164487d8490802b00544a9801517c100ae1988a9d084d005602b86a705fe00ac0168331008a3aac27b80630216109c425829303f200546a085c903fd005602b8045005a002400684f105fe3aac03189850cfe328c021829303f21a9c19884f7084e042c425821706b200ac027822903d619e406e897d076a02640ae83c90466024400a4043805a011421382ff1d56042c42586a7130e0a8c19884f700ae0b342ad821f0466010a022c057060a1162021c2cf1a1900ae02b830500561a9c17f8459010601247558abf130a0024198833700c6030c54e867f058a012c07a80ff04f20c2c0068009130a19ec84f837d09e2133c0e3823d0dce23c4470807d092500b6041802b80560c04353805480570c0435388b0805314cc29c8ac4802b29fc726401386620c4428e80e6800b08a419987e31d5619ec002801306d200541a38bc3008e21fa00ac22910fe08a47558fb500260ccc1b48289041a0142009cfb51d5608a4009820d00b60174009c015000a1f8c33d867f0cf21a947da800d1d561a3c11483330496034449f86e9041a150c7c2807305862f0c1e484f100260d640148c81005a183c322800b005607f44de849880571914000802b0086085457f4043829a01dc5724029800200a47a1864b001600ac1ce8ddb1bfa079c6fd402d86b200040d2865d19621524090843b156a3b3c73a8ed51db6085441e401381a23c9419983610246004c3688c71205d00ae3548ed91b6e1c5476f40158c523ed4755820d002a08441318216802b08a443f4005805600b4066800517de00b4199825706c100160168043008a3aac7da820d00561f8c33c868f045205e408f808f0422001400a402d80423aac7da8043041a00040228d53005608a41258db5005a02dc02d83591da2017c0ae81a501021874387843b169d017e7a1864b0015016e10b887e80870084006802b127e3b5c1998fb50fc61a943748e231d56092c10685431f0a18a40008e771bfe3c746da81ad01b63b74612836d0f5100ae199824b06d23944144805b0c523c946da802b00862fe46ff405b9d563ed41998369041a0a2402d4045808a01761448eab1f6a083402dc229145601464f68210808b354c7558fb5041a000412580c11d8500de6a08d670b5a35c2019ca870579009e77185a91db5008e36984351746060c07186068043210c3738846801b25cc36080270c52016c0118a2b06220bfc7ba800d02162724177884b006617b400781c508f217240788e8b1d02379c0fc871c801b009c0118021145601442568f750c7e18f400680470066232c10680370a6e011449188ed03f2333a022c5cf11b500de48a85cf1221003636080210c7a3dd431f83110106009c0118a2b00a212b40068033006e0112006c0d1119611c4106800d122a24440fc86271d8100ce1778032808f011c2e485cf1239011e48d85db124500de0238037123a117c46c404791b6248a022c89b1222243c01bc4ad1706200c3c18755044d008e011812d004614a419a8f751eca0adc3378545143e009c31482ef12523e141818ba3064603ba013c3f7005d008e36083110046009c09c80450e8a1792013c023006e011c360831100a6009c01083f70761011e3a2802e806f008c3608f6510de19f433d8f550581008e3608311004616345158051095a3dd401b895710de017402f8a1d008d017e7448e7f1a5a0f941fc81b080bb166c0418629139224a4021902b1f0a02ac07089730e8a081c0e686d10daa047442e800f1906017a023c083039e071201bc6c10622008c2c68a2b00a212b417f8f7506fa011c02e835b06aa01844b980370e8a0e8403480f50942043407280e3064e1a3c041895701d20a0c8428097061208b40078087100901a60238f750d82008402e806106be28ac01b83a1184e014418880230b1a25cc3a2808300d202b409984ad12ae0df403c87e500f601b43bf87ff1eb624142c7890680f701447ba8505116101e6041877d0fee01b4459858f116901b604186b30eaa2224145880480d3219c431886910ea216a01bc9731eea1b0403080470622))) (q (q (ReplayFast.packedGroup 6 0x12542788a1b002601e40f890dd10fd008650d90c70026033c0108a2a803b278c006801709e200fc50d89e3001a13c4081801c8033403c47e8923018a3be200bc9e31f6a002c00684f1001203fc0119049205601c4039843721ee04e40448019002e02a405590bf16ae081c01584a90d061a1c4c0859d039a00a4125833306121be405e887f01f200d40178026806b038c06080e6805f0264079820f217236ba015c9e3001a13c4011807100e6002c054902b0112005c5ab813921ee10dc82480090da202142d08661005321fc00785e9004e030c0648994804f3a0406e8e848047278c00684f10b89002e4f1800d09e214a419a89550016008c01380dd01a2359a013cd5f01a63bb2011c9e3001a13c4294833512aa002c01180cd01b23562011c9e3001a13c4063402180f207c2005c9e30a520cd40058bad001a13c44aa801381e21d72005c9e31f6a008407789e3001a13c401180090a52125436480130d6e0244005833512aa3ed403680a68047278c010800b1f6a1b242948335001a127c61489690af229c47d481830cbe190407a402193c6003400986b7092a1b247da80790016008c0108027004a165c32c887e804f278c0118021001a004c35b84950d923ed403c800b0a520cd427880090122196443f8969004d002e4f18013001a127c294833509e200241af800a804f278c00684f1178e2d0c00986b71f6a1b2424a8529066a002403e857900f6025a011c9e3001a004c35b84950d923ed403c84f10a520cd44aa800906aa0d5c0118a2b03e2165c029402193c6003400986b7092a1b247da807901fe13c4294833512aa019c24f8009005201e407f802701b201a46a08d091a26027c6ab808d01b61bfc21f82731a5e035c021803b035a0384010402993c603fc294895500ce1b2401281670c161654322802f006e027c56a812515c5009e6b38d111a76355416980e4803b00746a8401393c603fc00684f11d5614a419a8fb500ce00fc4aa820d0026007608180cd1db9004e081810c8017060c0118a0c800f278c186803f13c6147423c800913c6400c4f185a3041a002c08384f1000e004c32584710162413c00e89e5109626744f180010fc60014013867d0522085c5778113035205d407580548027278c01487e30cfe004a014c9e30332413c0028a7c8027278c01281cd01f6401a003c013000d002e2d1820d0015005600a894f1231005629c810a8027012c26980df009e004c00a80348027278c4c3851d067a0cc41b184d300560d8406a81fd00a2012c06f804f022a00a40138012809f278c4c384d3067a0cc41b1836101aa00ac0fe8051009600a428e89d115ca2b7c00a805a805300a42778ad88097278c4c3833d06620d8c1b080d5005607f402884d30dd214741068ab50226013c025405193c619d44f18051016a0cc419e8363194605b4461805480a3278c1988009001a13c406f805113c6109c4f1833d06620d840598265175a017408d89e3067a0cc41b08009001a0d1c06f84f1014900ae4f1833d06620d84004800d09e20d8c4c3802b01461d9406f805701721a2c05b900719460b640ef810e80af278c004800d067a0cc41b1802b01be261c05184f1023a0ef42138f6d13c6261c19884d30dd21474106833d00ae001208ec9e3023719d46514057802a015c08984e28057278c06f833d06620d8c035836101aa002408d829112fa261433f842700560fd46238ca28237278c19e806b0cea278c19e833106c20d8c8038ca304ca05d45d640df93c60cf4198836106c60354004802501bd045e75589e28227044c3c889e8822714c429c89f6821b354469d8d1105a2015a085c53311e9041e36089e280c70cd4031404b809614e4406410381b2034c6a940c1818603042e040ff9fb6278a07ac1a509e9018e05a8062809301244cc40f39c06382427f8dcc80ff1ff40698e8480c3018406980d91a41018668f80cd1ca500be1cf83970756286c017849501e20184155807e81e303643dc407f873e286c017868501e212542948a5f00fd03c6305869281df1a8c2f785710cee06d436482b700c1023e06580ef011e27ca077c0250b81032e06580c9004a0e4c5d940e781922f3a072c0e5011e032c4e640e5939e032456d40e3819621fa070c3b9036103761e581b081b30f540d840d788c606c2069c3d7036103461f181b0819b0fb40d840cb8baa06c2064c5e10361031e1f081b0818b0eec0d840c38bce06c2060c5d9036102f627e8416817713f420c40558a32015205cc51f00a902de2428054816b149402a40b38d8a0152057c33103c500461e58010815b00544c74011817a004204ccebf1d7213fc71c4097855e160c030409583d20954007809399fe08846ec409180ca0232047c5c7036102360a781ec8113215402a405380a62f1c5a182bf03d9021e04a81b0810b1b442eb4045808a145a040c045069d01fe022887c80fb0114116407b808a2d0203cc045154d01de0228c1280db011482b4069808a3e92032c0450375018e02286d680c30114346405f811a056a02ec52300a9013e00a804e80b717247714059870e06c202ac90d0dce240a028c2d90cfe261200dc01b1e9d013e0fc8012809b2394608889a808b26d402240498cca267a022c68f08b10096026830d016a009402487bd08aa011435c85508093013401281970316) (ReplayFast.packedGroup 6 0x7c08280208027278c000830f1621003e00f800105fe008400380090e0e01bc019400b93c600240008007003e0444515800b001e00c4012828b002e0252007c03713c60024003801f022228ac01080250516025402686e719c9002e0048001000e007c0888a2b002e08e2002c00f000a08a40184005801e08a44f1800f0666007c013800d0002002c17f8021099e001c0048379002a0284002801d0f1a0172002c9e300020054006800f0c32263400980070012007c0138379022228ac18782ff0042133c002820d0036071c1bd80ed157a2d640718896802b278c009802700020bfc010800d099e00540148295070203b402c8b528053278c0038009003e009c000837914560c3c0178020802b278c01080070012007c013800106f2003c006800b061e0bfc267897f00ba250445c4013803e009c435400f93c6007c013800f004a004c018886b13c628ac0138001061e0bfc010800d099e0e041bd829503962892009c9e3004e003c012800911da278c00684cf000e002400f80270002003c012837900420bfc00a82bd0f021f547b780ed13c6009c01288dd003e185c009401593c60df400780251456009c0108009038e072c5c78a3d01da28ca007c007001e00540638019800e07a4004801f022200d46f3401593c6001c00081e90012007c088830f001a0bfc010802300523e745fb80151bce224c81f80f710b100564f18001000e002400f811114560c3c00a8207003100a60038009003e04445158ddf002a3a02011c9e3003e000418782ff00420034267800700ea00ac5468932803f278c00f800b12fa009c49e89e3003e002c4be8952803f00242f589e3006e0094011800d0016133c00f877f0f021ffc3ea8029008a02d48608389038900a64f18a2b004200342678007001e0714016838916f9007e4f18037004a008c515800100160c3c17f8021000e00ec00781c520fe03a400f809b0c12018c01485c911161acc45a403b845200de013857c80270174009402b8042001c004805e8027278c00680010016004a013c6ed12a1004e5d685a5002500760038159036500164f18001061e153a000c9e31f6a045c00e8009000e00041ce8a2b0042224c0028118800300045154005822e0832000c9e3000a00ac237803f022e0074010800d099e123c3eb87831f6a0834000810915a6154a002c9e3007e00144f18027001208745b389e1006e001c01f801d0222008451b81cb1bb607a401284d4806f001c004801d0069009e4f1801d0042009c35c810513c6009c35c887113c6009c35c8a2b000e00fc00e800902220084012800503d204046ed403589c20132018c009065900be55e802d15b9007601786e5003a0c4c017c01d069500a64f18021001a133c152402793c60024409401d93c6002440989e31d561ae400e8023017e00a4015802708f100ae00485ea8053278c01281c4804f278c00684cf0ace14442e48a2a8047238437388d6803b00744f14021800e020a00ec00b12f9001e4f18311000d006e12a80198062024a00bc9e300120c4402689e306220024270401393c6002c0408077154a214c009401593c6030c0648379004a40fa009c9e300263ed41888009022228ac58882388027278c188800905fe3ed444980e91456216414d87070d360d0411881f305aa1e1c3bd80ad0081002e4f180090d8e1b2436580b3015e002c35c8c230026044400a893b0ed21e2407481370e0d00564f180130cf21f8c36586c9001a002c7da83f10c5210e400a80171f161eba00bc0b30d9a1b0c0358365003602ea00ac3571e860812009c9e30d961b2405786cd0012004c31481571e4e05fa009c9e300161ae40598c23002a24ea005c9e30d9a1b1c7da8013086e01cc87b81d88013278c00684f1002e286c00989e3001a13c400483330df208a4045400993c6002c00b800d09e2007418780091456278c27889e3143603bc0f4800f038a032474280d31a5d002e4f18021066600342788017003a286c35b830f0936125400982290df201e40508053014e278c006801d061e03fc010833309e2005c50d80130df2126c05086b700a60c241148645092a01e4429849f00160d7c1338061145600d412a803d04a200640b28975009100864f1800d09e2005c00e8a1b0d6e125400480210026008c013827914aa0094007808f00fd009e4f1800d09e2002400b8495003a1adc0108a1b061e08340098023016207c409840218042278c00684f10012005c00e849b154a04a435b8495004e09e45158029001e01fc06580468053436418d8242804f278c00684f10012005c00e849b154a04a4187820d13c600342788017143603f2010c9e3003a0c3c00684f1002e286c35b84950012004c03c802101fa008e4ef806503dd00864f1801d001a13c4010827906be0d6c5158023004a022a011c9e3002e0034278801d1436018418786b70012004c03d849500f2002c24d809d093e07a45a18bc7001e025401e809700fe059403e80868043278c00684f10016005c24a849f003a0c3c35b8009074a07a40108a1b0936004c03c802303520184515800f03e2025401e827906b6059403f8969010d008e4f1801d061e003435b8017092a13c450d80ff002601e4005849f00120e940f48021083a232c011835f00c228ac11f809516d200f2011c9e3003a0c3c00686b7002e)) (q (ReplayFast.packedGroup 3 0x1e00f830a800b278c00180250452008a001c00300260042001c9e30022005c01b828b004a0004005830f02d60d1c1aa80050c521ae40038009003e04445158021001e005408080031bba37646f0801904e616a41b682b28023278c00b803705160094000800b061e05ac1a38629000e002400f81110042013433180031bb2378400c85a90021003e4f18017006e0a2c01286e7001d005e00d86e7002d006e0058629000e002400f8111009a254c00190dd084a235a00bc9e3001618a40038009003e044401387070696000c01290dd045201bc0f48de1168a00e2009c6e7001223c2005c013001500564f180050d72) (ReplayFast.packedGroup 0 0x13c6003400484cf0042000417f8003006e0014003837b0bd5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29965 : (runProg 6 (evenMask 217) (s29965,get4 s29965 0) p29965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h12 h15 h40 h64 h76 h84 h85 h87 h96 h99 h104 h112 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s29965 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u3 3),(R Z5183 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1879,Z6016,Z1879,Z1879⟩,⟨(R u85 Z2758 85),Z7142,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨Z268,(R (R Z4768 u12 12) u76 76),Z268,Z268⟩,⟨Z1205,(R Z5372 u127 127),Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R Z6344 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2958 121),(R Z7544 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z473,(R (R (R Z4875 u12 12) u76 76) u127 127),Z473,Z473⟩,⟨Z1396,(R Z5580 u127 127),Z1396,Z1396⟩,⟨Z2313,Z6735,Z2313,Z2313⟩,Z3341⟩,⟨⟨Z703,(R Z5028 u127 127),Z703,Z703⟩,⟨Z1717,(R Z5789 u112 112),Z1717,Z1717⟩,⟨(R u121 Z2551 121),Z6892,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R Z5215 u112 112),Z980,Z980⟩,⟨(R u40 Z1928 40),Z6090,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2826,Z7254,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4795 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1270 121),Z5406,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,Z6416,Z2180,Z2180⟩,⟨(R u57 Z3034 57),Z7591,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4894 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1485,(R Z5690 u112 112),Z1485,Z1485⟩,⟨(R u126 Z2380 126),(R Z6791 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3386⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5053 u127 127),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1753,(R Z5821 u112 112),Z1753,Z1753⟩,⟨(R Z2612 u116 116),(R Z6939 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4022 u12 12) u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u87 87),(R Z5278 u112 112),(R (R u85 (R Z1070 u69 69) 85) u87 87),(R (R u85 (R Z1070 u69 69) 85) u87 87)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6180,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2857,Z7400,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4821 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1328,(R Z5466 u112 112),Z1328,Z1328⟩,⟨Z2228,Z6548,Z2228,Z2228⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7632 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4914 u84 84) u112 112),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1566,(R Z5716 u127 127),Z1566,Z1566⟩,⟨(R Z2426 u15 15),(R Z6816 u116 116),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3445⟩,⟨⟨(R u65 Z853 65),(R Z5083 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u3 3),(R (R Z5846 u112 112) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2665 u99 99),Z7039,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4742 u12 12) u76 76),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1113,(R Z5309 u127 127),Z1113,Z1113⟩,⟨(R u40 Z2047 40),Z6264,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7494 u99 99),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,Z5499,Z1376,Z1376⟩,⟨Z2256,Z6664,Z2256,Z2256⟩,⟨(R Z3237 u61 61),(R Z7764 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z654,(R Z4959 u112 112),Z654,Z654⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5752 u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u64 (R u40 Z2471 40) 64),(R Z6863 u99 99),(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,Z3508⟩,⟨⟨Z908,(R Z5148 u84 84),Z908,Z908⟩,⟨(R u40 Z1830 40),(R Z5870 u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2682,(R Z7088 u99 99),Z2682,Z2682⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5187 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1899,Z6030,Z1899,Z1899⟩,⟨(R u126 Z2800 126),(R Z7170 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z272,(R (R Z4778 u12 12) u76 76),Z272,Z272⟩,⟨(R u96 Z1222 96),(R Z5381 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2145,Z6362,Z2145,Z2145⟩,⟨(R u121 Z2962 121),Z7561,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z485,(R (R Z4879 u12 12) u76 76),Z485,Z485⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5656 u112 112),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2323,(R Z6746 u116 116),Z2323,Z2323⟩,Z3355⟩,⟨⟨(R u71 Z739 71),(R Z5037 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R Z5796 u112 112),Z1729,Z1729⟩,⟨Z2576,Z6897,Z2576,Z2576⟩,Z3575⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,Z5229,Z985,Z985⟩,⟨Z1955,Z6108,Z1955,Z1955⟩,⟨Z2831,(R Z7263 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4802 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5411 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z6436,Z2187,Z2187⟩,⟨(R u121 Z3058 121),Z7596,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4899 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5695,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2393 126),(R Z6799 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3413⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5057 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1757,Z5829,Z1757,Z1757⟩,⟨Z2623,(R Z6957 u116 116),Z2623,Z2623⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4171 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u87 87),(R Z5285 u112 112),(R (R u85 (R Z1075 u69 69) 85) u87 87),(R (R u85 (R Z1075 u69 69) 85) u87 87)⟩,⟨(R u7 Z1993 7),Z6200,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7412,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4839 u12 12) u76 76),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1340,(R Z5481 u112 112),Z1340,Z1340⟩,⟨(R Z2239 u99 99),Z6572,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3197 126),Z7727,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z631,Z4921,Z631,Z631⟩,⟨(R u96 Z1580 96),(R Z5732 u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6832 u99 99),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3458⟩,⟨⟨Z873,(R Z5091 u84 84),Z873,Z873⟩,⟨Z1818,(R Z5850 u112 112),Z1818,Z1818⟩,⟨Z2670,(R Z7061 u99 99),Z2670,Z2670⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R (R Z4746 u12 12) u76 76),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1121,Z5321,Z1121,Z1121⟩,⟨(R u40 Z2054 40),(R Z6288 u116 116),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z2946 57),Z7500,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4863 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5505 u127 127),Z1381,Z1381⟩,⟨(R Z2268 u12 12),Z6708,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z7780 u99 99) u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4995 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5761 u112 112),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6868 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3531⟩,⟨⟨(R Z912 u84 84),(R (R Z5158 u84 84) u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u40 Z1835 40),Z5960,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2686,Z7096,Z2686,Z2686⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z972,(R (R Z5192 u84 84) u127 127),Z972,Z972⟩,⟨Z1914,Z6042,Z1914,Z1914⟩,⟨(R u126 Z2809 126),Z7206,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z291,(R (R (R Z4783 u12 12) u76 76) u127 127),Z291,Z291⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5397 u112 112),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6380,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7578,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4884 u12 12) u76 76) u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u96 Z1433 96),(R Z5671 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2334,(R Z6757 u99 99),Z2334,Z2334⟩,Z3373⟩,⟨⟨(R u71 Z746 71),(R (R Z5041 u112 112) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R (R Z5801 u112 112) u127 127),Z1741,Z1741⟩,⟨(R (R Z2585 u54 54) u58 58),Z6918,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z5261 u112 112),Z989,Z989⟩,⟨Z1960,Z6134,Z1960,Z1960⟩,⟨Z2838,Z7299,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,(R Z5417 u127 127),Z1288,Z1288⟩,⟨Z2196,Z6500,Z2196,Z2196⟩,⟨(R u64 Z3088 64),Z7608,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z545,(R (R (R Z4903 u12 12) u76 76) u127 127),Z545,Z545⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5699,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2402,Z6805,Z2402,Z2402⟩,Z3422⟩,⟨⟨(R u1 Z825 1),(R Z5062 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,(R Z5836 u127 127),Z1761,Z1761⟩,⟨Z2635,Z6993,Z2635,Z2635⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4666 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R Z5293 u112 112),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z6228 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u40 Z2884 40),(R Z7451 u116 116),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4847 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1349,(R Z5487 u127 127),Z1349,Z1349⟩,⟨Z2243,(R Z6596 u116 116),Z2243,Z2243⟩,⟨(R u126 Z3207 126),(R Z7739 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z644,(R Z4936 u127 127),Z644,Z644⟩,⟨(R u96 Z1634 96),(R (R Z5737 u112 112) u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6841 u99 99),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3472⟩,⟨⟨Z882,(R (R Z5101 u84 84) u127 127),Z882,Z882⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨Z2674,Z7069,Z2674,Z2674⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z5353,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6300,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2950 121),(R Z7520 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R Z5541 u127 127),Z1387,Z1387⟩,⟨Z2282,Z6716,Z2282,Z2282⟩,⟨Z3317,(R Z7815 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z683,(R Z5005 u112 112),Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5771 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6883 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩,⟨⟨(R Z916 u84 84),(R (R Z5172 u84 84) u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1859,Z5972,Z1859,Z1859⟩,⟨Z2691,Z7103,Z2691,Z2691⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z5197,Z976,Z976⟩,⟨(R Z1922 u69 69),Z6060,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2816 126),Z7224,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4790 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 Z1244 57),(R Z5401 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2167,Z6400,Z2167,Z2167⟩,⟨(R u57 Z3030 57),(R Z7586 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5679 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,(R Z6777 u116 116),Z2344,Z2344⟩,Z3380⟩,⟨⟨Z754,Z5047,Z754,Z754⟩,⟨Z1749,(R Z5817 u112 112),Z1749,Z1749⟩,⟨(R Z2607 u116 116),Z6928,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z996,(R Z5270 u112 112),Z996,Z996⟩,⟨(R Z1976 u104 104),Z6160,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2850,(R Z7330 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4810 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1312 u58 58),(R Z5457 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2209,(R Z6528 u116 116),Z2209,Z2209⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7621 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z618,(R Z4909 u84 84),Z618,Z618⟩,⟨(R u126 Z1545 126),Z5705,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2413,Z6810,Z2413,Z2413⟩,Z3428⟩,⟨⟨(R u65 Z845 65),(R (R Z5072 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1767,(R Z5841 u112 112),Z1767,Z1767⟩,⟨(R Z2661 u116 116),Z7013,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4734 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1108 85),Z5301,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u40 Z2036 40),Z6244,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2908,Z7490,Z2908,Z2908⟩⟩,⟨⟨Z387,(R (R Z4853 u12 12) u76 76),Z387,Z387⟩,⟨Z1369,(R (R Z5493 u112 112) u127 127),Z1369,Z1369⟩,⟨Z2248,(R Z6632 u99 99),Z2248,Z2248⟩,⟨(R u64 Z3219 64),Z7747,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z650 u69 69),Z4946,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 Z1640 96),Z5744,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,(R Z6856 u99 99),Z2461,Z2461⟩,Z3498⟩,⟨⟨Z895,(R Z5135 u84 84),Z895,Z895⟩,⟨Z1826,Z5860,Z1826,Z1826⟩,⟨Z2678,Z7082,Z2678,Z2678⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5366 u112 112),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z6324 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),Z7535,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4871 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,(R Z5570 u112 112),Z1391,Z1391⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6729 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3322,(R (R Z7832 u99 99) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z693,Z5018,Z693,Z693⟩,⟨(R u65 Z1703 65),(R Z5782 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6887,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3563⟩,⟨⟨Z926,(R Z5178 u84 84),Z926,Z926⟩,⟨(R (R Z1870 u104 104) u116 116),Z5992,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z7126 u116 116),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z943 u3 3),(R Z5184 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1893,Z6020,Z1893,Z1893⟩,⟨(R u85 Z2761 85),(R Z7161 u116 116),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨Z269,(R (R Z4769 u12 12) u76 76),Z269,Z269⟩,⟨(R Z1206 u32 32),(R Z5375 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2126 121),Z6348,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),(R Z7548 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z476,(R (R (R Z4876 u12 12) u76 76) u112 112),Z476,Z476⟩,⟨Z1398,Z5581,Z1398,Z1398⟩,⟨(R (R Z2316 u46 46) u61 61),Z6737,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3351⟩,⟨⟨Z704,Z5031,Z704,Z704⟩,⟨Z1723,Z5790,Z1723,Z1723⟩,⟨Z2556,Z6893,Z2556,Z2556⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z5216,Z982,Z982⟩,⟨Z1931,Z6092,Z1931,Z1931⟩,⟨Z2827,(R Z7255 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4796 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),(R Z5407 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2183,Z6420,Z2183,Z2183⟩,⟨(R u121 Z3046 121),Z7593,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z4895 u12 12) u76 76),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u85 Z1487 85),(R Z5691 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u126 Z2382 126),Z6793,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3388⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),Z5054,(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1754,(R (R Z5822 u112 112) u127 127),Z1754,Z1754⟩,⟨Z2613,Z6942,Z2613,Z2613⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4023 u12 12) u76 76) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u87 87),Z5279,(R (R u85 (R Z1072 u69 69) 85) u87 87),(R (R u85 (R Z1072 u69 69) 85) u87 87)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6184,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2863,Z7407,Z2863,Z2863⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4822 u12 12) u76 76),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1336,(R Z5472 u127 127),Z1336,Z1336⟩,⟨Z2234,Z6560,Z2234,Z2234⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7695 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z626,(R Z4915 u84 84),Z626,Z626⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5718 u112 112),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2427 u15 15),Z6817,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3446⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5085 u84 84),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R Z1789 u3 3),(R Z5847 u112 112),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2667,Z7054,Z2667,Z2667⟩,Z3679⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4743 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1114,(R Z5312 u127 127),Z1114,Z1114⟩,⟨(R u40 Z2048 40),(R Z6268 u99 99),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z2940 57),Z7497,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4859 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,Z5500,Z1377,Z1377⟩,⟨Z2259,Z6672,Z2259,Z2259⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7766 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z657,Z4961,Z657,Z657⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5754 u112 112),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u40 Z2472 40),(R Z6865 u99 99),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3509⟩,⟨⟨Z909,(R (R Z5150 u84 84) u112 112),Z909,Z909⟩,⟨(R u40 Z1831 40),(R Z5871 u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2683,Z7091,Z2683,Z2683⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R (R Z5189 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,Z6032,Z1902,Z1902⟩,⟨(R u126 Z2803 126),Z7202,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z287,(R (R Z4779 u12 12) u76 76),Z287,Z287⟩,⟨(R u96 Z1223 96),(R Z5383 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2151,Z6364,Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R Z7562 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z486,(R (R Z4880 u12 12) u76 76),Z486,Z486⟩,⟨(R u96 Z1421 96),Z5658,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2325,Z6750,Z2325,Z2325⟩,Z3357⟩,⟨⟨(R u71 Z740 71),(R Z5038 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,(R Z5797 u112 112),Z1734,Z1734⟩,⟨(R (R Z2581 u54 54) u58 58),Z6898,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3585⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,⟨Z986,(R Z5251 u112 112),Z986,Z986⟩,⟨Z1956,Z6110,Z1956,Z1956⟩,⟨Z2832,(R (R Z7276 u99 99) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4803 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5414 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2188,Z6440,Z2188,Z2188⟩,⟨(R u121 Z3059 121),Z7602,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4900 u12 12) u76 76) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u126 Z1533 126),Z5696,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2394 126),Z6802,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3415⟩,⟨⟨Z811,(R Z5058 u84 84),Z811,Z811⟩,⟨Z1758,(R Z5831 u127 127),Z1758,Z1758⟩,⟨Z2630,Z6961,Z2630,Z2630⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4646 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5288,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z6208 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7413,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4840 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z5483,Z1341,Z1341⟩,⟨(R Z2240 u99 99),(R Z6576 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3198 126),(R Z7728 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z632,(R Z4930 u112 112),Z632,Z632⟩,⟨(R u96 Z1582 96),(R Z5733 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2449 u112 112),Z6835,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3469⟩,⟨⟨Z875,(R (R Z5095 u84 84) u112 112),Z875,Z875⟩,⟨(R u40 Z1819 40),(R (R Z5851 u112 112) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2671,Z7064,Z2671,Z2671⟩,Z3692⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4748 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1128,Z5322,Z1128,Z1128⟩,⟨(R u40 Z2055 40),Z6292,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2947 57),Z7512,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4864 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5507 u127 127),Z1384,Z1384⟩,⟨Z2270,(R Z6712 u116 116),Z2270,Z2270⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7799 u99 99),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4997,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,(R Z5768 u112 112),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6878,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3534⟩,⟨⟨(R Z913 u84 84),(R (R Z5164 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1836 40),Z5964,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2687,Z7097,Z2687,Z2687⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z5193,Z973,Z973⟩,⟨(R Z1919 u69 69),Z6044,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2812 126),Z7211,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z293,(R (R Z4784 u12 12) u76 76),Z293,Z293⟩,⟨Z1235,(R Z5398 u112 112),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),Z6390,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7579,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4885 u12 12) u76 76) u112 112),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5672,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2336,(R Z6762 u116 116),Z2336,Z2336⟩,Z3375⟩,⟨⟨(R u71 Z748 71),Z5042,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z5806 u127 127),Z1743,Z1743⟩,⟨(R (R Z2586 u54 54) u58 58),Z6919,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,Z5265,Z990,Z990⟩,⟨Z1968,Z6136,Z1968,Z1968⟩,⟨Z2846,(R Z7300 u99 99),Z2846,Z2846⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R Z4807 u12 12) u76 76),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1302,Z5426,Z1302,Z1302⟩,⟨Z2198,(R Z6508 u99 99),Z2198,Z2198⟩,⟨(R u64 Z3089 64),(R Z7614 u99 99),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z599,(R Z4904 u84 84),Z599,Z599⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5700,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2404,Z6807,Z2404,Z2404⟩,Z3424⟩,⟨⟨(R u1 Z827 1),(R Z5063 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,(R Z5838 u112 112),Z1762,Z1762⟩,⟨Z2652,Z6995,Z2652,Z2652⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4670 u112 112) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5294 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6232,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u40 Z2888 40),(R (R Z7472 u99 99) u116 116),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z5488 u112 112),Z1358,Z1358⟩,⟨Z2244,Z6600,Z2244,Z2244⟩,⟨(R u126 Z3208 126),Z7742,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4937,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 Z1635 96),Z5740,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2453 u127 127),(R Z6846 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3475⟩,⟨⟨Z885,(R (R Z5131 u84 84) u112 112),Z885,Z885⟩,⟨(R u40 Z1823 40),(R Z5856 u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2675,Z7074,Z2675,Z2675⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4752 u12 12) u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5356 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6308,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z7522,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R (R Z4868 u12 12) u76 76),Z436,Z436⟩,⟨Z1388,Z5542,Z1388,Z1388⟩,⟨(R (R Z2290 u76 76) u112 112),Z6717,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3318,(R (R Z7828 u99 99) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z689,Z5008,Z689,Z689⟩,⟨(R u65 Z1692 65),(R Z5772 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z6884,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3548⟩,⟨⟨Z917,(R (R Z5173 u84 84) u112 112),Z917,Z917⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5976,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2719,Z7104,Z2719,Z2719⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,(R Z5201 u112 112),Z977,Z977⟩,⟨(R Z1923 u69 69),Z6068,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2818 126),(R Z7225 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4792 u12 12) u76 76) u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 Z1248 57),(R (R Z5402 u112 112) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,Z6408,Z2173,Z2173⟩,⟨(R u57 Z3031 57),Z7588,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z509,(R (R Z4889 u12 12) u76 76),Z509,Z509⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z5680 u112 112),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2345,Z6779,Z2345,Z2345⟩,Z3382⟩,⟨⟨Z758,Z5048,Z758,Z758⟩,⟨Z1750,(R Z5818 u112 112),Z1750,Z1750⟩,⟨(R Z2608 u116 116),Z6932,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1054 85),Z5271,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1977,Z6168,Z1977,Z1977⟩,⟨Z2851,(R Z7360 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5459,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2210,Z6532,Z2210,Z2210⟩,⟨(R (R Z3119 u116 116) u128 128),Z7627,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4910 u84 84),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u126 Z1546 126),(R Z5706 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2422,(R Z6811 u99 99),Z2422,Z2422⟩,Z3430⟩,⟨⟨(R u65 Z847 65),(R Z5073 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R (R Z5842 u112 112) u127 127),Z1773,Z1773⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7014 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3671⟩⟩,⟨⟨⟨Z141,(R (R Z4736 u12 12) u76 76),Z141,Z141⟩,⟨(R u85 Z1109 85),(R Z5302 u127 127),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u40 Z2041 40),Z6252,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7491,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4854 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨Z2250,(R Z6644 u99 99),Z2250,Z2250⟩,⟨(R u64 Z3220 64),(R Z7751 u99 99),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z651 u69 69),Z4947,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1643 96),(R Z5746 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6859,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3501⟩,⟨⟨Z897,(R Z5136 u84 84),Z897,Z897⟩,⟨Z1827,(R Z5861 u127 127),Z1827,Z1827⟩,⟨Z2679,Z7085,Z2679,Z2679⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1183,Z5367,Z1183,Z1183⟩,⟨(R u121 Z2119 121),Z6328,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z7540,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4872 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1392,(R (R Z5571 u112 112) u127 127),Z1392,Z1392⟩,⟨(R (R Z2294 u76 76) u112 112),Z6732,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3324,(R Z7849 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z699,Z5019,Z699,Z699⟩,⟨(R u65 Z1704 65),(R Z5785 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3564⟩,⟨⟨(R Z938 u3 3),(R Z5180 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z7129,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,(R Z5185 u84 84),Z958,Z958⟩,⟨Z1894,(R Z6024 u116 116),Z1894,Z1894⟩,⟨(R u85 Z2764 85),Z7167,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨Z270,(R (R Z4774 u12 12) u76 76),Z270,Z270⟩,⟨(R Z1207 u32 32),Z5376,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2128 121),Z6352,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),(R (R Z7550 u99 99) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z483,(R (R Z4877 u12 12) u76 76),Z483,Z483⟩,⟨Z1403,(R Z5583 u127 127),Z1403,Z1403⟩,⟨(R (R Z2318 u46 46) u61 61),Z6744,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3352⟩,⟨⟨(R u71 Z733 71),(R Z5035 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,Z5791,Z1724,Z1724⟩,⟨Z2560,(R Z6894 u99 99),Z2560,Z2560⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,Z5219,Z983,Z983⟩,⟨(R u40 Z1937 40),Z6100,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2828,Z7256,Z2828,Z2828⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R Z4797 u12 12) u76 76),(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨(R u121 Z1274 121),Z5408,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2185,(R Z6424 u99 99),Z2185,Z2185⟩,⟨(R u121 Z3047 121),Z7594,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u85 Z1490 85),(R (R Z5692 u112 112) u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u126 Z2384 126),Z6795,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3390⟩,⟨⟨(R u96 Z787 96),(R Z5055 u127 127),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1755,(R Z5827 u127 127),Z1755,Z1755⟩,⟨Z2619,Z6946,Z2619,Z2619⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u87 87),Z5281,(R (R u85 (R Z1073 u69 69) 85) u87 87),(R (R u85 (R Z1073 u69 69) 85) u87 87)⟩,⟨(R u7 Z1990 7),Z6192,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7408,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1337,(R Z5474 u112 112),Z1337,Z1337⟩,⟨(R Z2236 u99 99),(R Z6564 u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7703 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z628,(R Z4918 u84 84),Z628,Z628⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5724 u127 127),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2438,Z6829,Z2438,Z2438⟩,Z3449⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5086 u84 84),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1790 u3 3),(R Z5848 u112 112),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2668,Z7055,Z2668,Z2668⟩,Z3689⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R Z4744 u12 12) u76 76) u112 112),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1115,Z5316,Z1115,Z1115⟩,⟨(R u40 Z2052 40),Z6272,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2941 57),Z7498,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R Z5502 u127 127),Z1378,Z1378⟩,⟨(R Z2264 u12 12),(R Z6702 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7767,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z663,(R Z4965 u127 127),Z663,Z663⟩,⟨(R (R u96 Z1656 96) u128 128),Z5758,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u64 (R u40 Z2474 40) 64),(R Z6866 u99 99),(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3512⟩,⟨⟨Z910,(R Z5151 u84 84),Z910,Z910⟩,⟨Z1833,(R Z5872 u127 127),Z1833,Z1833⟩,⟨Z2684,Z7092,Z2684,Z2684⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u87 87),(R Z5190 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1905,Z6036,Z1905,Z1905⟩,⟨(R u126 Z2806 126),Z7204,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z288,(R (R Z4780 u12 12) u76 76),Z288,Z288⟩,⟨Z1224,(R Z5390 u112 112),Z1224,Z1224⟩,⟨(R (R Z2157 u46 46) u58 58),Z6368,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2964 121),(R Z7564 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1424,(R Z5662 u127 127),Z1424,Z1424⟩,⟨Z2330,Z6751,Z2330,Z2330⟩,Z3359⟩,⟨⟨(R u71 Z742 71),(R Z5039 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R Z5799 u112 112),Z1735,Z1735⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6899 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z987,Z5254,Z987,Z987⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨Z2834,Z7293,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4804 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z5415,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z6444 u116 116),Z2189,Z2189⟩,⟨(R u121 Z3060 121),(R Z7603 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4901 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u126 Z1535 126),(R Z5697 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2396 u112 112),Z6803,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3417⟩,⟨⟨(R u1 Z814 1),(R Z5059 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5832,Z1759,Z1759⟩,⟨Z2632,(R Z6969 u116 116),Z2632,Z2632⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4650 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5291 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6212,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z7421 u116 116),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4842 u12 12) u76 76) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1346,Z5484,Z1346,Z1346⟩,⟨(R Z2241 u99 99),Z6580,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3199 126),(R Z7734 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z635,Z4931,Z635,Z635⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5734 u112 112),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6837 u116 116),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3470⟩,⟨⟨Z877,(R Z5096 u84 84),Z877,Z877⟩,⟨Z1820,(R (R Z5852 u112 112) u127 127),Z1820,Z1820⟩,⟨Z2672,(R Z7066 u116 116),Z2672,Z2672⟩,Z3696⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4749 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R Z5326 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7515 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4865 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,Z5537,Z1385,Z1385⟩,⟨Z2271,Z6713,Z2271,Z2271⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7801 u99 99) u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z679,Z5000,Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z5769 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z6879 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3545⟩,⟨⟨(R Z914 u84 84),(R (R Z5165 u84 84) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1837 40),Z5968,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2689,Z7099,Z2689,Z2689⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3809,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z974,Z5194,Z974,Z974⟩,⟨(R Z1920 u69 69),Z6048,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2813 126),Z7216,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4785 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 Z1239 57),(R Z5399 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z6392,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7581 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z491,(R (R (R Z4886 u12 12) u76 76) u112 112),Z491,Z491⟩,⟨Z1447,(R Z5673 u112 112),Z1447,Z1447⟩,⟨Z2339,Z6764,Z2339,Z2339⟩,Z3376⟩,⟨⟨(R u71 Z749 71),Z5044,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5810 u127 127),Z1744,Z1744⟩,⟨Z2592,Z6924,Z2592,Z2592⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,(R Z5267 u127 127),Z992,Z992⟩,⟨Z1969,(R Z6142 u99 99),Z1969,Z1969⟩,⟨Z2848,Z7303,Z2848,Z2848⟩⟩,⟨⟨Z334,(R (R Z4808 u12 12) u76 76),Z334,Z334⟩,⟨(R (R Z1310 u30 30) u58 58),Z5428,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2204,Z6512,Z2204,Z2204⟩,⟨Z3091,(R Z7615 u99 99),Z3091,Z3091⟩⟩,⟨⟨Z606,(R Z4905 u84 84),Z606,Z606⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5701 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2406,Z6808,Z2406,Z2406⟩,Z3425⟩,⟨⟨(R u65 Z840 65),(R (R Z5066 u84 84) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z5839 u112 112),Z1763,Z1763⟩,⟨Z2657,(R Z6999 u116 116),Z2657,Z2657⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1103 85),(R Z5296 u112 112),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u71 Z2023 71),Z6236,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 (R u40 Z2895 40) 64),(R Z7484 u116 116),(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4850 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1363,(R Z5489 u112 112),Z1363,Z1363⟩,⟨Z2245,Z6620,Z2245,Z2245⟩,⟨(R u126 Z3209 126),Z7745,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z647 u69 69),Z4944,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u96 Z1637 96),Z5741,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u40 Z2459 40),(R Z6849 u99 99),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3488⟩,⟨⟨Z887,(R Z5132 u84 84),Z887,Z887⟩,⟨(R u40 Z1824 40),Z5858,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2676,(R Z7075 u99 99),Z2676,Z2676⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4759 u12 12) u76 76) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5362 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z6312,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),Z7528,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R (R (R Z4869 u12 12) u76 76) u112 112),Z440,Z440⟩,⟨Z1389,(R Z5544 u112 112),Z1389,Z1389⟩,⟨(R (R Z2291 u76 76) u112 112),Z6718,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3319,(R (R Z7830 u99 99) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z691,(R Z5011 u127 127),Z691,Z691⟩,⟨(R u65 Z1694 65),(R (R Z5773 u112 112) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6885,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩,⟨⟨Z919,(R (R Z5174 u84 84) u112 112),Z919,Z919⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5980,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7105 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,Z5202,Z978,Z978⟩,⟨Z1924,(R Z6076 u99 99),Z1924,Z1924⟩,⟨Z2821,(R Z7241 u99 99),Z2821,Z2821⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4793 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1265 121),Z5403,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2175,Z6410,Z2175,Z2175⟩,⟨(R u57 Z3032 57),Z7589,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4891 u12 12) u76 76),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u85 Z1475 85),(R Z5686 u127 127),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2346,Z6780,Z2346,Z2346⟩,Z3384⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z5050 u127 127),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1751,(R Z5819 u112 112),Z1751,Z1751⟩,⟨(R Z2610 u116 116),Z6933,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3887,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1058 85),Z5274,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6172,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2852,(R (R Z7381 u99 99) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4816 u12 12) u76 76),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5461,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2221,Z6536,Z2221,Z2221⟩,⟨(R Z3120 u128 128),(R Z7628 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4911 u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1553,(R Z5707 u127 127),Z1553,Z1553⟩,⟨(R Z2423 u15 15),Z6814,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3441⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5076 u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1779,(R Z5843 u112 112),Z1779,Z1779⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7020 u99 99) u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3674⟩⟩,⟨⟨⟨Z157,(R (R Z4737 u12 12) u76 76),Z157,Z157⟩,⟨(R u85 Z1110 85),(R Z5306 u127 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u40 Z2042 40),Z6256,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7492,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4856 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z5496,Z1373,Z1373⟩,⟨Z2253,(R (R Z6648 u99 99) u116 116),Z2253,Z2253⟩,⟨(R u64 Z3221 64),(R (R Z7752 u99 99) u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z652,Z4950,Z652,Z652⟩,⟨(R u96 Z1646 96),Z5748,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u40 Z2463 40),Z6860,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3503⟩,⟨⟨Z899,(R (R Z5137 u84 84) u127 127),Z899,Z899⟩,⟨Z1828,(R Z5862 u127 127),Z1828,Z1828⟩,⟨Z2680,Z7086,Z2680,Z2680⟩,Z3725⟩⟩,⟨⟨⟨Z247,(R (R (R Z4766 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨Z1195,Z5368,Z1195,Z1195⟩,⟨(R u121 Z2121 121),Z6340,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),Z7542,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4873 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1393,Z5577,Z1393,Z1393⟩,⟨Z2295,Z6733,Z2295,Z2295⟩,⟨Z3326,(R Z7851 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z701,(R Z5020 u127 127),Z701,Z701⟩,⟨Z1712,(R Z5787 u127 127),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3566⟩,⟨⟨(R Z940 u3 3),(R Z5181 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1876,(R Z6004 u99 99),Z1876,Z1876⟩,⟨(R (R Z2745 u21 21) u61 61),(R Z7130 u99 99),(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5186 u84 84) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1897,Z6028,Z1897,Z1897⟩,⟨Z2766,(R Z7168 u116 116),Z2766,Z2766⟩⟩,⟨⟨Z271,(R (R (R Z4777 u12 12) u76 76) u112 112),Z271,Z271⟩,⟨(R Z1208 u32 32),Z5377,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2136,Z6360,Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z7554,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,(R (R Z4878 u12 12) u76 76),Z484,Z484⟩,⟨Z1409,(R Z5585 u127 127),Z1409,Z1409⟩,⟨(R (R Z2320 u46 46) u61 61),Z6745,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3353⟩,⟨⟨(R u71 Z736 71),(R Z5036 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,Z5793,Z1726,Z1726⟩,⟨Z2563,Z6895,Z2563,Z2563⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z984,(R Z5221 u127 127),Z984,Z984⟩,⟨(R (R Z1949 u46 46) u54 54),Z6104,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2830,Z7262,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5410,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z6428,Z2186,Z2186⟩,⟨(R u121 Z3048 121),(R Z7595 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z538,(R (R Z4898 u12 12) u76 76),Z538,Z538⟩,⟨Z1496,Z5693,Z1496,Z1496⟩,⟨(R u126 Z2391 126),Z6796,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3412⟩,⟨⟨(R u96 Z798 96),(R Z5056 u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1756,Z5828,Z1756,Z1756⟩,⟨Z2620,Z6956,Z2620,Z2620⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5284 u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u7 Z1992 7),Z6196,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2874 u87 87),(R Z7409 u116 116),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4838 u12 12) u76 76),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1339,(R Z5480 u127 127),Z1339,Z1339⟩,⟨(R Z2237 u99 99),Z6568,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7715 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z629,(R (R Z4920 u84 84) u127 127),Z629,Z629⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5725 u112 112),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2440,Z6830,Z2440,Z2440⟩,Z3456⟩,⟨⟨Z864,(R (R Z5087 u84 84) u127 127),Z864,Z864⟩,⟨(R Z1791 u3 3),(R (R Z5849 u112 112) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2669,Z7060,Z2669,Z2669⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z4745 u12 12) u76 76),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1118,(R Z5320 u112 112),Z1118,Z1118⟩,⟨(R u40 Z2053 40),Z6284,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2945 57),(R Z7499 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4862 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,Z5503,Z1379,Z1379⟩,⟨(R Z2267 u12 12),(R Z6704 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7768 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4972 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5760 u127 127),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 Z2509 57),(R (R Z6867 u99 99) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3527⟩,⟨⟨(R Z911 u84 84),(R (R Z5156 u84 84) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1834,Z5956,Z1834,Z1834⟩,⟨Z2685,(R Z7093 u116 116),Z2685,Z2685⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R (R Z5191 u84 84) u127 127),Z971,Z971⟩,⟨Z1911,Z6040,Z1911,Z1911⟩,⟨(R u126 Z2807 126),Z7205,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z289,(R (R Z4782 u12 12) u76 76),Z289,Z289⟩,⟨(R u96 Z1228 96),Z5393,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6376 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7566 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4883 u12 12) u76 76) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1427 96),(R Z5665 u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2332,Z6753,Z2332,Z2332⟩,Z3372⟩,⟨⟨(R u71 Z745 71),(R Z5040 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,(R Z5800 u112 112),Z1738,Z1738⟩,⟨(R Z2584 u58 58),Z6900,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,(R Z5257 u127 127),Z988,Z988⟩,⟨Z1959,Z6120,Z1959,Z1959⟩,⟨Z2836,Z7294,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4805 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1282,(R Z5416 u127 127),Z1282,Z1282⟩,⟨Z2194,Z6448,Z2194,Z2194⟩,⟨Z3071,(R Z7605 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4902 u12 12) u76 76) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u126 Z1536 126),Z5698,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,(R Z6804 u116 116),Z2401,Z2401⟩,Z3420⟩,⟨⟨(R u1 Z819 1),(R Z5061 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1760,(R Z5834 u127 127),Z1760,Z1760⟩,⟨Z2634,(R Z6990 u116 116),Z2634,Z2634⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4655 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R Z5292 u112 112),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6224,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,(R Z7442 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4846 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1347,Z5485,Z1347,Z1347⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨(R u126 Z3204 126),Z7738,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z641,Z4932,Z641,Z641⟩,⟨(R u96 Z1633 96),(R Z5736 u112 112),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6839,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3471⟩,⟨⟨Z879,(R Z5097 u84 84),Z879,Z879⟩,⟨Z1821,Z5854,Z1821,Z1821⟩,⟨Z2673,Z7068,Z2673,Z2673⟩,Z3707⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5333 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z6296,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2949 121),Z7518,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4866 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z5538,Z1386,Z1386⟩,⟨Z2276,Z6715,Z2276,Z2276⟩,⟨(R u64 (R Z3289 u32 32) 64),(R Z7813 u116 116),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z680,(R Z5001 u127 127),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5770 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),(R Z6881 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3546⟩,⟨⟨Z915,(R (R Z5171 u84 84) u127 127),Z915,Z915⟩,⟨Z1838,Z5970,Z1838,Z1838⟩,⟨Z2690,(R Z7100 u99 99),Z2690,Z2690⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z975,Z5196,Z975,Z975⟩,⟨(R Z1921 u69 69),Z6052,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 Z2815 126),Z7217,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4787 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 Z1242 57),(R Z5400 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R Z6396 u116 116),Z2166,Z2166⟩,⟨Z3018,Z7584,Z3018,Z3018⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4887 u12 12) u76 76) u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5678,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2342,(R Z6772 u99 99),Z2342,Z2342⟩,Z3378⟩,⟨⟨(R u71 Z751 71),(R Z5046 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5815 u127 127),Z1746,Z1746⟩,⟨Z2605,(R Z6925 u99 99),Z2605,Z2605⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z994,Z5268,Z994,Z994⟩,⟨(R Z1974 u104 104),Z6158,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2849,Z7322,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4809 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5447 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2207,Z6524,Z2207,Z2207⟩,⟨Z3107,(R (R Z7616 u99 99) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z609,(R Z4907 u84 84),Z609,Z609⟩,⟨(R u126 Z1544 126),(R Z5704 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2407,Z6809,Z2407,Z2407⟩,Z3427⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5068 u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1764,(R Z5840 u112 112),Z1764,Z1764⟩,⟨(R (R Z2660 u99 99) u116 116),Z7000,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1105 85),(R (R Z5297 u112 112) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u40 Z2035 40),Z6240,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2897 40),(R Z7486 u116 116),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4852 u12 12) u76 76) u112 112),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1368,(R Z5490 u112 112),Z1368,Z1368⟩,⟨Z2247,Z6628,Z2247,Z2247⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7746 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4945 u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u96 Z1638 96),(R Z5742 u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2460 64),(R Z6854 u116 116),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3489⟩,⟨⟨Z888,(R Z5133 u84 84),Z888,Z888⟩,⟨(R u40 Z1825 40),(R Z5859 u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2677,Z7078,Z2677,Z2677⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5363,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z6316,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),(R Z7529 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,(R (R Z4870 u12 12) u76 76),Z459,Z459⟩,⟨Z1390,(R Z5569 u112 112),Z1390,Z1390⟩,⟨(R Z2292 u76 76),(R Z6724 u99 99),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3321,(R Z7831 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z692,(R Z5014 u112 112),Z692,Z692⟩,⟨(R u65 Z1695 65),(R Z5778 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6886,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3551⟩,⟨⟨Z922,(R (R (R Z5177 u84 84) u112 112) u127 127),Z922,Z922⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5988,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z7124,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,(R Z5207 u127 127),Z979,Z979⟩,⟨(R u40 Z1925 40),Z6080,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2825,Z7245,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4794 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1268 121),Z5405,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,Z6412,Z2177,Z2177⟩,⟨(R u57 Z3033 57),(R Z7590 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z4893 u12 12) u76 76) u127 127),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u85 Z1484 85),(R Z5687 u112 112),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2347,(R Z6786 u99 99),Z2347,Z2347⟩,Z3385⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5051,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1752,(R Z5820 u112 112),Z1752,Z1752⟩,⟨Z2611,Z6938,Z2611,Z2611⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1067 85),(R Z5276 u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6176,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2854,Z7398,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1316,(R Z5463 u127 127),Z1316,Z1316⟩,⟨Z2222,(R Z6544 u99 99),Z2222,Z2222⟩,⟨(R Z3121 u116 116),(R Z7630 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4913 u84 84),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1564,(R Z5710 u112 112),Z1564,Z1564⟩,⟨(R Z2425 u15 15),Z6815,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3443⟩,⟨⟨(R u65 Z851 65),(R Z5082 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u3 3),(R Z5845 u112 112),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7032 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3675⟩⟩,⟨⟨⟨Z160,(R (R Z4739 u12 12) u76 76),Z160,Z160⟩,⟨(R u85 Z1112 85),Z5308,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u40 Z2044 40),Z6260,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7493,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4857 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5498 u127 127),Z1375,Z1375⟩,⟨Z2254,(R Z6652 u99 99),Z2254,Z2254⟩,⟨Z3231,(R Z7753 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z653,(R Z4951 u127 127),Z653,Z653⟩,⟨(R u96 Z1649 96),(R Z5749 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2464 64),(R Z6861 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3505⟩,⟨⟨Z907,(R (R Z5147 u84 84) u127 127),Z907,Z907⟩,⟨(R u40 Z1829 40),Z5866,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2681,Z7087,Z2681,Z2681⟩,Z3727⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z267,Z267⟩,⟨(R Z1203 u32 32),Z5371,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),(R Z6342 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),Z7543,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z472,(R (R Z4874 u12 12) u76 76),Z472,Z472⟩,⟨Z1394,Z5578,Z1394,Z1394⟩,⟨Z2310,Z6734,Z2310,Z2310⟩,⟨Z3328,(R Z7852 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z702,(R Z5022 u112 112),Z702,Z702⟩,⟨Z1715,(R Z5788 u127 127),Z1715,Z1715⟩,⟨(R u121 Z2550 121),Z6891,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3568⟩,⟨⟨(R Z941 u3 3),(R (R Z5182 u84 84) u127 127),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1877,Z6008,Z1877,Z1877⟩,⟨Z2757,(R Z7135 u116 116),Z2757,Z2757⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29965 ok29965)
