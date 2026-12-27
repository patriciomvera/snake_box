import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s26159 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228217940) (lf 90117) (lf 90117)) (node (lf 15302172834) (lf 125351037157420) (lf 15302172834) (lf 15302172834)) (node (lf 66526426882133) (lf 7969849198544423469064) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826438225983) (lf 7969930278730879074340) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9195012228) (lf 116553870213144) (lf 9195012228) (lf 9195012228)) (node (lf 12819226791) (lf 1053954470104891464) (lf 12819226791) (lf 12819226791)) (node (lf 140202833862863) (lf 891813890684928012) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227941) (lf 8781560015069509140550) (lf 3227941) (lf 3227941))) (node (node (lf 1543675923) (lf 4832264220) (lf 1543675923) (lf 1543675923)) (node (lf 1859779) (lf 123159932829786) (lf 1859779) (lf 1859779)) (node (lf 135805726957799) (lf 7674755343157132083220) (lf 135805726957799) (lf 135805726957799)) (lf 3277145)) (node (node (lf 10478164982626875818004) (lf 123151745122344) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7449747535) (lf 8781316786604770230280) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485263) (lf 6272631663363885400096) (lf 140203773485263) (lf 140203773485263)) (lf 116557561364504))) (node (node (node (lf 1204359) (lf 1035953267949748324) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 524340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526963769369) (lf 8781650052977196253192) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 936849888703545382) (lf 3260675) (lf 3260675))) (node (node (lf 918813498284261508) (lf 116554004594712) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450128) (lf 1117021358502264904) (lf 1450128) (lf 1450128)) (node (lf 12986944728738600517664) (lf 7305586274501646270484) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440941)) (node (node (lf 29139004497941) (lf 524316) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630279) (lf 128658296356966) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 7010483406417541988374) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3228009)) (node (node (lf 14966595743) (lf 125351036977192) (lf 14966595743) (lf 14966595743)) (node (lf 16040845519) (lf 7305604282303086018568) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 7305703374689027883040) (lf 1007699) (lf 1007699)) (lf 123154362794012))) (node (node (node (lf 2483200005) (lf 123151744991256) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783114616842) (lf 14630469684) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 122610245066955) (lf 8559955859918876213260) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 7305703380186586021930) (lf 3162383) (lf 3162383))) (node (node (lf 1433739) (lf 1053965465221333016) (lf 1433739) (lf 1433739)) (node (lf 135252682408102) (lf 126457528238156) (lf 135252682408102) (lf 135252682408102)) (node (lf 7181492323) (lf 7969714097152671875092) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 84023517438318590189256710) (lf 1026937269984591900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 48933703852103) (lf 738678308073668640) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638249700) (lf 7969741119849947774998) (lf 15638249700) (lf 15638249700)) (lf 3375481)) (node (node (lf 87045020344130017658339344) (lf 1026943867054456872) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5839167571) (lf 6272631650169745866760) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 8560181050895361425440) (lf 8121147495) (lf 8121147495)) (lf 1105960))) (node (node (node (lf 1122439) (lf 4832198680) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 119852807929920) (lf 3288719399) (lf 3288719399)) (node (lf 6241820701) (lf 7969714092754625363980) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 8781623053369664536624) (lf 3490073) (lf 3490073))) (node (node (lf 5435957257) (lf 119852807553052) (lf 5435957257) (lf 5435957257)) (node (lf 1564847) (lf 9371999948313946046548) (lf 1564847) (lf 1564847)) (node (lf 15638241507) (lf 8560036929110215540756) (lf 15638241507) (lf 15638241507)) (lf 3260747)) (node (node (lf 10330573011789929414664) (lf 1026943867054456860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 129206375243971) (lf 7674476113383164837896) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 8560289131788860375062) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359103)) (node (node (lf 11476967587) (lf 139646432870444) (lf 11476967587) (lf 11476967587)) (node (lf 12544308438262711230484) (lf 828755799051681800) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775456473) (lf 828759099465662500) (lf 136905775456473) (lf 136905775456473)) (lf 9060401216)))) (node (node (node (node (lf 155659) (lf 1106006) (lf 155659) (lf 155659)) (node (lf 15302172804) (lf 1026943867054456876) (lf 15302172804) (lf 15302172804)) (node (lf 53332287348761) (lf 8560181037701221892104) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310388959) (lf 8560262117887677497380) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 352267) (lf 128649974513688) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 123151745466440) (lf 35737416622125) (lf 35737416622125)) (node (lf 1144037465621479630) (lf 7674737324360576057356) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260711) (lf 8781587036667273412678) (lf 3260711) (lf 3260711))) (node (node (lf 1812127763) (lf 123151745187868) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 9371999951612480929882) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288167) (lf 8191291198819703324692) (lf 135805324288167) (lf 135805324288167)) (lf 3318163)) (node (node (lf 2214846487) (lf 139646432804904) (lf 2214846487) (lf 2214846487)) (node (lf 6375989319) (lf 6124994647185017716744) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696983758) (lf 7305649331493499338784) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 125353386082328))) (node (node (node (lf 1335435) (lf 1117019160485757030) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 981896874993221684) (lf 26940786663433) (lf 26940786663433)) (node (lf 136354476007636) (lf 5903624713299868942348) (lf 136354476007636) (lf 136354476007636)) (node (lf 3514795) (lf 1071957877524906022) (lf 3514795) (lf 3514795))) (node (node (lf 647185) (lf 14227767320) (lf 647185) (lf 647185)) (node (lf 1387172460461703188) (lf 8043735291414593568844) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025179297) (lf 8559964871516177481748) (lf 123710025179297) (lf 123710025179297)) (lf 3244337)) (node (node (lf 46732801187861) (lf 589852) (lf 46732801187861) (lf 46732801187861)) (node (lf 56630151028807) (lf 139653681234026) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 8191075027137100775446) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 12819095703) (lf 954875276826345512) (lf 12819095703) (lf 12819095703)) (node (lf 12396576851988690042896) (lf 8781343808202534502408) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 8560081971703559094304) (lf 679987) (lf 679987)) (lf 9328492584))) (node (node (node (lf 1122437) (lf 229400) (lf 1122437) (lf 1122437)) (node (lf 26941055131685) (lf 1117018059967332404) (lf 26941055131685) (lf 26941055131685)) (node (lf 122060489244826) (lf 6493929530858903093260) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293455) (lf 7674737340853250474026) (lf 3293455) (lf 3293455))) (node (node (lf 1695879) (lf 15301640216) (lf 1695879) (lf 1695879)) (node (lf 2031801) (lf 1008922871206690900) (lf 2031801) (lf 2031801)) (node (lf 15369789603) (lf 6493992585651732906004) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 86871553228934) (lf 119852807929884) (lf 86871553228934) (lf 86871553228934)) (node (lf 48933166964745) (lf 101166210785318) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 8191147084731138834454) (lf 61030076604459) (lf 61030076604459)) (lf 3473785)) (node (node (lf 123156108132496) (lf 1117018059967332392) (lf 123156108132496) (lf 123156108132496)) (node (lf 5839151123) (lf 7674584199774221926408) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 8191291205416773091360) (lf 7986798679) (lf 7986798679)) (lf 125353654517804))) (node (node (node (lf 1122313) (lf 123151745122328) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 1026943867054456896) (lf 4228243499) (lf 4228243499)) (node (lf 69825498701915) (lf 7305649320498383061004) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 999907981276201030) (lf 3277083) (lf 3277083))) (node (node (lf 9731940489) (lf 4295327772) (lf 9731940489) (lf 9731940489)) (node (lf 17114325151) (lf 14630469718) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 7674638249566820237332) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 50029859676187) (lf 1117015860944044060) (lf 50029859676187) (lf 50029859676187)) (node (lf 8634058124478159274122) (lf 5903624711100845686792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693645) (lf 7674566195271317061658) (lf 7315693645) (lf 7315693645)) (lf 9060024331)) (node (node (lf 15235113123) (lf 524332) (lf 15235113123) (lf 15235113123)) (node (lf 118761551708308) (lf 7305703361494888349704) (lf 118761551708308) (lf 118761551708308)) (node (lf 136905708339416) (lf 7969786163542802956324) (lf 136905708339416) (lf 136905708339416)) (lf 524299)))) (node (node (node (node (lf 548883) (lf 139646433148939) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1144039658134208556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53332287332425) (lf 8560199052099731406856) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243271870) (lf 8781415882289246978086) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1400971) (lf 5771952152) (lf 1400971) (lf 1400971)) (node (lf 91880723694654925561987088) (lf 14630469704) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1144037465621381278) (lf 7969930265536739541004) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408169) (lf 8781695123058330501190) (lf 3408169) (lf 3408169))) (node (node (lf 10403094675) (lf 136347495333916) (lf 10403094675) (lf 10403094675)) (node (lf 14295867525) (lf 126458870415456) (lf 14295867525) (lf 14295867525)) (node (lf 127008828350631) (lf 8560262109091584475156) (lf 127008828350631) (lf 127008828350631)) (lf 3490145)) (node (node (lf 4228112411) (lf 5771788328) (lf 4228112411) (lf 4228112411)) (node (lf 14027448519) (lf 7453160220494521352200) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712428351662) (lf 6494001599448057430048) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1138712))) (node (node (node (lf 1597603) (lf 16644137080) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 1026937269984591924) (lf 57727649128485) (lf 57727649128485)) (node (lf 16644833497) (lf 6493920523659648335884) (lf 16644833497) (lf 16644833497)) (node (lf 3227913) (lf 8560181054193896308774) (lf 3227913) (lf 3227913))) (node (node (lf 647215) (lf 125351037157400) (lf 647215) (lf 647215)) (node (lf 12819308695) (lf 13690912844) (lf 12819308695) (lf 12819308695)) (node (lf 1013431976446263456) (lf 8191048004439824875540) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424565)) (node (node (lf 14228299922) (lf 1008918473160097820) (lf 14228299922) (lf 14228299922)) (node (lf 98531217785703672605851654) (lf 666609718516678668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 6493992586751244533782) (lf 57731273269289) (lf 57731273269289)) (lf 3260783)) (node (node (lf 1318945) (lf 1053958868151468072) (lf 1318945) (lf 1318945)) (node (lf 123709085556881) (lf 828750301493461000) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 999900283084193824) (lf 1859795) (lf 1859795)) (lf 9328721960))) (node (node (node (lf 11074183301) (lf 3489988632) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 1144042956669141044) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510321755) (lf 7674521151578461880332) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 972878686393663536) (lf 3227925) (lf 3227925))) (node (node (lf 7600842271574581133446) (lf 15704342552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819194011) (lf 1117009263874195540) (lf 12819194011) (lf 12819194011)) (node (lf 15772442819) (lf 7969732111551181389844) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 18143619768329) (lf 128649974693916) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729796874249) (lf 5534653800828964536328) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962059) (lf 1044936278686892054) (lf 131407411962059) (lf 131407411962059)) (lf 3219847)) (node (node (lf 15033704592) (lf 17046683688) (lf 15033704592) (lf 15033704592)) (node (lf 14698569923) (lf 6494001586253917896712) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 828753601907441700) (lf 17114783975) (lf 17114783975)) (lf 116557292929076))) (node (node (node (lf 40134926016521) (lf 4832264216) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600047) (lf 1144037459110920256) (lf 7449600047) (lf 7449600047)) (node (lf 69825364451415) (lf 7305658327697637818380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 972891881070067792) (lf 3440925) (lf 3440925))) (node (node (lf 10805715081) (lf 5771722780) (lf 10805715081) (lf 10805715081)) (node (lf 175926223028272) (lf 1117015860944044118) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365639) (lf 7305766418486741418004) (lf 61029808365639) (lf 61029808365639)) (lf 3375445)) (node (node (lf 14698143899) (lf 1053968763756265500) (lf 14698143899) (lf 14698143899)) (node (lf 14027432139) (lf 828743704423596040) (lf 14027432139) (lf 14027432139)) (node (lf 69826438324327) (lf 891813891624452122) (lf 69826438324327) (lf 69826438324327)) (lf 9060024344)) (node (node (lf 29140078370853) (lf 954875276826345516) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834326425623) (lf 8781442887394336833544) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 891813892295540772) (lf 1040507) (lf 1040507)) (lf 126452897726536)))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 16643981356) (lf 11745419427) (lf 11745419427)) (node (lf 48933972287513) (lf 8191327221019652587528) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 8560081975002093977638) (lf 3187075) (lf 3187075))) (node (node (lf 80999653353768227677749252) (lf 589848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450158) (lf 1053967664244621384) (lf 1450158) (lf 1450158)) (node (lf 53332690018337) (lf 6051207677487115059220) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 8560262142076933308496) (lf 3195179) (lf 3195179))) (node (node (lf 14161240211) (lf 119852807749660) (lf 14161240211) (lf 14161240211)) (node (lf 116561924341892) (lf 126459138850916) (lf 116561924341892) (lf 116561924341892)) (node (lf 135805189808295) (lf 6051252714582900473878) (lf 135805189808295) (lf 135805189808295)) (lf 3391845)) (node (node (lf 6375858207) (lf 136347495333928) (lf 6375858207) (lf 6375858207)) (node (lf 14966972619) (lf 8559964864919107715080) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7969741125347505913888) (lf 974947) (lf 974947)) (lf 9060057116))) (node (node (node (lf 1409359877) (lf 3489890328) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331913224) (lf 125351037157428) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 104576584825608357357961290) (lf 7453151215494289850380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 8191291208715307974694) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 1008926169741606936) (lf 1302673) (lf 1302673)) (node (lf 12819161239) (lf 8412724216084984234060) (lf 12819161239) (lf 12819161239)) (node (lf 1859683) (lf 6493974571253223391252) (lf 1859683) (lf 1859683)) (lf 3244351)) (node (node (lf 1237015) (lf 1117004865827602460) (lf 1237015) (lf 1237015)) (node (lf 1035941177349128326) (lf 720657312494387220) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500509225) (lf 8191093041535610290198) (lf 66527500509225) (lf 66527500509225)) (lf 3482023)) (node (node (lf 35736342732817) (lf 128649974693928) (lf 35736342732817) (lf 35736342732817)) (node (lf 1008921229322190992) (lf 7969714090555602108424) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 7453376406470775062560) (lf 958549) (lf 958549)) (lf 123154362794024))) (node (node (node (lf 73735) (lf 123151745089560) (lf 73735) (lf 73735)) (node (lf 11068532857727317475340) (lf 589888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510321749) (lf 7969687071156861091852) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 8560181059691454447664) (lf 3277079) (lf 3277079))) (node (node (lf 3288473613) (lf 3489988636) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956063) (lf 9150593983432754987092) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076773038304280612) (lf 7305658332095684329492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457353)) (node (node (lf 48930482233365) (lf 1026940568519524380) (lf 48930482233365) (lf 48930482233365)) (node (lf 58829979623499) (lf 6272523563778688778248) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139978) (lf 8191246163922941165590) (lf 130857656139978) (lf 130857656139978)) (lf 3441021)) (node (node (lf 2886000675) (lf 5771788332) (lf 2886000675) (lf 2886000675)) (node (lf 12544308438262711230546) (lf 7969741112153366380552) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13872496543863466164312) (lf 828755800930730020) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 425991))) (node (node (node (lf 79791760605864921497911300) (lf 125351036878872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 15435874368) (lf 16040468655) (lf 16040468655)) (node (lf 105785658228184424395685918) (lf 8560054939110678544396) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211553) (lf 1044953873154637912) (lf 3211553) (lf 3211553))) (node (node (lf 14027071633) (lf 128649974349852) (lf 14027071633) (lf 14027071633)) (node (lf 5033746499) (lf 15704342614) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 7674737328758622568468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539285)) (node (node (lf 18143888236557) (lf 16643981340) (lf 18143888236557) (lf 18143888236557)) (node (lf 1695823) (lf 7674512142180183867400) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 8560181047596826542106) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060286488)) (node (node (lf 55528894275589) (lf 1144026463994478636) (lf 55528894275589) (lf 55528894275589)) (node (lf 103367511432038939215151126) (lf 972878683709308936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007709) (lf 1071957877390688292) (lf 1007709) (lf 1007709)) (lf 1008918475777507404))))) (node (node (node (node (node (lf 155653) (lf 123154362794070) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 704556) (lf 125355399856260) (lf 125355399856260)) (node (lf 48934106603545) (lf 7674737322161552801800) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884496544902529118) (lf 8191291207615796346916) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9664798852) (lf 5771886616) (lf 9664798852) (lf 9664798852)) (node (lf 16040452263) (lf 13690830920) (lf 16040452263) (lf 16040452263)) (node (lf 140202833862815) (lf 936849886958714892) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162407) (lf 7969930297422576746566) (lf 3162407) (lf 3162407))) (node (node (lf 1812111379) (lf 112155286732828) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 125358956118106) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 8191264177221939052564) (lf 131407277777095) (lf 131407277777095)) (lf 3359067)) (node (node (lf 10478164982626875768844) (lf 128649974349864) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5302214727) (lf 5682272789415183171592) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485231) (lf 6493992592248802672672) (lf 140203773485231) (lf 140203773485231)) (lf 9060401176))) (node (node (node (lf 1335431) (lf 1117018060974129252) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 116553870278708) (lf 26940786663461) (lf 26940786663461)) (node (lf 66526426767385) (lf 8781695088973470040072) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 972878685722574886) (lf 3318163) (lf 3318163))) (node (node (lf 112159649513604) (lf 1008922871206674456) (lf 112159649513604) (lf 112159649513604)) (node (lf 3557187619) (lf 1144042956669141064) (lf 3557187619) (lf 3557187619)) (node (lf 12986944728738332016672) (lf 7674521155976508391444) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457325)) (node (node (lf 46731190542357) (lf 139646432968732) (lf 46731190542357) (lf 46731190542357)) (node (lf 47833655337027) (lf 136354877866086) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266164902) (lf 7305631311597431685142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309929)) (node (node (lf 10671579287) (lf 524328) (lf 10671579287) (lf 10671579287)) (node (lf 1712209) (lf 7674539163777948139528) (lf 1712209) (lf 1712209)) (node (lf 1007667) (lf 7674638256163890004000) (lf 1007667) (lf 1007667)) (lf 126453166161948))) (node (node (node (lf 9463472261) (lf 125351036682264) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 1026943867054456884) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 122610245066907) (lf 8781316788803793485836) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 7969786166841337839658) (lf 3211535) (lf 3211535))) (node (node (lf 1695883) (lf 15033171992) (lf 1695883) (lf 1695883)) (node (lf 135252682408086) (lf 128656551526476) (lf 135252682408086) (lf 135252682408086)) (node (lf 15504023779) (lf 8191075026037589147668) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 10256777027746147745798) (lf 1035944469373550620) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 57729796874311) (lf 936836691678330912) (lf 57729796874311) (lf 57729796874311)) (node (lf 16644907238) (lf 8191102048734865047574) (lf 16644907238) (lf 16644907238)) (lf 3408249)) (node (node (lf 87046200935750735069642768) (lf 15033172008) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6107603027) (lf 6493992579054663139336) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 7674755349754201849888) (lf 8121147479) (lf 8121147479)) (lf 1138728))) (node (node (node (lf 1237127) (lf 112155286667288) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 704576) (lf 4228259887) (lf 4228259887)) (node (lf 6241755165) (lf 8191075021639542636556) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 8781695110963702595632) (lf 3162395) (lf 3162395))) (node (node (lf 3288604689) (lf 123151745089564) (lf 3288604689) (lf 3288604689)) (node (lf 1564831) (lf 136353669906516) (lf 1564831) (lf 1564831)) (node (lf 15369789605) (lf 828759098391920660) (lf 15369789605) (lf 15369789605)) (lf 3293515)) (node (node (lf 10330573015638421454856) (lf 1035951066443415580) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 129207314784459) (lf 7969624018563054534664) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742821) (lf 6051252716781923729434) (lf 7315742821) (lf 7315742821)) (lf 3383707)) (node (node (lf 15235063971) (lf 112155286831148) (lf 15235063971) (lf 15235063971)) (node (lf 14564368595) (lf 7305676339897124077576) (lf 14564368595) (lf 14564368595)) (node (lf 136905775456441) (lf 7305703376888051138596) (lf 136905775456441) (lf 136905775456441)) (lf 125353386082368)))) (node (node (node (node (lf 286731) (lf 1138774) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 15033172012) (lf 1368103) (lf 1368103)) (node (lf 66526426882121) (lf 8781541966586139164680) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310257855) (lf 8781695104366632828964) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 614411) (lf 524312) (lf 614411) (lf 614411)) (node (lf 35737416622121) (lf 128649974693960) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008928926708908190) (lf 7969885229540465754124) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 8191327255104513048646) (lf 3309863) (lf 3309863))) (node (node (lf 3422740499) (lf 125351036878876) (lf 3422740499) (lf 3422740499)) (node (lf 15369609411) (lf 136354072559706) (lf 15369609411) (lf 15369609411)) (node (lf 128108608413863) (lf 8560226080294565445652) (lf 128108608413863) (lf 128108608413863)) (lf 3375457)) (node (node (lf 4228128799) (lf 4295393320) (lf 4228128799) (lf 4228128799)) (node (lf 7449731143) (lf 6493929528659879837704) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983726) (lf 7674584212968361459744) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 126452897726488))) (node (node (node (lf 1597579) (lf 15704612970) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 1008918473160097844) (lf 57727649128487) (lf 57727649128487)) (node (lf 15034163412) (lf 6051198665889813790732) (lf 15034163412) (lf 15034163412)) (node (lf 3383707) (lf 7453376409769309945894) (lf 3383707) (lf 3383707))) (node (node (lf 253963) (lf 1117009263874179096) (lf 253963) (lf 253963)) (node (lf 11363716796102272647188) (lf 8265096220299510841420) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123710025113761) (lf 828747003763834900) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 83418980732527781374738436) (lf 954875276826345500) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 56630687899719) (lf 139654620758136) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 8560009908611962896406) (lf 57731273498665) (lf 57731273498665)) (lf 3162479)) (node (node (lf 14966579351) (lf 1008918473160097832) (lf 14966579351) (lf 14966579351)) (node (lf 12396644407632502292496) (lf 6051252706886319079432) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 111830139851395718072385586) (lf 891813892027105312) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9328558120))) (node (node (node (lf 10000375941) (lf 136347495137304) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1144039658134208564) (lf 26941055131661) (lf 26941055131661)) (node (lf 122060489179290) (lf 828744804203675660) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326223) (lf 8781541985277836836906) (lf 3326223) (lf 3326223))) (node (node (lf 1433759) (lf 1144039658134208536) (lf 1433759) (lf 1433759)) (node (lf 1564843) (lf 1026937269984608340) (lf 1564843) (lf 1564843)) (node (lf 15772475619) (lf 828752501322055700) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 18143619768341) (lf 123151745466396) (lf 18143619768341) (lf 18143619768341)) (node (lf 57729259986953) (lf 101166210834470) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609034) (lf 936849887629803542) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506553)) (node (node (lf 15033704606) (lf 1144039658134208552) (lf 15033704606) (lf 15033704606)) (node (lf 14698586323) (lf 7969732104954111623176) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 8560226086891635212320) (lf 17114800375) (lf 17114800375)) (lf 126453166161964))) (node (node (node (lf 22541666164741) (lf 128649974349848) (lf 22541666164741) (lf 22541666164741)) (node (lf 7449468971) (lf 1035951066443415616) (lf 7449468971) (lf 7449468971)) (node (lf 69825498701911) (lf 7969732107153134878732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 1044943977549987910) (lf 3293467) (lf 3293467))) (node (node (lf 10805715085) (lf 4832198684) (lf 10805715085) (lf 10805715085)) (node (lf 17114325167) (lf 1144034160575987798) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616135) (lf 7969786154746709934100) (lf 61029942616135) (lf 61029942616135)) (lf 3244369)) (node (node (lf 10404098780955983101962) (lf 1144037459110920220) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1679437) (lf 6051198663690790535176) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 7969714100451206758426) (lf 7315693613) (lf 7315693613)) (lf 9060401163)) (node (node (lf 1017906985415508131) (lf 112155286896684) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 52232775721031) (lf 7674638242969750470664) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708339384) (lf 8191147092427720228900) (lf 136905708339384) (lf 136905708339384)) (lf 9060401224)))) (node (node (node (node (lf 548899) (lf 14630871130) (lf 548899) (lf 548899)) (node (lf 10847144904496058220550) (lf 15435874348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 66526963769429) (lf 7969930263337716285448) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243140798) (lf 828759099599880230) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1663115) (lf 119852807815192) (lf 1663115) (lf 1663115)) (node (lf 11215841098488869093392) (lf 1053965465221333064) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1144036915530023070) (lf 8191327223218675843084) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424553) (lf 8191327257303536304202) (lf 3424553) (lf 3424553))) (node (node (lf 14161191059) (lf 139646432870428) (lf 14161191059) (lf 14161191059)) (node (lf 15369609349) (lf 128657893703776) (lf 15369609349) (lf 15369609349)) (node (lf 135805726941383) (lf 8560289130689348747284) (lf 135805726941383) (lf 135805726941383)) (lf 3514795)) (node (node (lf 6375596059) (lf 123151745187880) (lf 6375596059) (lf 6375596059)) (node (lf 14966989007) (lf 7674521149379438624776) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 828753601639006240) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 136348502523928))) (node (node (node (lf 7158066364012550996100) (lf 17046790270) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1035944469373550644) (lf 57727112224777) (lf 57727112224777)) (node (lf 136354476007636) (lf 828743704692031500) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260681) (lf 8781541983078813581350) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 704536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416508055) (lf 8265123241897275113548) (lf 12416508055) (lf 12416508055)) (node (lf 123709958062240) (lf 8559982885914686996500) (lf 123709958062240) (lf 123709958062240)) (lf 3473717)) (node (node (lf 116558232961156) (lf 1026932871938015260) (lf 116558232961156) (lf 116558232961156)) (node (lf 98531217821735768226848774) (lf 666609718919331852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 828752501456273430) (lf 66527500738633) (lf 66527500738633)) (lf 3285391)) (node (node (lf 53330676293663) (lf 14227767336) (lf 53330676293663) (lf 53330676293663)) (node (lf 123159329751244) (lf 7305631303900850290696) (lf 123159329751244) (lf 123159329751244)) (node (lf 16510632146) (lf 1044936279357980704) (lf 16510632146) (lf 16510632146)) (lf 112159246352424))) (node (node (node (lf 1220741) (lf 4295295000) (lf 1220741) (lf 1220741)) (node (lf 59926672416781) (lf 16643981364) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241869909) (lf 8191029985643268849676) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 1044936280431722544) (lf 3162391) (lf 3162391))) (node (node (lf 1187857) (lf 1144042956669141016) (lf 1187857) (lf 1187857)) (node (lf 12752076954) (lf 119860995244116) (lf 12752076954) (lf 12752076954)) (node (lf 15772442787) (lf 8191093040436098662420) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 48930482233367) (lf 704540) (lf 48930482233367) (lf 48930482233367)) (node (lf 57730333745161) (lf 5682227753418909384712) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411962027) (lf 7305766419586253045782) (lf 131407411962027) (lf 131407411962027)) (lf 3375485)) (node (node (lf 1335331) (lf 4295393324) (lf 1335331) (lf 1335331)) (node (lf 14698569875) (lf 828753600028393480) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 7305658340891777351716) (lf 2089207) (lf 2089207)) (lf 125353654517812))) (node (node (node (lf 40134926082057) (lf 112155286732824) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702699) (lf 1035953265466703936) (lf 11879702699) (lf 11879702699)) (node (lf 69825364451407) (lf 828755799320117260) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 999913478834339920) (lf 3490077) (lf 3490077))) (node (node (lf 11879456905) (lf 119852807585820) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028256) (lf 1144039658134208598) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 7674701299961603538964) (lf 56631493189671) (lf 56631493189671)) (lf 3391829)) (node (node (lf 14698111123) (lf 15435874332) (lf 14698111123) (lf 14698111123)) (node (lf 13758980237) (lf 7010429355525432049672) (lf 13758980237) (lf 13758980237)) (node (lf 61030076833839) (lf 936849887898239002) (lf 61030076833839) (lf 61030076833839)) (lf 9060057112)) (node (node (lf 55528357437477) (lf 112155958018092) (lf 55528357437477) (lf 55528357437477)) (node (lf 52232641372183) (lf 855785093397463048) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 936849888569327652) (lf 1007723) (lf 1007723)) (lf 1105992)))) (node (node (node (node (lf 1204357) (lf 1117015861950873696) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 17046683692) (lf 127005338427555) (lf 127005338427555)) (node (lf 66526426865689) (lf 8560262102494514708488) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 855785095410728998) (lf 3195139) (lf 3195139))) (node (node (lf 81000833945388945089052676) (lf 136347495497752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879694480) (lf 15301640264) (lf 11879694480) (lf 11879694480)) (node (lf 53332689952801) (lf 6124994653782087483412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 8560289163674697580624) (lf 3260715) (lf 3260715))) (node (node (lf 945840594210685075) (lf 125351036977180) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 125358017364100) (lf 9371981942711529554020) (lf 125358017364100) (lf 125358017364100)) (node (lf 9076870068535266394310) (lf 6125039690877872898070) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424613)) (node (node (lf 10805829787) (lf 139646432870440) (lf 10805829787) (lf 10805829787)) (node (lf 16040714443) (lf 5903651732698609958920) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 8191102054232423186464) (lf 974931) (lf 974931)) (lf 9060122652))) (node (node (node (lf 2483101701) (lf 4832067608) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 126450683002932) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 7674512144379207122956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 8560226090190170095654) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 14630469656) (lf 1433745) (lf 1433745)) (node (lf 16577454231) (lf 8634085144969901506636) (lf 16577454231) (lf 16577454231)) (node (lf 6913040483) (lf 828750302298767380) (lf 6913040483) (lf 6913040483)) (lf 3277119)) (node (node (lf 47830433718291) (lf 116554004594716) (lf 47830433718291) (lf 47830433718291)) (node (lf 126457193447558) (lf 792714906532446228) (lf 126457193447558) (lf 126457193447558)) (node (lf 13282128667113555558440) (lf 6494001593950499291158) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359091)) (node (node (lf 53328528777233) (lf 704552) (lf 53328528777233) (lf 53328528777233)) (node (lf 123159329751184) (lf 8191075019440519381000) (lf 123159329751184) (lf 123159329751184)) (node (lf 958517) (lf 7674737335355692335136) (lf 958517) (lf 958517)) (lf 125353654517800))) (node (node (node (lf 188423) (lf 327704) (lf 188423) (lf 188423)) (node (lf 11068532859376786243596) (lf 13690830912) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510321741) (lf 828750301761896460) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 7969930285327948841008) (lf 3293463) (lf 3293463))) (node (node (lf 5435957261) (lf 4295295004) (lf 5435957261) (lf 5435957261)) (node (lf 1432179870104141854) (lf 125358553464916) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 13134604255219359170596) (lf 7674593213570546450452) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3162443)) (node (node (lf 48929945329673) (lf 1035947767908483100) (lf 48929945329673) (lf 48929945329673)) (node (lf 99739700883462732043010058) (lf 6493884492663606050824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139946) (lf 7969930271034297679894) (lf 130857656139946) (lf 130857656139946)) (lf 3473789)) (node (node (lf 3422871587) (lf 123151745187884) (lf 3422871587) (lf 3422871587)) (node (lf 102762974726248130400632852) (lf 8560036922513145774088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583272) (lf 7305676355290286866468) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 425995))) (node (node (node (lf 79791760605869320014209030) (lf 126450682724376) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452199) (lf 15704342592) (lf 11745452199) (lf 11745452199)) (node (lf 123710025195727) (lf 7305703363693911605260) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 7969885257028256448574) (lf 3244321) (lf 3244321))) (node (node (lf 14027202705) (lf 360476) (lf 14027202705) (lf 14027202705)) (node (lf 1630403) (lf 1144042956669141078) (lf 1630403) (lf 1630403)) (node (lf 131407277777123) (lf 7969885233938512265236) (lf 131407277777123) (lf 131407277777123)) (lf 3359063)) (node (node (lf 15944730714125) (lf 17046683676) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436465227) (lf 7969660047360073564168) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485287) (lf 7969930273233320935450) (lf 140203773485287) (lf 140203773485287)) (lf 9328721944)) (node (node (lf 88253503491431971867082756) (lf 981901273039798316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1777753) (lf 999900281473581064) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 7674737337554715590692) (lf 893021) (lf 893021)) (lf 13691314252))))) (node (node (node (node (node (lf 286725) (lf 125353386082390) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 139646433148972) (lf 125355399856260) (lf 125355399856260)) (node (lf 53332287348809) (lf 7969885227341442498568) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902529086) (lf 8560226089090658467876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 106507) (lf 125351036977176) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1008922871206674504) (lf 16040583343) (lf 16040583343)) (node (lf 140202699612367) (lf 1044936278015803404) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 8191291226307494019142) (lf 3211559) (lf 3211559))) (node (node (lf 3422724115) (lf 116553870114844) (lf 3422724115) (lf 3422724115)) (node (lf 14161600707) (lf 126458467762266) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 8560199058696801173524) (lf 131407277777063) (lf 131407277777063)) (lf 3391835)) (node (node (lf 1302559) (lf 360488) (lf 1302559) (lf 1302559)) (node (lf 6375989323) (lf 5903633718300100444168) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452495) (lf 828752502127362080) (lf 140203773452495) (lf 140203773452495)) (lf 9328836632))) (node (node (node (lf 1597575) (lf 15435874315) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 589876) (lf 22542605918217) (lf 22542605918217)) (node (lf 103971162662587912732344344) (lf 5534689831825006821388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3350935) (lf 999900283486847014) (lf 3350935) (lf 3350935))) (node (node (lf 253969) (lf 1026937269984591896) (lf 253969) (lf 253969)) (node (lf 3557187603) (lf 16643981384) (lf 3557187603) (lf 3557187603)) (node (lf 12986944727638820388896) (lf 7969669061156398088212) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178801)) (node (node (lf 46732801155093) (lf 116553870278684) (lf 46732801155093) (lf 46732801155093)) (node (lf 56629748359235) (lf 9372063008604333998182) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 7674566193072293806102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083)) (node (node (lf 12819095707) (lf 128649974579240) (lf 12819095707) (lf 12819095707)) (node (lf 53331750395977) (lf 7969687068957837836296) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 7969786161343779700768) (lf 811091) (lf 811091)) (lf 229387))) (node (node (node (lf 10000343173) (lf 126450682527768) (lf 10000343173) (lf 10000343173)) (node (lf 15771984035) (lf 15033172020) (lf 15771984035) (lf 15771984035)) (node (lf 122610245001371) (lf 5903633720499123699724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 8560081977201117233194) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 1144037459110920216) (lf 1302663) (lf 1302663)) (node (lf 135252279607446) (lf 136353133035596) (lf 135252279607446) (lf 135252279607446)) (node (lf 15772459235) (lf 8560009907512451268628) (lf 15772459235) (lf 15772459235)) (lf 3473729)) (node (node (lf 10256777031044749778950) (lf 14227767324) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 44535120453641) (lf 972865488697360416) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644907236) (lf 7674638250666331865110) (lf 16644907236) (lf 16644907236)) (lf 3424633)) (node (node (lf 87046201075363972919787536) (lf 1035953265466703912) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6107619411) (lf 828752500516749320) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 8560199065293870940192) (lf 8523800679) (lf 8523800679)) (lf 136348502523944))) (node (node (node (lf 1368199) (lf 116553870049304) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 1026940568519524416) (lf 7449485359) (lf 7449485359)) (node (lf 1826911) (lf 8560009903114404757516) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 936857586492899398) (lf 3195163) (lf 3195163))) (node (node (lf 5436088337) (lf 327708) (lf 5436088337) (lf 5436088337)) (node (lf 2089151) (lf 139652204838996) (lf 2089151) (lf 2089151)) (node (lf 15638241445) (lf 7305703368091958116372) (lf 15638241445) (lf 15638241445)) (lf 3342667)) (node (node (lf 10330573015638421438472) (lf 1053965465221333020) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8043708269824413548682) (lf 5534689829625983565832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742797) (lf 828750302701420570) (lf 7315742797) (lf 7315742797)) (lf 3408255)) (node (node (lf 11476983971) (lf 123151745286188) (lf 11476983971) (lf 11476983971)) (node (lf 14295916693) (lf 8191120055436793167880) (lf 14295916693) (lf 14295916693)) (node (lf 136905775325369) (lf 7453277329477995986980) (lf 136905775325369) (lf 136905775325369)) (lf 126452897726528)))) (node (node (node (node (lf 548875) (lf 136348502523990) (lf 548875) (lf 548875)) (node (lf 56627600613411) (lf 15301640236) (lf 56627600613411) (lf 56627600613411)) (node (lf 48934106505241) (lf 7969903241739952013320) (lf 48934106505241) (lf 48934106505241)) (node (lf 140203773386943) (lf 828755801064947750) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1155211) (lf 139646432968728) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 704584) (lf 35737416605737) (lf 35737416605737)) (node (lf 1144037465621479582) (lf 8560181039900245147660) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326247) (lf 8560262136579375169606) (lf 3326247) (lf 3326247))) (node (node (lf 5570224147) (lf 126450682724380) (lf 5570224147) (lf 5570224147)) (node (lf 15369674947) (lf 139652607492186) (lf 15369674947) (lf 15369674947)) (node (lf 131407143526599) (lf 8781587009179482718228) (lf 131407143526599) (lf 131407143526599)) (lf 3408225)) (node (node (lf 6375612447) (lf 112155286732840) (lf 6375612447) (lf 6375612447)) (node (lf 7449862223) (lf 828744803935240200) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 7969732118148251156512) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1105944))) (node (node (node (lf 1335443) (lf 1144042957541720170) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 1035940071326974004) (lf 57727112241161) (lf 57727112241161)) (node (lf 136354476007636) (lf 6124985642184786214924) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178761) (lf 7674737338654227218470) (lf 3178761) (lf 3178761))) (node (node (lf 385055) (lf 119852807929880) (lf 385055) (lf 385055)) (node (lf 1387172460461588500) (lf 116561923440716) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709622460577) (lf 7305604288900155785236) (lf 123709622460577) (lf 123709622460577)) (lf 3326257)) (node (node (lf 10000416900) (lf 112155958018076) (lf 10000416900) (lf 10000416900)) (node (lf 56630687883331) (lf 666607519493423112) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755017) (lf 8781370837496880168982) (lf 66527500755017) (lf 66527500755017)) (lf 3211631)) (node (node (lf 14966841503) (lf 13690830888) (lf 14966841503) (lf 14966841503)) (node (lf 12396644407632502259728) (lf 6125039683181291503624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 936849888300892192) (lf 2023651) (lf 2023651)) (lf 9060220968))) (node (node (node (lf 11074117765) (lf 139646432673816) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 15435874356) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410617757850) (lf 7305586270103599759372) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178773) (lf 891813893100847152) (lf 3178773) (lf 3178773))) (node (node (lf 1695903) (lf 15435874328) (lf 1695903) (lf 1695903)) (node (lf 1564827) (lf 1035944469373567060) (lf 1564827) (lf 1564827)) (node (lf 15504007363) (lf 7305649324896429572116) (lf 15504007363) (lf 15504007363)) (lf 3162439)) (node (node (lf 13745439023113) (lf 125351037157404) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333810761) (lf 118759604838488) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261609002) (lf 972878684648833046) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539321)) (node (node (lf 123156108132496) (lf 15435874344) (lf 123156108132496) (lf 123156108132496)) (node (lf 14295916739) (lf 8560027915313891016712) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 8560289137286418513952) (lf 16712130791) (lf 16712130791)) (lf 360459))) (node (node (node (lf 40133852209157) (lf 360472) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243495) (lf 1053965465221333056) (lf 4228243495) (lf 4228243495)) (node (lf 53332690001951) (lf 8560027917512914272268) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 1071965575314260038) (lf 3375389) (lf 3375389))) (node (node (lf 11879456909) (lf 112155286667292) (lf 11879456909) (lf 11879456909)) (node (lf 17114325151) (lf 1026943867054456918) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616103) (lf 891813891221798932) (lf 61029942616103) (lf 61029942616103)) (lf 3293521)) (node (node (lf 85232590831888008332066826) (lf 15301640220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535388921869) (lf 6124985639985762959368) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 8560009910810986151962) (lf 7315497005) (lf 7315497005)) (lf 9059926040)) (node (node (lf 1351717) (lf 5771952172) (lf 1351717) (lf 1351717)) (node (lf 52232775720983) (lf 7969786148149640167432) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708208312) (lf 8560081973902582349860) (lf 136905708208312) (lf 136905708208312)) (lf 9328836680)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943869403299936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794660253702) (lf 15704342572) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53332287332377) (lf 8191291192222633558024) (lf 53332287332377) (lf 53332287332377)) (node (lf 140203706269886) (lf 7305703377987562766374) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1155085) (lf 123151745351704) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681310224) (lf 15033172040) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1843297) (lf 8560289126291302236172) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 8560262138778398425162) (lf 3457321) (lf 3457321))) (node (node (lf 10403111059) (lf 116553870213148) (lf 10403111059) (lf 10403111059)) (node (lf 15369674885) (lf 136354475212896) (lf 15369674885) (lf 15369674885)) (node (lf 135805726941351) (lf 5903651740395191353366) (lf 135805726941351) (lf 135805726941351)) (lf 3539297)) (node (node (lf 4228112407) (lf 125351036878888) (lf 4228112407) (lf 4228112407)) (node (lf 16040730831) (lf 7969669054559328321544) (lf 16040730831) (lf 16040730831)) (node (lf 1007733) (lf 7305658338692754096160) (lf 1007733) (lf 1007733)) (lf 139647037456408))) (node (node (node (lf 1089541) (lf 2684583960) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 14227767348) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 8781559997477323096102) (lf 3293449) (lf 3293449))) (node (node (lf 1187979) (lf 136347495612440) (lf 1187979) (lf 1187979)) (node (lf 16577405095) (lf 8634058123372137234508) (lf 16577405095) (lf 16577405095)) (node (lf 123709957996704) (lf 6051252713483388846100) (lf 123709957996704) (lf 123709957996704)) (lf 3506485)) (node (node (lf 116558232961156) (lf 1053954470104891420) (lf 116558232961156) (lf 116558232961156)) (node (lf 98531217821735768159698950) (lf 792710508485935116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738601) (lf 7674584207470803320854) (lf 66527500738601) (lf 66527500738601)) (lf 3309935)) (node (node (lf 35736342732825) (lf 1144030862041055272) (lf 35736342732825) (lf 35736342732825)) (node (lf 1008921229322190992) (lf 7453205256490795139080) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991349) (lf 7305766425083811184672) (lf 991349) (lf 991349)) (lf 116557292929064))) (node (node (node (lf 1351813) (lf 4832165912) (lf 1351813) (lf 1351813)) (node (lf 59926403915789) (lf 17046683700) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241869901) (lf 828747003226963980) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 1071957878195994672) (lf 3211543) (lf 3211543))) (node (node (lf 1140957193) (lf 16643981336) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 6494001592850987663380) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 48929945346057) (lf 136347495612444) (lf 48929945346057) (lf 48929945346057)) (node (lf 12101532535098593320968) (lf 5903588682303826657288) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 131407411765419) (lf 7674737329858134196246) (lf 131407411765419) (lf 131407411765419)) (lf 3391869)) (node (node (lf 2617548835) (lf 112155286732844) (lf 2617548835) (lf 2617548835)) (node (lf 981901281160872082) (lf 7305658325498614562824) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023655) (lf 7969741127546529169444) (lf 2023655) (lf 2023655)) (lf 126452897726516))) (node (node (node (lf 79790579942186610048679940) (lf 5771788312) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702695) (lf 15301640256) (lf 11879702695) (lf 11879702695)) (node (lf 69825364418639) (lf 7305676342096147333132) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522845) (lf 1044949475108126800) (lf 3522845) (lf 3522845))) (node (node (lf 14026940553) (lf 123151745122332) (lf 14026940553) (lf 14026940553)) (node (lf 175926222913568) (lf 15435874390) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 8560145015501272629268) (lf 61029808136231) (lf 61029808136231)) (lf 3473749)) (node (node (lf 981871590588432522) (lf 15704342556) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14027432077) (lf 7305577260705321746440) (lf 14027432077) (lf 14027432077)) (node (lf 13503516619794991923246) (lf 7674737332057157451802) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060122648)) (node (node (lf 55528894308389) (lf 981896874993221676) (lf 55528894308389) (lf 55528894308389)) (node (lf 65426780905495) (lf 891813890416492552) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007707) (lf 972878685588357156) (lf 1007707) (lf 1007707)) (lf 112159246434380)))) (node (node (node (node (lf 1335429) (lf 1144037459715145824) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 112155286831156) (lf 15503515811) (lf 15503515811)) (node (lf 66526963769417) (lf 8781623031379431981064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 891813892429758502) (lf 3227907) (lf 3227907))) (node (node (lf 81000834017446539126980612) (lf 139646433034264) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879694480) (lf 15435874376) (lf 11879694480) (lf 11879694480)) (node (lf 53332287299617) (lf 6493929535256949604372) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 8560289168072744091736) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 126450682822684) (lf 1220629) (lf 1220629)) (node (lf 125358554235012) (lf 128658162139236) (lf 125358554235012) (lf 125358554235012)) (node (lf 9076870068535266394278) (lf 6493974572352735019030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381)) (node (node (lf 10805829783) (lf 119852807749672) (lf 10805829783) (lf 10805829783)) (node (lf 14966972615) (lf 6272586614173472079880) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 7305676353091263610912) (lf 974899) (lf 974899)) (lf 9328721948))) (node (node (node (lf 1409392645) (lf 116553869918232) (lf 1409392645) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 704564) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 104576584816600607743361050) (lf 7969660049559096819724) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 8191327237512327004198) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 1026943867054456856) (lf 1695889) (lf 1695889)) (node (lf 16577257623) (lf 123158993305676) (lf 16577257623) (lf 16577257623)) (node (lf 7181475939) (lf 7305631310497920057364) (lf 7181475939) (lf 7181475939)) (lf 3309887)) (node (node (lf 47830836387863) (lf 981901273039798300) (lf 47830836387863) (lf 47830836387863)) (node (lf 126457663250566) (lf 936830094205911060) (lf 126457663250566) (lf 126457663250566)) (node (lf 13282196222757367775272) (lf 828753600967917590) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3506547)) (node (node (lf 53330676293661) (lf 1026940568519524392) (lf 53330676293661) (lf 53330676293661)) (node (lf 123159329734800) (lf 8560009900915381501960) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023543) (lf 7969885240535582031904) (lf 2023543) (lf 2023543)) (lf 126452897726504))) (node (node (node (lf 319495) (lf 3490021400) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 981901273039798336) (lf 1433647) (lf 1433647)) (node (lf 6510321693) (lf 7305631306099873546252) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 8560226095687728234544) (lf 3326231) (lf 3326231))) (node (node (lf 2214731785) (lf 112155286634524) (lf 2214731785) (lf 2214731785)) (node (lf 11732696719620923834398) (lf 126458065109076) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 13134604257418382426148) (lf 7969741118750436147220) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195211)) (node (node (lf 48930482233353) (lf 1053962166686400540) (lf 48930482233353) (lf 48930482233353)) (node (lf 99740291179273090748661770) (lf 828739306377019400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 8560226081394077073430) (lf 130857655943338) (lf 130857655943338)) (lf 3506557)) (node (node (lf 6644097059) (lf 426028) (lf 6644097059) (lf 6644097059)) (node (lf 12544308436063486623764) (lf 8781397851398063046664) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988264583256) (lf 7969759141945038684196) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1138740))) (node (node (node (lf 79174032212100) (lf 426008) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 16643981376) (lf 12819226795) (lf 12819226795)) (node (lf 140202833862875) (lf 7969786150348663422988) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 7969930293024530235454) (lf 3277089) (lf 3277089))) (node (node (lf 7674638256168252833928) (lf 139646432804892) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1663171) (lf 16643981398) (lf 1663171) (lf 1663171)) (node (lf 128108608643271) (lf 8191246162823429537812) (lf 128108608643271) (lf 128108608643271)) (lf 3490135)) (node (node (lf 18143888187405) (lf 4295327784) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465223) (lf 8191020976244990836744) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 8560262112390119358490) (lf 131407411994831) (lf 131407411994831)) (lf 112159246352408)) (node (node (lf 88255274378863047984037892) (lf 1053958868151468076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53332287348821) (lf 1044936277747367944) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711434936395595868) (lf 7969885242734605287460) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1035944471588290644))))) (node (node (node (node (node (lf 548869) (lf 126452897726550) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 14630469676) (lf 125355399856260) (lf 125355399856260)) (node (lf 66526963769431) (lf 8191246156226359771144) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902398014) (lf 8191327236412815376420) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 221195) (lf 126450682822680) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 14227767368) (lf 1450033) (lf 1450033)) (node (lf 140202699612319) (lf 7305766414088694906892) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 8560226107782356140102) (lf 3227943) (lf 3227943))) (node (node (lf 5570207763) (lf 119852807651356) (lf 5570207763) (lf 5570207763)) (node (lf 15235342531) (lf 128657491050586) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 7969930269934786052116) (lf 135805324288199) (lf 135805324288199)) (lf 3277151)) (node (node (lf 2214846491) (lf 136347495268392) (lf 2214846491) (lf 2214846491)) (node (lf 7449731147) (lf 6051207670890045292552) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452463) (lf 7010501426313609642016) (lf 140203773452463) (lf 140203773452463)) (lf 123154362794008))) (node (node (node (lf 1204363) (lf 15436177510) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 954875276826345524) (lf 57727112241189) (lf 57727112241189)) (node (lf 136904298930389) (lf 5682263784414951669772) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 1044936279760633894) (lf 3449251) (lf 3449251))) (node (node (lf 385041) (lf 1035944469373550616) (lf 385041) (lf 385041)) (node (lf 1387172460461703204) (lf 17046683720) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025179345) (lf 8191029990041315360788) (lf 123710025179345) (lf 123710025179345)) (lf 3211569)) (node (node (lf 29139004465157) (lf 128649974579228) (lf 29139004465157) (lf 29139004465157)) (node (lf 47834058006599) (lf 136355146301546) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 7969714098252183502870) (lf 1908841) (lf 1908841)) (lf 3391851)) (node (node (lf 14966579355) (lf 589864) (lf 14966579355) (lf 14966579355)) (node (lf 101553310987325458780586000) (lf 8559982879317617229832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 8191147090228696973344) (lf 811059) (lf 811059)) (lf 1138716))) (node (node (node (lf 11074084997) (lf 128649974218776) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 15301640244) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122060489244874) (lf 6124994649384040972300) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260687) (lf 1044936280029069354) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 1035953265466703896) (lf 1433735) (lf 1433735)) (node (lf 135252682260630) (lf 139651667968076) (lf 135252682260630) (lf 135252682260630)) (node (lf 15369789635) (lf 6125057704176870785044) (lf 15369789635) (lf 15369789635)) (lf 3506497)) (node (node (lf 10256777031044682629126) (lf 1117009263874179100) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 57730333745223) (lf 792723702625468452) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 7969786155846221561878) (lf 1925227) (lf 1925227)) (lf 3449251)) (node (node (lf 10805821584) (lf 15301640232) (lf 10805821584) (lf 10805821584)) (node (lf 5839151171) (lf 7305649318299359805448) (lf 5839151171) (lf 5839151171)) (node (lf 8523800663) (lf 7969930276531855818784) (lf 8523800663) (lf 8523800663)) (lf 112155286667275))) (node (node (node (lf 1630343) (lf 5771722776) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 14630469696) (lf 3154468903) (lf 3154468903)) (node (lf 53332690034775) (lf 6493992581253686394892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 972886383511928902) (lf 3244315) (lf 3244315))) (node (node (lf 5436219409) (lf 3490021404) (lf 5436219409) (lf 5436219409)) (node (lf 17114325167) (lf 1026940568519524438) (lf 17114325167) (lf 17114325167)) (node (lf 127558718603428) (lf 7453277320681902964756) (lf 127558718603428) (lf 127558718603428)) (lf 3490125)) (node (node (lf 1269787) (lf 15033171996) (lf 1269787) (lf 1269787)) (node (lf 8634004080183119200394) (lf 5682263782215928414216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742765) (lf 7305631313796454940698) (lf 7315742765) (lf 7315742765)) (lf 9059893259)) (node (node (lf 15235080355) (lf 125351036977196) (lf 15235080355) (lf 15235080355)) (node (lf 14564368533) (lf 828759097586614280) (lf 14564368533) (lf 14564368533)) (node (lf 136904835801273) (lf 7674638258362913259556) (lf 136904835801273) (lf 136904835801273)) (lf 1105984)))) (node (node (node (node (lf 286739) (lf 139647037456470) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 1117018059967332396) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 66526426882073) (lf 8191264170624869285896) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204243271902) (lf 7305676356389798494246) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1269899) (lf 116553870278680) (lf 1269899) (lf 1269899)) (node (lf 35737416605713) (lf 136347495612488) (lf 35737416605713) (lf 35737416605713)) (node (lf 9371954918371161129118) (lf 8781541968785162420236) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375401) (lf 8560289158177139441734) (lf 3375401) (lf 3375401))) (node (node (lf 10134659219) (lf 426012) (lf 10134659219) (lf 10134659219)) (node (lf 15369674957) (lf 8486529217773582450784) (lf 15369674957) (lf 15369674957)) (node (lf 131407143526567) (lf 8191327227616722354196) (lf 131407143526567) (lf 131407143526567)) (lf 3440993)) (node (node (lf 2080595991) (lf 116553870114856) (lf 2080595991) (lf 2080595991)) (node (lf 14027448523) (lf 7305586267904576503816) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712696787118) (lf 8560027928508030550048) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 196619))) (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 13690830900) (lf 26940786647049) (lf 26940786647049)) (node (lf 16644776148) (lf 6272559594774731063308) (lf 16644776148) (lf 16644776148)) (node (lf 3211529) (lf 7969885243834116915238) (lf 3211529) (lf 3211529))) (node (node (lf 647199) (lf 123151745466392) (lf 647199) (lf 647199)) (node (lf 12819308711) (lf 1053954470104973388) (lf 12819308711) (lf 12819308711)) (node (lf 123709958062288) (lf 7969687075554907602964) (lf 123709958062288) (lf 123709958062288)) (lf 3391797)) (node (node (lf 116558232961156) (lf 981896874993221660) (lf 116558232961156) (lf 116558232961156)) (node (lf 98530627489893313900199942) (lf 666607519896076296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 6125057705276382412822) (lf 66527500754985) (lf 66527500754985)) (lf 3244399)) (node (node (lf 8191210140627843104918) (lf 981901273039798312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 123709085573325) (lf 6493974564656153624584) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 972878685319921696) (lf 2023635) (lf 2023635)) (lf 9060286504))) (node (node (node (lf 1155205) (lf 2953117720) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 15704342580) (lf 26941055082509) (lf 26941055082509)) (node (lf 999919527894007962) (lf 7453160222693544607756) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 936849889374634032) (lf 3195157) (lf 3195157))) (node (node (lf 1695919) (lf 1144040757645852696) (lf 1695919) (lf 1695919)) (node (lf 1400987) (lf 14227783764) (lf 1400987) (lf 1400987)) (node (lf 15504007331) (lf 7674584206371291693076) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 48929945346069) (lf 126450683002908) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933703852041) (lf 5460866824533992112136) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288167125515646877738) (lf 999900282413105174) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075)) (node (node (lf 123156108132496) (lf 16643981352) (lf 123156108132496) (lf 123156108132496)) (node (lf 14295916691) (lf 8781388844198808289288) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 6494001601647080685604) (lf 2040055) (lf 2040055)) (lf 1138732))) (node (node (node (lf 40133852274697) (lf 139646432804888) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468967) (lf 15033172032) (lf 7449468967) (lf 7449468967)) (node (lf 69825498701855) (lf 828753600296828940) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391773) (lf 1071967774337515594) (lf 3391773) (lf 3391773))) (node (node (lf 14026940557) (lf 116553870049308) (lf 14026940557) (lf 14026940557)) (node (lf 35738356162593) (lf 15033172054) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 936849887495585812) (lf 57731273252903) (lf 57731273252903)) (lf 3342673)) (node (node (lf 10404368998033136959498) (lf 1144039658134208540) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12249124504285601153036) (lf 6493920521460625080328) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 828753601236353050) (lf 1957999) (lf 1957999)) (lf 9328361496)) (node (node (lf 55528894275619) (lf 589868) (lf 55528894275619) (lf 55528894275619)) (node (lf 48934106488855) (lf 8560081958509419560968) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904768684216) (lf 8781442902787499622436) (lf 136904768684216) (lf 136904768684216)) (lf 123154362794056)))) (node (node (node (node (lf 1106053) (lf 1035951068658057312) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 1144042956669141036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 66526426865737) (lf 8560226073697495678984) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 7969786164642314584102) (lf 3162371) (lf 3162371))) (node (node (lf 42334217805837) (lf 128649974579224) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879694480) (lf 1117015860944044104) (lf 11879694480) (lf 11879694480)) (node (lf 53332690018385) (lf 5903633724897170210836) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 8191327260602071187536) (lf 3162411) (lf 3162411))) (node (node (lf 14161207443) (lf 5771886620) (lf 14161207443) (lf 14161207443)) (node (lf 125358554316994) (lf 139653010145376) (lf 125358554316994) (lf 125358554316994)) (node (lf 131407143297191) (lf 7305604289999667413014) (lf 131407143297191) (lf 131407143297191)) (lf 3375461)) (node (node (lf 6375596055) (lf 426024) (lf 6375596055) (lf 6375596055)) (node (lf 13893198023) (lf 8191029983444245594120) (lf 13893198023) (lf 13893198023)) (node (lf 1007735) (lf 7674593220167616217120) (lf 1007735) (lf 1007735)) (lf 9328459804))) (node (node (node (lf 872488965) (lf 2953019416) (lf 872488965) (lf 872488965)) (node (lf 10920688686960707141640) (lf 1117009263874179124) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 52232909840411) (lf 7305577262904345001996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7969930279830390702118) (lf 3326217) (lf 3326217))) (node (node (lf 1187975) (lf 139646433148952) (lf 1187975) (lf 1187975)) (node (lf 16577405079) (lf 119860458373196) (lf 16577405079) (lf 16577405079)) (node (lf 123709555343520) (lf 6125039689778361270292) (lf 123709555343520) (lf 123709555343520)) (lf 3522869)) (node (node (lf 14228299908) (lf 13690830876) (lf 14228299908) (lf 14228299908)) (node (lf 113263053914246) (lf 936825696562053132) (lf 113263053914246) (lf 113263053914246)) (node (lf 57731139051561) (lf 7969732112650693017622) (lf 57731139051561) (lf 57731139051561)) (lf 3342703)) (node (node (lf 53328528777241) (lf 125351037157416) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912791199888) (lf 7674566185375712411656) (lf 114912791199888) (lf 114912791199888)) (node (lf 958565) (lf 8560145022098342395936) (lf 958565) (lf 958565)) (lf 9060401192))) (node (node (node (lf 1105927) (lf 116553870016536) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 128649974579264) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6241869853) (lf 7305604284502109274124) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 7969885249331675054128) (lf 3227927) (lf 3227927))) (node (node (lf 2214731789) (lf 17046683672) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956079) (lf 123159530176596) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134604257418583777378) (lf 828753600833699860) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3342663)) (node (node (lf 18143619751945) (lf 139646433148956) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663051) (lf 6051162634893771505672) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 7969885235038023893014) (lf 129207851638955) (lf 129207851638955)) (lf 3416479)) (node (node (lf 2885984291) (lf 116553870114860) (lf 2885984291) (lf 2885984291)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929)) (lf 126453166161972))) (node (node (node (lf 79791760533807327459983364) (lf 123151745187864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 1144039658134208576) (lf 12819243183) (lf 12819243183)) (node (lf 105785658228184424664121374) (lf 7969759128750899150860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 999917876880851032) (lf 3178785) (lf 3178785))) (node (node (lf 11879587985) (lf 126450682658844) (lf 11879587985) (lf 11879587985)) (node (lf 1597507) (lf 1144040757645852758) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 7453376399873705295892) (lf 65427854647335) (lf 65427854647335)) (lf 3490133)) (node (node (lf 18143888236565) (lf 1144042956669141020) (lf 18143888236565) (lf 18143888236565)) (node (lf 114362968260748) (lf 7453151213295266594824) (lf 114362968260748) (lf 114362968260748)) (node (lf 13503584176538181550126) (lf 7969885237237047148570) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060220952)) (node (node (lf 55528894341157) (lf 13690830892) (lf 55528894341157) (lf 55528894341157)) (node (lf 103367511432038939215151174) (lf 936849886690279432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007725) (lf 1044936279626416164) (lf 1007725) (lf 1007725)) (lf 981896878281670732)))) (node (node (node (node (lf 1597573) (lf 1035953267681312868) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 125351036977204) (lf 15503581351) (lf 15503581351)) (node (lf 53332287234073) (lf 8560289124092278980616) (lf 53332287234073) (lf 53332287234073)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619))) (node (node (lf 79174300680324) (lf 13690830872) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879694480) (lf 15704342600) (lf 11879694480) (lf 11879694480)) (node (lf 12986944728738600517712) (lf 828744804740546580) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391789)) (node (node (lf 29139004465171) (lf 128649974513692) (lf 29139004465171) (lf 29139004465171)) (node (lf 125358554316932) (lf 136354743648356) (lf 125358554316932) (lf 125358554316932)) (node (lf 8781695141208057757862) (lf 828750302432985110) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457383)) (node (node (lf 12819112095) (lf 123151745286184) (lf 12819112095) (lf 12819112095)) (node (lf 16040714439) (lf 828747002958528520) (lf 16040714439) (lf 16040714439)) (node (lf 1007715) (lf 8560054950105794822176) (lf 1007715) (lf 1007715)) (lf 116557292929052))) (node (node (node (lf 2483134469) (lf 5771591704) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1026940568519524404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 104576584825607806998102042) (lf 8191020978444014092300) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293453) (lf 828759099868315690) (lf 3293453) (lf 3293453))) (node (node (lf 1302667) (lf 1035951066443415576) (lf 1302667) (lf 1302667)) (node (lf 104465954029718) (lf 125358016593996) (lf 104465954029718) (lf 104465954029718)) (node (lf 6778806339) (lf 7674566191972782178324) (lf 6778806339) (lf 6778806339)) (lf 3350935)) (node (node (lf 10256524826167014998022) (lf 1008922871206674460) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1035941177349128326) (lf 936830094608564244) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 7674593214670058078230) (lf 136904835916005) (lf 136904835916005)) (lf 3252619)) (node (node (lf 53330676293657) (lf 14630469672) (lf 53330676293657) (lf 53330676293657)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 8191246169420499304480) (lf 8523817079) (lf 8523817079)) (lf 126453166161960))) (node (node (node (lf 581639) (lf 4295327768) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 14227767360) (lf 3288719403) (lf 3288719403)) (node (lf 6241820749) (lf 7674566187574735667212) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 8191327243009885143088) (lf 3408153) (lf 3408153))) (node (node (lf 3288473609) (lf 116553870016540) (lf 3288473609) (lf 3288473609)) (node (lf 1432213954964602910) (lf 128657088397396) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 13134604257418583777316) (lf 8191102047635353419796) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3244363)) (node (node (lf 10330573015638421454868) (lf 14630469660) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 99740291233317385788735498) (lf 7305541231908302716936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 8191327228716233981974) (lf 129207784521898) (lf 129207784521898)) (lf 3539325)) (node (node (lf 11208532131) (lf 136347495333932) (lf 11208532131) (lf 11208532131)) (node (lf 12544308438262509879316) (lf 6494019600652427411464) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988130267224) (lf 8560054952304818077732) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 9060286528))) (node (node (node (lf 79174032212100) (lf 136347495333912) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 17046683712) (lf 16040452267) (lf 16040452267)) (node (lf 123710025195679) (lf 8560081960708442816524) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195173) (lf 8560199086184591867974) (lf 3195173) (lf 3195173))) (node (node (lf 1204243) (lf 4295393308) (lf 1204243) (lf 1204243)) (node (lf 1728707) (lf 17046683734) (lf 1728707) (lf 1728707)) (node (lf 128108608643239) (lf 8560181044298291658772) (lf 128108608643239) (lf 128108608643239)) (lf 3178841)) (node (node (lf 10477894764999764770828) (lf 119852807585832) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6376005711) (lf 8559955857719852957704) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 6125057710773940551712) (lf 131407411994799) (lf 131407411994799)) (lf 116557292929048)) (node (node (lf 11074289796) (lf 14227767340) (lf 11074289796) (lf 11074289796)) (node (lf 48934106603593) (lf 1071957875511640072) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089087) (lf 8560181053094384680996) (lf 2089087) (lf 2089087)) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p26159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f927f7c19d01a13fb60ef82029fd702e405e84928d331a641214047808e3b12059c0e706fe02ca323c64701653fa60238ecc9fcf03ec1c880d09fcb03ec7f1c39301a11a0e341809c810701240414fe184f20a7a79fc0590166016479f4fdf85de07027eec0891ec53c260598f090c813f6e07f8fae9fb31b34316462580b2022c3128fc49faf1994367433d80ca142c19e4fd586d60eda321c0b30dba190a7c1cf8303893ed617c8fb49e3f099c78f4fd38d9e1b763a886dc9e83016405986410e9e18b403c80051f551b460598f410281191605986410c8a1d3c39f862d0da201dc003832e86d3024c1b44fd180ca09d40684f738322021c7b94fcf817a033c14d4fcd8726124a7e0cfc106d13f2e01b809c8c9302cc32487090e6a15da7e4c0bd053d3ec606f83831f613f161bd805905f23f127e3c0591f8b0d141984fc381be0e242778fb09f7b3ef40594fc1804a03427dfc2850b1d3ef6322863100f1192e32580b29f770f9c2154fb987ce10ca7dbc05902a205027dac54906bd3ece31886ea9f6308d41a58f5780b23d5a35dc0b30c8e1ccc35d82da9f5f0fcc7b14fad8c8202ca7d5c20904213ea616a82c69f4f12b41dd4fa580b2089401d80749f47054406e822904c23c9a7d0c2ef05293c9e02c8f4b0e121a2c107800f000a3c9a7a5c0590c6a196c7a54f9f8e661aea7cec6570ccd3cae00a80b31e56186a34ec7090d393e6e0878f949f33033c1dd4f978dd20eb27cac063035605227c8c063021e3e427c9c0631f2306740a446d78d7e1b5a7c7c7090cd51a0e34180b29f1b07840ff4f8b8c8602ca75ec0b3075a3af43204f899efe0bd27b3cf6703813e1e02a81fe9f0b18c431e4f8181963e0211ec08904791d1e2da87468d270a3417a46278c4e1a4a7c1c6570cf51a6e399869a9f0302e414f433780ce0e4417d83368c7f1a74384863e9eff1d1436146238c461bba761c06100923b0a7bec5db1ef717f43a187570ea91a5639c86948c5318a437b4f79877a12823a3c5bf0bb51c163ab87048e8b1d1c3a24f778c9202ca379c7570de53dd60758f188ec31d8c3b08f0c9ee704247b14f71872a0342074c0e900853dbe27282028d3302cc79586988d2f1d3c34b4f6d81260bf41b44f6b808e3bc27b4c1d909ea085a343c73f0d0d3d9e33d86318e7e18c278ec05d04523c72040c061008a02027b2c05b027d3d8e02d80b31e82051a7b0c0f9095a073a7afc5bb054e3c2c2ed46a78d321a9c1494f5d808a3b3278ec03900e918ee3a8863a8c573c7414946078c56181a7adc5b50c563c3230fc0b30c8a187c34382149ea31d4434c4f3d80ba3d42341c6410e9e18e2021c08d0086027a312c6d70c4702cc312864a8c331a0c34586190c4618b436a8f3c9eb319140594f578166190432286190c3e18b43688f3d9e7a01e27aac73f0da13d4e34587090da93d460ec82109e9f0be41f98334919b233446b8f4d8ae223427a5c075000604fa7a4c0471d811a9e3a886a69e8f024c1c780d09e8b3d040594f439e7e02ca32bc73f0cad3d0632b873f0c893cfe3238ee1027d1aae31186aa9e7b001c1984f19811a3c62329c74f0ca53cee0fa89dc9e73016c01d80dd02a23cde03a8f1b81663c6c3164f358e6619a2799c0b30c8a187c343820e9e473c8c3414f31831e04fa797c74f0d0519963a886649e5b0e6424946cd8e9e1b32795c7510c853ca633b81c28cb3196439986889e4f04fc03a8f258ca63c8e3a7862c8c9f1d443274ed981263b62790c6230d151c9e3ab872684131a2c05986230c910806100801d04113c7e0ec820e9e3b02cc3528f1b8e9e190278cc04b013d3c5e030804901013aae1f381328c0b16fc3028eab0bb13c5603382fb06753c4e00f803103fd01f6024807c8c571d8431587538ea617f2756c5bf1d593c460f385b28c5318a43a54f0f8b8214b42ec4f0d8b7e3c02785c7430d5f1d5c3574f098c321ba41d44f078b920cac1fb4f05819e1242781c1bf05e53c062f886068c4f189c36145dd8b6a177277fc5cb0c21198631486609dfb103460247038ec61c0a77dc3f70de21bee3b186fa8d631d1c3584ef983d209fc1234ef784f6091a387c49f077b1d143a3870e87670ecc05e83bc9deb16e41ff83c107b13bce00d802f06313bc603080809d730c0c75c4eef81260e5c18183689ddb3bb4609834318093bb61a68c17068e300a775c12d005a0812774c6830e9e1a92773c0bd019a07221a6c34d06823022772c067066d3b8e3698ee18e66196219cc3390a0f13f428385b29dbf030c06480328e3717f438d87470eb13b760f185b29db7019c1cb83369db30e641b44ed78bce10ca76ac3a101a13b4e1c98ed18342122a767c37b07553b360788ec083a302dc06281cc8397074405c81ca9d97172c2f64ec989563b1e1c983ba9d8b0184761c0f300fd3b06030807e9d7f03dc14f4ebd8e9e1ba275dc2790b213ae6049839706c93ad604982fd1d69123603382fb0671122624680cd09113ade0d084ab0726123a03ec06101ea01f275ac371071e0d92759c391066d3ac62da85db09b23abe3a187198eae1c62351c5fd0d461ce43ad44738bea11cc21f83870c053ab62ed86051d571d04754c7630ec13a9e2da85c3081e1772752c11902e93a8e2008aee9d430f341e780329d3f11442fa8467078a10e22ecc5b50bb1) (q (ReplayFast.packedGroup 6 0x342862ceb51871430e0808109184d430630d862e8da3016c36850bf8496076411e50bd80aa3dba85dc055006542e626690b78baa16ca85ac25f03ae092411f50b3871613ac198431f872e0c7a7a2c1891e8a0512150c459093e1c3437983e085330a8405d8298a1631ac436141379d52180a098c137003604c2857c42721490c7e181833e85570aac2d384dc862f0c5c00f831ea15b03bc05050ab85fa0c62854c6f70eb1429e22884a0a14b0f2c1f4454f8ac6153a851c5a709ad428623584070941426e200909b07b5427e2628558a13b0d8c223509b8dee42663a585dca12f16fc2ee5095a12a0aa2263c4c9098e00ca84ac59d0bb9424e1e584469eff3dfc17950918802422a847c5fd0b2e1772846c1e1048d153e04580890a9d422e7bd85dc8a9f12f42a7508980ba1b547aa8f211eb2002c108508781160e1c3895085811a03ac0685083803607fa840c04f014101460288204a0ff0cc47ec8078a0fb068407c8fe2a0f7016c1f9875d1dc6051a83cc17d01310b6e13182ef05b541de2658558a0eb098c35dc2ef0d7541ce7ec8076a0e3110c752506f8996163a836c4eb0ae941ae0ca8f64a00f134c8034513886a122a286c39309210c1e28685130b650c1618383050b651a6604482690d313c8e7918210a0d312b41d9506784ee417a832c391067d418e0ea8fa520c33c8c107505f81f60a7a82ec06303520342399c73320b700b409650599f0a026a82bc6ef07594156343820e9fdf018c7f750538196071a828c2771d7d413e0cf81c69dab06b476a504d8b22163c265855ea097070c04d863b0cf141267d6831ca0430e848105047873a0cfa822c26109da15d276ac2851da9410e1ce848ca08313142af503f8ca218f281ec64f025540ee17d9039873a3b92810c60d204140de0188204a06b12740e1401582823b8400a503389ca40c62f38544a05f0bec772502d840e40ae018831aa04f1c4c325862d0dae409a814c5e7085d409e03c9025800e0cba326c6530c99408e1f981469e531c4c7945021850a164280fc4a70775407601181fea0371834249466982d619a412150199dba081a80bc39f09194056142839f01a1404e075809e9fcf18342484fcb89ca0c722d5c6fd0b553f1e27282009f8703bc7dbc37501413ed617d831c9f6317f436482f29f5b0c0417f85b29f5701d47928f308d4f097c12481d70d4e08fa022c0451d813e8e3ac8711093d3e8608781489ee705447984f698bce150a059c0e701651a0e04286829eb701747d5461f80ba187a303c5f10c0d0ce603383389e9f022c7d84f3984c23f0a312c3830c49186602f86189ddb062479c4eeb84c63e82756c08b1f691d8e1368f728ebf017c7b4475d870a3d3a3adc5f11eb51d5e2f88eac8eab149c776475180a23baa09fc189027d01fe033807e8e9f019c7f3473f83123eda39cc1891f451cde1be8fc68e6b02147e5473380a207fa302c5f10c090d361a7834c80f3016403c407580b201d203bc05900ed01ee02c807a8a9f17cc2a7454d8be615322a5c5f30a9510fe2fa843e887317d421c44db8b6e136a26ec5b709b905ae043816a841f0174107409d810a027211fc089047d05b6043816c82df021c0b7433180be0cc204cc08501310d76045835c865f017c197433580be0cd2199c05f0665084e02e8212842f017410b421180ba084210ac05d0429051e02d81468283016c0a0414380b6050a0a2c05b02890d6e045835a8137021404d42ab8b760aaa154c5bb05510ab62dd82ac87bb16e41ee43e18b720f821efc5b907bd0f6e2dc83da854f16ec15342438112090a1afc08b06bd176e2da85da8c0717c4301443d8bea10f221dc5f50875177e2da85de87b316e41ec42418112090226fc5b709bd135e2db84d689b316dc26c472b8eae1d5234fc7570d3d19be3ab866e8c3b1cfc30e47218e7e1c82340c73f0d01194639f86508e271d3c7d646178e9e185a36dc74f0e551b2e3a786da8d931b2c36446b78d961ada33ac6cb0ce91c4638987108dfb1c4c37e46f78e261bda373c7130dcd19ce38986728e531ce4394471f8e721c7a36cc7390db11c7639c871c8c431d8c31047258ec61c9235fc6bf0e6d1bbe35f86ee8e131c2439a47238e121c8a383c7330e0d1c0639987008cfb1ccc33e461b8ea2186a33fc7510cfd17f63af85fc8eb31d742fe47558eaa17f239ec75b0bf91cee3ac85fc8b571cf42d546218e7616aa00ac6210029187630e80148c37186c00a46178c2e00527b3c0dd00b23d9a808c19104d20b6a78fc05d1e3d3cc6084805b1e61403e1c8833c9df3024477c4ef781223bda759c0671d653b2607c8ec886cb024c1b240a3811a028a1b3c09306cd08860328220848f024412340a1811a028204fc08d013d052603181489d4b023c7524175811e05d219dc06706753b6e1818edaa01b03d47a4500b80923b32804c15d03853d9e7b38074a00f1344019500586ea0eda78ec0df1e39400e13180e305de0a42800c22305253b4e2558ed28c83139418d40b381660dfc24d86410e9e1ba41d54fff895a072a7fec1a1095207227fdc4a903950cfe033833e9ff306842494ff789521a6e0d084908cd31a6c3344ff581f20eda7c7cf4b0d7b1c2435e468b9f1e1a2a372c6bf0dc9198e3a786629fe7021406c824f007e026209fc101029604fa7f8c08f034e) (ReplayFast.packedGroup 6 0x34823cfc70b018a02dc0e780c900c21fbc5dd879f092201845de8067176601945d684ef00c6205c3f847ef8fbe1c2e062878d0eee0324033806500c61fbc3cf84910e16205e29187e18c1a0b1a3d6c06700c601845cc8343171d1c2e06280b7039e019c3d687e10f6e1ef4385832b230e1f923f0c0c5016e073c03987e5037e39743f088168fcb019c0308bbd06862eca3f0c06700c246223d6c06700c21eb43f087e500e64626298832b1811461e1a88dc0a2eb172c2f54cdd87823c1a668c06300c245d23f7c06700c21fbc7478351180d1fbe1a28343183d1f9e66e822519a11f068c387e70ef21f043c680c5016e073c06387ef04521f7c14f8da4a30f1f9c3bc80c5016e01840e787df17711f9e3bc8777018a02dc0e791870f1a031405b81cf00c22ee440c81bf0fcd461e8c1878ca30b019c0308c19068a3a2a8c1c06700c60d146ab81511b7946061e083d89a5f0fbc697517f80ce01940308bd51ba7374c1178e14a2fb088c1128beca2f71f4c15347778eee1e32401c29f1cb51dde06280b7039e1ddc3bc880322f645246e3517b80c605448a48d5a900701848a48c128fdf0194031806117b235040a88d988ef31de43f78803083e1faa3f7c409081a1fba3bcc7870ef210143c1479f819203143cf4e5fa0be397a8bcc3ef10111e7e2e584908eef0324062877709221e7a8bad17322ea2dc4031806122ef052c5c6517580c645cc0308bb0a2e745cc0a88157193d45ce65d814d1a3d45be0338cbd198a458c8b75171842e19640a3514b9726052c5bc4d598042005c099479f818a02dc0e7878d2296179c030879f229230523cfc06500c61e7c6ac8d428f3f019c0a8879f1b9a36fc8b7c34b0f5d45b60a68151198545ae0318061172e45ac5dd4d5980ce018c6b08d59069608b43d7516b82962df2385c7b9037e1eb209bc1370e1541be290906f0a45459e1118beea2c31abc15447df8fde1de40df87dea2af05440ab8ca29cbb200c0df87e08eef455c2f387768fc713bc5b647778b96032405b916722c21ddc3f183bb0ef2031c05b806522d645b471d8229052e39728b6c06700ca0d2c1168e2ca2d7019c03280611806305c5eb84ef0a6e1e2c40ad1550f111f8e033806500c206fc3f780732292300c60b881517ad1dde06480b70fbe1ddc03983bb00ce01940308c03182e1f8c5eb516984562f0a8b0c0c5016e073c06483bb22c11f8e27785370fca45543f1481589de14dc40b91551029459e06280b7039e019c03087710f721ebc3d681bf22922edc6dd834b1b95459606380b7053d1e7e03280611b362eec1168dcc8f371e6c3cf516380ca01846628cb7045a2da28b0c06500c22edc6cb822d1b95457e3c5877906561e0a8abc0c9016e0eec8ab515d80ca01845e98e13045e37428adc229044a37828abc06117ee019471080c7018a02dc0e7829f22ae393c8acc2290ee1455e03180611a962fdc0a88daca2ab019c0329153898614828a8c2251be1453e00b80230409453627a8be8a29739cc8a4c0c9016e0eea8a3c6330da60d14197800700ed0b6e0c582daa28b09847ad51438c3208428a0c1a3029144fe76f833ea27b0e7c19f513b86e644e617e8364a26f040c0bd816ca26b174c308513384ca03647ac5131886e05ba897c18f0212051a896c05b032e3dda7bfc0b7016a0bf402980329463099c10b4941832a051a485c2110d1a1afc2ba48799efe177a394c39b0aa20c241b3454d8b8616f42a68ae908fa0b94309454d85ca170c2cc859b0b7a16742e08a6315ea165c2da86130c2211942b7857b15f228f450189530ace115c2fe873d0ea61b2435b87290e060a9c154854d087609240bb82f48fa31f4443c8843024a250243cc121025222923e8c8791216048c518479f8eda1dfc09487748f371f443cd81250f3d1f4609181210fa11be603282210052034237ac7430e32135a26ec5cf0a8217a2155c2ab07ba16942d484dd0fa60aa2155c6f50df21c7435b82aaa25712f426b51298b3616748885127833e431a892c5bf0bb142ae27380552155448e22884690871448602780a29e47383470f85491c51391e7918078990b391c642824b1ca5447e049808d06ed44762308123222531ce1278c72a2370be479550c9a192128288cc093012241040158019063932ae65d8cab02f230ca88bc2a90d6e1d342ee47f788c6115c3fb47d38e3a1aca3ddc7d303e207dc3dd47d38f5607cc3e951158126023c23e844aa217024c047910aa2270f0420183daa2230f6c887c2a9221b1adc37c510b87961132884c019005207fa883c03700e913ee27d85b2a20b1cf438e84d6a20720ac2b387cea2030eec1bb4f85806e01dc7c28734a1ff18a41ed50fda1520f62630c17b18c143ee13d81e5044143e67928f64a1ef09d487750f58b3216941fb50f38b761abc3958255055907a60f485b2a1e3022412f8f76a1df077c1104fd387060be419a8fd306bd43b602e81d50c2d43ae1c382f909ea0cd2874c08b070a1c4a873c2351c4d439606c80e316a903b607680a0a1c703dc870c19f01a1437e07b90dd8342034286dc27305351d863b087409d5f3abc2ed50d9897a1372839d073065d435e61e81551849435607c80eb1875434e124823ca1a300dc867c36d013543360c7810902d53ece7d983a8a1973e1404c50c98e221d62863c09104fa))) (q (ReplayFast.packedGroup 6 0x19c03087ff0eaa203c1a08c1690470fcc40447ff86921ffa407c06700c21d5460d47ff868a0d2c74c47e783b23d6a26fc56b03ee0ab43e984de8fc3099c79e4795844a418a3c4c287045245fa3bfce5f1d2d1d863b087468ef3019c0308bf517f20d045fb476b849e18aa194c26103aa093c1944683816e005c04f43298d060274194863d0d0e08423abc2232289042e08587178042005c09646058b9617a21f8c0570ece1e4c3c187950b861d1c3a08ea90df63c0430183f704da0e041e48f42878f008400b8eaa8543167415441db83b60d3c1a88e8c83b73a0c1a98e868217076c085806700c22dd4150860483b7042c033806116ea076c67c8351069e33ec0708cfd00c632842548cbd02a20774030806716ea018c6508cfd19f612a465e815119fe33b42f3806519b21e4c217876700ae0c3c3c187890b8617643a187410e321bec87a83f709b60f1c1e4803b03aa43047d241dd80ce01845ba835119fe019466c8025002e0c6c272916f1999076e030806702162dd467e80631942032405b9149094e12ac67d81550f06102c1ff87930efe42bc696900500ce32b465e81db186d042e06480b702160d141a5834903ba3444685901f1a25077608582a103ba45241f8462184521ee21f8c34507e118163c380730f710fc61f88c57199d0fc60328cdb044a1ee20eec10b06920d2c1a280630c421c5c6778d070bce12a465f80dd22ae2cf459f806519b6018c65180570f061d9c3c9832b07e20fd419385d90e8204340ee826f04da3434679860522b91c5e06480c500ce019403184a709563294660815122be1c5c85283e9092616bc2d887e10a491c5e0328fcb0fce1dc2310c06500c6343c6848cdf194e12b4661916d01ba1c2c1b583710c42340c658838305f234b421a844706b60f8c36f8fcb0c623e94669470b819202dc1db46218212062406e836b06ea30fc27bc1790ffd076e0bc876c821701845be810b0c321de42188b7a821701840328b6d00c62d945b880c900ae203c5b48189105e2dec2538b790e160df41a180e50bce042c19583f107ea076c27981dd010a022c0438b4f16ee2d9c222913a89e701840328b6d018e02dc130829f853e2dba0eec1891eee3c8410b41db80c22dec5b885e7165e01945b68b2d03aa07740868b6b0e2e1d0427284db0bb2208a086c1dd03b61882085c061165e01945b6806316ca2cb402b876b101a3c3c3ab826d1eb23d8c7aa80110216043419a84f709e62dca3abc06117022cb43ab4f0f89ea09bc7ac8f55066a00447b14b738bb218843a0482f82a60fbc3c1480f895212ac5bd834116f11d5e5b987570c1a203a40ac3bb16f11ef63698f551dc23d6400481408543125430c882f05411e2e41485390f790a8630c86290542032405b8061077610c460945bd8f26177478785df0b7a1e2c29385331029207e26184e6900714b4299881e8f83459c5ed452384c2015c79942a18f82148c29386291f720d2415085df0e961c4440184a2a31b1b743424f6781ba01940318d5b1c6e38040a8818900763d9c8c682f1231f09b479348038192031c05b83bb100646360328e3700c61ce46ad42a19f720d2429182a10c52186406480b700ca008c1dd8e37230a380411287c4a30b13940284fb98c3220bc31480c9016e019c8c64523854218a406480b700ce148c8c283531f7246361dd8e829f7318647dc51858c3220bc033861908623a328aec60d0f29148e1a4834b054218a430c80c9016e3ee41dd8e98854318a406480b70542148c1a587b38776342a387c6af0559148e31480c9016e019c387451f8a4616b428f42a18c52032405b806705421c3e1dd8cf8854318a41a4914905421c3c30c85448e1f019466d85270c320c3c2728ccf044a1f143d985df08b61c3a150c3492292019466d8fcb199e08941504fcb804a005c7e547b5a2b64572150c2a10f69315e272914e8fff00dc04d863d0cae3d923cfc17d0f3d1dd63ba8d6702f631723bac17d02ee315a314c7750ffe0d441a787fb0c320324062806700c610c48c28d5719f6122c0a690a50f261e0c3bf85df08b218a477a477583a21dd28c1c5a90b3a0fda3bac11d0ffe0d441a787fb0c3210c48c187930f06170c2ef87430e821abc37d8775055216a41fb518b80ce018c8c4cd23029a32f28c3c5bf0c0545be1128770a2c70d8c2ac507f84da3d123ffc6190ffe20be20e840510191ffe03387fb00c21f0460247fb8c320d041a1882f0bbe1d0c37987fb0ffe116477a88088ff741fc30c83a50ff60c3c2a2507f8c320d0c1a08345018a02dc0308c1b0f5a3ee45bf878d0296073c3f2442987c610a281fc5af058d397617c835a9a5b03140108174902f1abc15347f18fde2da45a7817916cd1fbe3f78b5502f62e6a3f7c17d02ee2d4a3f5c71903ee15ac26f47c18c3210c23cfc09b207e04aa30cc7c10c3217842f3806500c60b12385c06700c22dfc1a18b748c33031405b878d039e1f043cf861902a2053438583e722dd1c2e30c878d0e161e7c0a68151018a02dc0e787c107f6008400b87ef0fd604cc8b187b48fd70f041ee86f30e1a1faa3f7c021002e04cc8b187b88fd71164250470b8e161faa3efc013000a41fa30cc7770f3e038438580c5016e073c064806700ca018c3ef8d291a56348c68d8491045a0df42778619042a09bc1368d2d0c1a) (q (ReplayFast.packedGroup 6 0xfc408088151b622cf60cb83f302812056059862d0ca6015c09f47b3816e005c05047a1804a005c3ccc3711d6a429418c43f199a60fc23b9d0550c79193e127809887e3019c1f8864f22ca3682327c0b300ce018c1f88d23020201946ca811d0ee6462c78e82610c5a1a5c329906b1b6a193c3418c5d0eea0b4485f8d9c8c9f019c0318d23020204748c580651b2a3c74317864f0c7600e409583d700ce037c05b8025002e0c641b5809b013e31723c4c4950f65188678e82611e350fc640a87730166055c06e8067016e005c31084b5096e1e243cc87a106a20fc404f87748f43019c3418c888f331dcc05981570ed90fc61fd846500ce01940318d2d0d0611f46388c4d190232340c485e707e11e263b980b302ae1bf60be876c87ef170c1fb86fd2131188640a86210ee602cc31187990f661ee48b287888f33055c06e803900ce01940318e2d1aaa35d46fd82251f5518863b9806700ca1a0c3cc8c8918e21ecc8b2862118f51e66059817d00ce1e843d982cf0f322cf47244b6b8f6605f43d04b3d8496093459e481580ce018c40a8189030e062c68b82cd1aa5205606480b7102a0eea59ec0670c4645946f147898f12019c8bf8823844a378a40ac823101a1dcc059815701ba00e433d86310cf218ec06480b7102a2cf47ea809a967b019c063806518e23c7482f8c7a902b055c06380b700ce01940be8c711e3a2052411c4950ee602cc0ab80dd018e02dc03381c3038a05f44068775059a321c1778815852e31ea406c0b7002e3eda3d9c49b0c511e7e0be80d701351df601e817b02551dce03080670166018c5c7878d0296334c5d947178cae04fa367c17d2095188e00b901c89ef052c3c644f3807a035c3cf4479810a098406c864a878f0b445cf4329849e02720eec4ad2291042e1f9878281671c5c012801703ba0c641f3810b0166032405b806306520d141db882319450ca638b8017004a0774030831907ce02cc08580631679077638b8021002e3aac0ee429f80c601840c68197170907761b5810b01660e2438b806500ae077414f84f3032e0fcc19483c70696342c670837106ea12b46828c41198a022c06a815109ee41fc65982cd19e90f1e1f98197092a0dac1c480c9018e0194030805716f22db41e38b7f06e20dd425684ef16ee2d3c5b4875d05f2035c36786d31eaa1b743838f5906ba11e413785470bfe163c5c04329821602cc38b8b6b03ba0a7c27983f307f6149c2f3832906aa1b643a485238bbe2032194c71716d6042c05981dd053e13cc1f98197071201948b283290c460dd41b98cdb19d2148c680462380ca015c61d8c2d18620dc42568c391852022c0a88b3e86530dac27981970bce45943118371095a035401b808507e6065c1c4806500ae15142a184e509d21dcc3be807302a232dc1948cb48efb019402b8b3f198e08bc3db477380ca015c66a8cb919ce33240a8875d1fb23e92311c62319d113ce1b580c700c6328c1ba84ad184a325c0c684f320be3272279c06300c22d9406a8037069632a40328c9b00ae005c011822906523dbc64c429f83ba02cc0858063053e0fcc8a48ca2853f077408580b307120194031829f069613cc8a48ca319b6065c3b98c3b06e634048b28ce90a47022c130822901be148c0078f628ee745241b5862322ca33a2311c0d5006e019466d8057002e008c11483291ede333a279c0c9016e1eca14fc061019202dc40a41dd821602cc1c48b6b0e2e01841a2834316fe0774187829f092a3b5a14fc061078e13cc0318b65032e0dac06380b700ae0eac073829e8757188c1d543c7810a022c5a7837316ed0776059834516d60d0c0308b7f20621c5a059cb6b0e2e042c0338773078e33e4033806116ea0d4467f8ca70bce018c650819706fe03840328cd900ae02cc3be8f590d0e15142728ccd044a330a059c06700c22dd41a88cff00c632846698cbd02a207740338063194201845ba8151194e065c070806519b2119402b836b016630dc1b98cf7088e43a41e5862d1f963e9466640b380ce018c6508ca7032e015c04280b3193d334e06280b7038d330e0ea820e99630dcc0504ca780ca019c66c8261193f4594672477d8192019c042808b186e44ec67b43c7878e1c5a3b9c717021645241e3806700c212b4031801716ea328465e8151193e42b461b877d0eda025c3b94c9f80c2019c5ba80631942065c1b5837106ea33dc61b808b070a13dc656806100ce2dd406e80c7016e015c166829d19e241d467244f782a2037427b4b6b80ce327c5b58d5919d92df635b82ac96d72dac64f8d5896d72dac38b810b019202dc0318b7c993f2dac38b810b019202dc033806307ce33b45becc9f07e62df47d38cba96fb018c64f806116e205443c14b6b8e2e019c0308b6b07ce2dce5b88ced068a33ba5b5c71716d60f1c6774b6b96d6005c0308021068a04cc5b84b6b8e2e019c1e38cec9013170c2ee44f7821213da38bc06310122dac1a48b730e2e32925b9c10b10462dae033806316d61c5c6504b6b9012019c3c681550e2e33ea5b3c5db1e160aa259fc0df0452098438986d10c5a000c03a48098216019c0318061101230144118b949013042c033806300c22cfc5c783ed10112cfe1f58808967b208c5b24b2f868a341a596c0c720bd1de60338779165a0d241a28e70965b399c1a78e64901f) (ReplayFast.packedGroup 6 0x5f4030806300ca2e2402b8b2d171609847c5863b0c9e188c5c340c78c7a1a040fe4025802e0094031806117261eb40638c57170d031e031801700c200945c9813f07e21eb42f380b322ca2e2c073834306fa01945c483fb00ae01040ea82230ee21f143b487b704c20cac19185c3228a08442ec86850e821d2c30d86fb0cc2041c0b1818d07f100961f8801700c602cc08e834519a634948ab801707e2018c1a28025013745946a24025802e018c1f8834500ca456469f401789ee031c09f80170bce02cc1f8862908f2009429383fb01360d5436c87490b79026e06380b307e204fc314801708f200940328039064a203459683bd0f06129c38583f306d6366c6d38c6301be026a1dec0b307e204fc0638629002e11e401285e707f60ef223cc13f018e005c2f3862907f60fc405981dd18ae128c01c814d0a460ef623c83bd0b79148e0a6806509521e0c1f98e3922de380a251c13f002e031c0ee85e70a4e18a41fd83f100c20d5436c874903a212a460a83f30a450f0e22983c307b111e61fd81010f0e10cc25183d7094a1c5c59e40258bce040408e80c9016e0194030814d175a2edc4068b2d16aa2ebc01e90e5004a10cc1da836b061e1dca012c06100ca2eb41308085094e45ac0cb83891f5d005e31480c7027e0fc4059811d019202dc032806109ee1e340a687930f12186400b8025175a2edc277882910060c3c1da84a7100e0fcc8b5402580ca01840ee8bd709de1e2a00bc025002e11e418d85d522a911e6274814d0f12186408e806500c2015c2188cd3175a2edc4068371094e2d545da916b22ca0e0c3ae8197175e1b5c23c479b88920da23c4c025002e0c743c491550bca10ba3c4c06500c21e4c3c484ef17ae07745d647898ffa04943ea46198bca109c30c83f30f1220143c985370f6d1e4e0308c1703ba2ef23c4c0c9016e0194030830f22aa0ed44038c1709de2f5a27bc4f7016518a605984f70c511dfe01e86ce8eaf07543ab47798bce0b22314c0c707e204fc3bc83450efe18a418781d10fca179c1a285450fc918a6314877f818e0fc409f8779084e0b223b9d14f1756075413082230ee60ca23bcd029068a031405b81c70fc91d9e25385128c530fc43b387f90fea0fcc3144767874a20621e3c44502e90b3e0c480e30da1042e0438085011201843418b53059e2d6204dcf1d0c5e18ec01c809d02023c74316865320d618bc31d834b0072015c085809b049605ec1e38c571ada36dc1688d9e878f361c6c082d11ac5042e042810a864b0d141a580390202019402b8d971b960c9462f808501aa315c6c5810b83aa042c7d2832321810c961928c571b150c960328d970072015c0ea87b306e645946e18da301160be48608f1c82170754112808501aa3e9431686531e5e43b40a08325015a0842063c3f1078e0d141a480c70166042c8b28e5a8217019471b814d22b1031e05983c7029a1e0c1f8832b01660f1c0a6810b0692031c032880d0ece366482f8da51e3a08a4130876d8c5a3cbc10a4767823a05343b38d2d214a1e6a3b3c76d093f05f40bb8c588217042c1f883c701660534080811d09561e84406878307e60fc41a58345016600e41a480c700ca3a7471e8c931d261dfc04282f91e3a18b48768c571c0d042e05983c7029a0fc4085849f078e02cc0a686190f25127e06480b707760fc41e383450692019471b880f069602cc08e80c9018a1d9c1f983f51d2e1764245874b0e9a429438886c91f96380411287b900ca38dc70082250946127c22e8f668ecf02cc1e3814d0f051c5e22e903d0ca90f1e1e3917907e10f1e1f883c70e2e0c9c3c14717878e0184059871717721d9c0c480610202015c3bc8f4301ca035c609880d16c51de6032806117b209843bc4717878e0fc405980610e2e304c1be87b50f12206c0ca87fb1801206e080806100ae3d0c042808b16c630341b987b28f13018406380e70f111fee030818f059a2e923dac06500c22f6406382610f133afc5f64779a2ca2fb238bc3c707e2032405b871707751dde38886c68e2f0184255810b18310f1e03080b30296334c5dc413f827e02cc08e8cd319a104fe030813f00c62e341f8810b078e04fc03083f10eee2fdc1a1877900ca018c5fd84a90ff6186440d82bf05aa1d8440e860b05890f1e09f80610eee2fdc1f8837d0166018c5c6805717621d9c07287890e2e01840318b8d031201945e980570cf63d640e1826d04ce05dc5f983c717c11dde06480b707761ddc09f83f100c212b42558bf917f60fac3c1477780c2018c09f8b8d07e22ec4417878317f20fcc2538bfa827f04fc0388770827f0fc41a5834500ca04fc3bb8e211cea3e9462b8df28eef02cc01c813f00ea1ddc5968c570f6920561b883b68eef0fc41a5813f016601947138f1d22ca394a09fc62d0ca60fc41a280b300c604fc3bb87791a9604040e884a9167a39ca3bbc13f07e20d2406480b700c61ddc7d38d4c8eef0fc41a480c9016e3e9c1f891490956042c73b413f8c5a194c05983f10692018c02b88150eee36bc09f8d4c902b02cc031862d0ca60fc41a280571b5a04fc6a547778166018c317863b07e20d1401c80c9016e2db41da836b06ea2ddc40a84650eee10c25bbcd1f0f3e312a5b6c6330cfa02cc0318495094e205468f8d4f031a070c0be868318952056059862d0ca6)))) (q (q (ReplayFast.packedGroup 6 0x423a68ac273048d132626485b29a1f2ca42b38a1a99cf339c2b2856713ed34361878ab68f671ecc21d4d09874a2a7a682c5af07c617a2681c1f1054d18a623886289417159c5054d01843a1476290851d19fb0e7c7724cf79dba07fa5b5c3c516d5206640c86a0961317c42fa8b0899eb1b0417a4cf3837a19d40c14cf1849e0ab2673cac30ada2852672c45d08b624d258ecb1d0a662a7a670cb1d0ad628523ffc7ff0b2e168c88b4cdf9d621d0c2d3881699b316748bd4cd5869a177a669c1b7030119d62dd86710cea1ac42fe85a3055110e61e28438930307dc0fa898099a3175426785b2999f07dc0fa8986998f16c42d78cc68fff16d43ff4ccd8b6a422a575c5bf0b862baa663c21d0a4932e685282fd18c7014c18d47ff982e1cec2ce87fe8c7f18fc04e4ab983e2270237acc630de924ce55c845b08ba24ca65bc46311c52ae655c846312c128ae65b8a2b08c6242265bc45b08ba240a659c5cf0b65329e2b18eaf225532862b5872a92fb07dc0fa897c993f04941ed4c9d8d6e16741534c9b824a20ba64ccc3719270fcc61f498983ea2622646c46b0c05321e195852d0816321a174c17105d211242d78612990f17743a4871f09f1201e2608571100d318e3e982ac98c317c42df8c1698bb16e487e47598b7231743ac483b824a20ea62fd0b10559317637b864e98b3443c3274c578a661dca43bc1bd036a21da629c5cb0c1d013602680a296fb2df42fe4c51898215c42a5436f86de1d62627c129105d2aae6278aab1256116c49f4aab88ba118c5554c4f88be116423089309277101c49d4c4d837a3ec2625c38f095d20be894882e92af16fc2e1895698931ad435b86f70bfa16841ef4c4785ca31162e9861298371ecc1ef4c178b76422a5f9c46b21912f86181839706cd2e362b1872a970310044a5471b8e3613625bbc1bd036a22f25b6c34d0bb92dae238843896ab14cc5124b5381260bf401947e58fca246a423c1bd108d2cb6088812c8eef1ddc17a4b25805e007c0994a519f121772518c5d10a4922162008417151920e60d1811502e920be2ee87b58e861abc37987b4905303e41dd47fd8be21ff2150c72b0e761d0c35882a10bb5208e0de8182903b42a41ef481b8bce2ec240cc6b10559203e2b88b108f7315c456e4415882a1ee2406c57114990d36387874283b7076c1a6480587822012403c32b09f1201609485c32135200e4bc812915c51ffe35882a88ffb1cac3a187468ff7016c7a247f9824a04a442047f58be21cac3a191248fcb06dc44243e187c21f7e88682ac8fab06fc41c47c58b96184a208c41108260ff454747b988220ff444847b7833607323dac3db0f6716a415447ad8be216fc84547a19ef6177a34cc5f10be62942320c0550c8114a60c88698804b14a4012405781c6015a3bfc0d70efd1e7e07091468f270214899429581ce0a523c6c0dd20111e2e0cb907a8f1309a416f4787871641b2312c0e10c491df6081877c865300fc1944783832644c23b9c56322551dc613b90e28ebf00f483c423d84d208f23aec0e31dd51d561c18eac8e6b09ac3af471780be1d72385c055091d07460d381d0878f069c1e346fd807a1e7a37ac56321b11b9e08a91408d9f035439a46cb834e41c21b7c6e706dd1a0e17e83668d0313d42c4467f874209fc068464f824a444a322c4270bd918a62e386028c471914000800d20e5188677c82d28c33131427345bd81be16222c5c249200516263ef91428a47076451844f788a6118422f892e893f127c6308d6a89a317242e185c71649076e0ed8754869b076c60b834d1835076e3ff81da83fb00dc0fe44a383aa09b4107448f89ca11e60f0820287e30f2c22443bd8b663eb41b0c4cf00650d1e281913c864b079477b429f80aa080a0fec0d5219601d20fdcdd30452208a0e8c399088a123a0b5c4d106c2156209fc589019e162a085c2750441032613180e71d79027e027809e8167100c204840f15b1026e0418ef1017a007c77240258b8212ec37a85da802f018c05983f1002e009404d8349068a356c8a48063004a019400b83f10166026c1a48d41068a356c5968d47045203246af84ab1a4e055c3b840c988ca334c259409b80c601840328b9517120d041a38b93173220345968b511716452404d8b9707d6315c5c382230f6d026e0318061172a12ac5c281590df9009601281d100c6018400b83f10166032405b809b170a042c5c983b5101a0dac1b88b51172200f40be838305f21e7c31c86630d960d6c21a8d2d1706040c0c3816a8217018400b806302161a0c5a8410b96d602ca04dc1d100c604740328039068a0d2c8a48d5d1a7e315c69a8d2522ae03747d2862f0c76026c03180570d06314202bc17d0c9d009600b83f101660094085834b094e12b4032806300ae02b4052813f02ae06346b08d43165a315c6a48d390452418a09fc0631a52064c0cc8d15059a348202bc34b0072129c256806300ca015c09f8d1b1a5634a44068b2d0712311468e808501aa08a41308f8b0e2618ec33f862d00ea315c68c81d5049e193c09081fa827f129c06e8157027e1c2c031806500ae20341b88c4718a6313c596838901161884624413f82ae037401c84950d9e0dac385410b804a018c0308017101a042c5a8806300c2005c01283f1095a129c5cb829f07122e14059803d01ae) (q (ReplayFast.packedGroup 6 0x84a4edc07720ae18da4c9c993148607cc4ed4a0980aa40dc18e498193022ae450450638b4e0a9a37fc6cd0dfd40ae7ec8f449c6715ac71941e183c216f2488c947024a2442450c41b116121d643a883f02522282101c2450405390e16082c5035238e40a44e3383ee13326fdcbc9069237ea70cc01d2055375e0fa84cc98e30e8472147c198e21f045e64c7198e208a41128dec98e3375c1178e18847f38b47198e15047e31c281ec0592079415615182a8a07b016c02f8b8e9f7f11a48c3409982fa00f406b80990ada1bf277dd18107823bea62ac3a11f7d266681e899918a9412e048827f1d2540f60be8c54a06b09b410a468187161a02818c18b01ca192a740c13f0b1a0e843094e35895e03e42594e2b8b7211843954d65884e17a2657ccaf1c5613ac71a4caf89de13b47404c5b98b630da656cc3d195e05e46604c5b997a05e46564c5598b605dc62a499982f635924c3c9c9133207dc4c34a4983e207cc52440c78a6e2c7a01fc03f049e031c1944fbd80763ef2816c23500f5408e01d80768e67014c3994d47a04605740a88d46a04740b45c54d37a046057469b502d82a62fb2811cbcb02a62e1a80fc221056a3c4280ec02b0635406601b8098a01304240a050059b3604b2028cedd00a1400e685834519fd3f8e1cc91389a230d241a58d109fab129c0d583e9079e05227e5c43502e93f26029812c9f830c6c017812c9f7b08bc03a4fb987de10927dbc03700ed3ec605c80cd076d22461f788909f5f0e3c3414a71803629c27c1c4e3053d29c6017831a92d706247c18f6492c701f425b491d92c621140df891c9247039481a4917801a004c7ad488d88d6220e44181bf037a20fa441c883036e245a426c84d14e222340db8922909b21344b581b5118921360df81bd10993aee13c8fc91d75337e2b385748af30e342bc4c4b86c6113223dc47b1896111a266ccdf0b32133266fccdf0bb520be230882e9f53119c8534fa5843a07fa7c4c45d21913dee2e085710c050c262d88449089a0c241b347a188ae1caa371c5b508c61e822dec05516a5090613085bc847f1524132838706da09041258007000a0d7411f869d0dc509061b6824b0a920994073809d0c721a5c1204f7180b23ef27b7c039020605dc06e816d15ee01da6aec2b51ab93d9e07a8061035a3f8a7a9c09104f603427a2c38305f20cba7a1c103030e05b23c6c499031a1e3279ec115078d3c760cb90229e1f13142ad4d3782a234da69cc2d51a710fe606f8078879304041e483f89e170d5c2ac4f01829a052c5de4ef997a613d45fa4ef7a1fe1762775c6f323013b5e2ea852483d309fc0f482468f3f145c6db4057807a015a14ac26505291e260c887888ac7052c3cf44bd8ac612f2194c0d906511d7e06b875e9d7b016c7a14eaf831641d23dec05b0f7933d627a90eb1ea608523cfc1891ce51cfe0a8879f068a3b8439f8011000641ca678ccf104a717dc12990f319e933c6395873b0d821ac467882f4994316dc6504ead88aa1cea755c5cb0c1e0a143e24ea38ba2161c3084e9988be3bd2749c0f91ee13a0e09091169c8709e486f4e3f837a11742504ddd8b5e046a6ecc4530e5531f62d682c28fdb103c21187ec95ef199431745158a2a16ca290c5d50a4113462688af698ef45cc5d8917716e131ce71f8c731bb131ae6358e4318fa09346f44c6b98d609241278c7698d731ac1258ddc9cef02d406082969a4f00b484147f58b6a1fd2652cd2719822dec0a88ca49ce704040a04d279cce2e540ab8d269ccf052c0a68bb89cbf2fe472882291c45392614082209c7b00e403b4da38ada096a68fcda3178a456c6e84d1b9a36347a71cc2c51c0f045c2d94e0386860d445fa4db5809e3f0a6d1cdb51b45374e1c983b48f5f005c3d74db78506088259fc05d167d129622d83a5094936d6117822317a536be5fe8e530452389a6a4c4151a91369e23388b69b47384c8ad8be68c47017c3114da180a604ca6cecaa7074a2b1a6cdc1130b6514a60ec852895ef170457b4d99947a102c5124d9795fe102c5534d9595c623542018afc95472a8c2058afa93db2214567840f1151219e51283ff083221d2430c54b10ce0ffc430454b8832100c4f641fd849e07f225ec4bd0a9533662998535134d2b862f885f315c10ebe1d883af01a1133666c84d886c313341b0413982723ea26c5c0552059361e02a90189b03039c1d44d6b81263f02407c80f162d26260fb89889ac7119c57f498993122782670cce10ace158c5064137826e128240cc571142509660fb881904b135860f98850960f17d42f98b069abf3bfc1d087c49abb0c1419f4d539aa62a2420188948c87190c1ae4d5988ce22ca3d6c5b50f59354e1ff8419115d353e2fa85f3156935361fe8a8c9a932b3c2028a869a8b119416a87c49a8700b401883d498b3049462c4d41817a12421b3c39906cd326e20d8c9a9a7f170c8484d3988ca184a69ac1bf05e934b600e80310631345e26190b6961317cc5844ad99a2e1adc15385a30b3a422a568c28d05e110460468093016a030c88040b395b2104468d88ab01662b4256ccad91d4634b256ccac915b2102c5424d2d952e0ffc5784d2988d611a45744d23948a108420388749a4316d43d04d1f9a3e103c2118a889a3f225420588ae8fe7005c3f94d1b880e10844594d178e9a) (ReplayFast.packedGroup 6 0xe8c30390d51852061c0c686408c0f0e5c03384ed045609848638c2f0fc21a3435f85750a8e0dc45f0454f815e30ec0648c370c0e1aa42a78c348d5306640c88641987e1114613460786060e5c75c836906d6151c1d490450e121bb22a7cc3b019230dc27680af04c2153c6138193187e110418f90b7042a132c34683090dde0dac6c0454f888a30fc0cb8c250a7b0ac4619453b8002002c723446f9db630e21b3cc2521ae3c9a17bc37d08de1cbc36d8f550dd20cc46c082f700260dac1b3446f84ca039c1be85750aee151c2ff853b06623d5437583ad092a0744237453b85ee3b64222846f984e06440c7836f986a0ae4612436781923104132837d1fc60d9c2228547184e19040c8818f185630d461282b9185a13d4111890a8367003417b80c918820994073837d00be192c7bb8f090dde1afc34e836b075a06cc2ba84e909ea30b43208c2b216a0a5687d8c2e8367116c17c8b31166615941b740c984ca039c1be805f06861aa40d98295046a08ac1188b4f186630b46158fe9055e30a461a818b08de42cc17b800d05f2192c0648f0918721afc24d836b0f0e30fc2a3836688df1aa40d98295046230ac11a8b4f18663fa4614822b185a0abc61a818b01ce09941be805f0daa3d543848f590f0e02242a38325185d06ce0d98235045608c45a78c33185a30ac7f482af18520bbc61a41b38d5213ac1a1826501ce0df402f8b3116660a4c0d983310daa3d5439187090dd614ec29e87870aee337c6c083ad08b632843a987650e4a153c7ac82d908de3c320d9c26501ce1aa414984eb06860df402f800d03660ccc36a8f550e461c243758f590a7a15dc66f8d81075a0b64237845b0eb506ce006826501ce1aa414984eb06860df402f8b3103661bac3978f591b020eb42bb8cdf08b611b42e382d90c0d06ce0098007001a099407386a9052613ac1a1837d00be2cc459986310d0e1c8403c82110a7614f45a78c2d09aa15ac0248fed1856092461783250a8e1e1c35f86db0c961ba46c083ad08b606cc236840721911aa6275834304ca039c1be86a90d4a1ab47aa86db0dde42cc19987870aee36041d682f705f211ac2a3836b18720d9c61f48219f5a00ca280cf9d219913ee28084fa9027106c2108ad49003266465547ef82aa056c0ae8c968fc71f8c3f788ef024a239a3f7c1210246275a3f1c865106e04a442e47dd84c63dc23ebc15102891f3e1cf879f0a2e00c419f455d811215723e5c0d51f091f26137822d1e811f064288857025220d23dfc0e1069e276a3ddc6d10f7a1ea6008832e8f4721144a1812512191dde3bb87a3037e06dc46d47a3933e06d4471477790b2214c0de88348773129c07c81a1039d089e3e0822707721ddc3e0822707722f0a3cbc221058d1e464c5897d1341089e3e082310466089c5e8477784562efa295c1bf0eee128214fc031053d127e00e80310639112e2f885f310590f6e0478093089602347648376853b0f0420083da840f081c3ee4255893e32b2103c2070f221fb43cb82070f460954885881308ae1e9a12ac2070f46442c40985f504aa1adc3a6909706b620ca12ac0c1016a009c00c82ad055207b42ce829d0f9e333409682550a551e8e3c888010836049441787a68f2f1e4409087a68abb09a475e4207840e030c817451f88ba313214bd04d0ab9081e10388310f86173c29385eb0122023c14b82af05a50a5e06080b5003200a414b81ff077308b411a82331b9d08fe1c1911a840f1e8c01480c1044239dc1038ab90186009c00c85270b1a20c42e7851f077235942f48133104e08fc25687a90f2d0ee628f80c301822ae42c684110052030411080c3016a0ee4413823f847e1eac5ee423f81221eec0498caf011a13b4275823e8f771eec27684eb1c1d1eee72584ef1c211eae2778c0a8f53023404787ef0fc61dd23d1c207003200a429381ff103d1dd63ba8c5a8f3b2d643ce8b5704922d6a3cec24b049a2f0a3cbc7970f4614c43ce452b811a02446178c2b049230c2103c2070a3f02d400c8ec086b7024404782e505a5081e1ad8be30182006401482070a3e13bc29587c90f7608845df452b97c613bc00c8029040e0d6c29580c1005208843d587a903ee2efa28fc0190052081c06080b510421f5c3e581f704421efc14b9169177d0d6e2ea8c5517220d6c2748be30126149c28f851b099620ac5cb8c0f07e6202a5cbc08f172e1524610906b17512e5e048808f17822e7228fc51f172d315628f8093011e149c22685af0b62146c5cbc0c30182024c048904c86b73f5c28f8093011e149c1ad8b91221611342d785b10a36446462a4b918a3e415a5c1c17903850d6e1ad8fd70a3e030c06085270baa0ae4837435b89d22f8c049808d005600640478b8316a22e5c5c884370712064c17c906d06b61b7c3708f551e6a0cd489b83eb16ca2e54838c3e7063941b6015801906d60c6a835c1090f15147e28f8fd781222f9604782d28a3f147c293917510612f7e38b8fd70f052f06084878b17c9147e29382af0a3e18346234b5996b22f041278bdea0af030c05f849297c700640148205178e02345af809117c6093473b87a904622fa2820c5f30aca118c39550378bf6375e29a8dd6957302440499040823f0a9408f82a8897b0d5c25e48178e32205c2d384da9487111476841438202050a109c1d5044a))) (q (q (ReplayFast.packedGroup 6 0x9c4300808701ba1922038cb9d18821414621850b186e0e2c5a78071187e06b40d0882b185101c661b83f3188613a40c281450cba1b5c649833500e200340088ebd195709c45f14b9d969e02e406582351739031606582210a0a31043cf8c3709d2061478b8b4f0696031461f838905ee30941f98c931dc60512062c1ab035a068461280c518513286615822f16b32d646184c21969e219605c80828a7714ec35fcc3d21ae05740ce8c288a7714ec35f8c288a7705446128c3310ca0334354853b188205446128c330bce03740c28059035230d413881a3184e021c32387071eee1c240d58c3f0c0230842bc8547187e309c0c280cd086210bc24a83f108ee10dc7b68c38984313a427a848d186d1afe3548059019606740cd81a1033e30946138c3f186a308461686bf01be0384618905f18751afe1388601010e0614066864b0ec61afc1f9857710a730dc274848c8a7730cc354853b185a3084429453b89da08b41378185194230940ce8c2901ba14ec1a58351186e0cdc61d4ca184de06140a88c290336309c043861f192f037c7c08c3098430544614805b0172032c61080df1739324e1f983329843067c61a8271034230fc300838d0336309c04381850c8e192c7cf86bf0aee13a487d8789185d20ae0628c41169e037461a80cd0c4630ac1178c3118662d64621882b186e142c6ae4b5981723f82415c18504e20e2c41583f3187e069c61390c3010e3af2415c7bd0ff602243ebc00d185e0cd427490fa8c470314620854f83be42f2062cb4f01ba30d406280bf0a9e310c41587d7046630ac61981df21ee308415a84e90a1e30dc2d9834b0c4630fc0d38c271ee6197477086d70c66216403b83d3000e1cdc1988c3b070643123ebcb4f01ba06140668b59185600ec7d58075184e18b40d38653187e1f5c1f98c5ba05e30da5acc54f18862d3c06e8c35184230dc1a5862300f630fc31681a70ca63dcc613482b969e037461a8185186208d45ac8f4a8a9f2d3c06e8c35030a153c4158c27034e30fc3008f81189a30c262acfbd1855313606e82ef046a3e3c16e4c218196145c877462381ba061405c80cb06960fcc1c4862304c62e7614d8c309057153c5a7882b186e0e2c303482b8a9e2d3c303838718720c0c0668ee48c0f042404381851e7d153e13882e3186903ce033820701a2431c12e828104ee30bc6168c31011207645ce821101be4514346854f0d7e0d448228c3b0a92181c61c40ad9d822d3a011c1e5185e077c6158029004603cc28b80ad105630da079c1e5185e077c61580310052008c89e8c3707e60fbc61f8c3d07423b5430681ad01e63fdc47380fc981f145c89e4be38f0e30d25d4c26304e22ea25e0c25f04d62ea66188c4301f60e547e84b9d840e13bc2768c37202a310a5cbc19500b61ba47ac8f630d0e003c10b46e98012002c8b840e781ce0974140827d185a30bc391872518561f8477486e89723097413a8c2d03b22d6e10b8659225d2d6635e82da90a306245ac40ad8112145c61b805f0a0a310406980bd017202ec05a80ad169e03d40788061187630a4618837d04be092411888510c5502b628b8c370a0a3104069803b069608cc03c862d0c6a02b43558c310527097c1248292815b03ec61d80ad06fa0e0461b8517188502b607b8c2901f630ec06986530d9a13a404489db186e1cdc0088b5b015a09a461a82b9184a05447b24b5b80b23bb43898b59984a062c15c8c3493b702f481740f381f630ec5ab80d301e62d3c07b8c2913b630b405d8b5b186e2d641104b5b81ee30a40798b4f02a20624044805901f630ec06983450e7e0fcc8118c3f0c5a18c4389894304d630d48108c4296b300c405e833e96af0dec1be8ad598720c7c61b49db82a2099c3ca49d78f0e30b24cfc4e90b21018603080f301a126661a283491876129c61e498b8316098c3894943811209a47ac490b86fa0dfc61b903b187d239e1ca860d094e1242471c22511b730cc432c2b3185921667d690ba904301947de8075185600d40ef882090a70acc61248518312061c422cc25106b1b9c613482f817a020a3eec7c91862039c117803b00f218b479787dd185a098466147dd8f9230c4073822f007601e431b86ef0c6a1aac31686cd06f220bc274883318860e841cd8c3f1872022c7a283f3184a1b9c15c8c27186a06443ee4833986208bc073826521f60a4c1248c2e905f0de40738fc518720e6c62181b383660eb2416c0f121aa2d3c3e4822f00761f9a415ced519251ab61c486ad187d209e00d8ecc8fcf038403c47c9868a1cbe8058b4e8dd3092480046db8e4630b407386db0dd21cbc7aa87090716017c1a283ad036613a487d90ef185e0a048788c35032a11b661282f7856630ca0d9c34507161cdc7e28333036630e423682f7187d1e1e1578c328eb701743258f5b0dca004c1af460b81121f9a221c055030a06340c58189030e30fc61a8c25184e0e4c2538063011e0454248848b0c16110c76e88208ea71b5461c4725844608a46158b4f0e46403461d47238dda1c867b58b4e8ddb039c1378229068a1a0236ac3711f5d1ab61c1837d187230ec0498f668a9f0294276822b0fc21a3435f86ad0a8e152461c854f1ddd1ab682286a987160e041c38c37187630e41818eb28c8330bc1688c268a7713b429d87c88a9f08ac0c280af0a9e) (ReplayFast.packedGroup 6 0x1c1e30484928af306ec1018115184e0bdc616802f022e11dc15b8f3501fe30fc2bc86e18f0630e22bccc270f3614a602e85470aaa14662948c2e88ef11dc61f83890a2344f461b4477a27a30dc288838318710ade0dd8203022a309c0c882f7185a017404381170162191c15b837d06f630dc61c8307063d0ade0178117037604546138191010e02c417b8c2d00ba080c32380270042008c1bc80d108ee30fc344802d18763f9407a8c31169e08a415b8c37070630e428884e90fc230bc2aa82468a2316342c885510c1216ca23bc389186e0ade183913c84070084013802301a605140688395187506ee08a8c2703220bdc61680b101fe0084013802d0046310c10180d3028a034461d839107260e3c61b8c3f187213d4300843703761cc437085790eaa151c1238c2e8377051461d8393187e0e3c61c843701523cd4383816d08ee12540dd8ee71851080e6218511022a309c04380b103220bdc616805d0a323ddc3848f21005e080c61f82b709ea0cec61b42b78c020bdc61680b1005a15e42a382470a4630ba101c519005e411c61b8c3305ee30b427a805d022a309c04380b103223ddc7908117003600b415b8523042e16cc61781d5048e30ac26282028a330e2c1c38ad48a23175408a82d5022e00b42d984cb15110a5628885190b6507a661d90d501f603d46148c31169e05441a5902c81630a546218b57186e07a413380b101fe009c0118bc109d214142bd857d0a2a310408b83d3184a124c61f8f1d0f16197461c86d70aaa324c6178343108a30ea5e0c26704ba2e760168220852b09c414a8c3496af099c5f18267005e09c46078c42852b1e1c13341e984ce07a46558c4283d303fc5ab8395073e0e841cd8c3b186e30fc61c88e303d230941f98f1d1dc63d120f4c267022e0af415c8c3503d20a52471c34511c52d5e12e8267005a2d5c5adc2210a2b143c28a4b57805e099c12e80ff005a008c08b83d3023230941b48c2718722d5c2748517186e2d645ef901b187d2d6619282d296af164c1728a89848e0b4a133cc2d04ce30bc13682cb1869238e78b8b4e908b2f041338c2c906b065c0c9884490570f4c85b47cf829230921b7c031067506660cb819906dd1ef66638cd084df09bc1f984f516b51d8e1c0838b070e30ec61b8c3901261d3a39bc5ff1852062406980b518620a0c011806902a203f461982af186a2ea41778c4d05ba310435c85050c6243bc62a429584d230ba003c19500b605140a880070f7a18b431886cd0ca63d9400480110ec6310c3e78c3706fa1cdc4a184e905291ef60a28fad00ee0d141a88c371882142c19d4007832a016c0a28001000e000c01d8f651856197432b90f70dae13a439b8c370a2e310c3b1c38104e23d623a9c195184a064441a472f804605221fcc22907f11926111900d185518ae06e815d00ed188e2a487528b1743ec61644b18112092431541a98f7a0cba0d2cf210a450616281848c8047008c2c58c36828b038407281448047008c6168185184a06a461a826d034a30ec0ce8c2901ca21945a7834506fa12c432484f50c46310a324c589044a08b46158c3320663102311c185184a008c61681a90356033406584e909de164462087c50a8512c60d28c3b030a30940ce8c29035630fc24d8c3d09620d041f58a88830b069461d837d004630b40c286231852039432483f3187e06b40d38c35184e430c13680871d7a054461046bf81062d3a324c1a51876188c614837d01ca1cfc6104623834a30ec1be8023185a402c0cd81a1033e2d3c6138c3f186a03841f98762834b069403e8b4e86070e241818c36834b069419b8c3686070e341c28c43060630e20d2c6bf186a06946138087035a30fc0d48c250c46008c616818501960e241f98b3f0c910c0e18183468d7f1afc612819d185203740d18c27010e06ac61f8023185a09b402e8185019a40bc61b83890e261a943978c3104521d72397c0cb20bd1afe06680b90e5e1afc0a8879f9f4e30a2397c023185a032c39782290c911cbe0118c2d030a032c8c780df0c93417c6184623833e06a461481511849162e066902e8a77038c06f81458e5e30a2062c0df1f79008e17b8865004501c62858220804701c46218c25169e14ec011814480e3309405c80cb00e203143cf8c3701062d3c0a88c29033606840cf90c3187e30d42c58f1c80e302e400e8ec100e2008c612458b8caa19747a886d70b16074c0ef81e5185630bc11e82490c0f3afc618458b84421e7c2748505186e31041c4834b19250516614819f186a068461f819b184e01c40628c43071a09c464b860680e330a40cf819b03ca0b4a011cb4f00e203740a88145188603140ef81e5185630bc01d80750c5a18d432986ab004630d42c58b58804706140d28023218605020a2cb4f02a21aa40a2803b18560b8c311414582a201c406e8185028a01d400490f8828b14ec02c8071030a03747d58f37184e09c40d28c3480e311b40658865169e01c429d815100e6310c6148ca1033606840ef90ef218630fc3cf84e9186e3c741f983890cba1b5c1994071830a032c5a7807121de43ec6158ca1185e08bc4718c43011209ac6188c2518660abc82f882b187630a45ab80e10336430c75e4071973a31045a78059030a13a4282850b188630dc1c58071184a06a40d181ab033a30d46138c3f1852)) (q (ReplayFast.packedGroup 6 0xb4086853b186209d40f4c1e9040713a4110410d986a04341098c3701fe0174612819707e602c47b1811b18860b0c2e98601102104361098c3701fe01746128f1d0cba1b5c32b80f3185a065c1f9805b016204347b189430fad04360308c27023214ec6188275203e13a40f440f3821a30c41098c370406310c27a80f300ba30940cb83f3016203fc0f486e91ec503ce1098c3700ba309407f8273185e03cc78e4203821a30c402e8c25032e084c61b83f3016203fc13c82031ec6046e0308c27005e046a086c01b021a0e7e7788b4e84df13d4392807e821b14ec02e8c25032e084c61b83f300c2309c058802f045201fc27a8c43021a046e044808b185e30e41cd855502e60da2086c05d184a02c40cb82131fb630da085c0ff1ec501fe8448917066901860868c35004e0184618807f0042008c29d83f501a2042c616805d042630dc612826f06fa1ab408d426f810e042c616805d184a063c0308c310a760e7c2748757185602c430f82290e410436030826f186101860868c4300ba30940c78087042630dc05880ff0042009c011827904060fd4068806101ee03ec5a78c29187605441be8ebc87eb0434621805d184a063c0438213186e016c058837907360e841ca864b187230fc61d86d705f20fcc471832e873f30c403f810b185a084c61b805d184a0084013802304de30d41cf837906fa1ab408d80d0873f30c41378c350a760434621805d184a063c0438213186e02c407f8f6307e60bde8108c3e84df01fc29d810b185a0bdc1098c3700ba3094010802700460de41be80d1187603d408dd0d5169e1ce4614407f8a760434621810b185a0174612818f042630dc05880ff005e008c067828504fe30d4617807f05ee05bc1c48383086a30fc61c83690b06124a086c10d186214ec08d410d821a033c1098c37021630b427a805d184a063c07f802304e630bc0ec8b9104de0fbc39a811b187e30f434281450cca30ec3b3816e8237084c61b838b00ba30940c780b1010e016c32586d71eee3c840858c2d09ea03fc75e861f042e1c9400981d518620cc46158073008f011c5a7410d842630dc1c5810b185a13d402e8167184a063c043805b016203fc010802700462cc4599811b077e07a47bb864b1d7a3d8c30f8f210dae0fcc1fa8725042e30fc618801303aa04347f283310d1e30ec0398343047107a61098c3700ba309407f8021004e008c069814501a230ec1c9838f187e1e2c61c410b805a07a41cf853b021630c21cfc167073e11dc1408275186a0bdc618447783d22e721cfc213186e01746128021004e008c1bc838b07120df46218c3f18760a0c7498fe501a203d408d8b4f07a61cdc7f541e98f0e07a2183c60d1fd507a60f481450a7630ec618827520bd07a60f48c4109fe14141098c3718860e2c02e81671bba30940c78087016203fc00d8021004e00b47b183ef187a42dc1618ea120510bde1098c3700ba3094043818f01fe02c47b183ef187a0fcc61f805b1d5e3fec61441e9986a059c1098c3700ba309401080270046149c17b828304060c1c1bc837d01a230ec86a81e901ea30a43168b4f0ca63dca183c05d0426059c29382f70506080c2878c25031e021c61b805b016203fc0118f770c8e1af47708f1d187e0e8416f85ff1056124a17bcddd0a3616c408d42b785a230ba109c02f06760adc1ce8c3f00ba30941bc8197072230ec0a280ff01620e5c61c808b1ec6016c32586ef1eee1c24790839f188602f400d84e91d822d3c17b8c410a1630b42918213185e1c2c61542f786a20eb42358576856f00bc7724243867a310211ec0790377001410740f38cb2148a03fc66b0d7a1a74333868703b208f4107828d20210176017807f18860bdc28881bb00fe310c1418c2d00ba09fc617801b017609e461880ad9e3e08a4056405d837601fc6218283185a017408a8c2704fe30bc0ec8279186214ec07980cf010e02c407f802f0d0a1a1c7a886651eb2090c0b783830a8e0ada17bc1bb00fe310c1418c2d04fe30bc0ec8279186214ec1428c35019e04546138117016213a418384fb186e310411585290d16084203fc1bb00fe30c408a827704e60b4a15bc43506d230e203fc8db037602ec00d82b704521c945a7807f186d0ade29d82f7187e0e3415b42f785ee0e2c1afd03b186d0bde29d82b781e604546138087016206ec067802f1dca30dc27a861e81e706ec06780bb022a309c08b80b1005e008401380a5015e064c0c38191187e30a461a8ed520161dc41408c43169e30c4616822901e630dc34086ed13320eec61d40f3804603cc19c8c40837706ec29e8c348377045461380ff03760adc79a82f707420e6c3708c3e85ef0adc79a81bb04060454613819105ee30b404381170162009c016802306be13a418384fb186e310428c8529185e091c23b85470aaa30fc61c8389086e1d6a294c191016203fc01781d90c161f840b783830d0a10d461c8f5106d2151c1214519804608ac1168c3100c22d3a23bc2470aa615542d9844d0e0d0d7e15b8f350376080c08a8c2703220bdc616811701fe00bc23b857906be30e42948ed9086a05ba1afc02f037615e489e8c370406045461380870162064417b8c2d00ba045c23b864b0dca0adc7cf802d05f20d7c1238593185e17fc3c4435f80ba008c2a3835f086a1c1c2d985530a31) (ReplayFast.packedGroup 6 0x5c6128c3703ba30f486b83ef00f63f647a28c390aaa1b52073c02300ca14147a990ef0b1a30bc6158547216902c617d8346815b09e482f40a980261cba035c18d21d1017617781c4804330a45a7805d00424594618405d80c2008c02e82791fc901860098029003200ac0498207187231041c18c370a0644fa010c065004101766148b4f1862011c0a880a9015e0de401180d10e7230b402e8c3505de1cdc0308495094e25ac0e28c3d0b22000c33d85170a0a18c461b8d110c5501861bc8023092101766148b4f0e7230b41bc80230c1a12446148b4f02a2129c61e90210a2e141461b8d111121011e14180218e7230b2009c023004e0084017805d184a084c61b8061184e0464009837907160e241c1837d188630fc61c8c3b088a0da41b285510b66182475b81d118520ebc1418279185a30c403e8739169d004e0308c2700ba309405880ff0042009c01180f3187e004c023806b1886046c1d080d1015a30ec86a8ff101ea30a46188b4f02a20b3a056c0e7015a30a2073c213186e042c61687c9004e00840358c4301e630fc6388c3101ce402c5a7824109d2017461280b100b6004c023810d0236409c0ca90211869039e0358c43021630b40798c3f0042009c0568c29201631c45a78229186102b602380f3187e04340098213186e0174612801b0e7e0e7a035c0f3187e011c086801300c2309c1098c3700ba309400d802100d630c47f88c3b015a30a439f8ec5169d02b6023860700d7084c61b810b185a13d40798c3f008e0434009805d184a02c401080270e4a01fc0c48c29201641f45a786ed1875011e009810b185a084c61b805d184a02c402380ad00d6310c27a8b97186a09dc13e8c31185e1c9407387e118761a3436b90eb218902b6009810b185a084c61b805d184a03fc052853b186209e41398147188630bc32d84f5034901ae009805d184a02c407f828504fe30d461781951fb9011e00980f3187e0184613805d184a02c407f84451872022c023806b18860a1461a81951ec501ae0238061184e03cc61f8445187210d4009810b185a084c61b805d184a02c427a8b971fa630d42a4827d185d011e00980f3187e017461280ff014a14ec618827904e6051c6218c2f0caa1b741994013821630b40798c3f042630dc02e8c2500460fbc61e8013028a14ec0868c3b1862033c253827904e6122c6218c2f09ea148c8c683328027084c61b805d184a0fbc61e810b185a03cc61f8061184e00840138013031206546148c35201612a42888b4f1886011c83e8c3b0dda30c477390de808f12a405d87b6802701ac61a80f3187e02b40238c4302360e84306899f002501ae1098c3700ba30940858c2d00b602c407f80471886046c7ac8f8b1d7a18c4343801306560cb403584a3047a1c84615406b821630b402e8c2500b603fc00d820d0c3601ac1cf401380ba309405880ff1d7a016c7ac86871eaa042c6168213186e187c10b801303aa0cc461580730e41011e056810b185a03cc61f8061184e084c61b805d184a016c058802109ea080c7ac861f1eaa1a1c39282171862004c0ea8ff1066230ac61d8345008d080e1098c37021630b427a856f01e630fc0308c27005e008401380230112022c4128c2f18720e64222836901a23fac2ab8a30815b042c61680f3187e01846138213186e00bc01180cf015a02240458c2f187209fc22283691886124c2ab84f514622092056c203186202ec0858c2d00ba309402d80b100363d643438209188609fc0568c2e8413084c61b80b109ea1c9410a4203821630b41098c3700ba309402d80b104f209cc6218c2f09ea02241048522821703cc61f820304f630bc1418c43011202c413a8c310a760174612805b050230d40ca864b0dca0ccc7bb86bd019e008c0858c2905de065424985ff05b90cce0308c27042630dc21a84450eaa30e2085c20304f630bc04480b104ea30c429d805d184a016c1408c35032a192c37282831886033c0798c3f00c2309c1098c3702160fbc61e84a90a1e3b4461c84350ea9042e1018275186214ec02e8c25050230d40ca827b185e0224058810a840703cc61f8061184e017461280b101fe00840138023021a080c1998c4302360e840688f63032a30d430681731fd50cce10183f5042630dc02e8c2501fe146c5a78345173a13a419986d31dc225045f1420387ea03cc61f8061184e084c61b805d184a02c401683ef187a11dc09e85291886146c5a78151185212a42878c3904061892294c061184e04640168b5a88ef0fd40798c3f021a017461280b101fe11dc5a7900b1852062428d8c4302363af228dc061184e04641098c37005a088485b84ff18823b0c0648c3088ef017461283f501e630fc08680b101fe11dc79f819517c514461d0860d1fed143e1cc8a4288ef084c61b834501e630fc0308c27005e008c0458001187201dc1cc844506ca18dc245836b0dde12541d343f581e630fc0868061184e084c61b805d184a02c407f8021004e008c61d907d072630a4068818901ea2d3c0a883f507de30f4253848b088a30e40458f3e87eb03cc61f8061184e017461280b101fe1b440458c3903d3111475a410d8042009c01180d3028a03441c98c3a81e703cc616810d050201746128197042630dc1f98061184e02c407f81e91ec6022415b41e9805a07a2086c0f3185a))))) (q (q (q (ReplayFast.packedGroup 6 0x8c02ec14900b9032627a84ef002e310a02ec035187608540038c2d04c23c5c5a782290a76008c612805d09d203246218017072a0d2c1018389187e0084255810b03a208a481a86891e5e3b84316894100060fe2085c03518760fbc1dc8c3c81933c5c5a78215000e30b4612803518760984114853b0d020e2c137834907e630f461f8063894e3b1a02ec215000e30b41308f17169e08a429d805d188613d41c588250c3d01766128035187608540038c2d04c23c5c5a78229002e0e54277834b104a09047a78f39187230fc01084ab06e20ed201ac321042a001c61682611e2e2d3c114853b00461bb40a2834506fa310c2c484e9006a30bc048827f01a2018c612805d0ed201c602c8f591ee21a1c0dd405d832a01c461a4035800e30b478b8b4f042a08a4130837d0a760d142c484e90dda310c1908145002600d461a828500ba01c4612905d011e309c0c981a480e3065c17b405d800e30b40ec808906fa3c5c5a7821504c208a429d80591e6500d60038c2d03b202241be8f17169e085413082290a7601643a98f32800f085429d8f17169e00d4141827b188630bc0038c3b021630dc1a280c900e20174620410b806a033c19e8215000e30ec78b8b4f188208d41a889a680e300ec11780790c6a1aac1494007806a09ec61782831886085429d8f17169e001c620823500e230ac35385470c4501c60038c4100ca004c0ef85bd03be085478b8b4f046a00d413d8c2f0506310c0608065002630e42a4805500660bec1808c370ac20d2c4d24007800e403c61b405d8a9e30aa003cf17169e01c401a8283188609ec6178281186a08540038c29186601742f384ad086101c601a828304f6033c10a84ff0436084c6218c2f06ae15242b08071217a30ac124898280e33c5c5a7822f217a30aa01ac065042a14ec78b8b4f00b2008c01a8c3b1e8e30e4045810b186e01c41c182f9046a08bc6208017185630cc62190ef055e0acc15a826509d213fc61a8c250b6606547ac8f5506621c5c1a48c3f187a26642f38428821700d461d806500460e44068802b040e3104285906480e300d461d8065004601c461f839301a20e4c78b8b4f077626643d84071806a30ec10a8f17169e01c41a58349002e30f4621819904ca0e0c045853b1e2e2d3c02c8f591eaa042c38b846c8217099429d8f17169e0164843862d004613a48778c2b1f7a3d840858c2880e30e0c04580351876019410a853b1e2e2d3c0388017188609940cc8f571ee213a401d90ef185501c610a8f17169e008c10380d1072a310c2758265106a3d3a01ac0351e2e2d3c6208351042a08d44d34035842a3c5c5a7802300e230dc1be818509d2141428484ff188609940d98035045e30ac61986db055e0acc2bb8575186a30942a386010b66065461f862518720e642208d6a806b3c5c5a7820d006a00ec61584e51fd906ce1be8f17169e0d1429d862d0c6e1b3437781b2830b01c461b8215050e3c5c5a7802321de30ac01d822f041a18d435588330442061437c40718a1601c210ac2991861084e40a8c3881cf039c614420d868a1f9a104cf110441080e1a5858883bb077c42c41d19fce30d20e2c2651eb106967ca8c3e828b30dc05e8c2d028a30ac0d28c430dda1afa0a2c26100be05141bc80bd0e46310c1cd83a1187230fc04588e3106a3ddc3898f210c5a08f47a48b4e834b0984143839b18720e8461f88e3011605141bc882f169e00ec3ee8f71031a30a20c2cc43074230fc02f814506f2077c0f28c2b185e097c0cc84b080e30dbc038400798660614618827504d20224085885101ba019401182b3000e309461d81a50ff61574861808f1fe21d3c64c41a581f609d401183790ec63f440308c42830b09a411d808910a20374032805900260a1c0868235045e310461586bb03be0de402a8b53067a30e41c18c36821b30c43c38c3517ca042c428853b00260b6c35c86bd0c623d2c41082bd1849042e0a8846c81e730ec073cc33000f0acc15782b5184a001c61a407f984a06541b3405d871630f4132853b06920174617808900fe30b4392868080ff30f41a482af186a0acc61290d707de06543dd405d84ca14ec02e90fb0e4a30b202ec3490d02162a00bc05d01ea2d3c0568c3118820e54619801700fe30b41148261185214ec009802301ce13a40798c3d0bce15142728c2b03aa0844797862d1f7a05443e740f3988213a402e80f5169e02b461883951866005c03f8c2d04520984614853b02ba042c3b6807a81cf017407a8b4f015a30c462083951866005c03f8c2d045230a40738f69187a057442a40e78216150c2f38c3c80ff02ec282859105661cdc612405d872a310401180f3015a30c41308c4101ce30cc00b8c290a760e54009802300ba30f42f383bb0a86129c2748503187e30dc181818d00fe0fcc3e7405d988202b461880e701062d3c00b8c290a760e540ae810b00f618cc33e853b072a008c1dd87b10f5e12540688285186a062c02e40e7872a008c0738c2d045219245a74017872a008c80580f9169e005c11480f3985a039e14185050df1005e08d8c3d01f214ec1ca8017021a30bc316869701e630b414180e6823703e41ca8fa6821b402c5a783950026008c1fd810b00f6052486b410b8692061461b40f39e5e3c7a00bd00b169e03e41ca8023012209fc8258fef00ce) (q (ReplayFast.packedGroup 6 0xb6e2df84d0858b27b46ca42bd890e0ba215bcedb066e0dda050c0eb01410ad606b8b828527063c804428584964062140c0d90ed509f613f8555211909ee21384ae84eb09d40db81bf123d09d6423888884df3de44044267884e0fa2130c7190972135a12dc4270292043c08b83e88487048c77b413d8b6a1ff209dc13d02763caa005c395001509061759134847f38d41db84ae847b025c23186a304b5086e0f881f3148d085e2af855904fe164210acd491aa62a14451840d1591084e1f381a48423014c83841eb848a07aa107c2c3058a0a04104420d9b2634f40a88bd28407109c2f741e19e2236da0eec5b51ef907660fa85bb0e7a17f438e86b720c613620b1c05b00b2058a0eac407101107460c481c2838b056449141bb82ae3dba0d9c5d10902161430741a580a62c9418e4185812a092c6394145860a3b9209bc0bb20a504363d1810d024604a443d410d914e0484519410b871212641f5832f0dfe109207bc08b047d03ce39d859f09ad039e088819b02e9012e02580a081930c1419d40b788d204da03fc1f500fe0ab2057c0af016e2ebc1128d90816f08bc1118bac815f360c5d582291afd02ae2cf8eb0815306d443c407f8fa6136a03dc5df02be19843a5407995d61534580401f805e007c096407180e2048c092890e80e325140908a3480cb024c1cc90dc800b001463f8c6d049231e2030cd4b19de05345fb405d88d22bba023cb011a522c3201dcdb70ab500d637382c2804701940ee4021835a124200bc03309a60914009c3630abd003e37382d280170a148704009826231da003c0e3038900160028e45049a37b2002c24f0496377a001c13f0b220e6c2af40018002099c0018c290002001c05a8f17169e008c3c38c3504c62ea40798c308007001c07b8c310002098c61a826113ad00060008003185a242c0548c25000e3c5c5a78c3b21aa03ec61487391861000e05780a9184a001c0698f17169e001461580031876435407d8c291862054411780611e96043486186ab000e000c61d80fb18624354614875d05a230d2001c003186e0dfc1c08c3f1886145c8214005800e02ec0018c3703be088428b86a91885000e0548c25000e3c5c1be838b071230ec86a8c43004230fa000c003185a1e1c00040038006001461581d520c200146158f17169e00ec00180a9184a001c06980bd00ea054461490d5041a316a002c003000e02dc0098009001618b4002868d0d0e3c8436b800f0112022c61781e11871003e78b8b4f000e02a461281511852435406980591eb244b40c28c3f207630dc1a290250419001600180070152309478b8b4f0012054461490d5001618b402a820f1e2e2d3c00380b7016a004c0e980050066083417d8c368017000478b8b4f01523094001800701a60164797800b0e26063c78f86408017002c1074009800600040548c25001e00240c78c27002e18b47978f1f056d005e00380a9184a062461490d5032e30fc0698f17169e01ec3e4835e8013002461880030152309400380d3017a3c5c5a780590e263d6479b8b3f0c5a1a1c002807b04220cac429400f8152309400380d31e2e2d3c0558f268013000c0548c25000e034c78b8b4f01ee30a40c48f26800702a4612800701a602f405d80b51e2e2d3c02c82290a3208946188c41185603ec07b8c3b185205440c480350e2618b400480031d79002600380d3017a3c5c5a78077068a316a000c0a9184a30d40ca800701a602dc78b8b4f0026003c616805d0112022c0048c2f187207942de8c2b000230ec86a80fb185230c40a880608003004c0448c2f03ca022c61c8007016e16f46158087184e002400080a9184a065406980bd1e2e2d3c1d18017186203f403090d7008e18b4329902f186e3c7461f80678952143a023cf17169e08bc00380d3017a01e4416804680c33d947928fbc80bb017400380d31e2e2d3c02c8c3b21aa03ec6148eaf186101760548c25032a3c5c5a78059000e034c389862d017a02dc05a80130746005c61880fd18660ad40ee8c2b007608bc4168f71008f30dc1a88242802f001c78b8b4f01ee039a007c0a9184a30d40ca800701a602f478b8b4f00b2005c8c78795045a08a46158c41186203ec61d80350e263d6475e862d0d0e000c0078077042e0d14429403581121c2c61740178152309461a8195000e034c05e8f17169e054461490d501ee30c4114902f186e0d140388001001641841fc4007802e30dc0038035073a20d461f4035802e316a003c017186e0bec00b8c371dca005c61b83971872022c19d84e9006a08540038c2d04c23c5c5a782290a76187a01ac017186e00d4621838708dd00d60238c3f042a001c61682610a763c5c5a78229015200d403f8c35002e30dc03380611da9011e10a8007185a098429d8f17169e08a4054803500fe30d400b8c3700ce008c1bf838d070a30ec6218c39050a3d1a01ac0a9184a0de400b8c3700ce085478b8b4f00461aa46218035187e0dfc1c28c3b18723d1c023879e806b0d7c00bc0130046005c057805c802f042c01a8c3b1e2e2d3c10a853b000e30b413082290192080c00b8c43028a061467a8c3903330e3c40a41858026008c09e87ce828b001c61680351876032478b8b4f042a08a4130810b0a7616241a48c3d0026008c3ca8c2b088630a40a48c25032e3b2461f410b8026) (ReplayFast.packedGroup 6 0x130c2ea85270dc23c4c28e86e5843a3e1a370c5790a4e207a36dc4c3062a1a9a36ac34b06862de201dd0fb00751b0e5c0893e8d7f24740da81bd117d12960de84a48d770f8c2d946b98ba60bb42418612881f103c4508aca8147028c07e46b7917a104c45246ad88aa24f2355c0b91a811aa61e585b28d4f165485b46219dd61d9230ac2eb01a10b8617082e301a1162617d8cfc8b0f12440d3844c8b0b352c0a88bf6806b00d45ac457f80a60fa22bec4611935152637386208a430d5c849451f8722051211ec56d0479103e2078401114911ee230880488ef0874290441f8b0e1614068441b9502118c49342438836090a1b7c57d0afe034215ec40f151907667408610802f0dbc00b82bd0c0a149c20f8a9b152a24a423d845d03b2289220fc36f057a18142c485cb0a820b9462391350906141412d82c6857b0af454d8929154a2a5444c842108f6107a15ec36f057a24a454d847b154a22645128a8d1522048420784570ffd0af615e847d07e910c62ca83e88017002c307436f94b2162454d836f08f6109c2db83fb002e24a42a4851f15290dbe1b78430883f2a5422e8aa5018e107a1b7c92915360fec2c48017154a2a342a688991d4e06d43a1874d0e4e1b2417982d508f6333422b846315222a0c23e83cb08ee424c30a836f153d1a8e05e80cd038d1a7669b869d1b1a055468c469d9a6e2eaa34bc2eb1d451a3e2e5800b18a51a361b184a2896316c4258468b899220ea28fcf891a8a147a291c7f30a450f463f983d080171fcc00540658fe601921b0c7f306c11a263f98f468d0f1fcc42c45bd8fe616f2263c7f3098d1a163f98c70875f1fcc1d743bd8fe60ef233fc7f3224d193e3f990c68c971fcc3b846498fe642122cdc7f31da903463f980d080671fcc01945958fe63a822c4ca87153624a42308a25025227bc54681f7113213663ef864e899304a40918870897b06d417a41d983b2269a23dc56b13dd11de23e909c883f005c690436f8ade12f2180cc5d0b36333213ac04f2025005e2f88aa70c960c041fd864904ea005c54a8d4d150d004e3f98ab9098a004a180c017150e17e42d185a11252289409491108027004c189824507a109d623e865b0b5e42741b740178c920f2c00b801b062a0c0413a85cb057a13640a482e519660b1c63e84cb203d09d63248275214a10c43408648802f005c18086490ba611da180c5f3112e192413a90a507f6293c23d83010b96107c0908926860317cc3248275214a0fec180447b8be6192413a90a507f6109c180ca8b154211ec40440178c920f2c34286490796442c13a90a5002e0bf4180909308fa32cc21840178fe60c6c6258173002d11ee2f98a990bf217dc2ca87430e8a1c642c480f288ef1fcc1e5910b061e0c3418a84c9006616cc0b9830884eb0f9c13a441f8bf217cc2d18a57112e2a4c23d8a4e84eb19241e5841f0d0e172c13a867f07960d8c23b8cb884eb072c2f9889715162a4c13a840916891a1e2e584270cb5107e324841f0d0311f4623441f8c920f2c2188681083e17cc0e58b4504ea0d8c65c8685898a14f2340c649079619fe22681731f9119b63f9900684eb09d4549465b8fe611f488a800b0cb311f430744d985ce160c308441f89b2107a325c5f3153d19262fa8a9088f711ec15446418336071a31ace07029118965eb8bc904462faa311c5f503b9187e09e88ca8c1b2ebc68e81551b49182e1128d3a8c13359421385af07d1101e2fa8eac84df101c13744bb897601fa052c0a500ed181e1f38da08b4f08bc5ec459f87963a922c9cde10bce37a2177c2ef0552168c2d4881c87c317ec1f0458b9302264a2c4cb1d164d031e063857999b22a6c29c89c6818f2a9406389ce8353207c18e400d8f7600340d4457794360a3453f4575870209942bb4561851a28621e8c5b307a60f44019455d8c22124a181c92b127224b427b83028aaf00f40bd90ce89df417c06784ee8aab12dc0d084ae8017184c259800b095d154622d8cb68a9f108c20588b28a93296449481bd152914f62e985b28a770c8457b80748a5316ec230812916f914964078b1287370e6c49b845d1579148e048867e8a3702e406683ba8a333e5416345179312266c0f981f513c114460388849025221f203ac03901ba055c03a450f8532393a27cc08904be3d62277c0fb0775136668d8a970812226a20fcd1b116a2a3c20f8af0813f027c1bb44d18ad615a44fb44b1828a149223dc6af08f50a862da82a089570bd452886c10b3a4582251c57b20ed12662d384f88917006480e44878b8214bc2ed447b8e1a1b040df8f031a72128223bc4c50b6511be0a98b64840b009c09641e383c60812236c4b3033a0fd2221c05509ca3ed2214c0d5220d0fe622b81810ce219b435887030f650fd671a81c709650ee617986c10d861abc3a29094873f0e7c4888123024228da1cfc8ab109604a443f439b88b6118c4b3426d998a3c04695426984da09a4706438d84ea29b44b281b511810e1e461888b037a21221b7c47b047d0d9e394844686cb25b45238adb189e2c7a15ac1870569002e07c800a8377061c0dd435f835a239a1a3c5c719190cf611490e686770e0c72e433383c63e0a196c0d51f6d0c860bb8f4285b7175c16d43038b7234fa17bc5bb15b10bbe2dc8c4885d3170c64342598ad6096216ec14f1ccd))) (q (q (ReplayFast.packedGroup 6 0x2ac220dc2db0bb61d2438f87430b6a106c2f9904103ba1cd46cb441b954604f420d846308162542260c4c10ed91486557840b150113062b2872908162a7a1cdc5f307350ba63c18ac70f06090c3b5852d0bbe1d0c39387411d520ba43d6872315862b047bd852118a10ba63c1876b0df22b0c26085710e520ba454147838ed614b42ef87430b6a1e0c594904112f51e0e16d876b0a5a177c3a4871f19ce1eb4231873592ea1c944a9880712e50c2618486e70f05153e2a787348f070b243fb473991e227644f98a0508c63182181caab0d020c0a121c76b0a5a090c5558ce70e72165c2d185f30bb6293c3a18b670d5e1e0c68189b911ca11ec4d8424384861dac296868119ce175c1818b070e7307742e185c11476253c42a8acc84871dac2968ce704860b6c2ed87430e4216d4395813d0e71090e3b58ce70a5a090a437c1fb10a22f1a40cc21d058d1fde2d8820e8487090c2cb87f68feb206443742438e421fdc3fa82428fef1c8469047a799ce34843fb87a683b73c540ed42198432000a42ccd091625101e3da8a41080e28ba3dac9dd0ada28ba2ecc12922521ed42ec485582520a8232cc1b30af61744251865922710e6e1cd8d20903b37d45fc822f1ca1153e6a7881d0e550af62a782bc8f93218c09089d48603177c3a186f3108e14bc18087c8842f0d8c8b182170f2a0e5404f476b8ed618621e1c417078515862b089ce85db0bb430a485380923b344b1485183f62f541118be88b0723b44788e9911d515862b08a7c8b03160c2c080d090972ab42b689fe86b30d6455e4847930a15b44d6479b8f36115c23089ae908b25a44a383fd12a92006400876e9027204c50c483b9d561632257c83b095d0b0e2e982c31f2a184a421d1572295204e2b68ac48fdb1fb444c423f847e3fac409882c847f08fc06683f490773fac416482f837e20ba38dc5990e351e163c2845388c2114c4af48339066118422b89fa906b198c0b7483391de114c479482f836a23d240ad00316fd1ff640a8a1884db09b43fe8b7e8ff71fec5b1482d8aaa071c25b412f884e04ba414cee7105120ae2b588fa904b3b9c7fb47b995ca1ee456f4795817602f42c847638ec61e52410ce7d18020d1473d481d88ae1174559471b8b6e1c6a40dc6bf110d05465fe8db302a23542268c4d1141a15b455f48158ad62c7a3fdc7fb1921204e1c983b69023025c6d1480f886e304218ecdcb068a3702136c26d02ae0544654402f805e0c72402c9c3074a26b23ffcbed1cb60d1472b43bb87220eea3fecf0117311fee1a7834519151fb63f688c28fe73b6c80b909e8fcb1f945e947ed874a227a276ce2302aa34f2275c4ed17aa13ac5ee47e59c3a0d1471040038006156a3f0cedb0a06427a2d3c5a722fa2f2c1148de88b4f385c2d38dd48fbb2f2c70083451bf91eae029831c89db13b43d547d79be20d146f947d59ba231bc1268e0c8fa71f4c5eb834117a91f4e1a4834f1c591f3e5ec8e2f068a38da3e4c7f513690c161828edf02891eee01c803700011ec61c984b28e3b1c743d847b7861e0eca3d8cbfd1cea0d1473540478f62011a3d9d043202e314a023caef162e11c402347b19a52358c02347af843a390a097c053042200bc09747a3977a206c5dc478595a6115c4a2477b8fda1e14205877a8ecf23bc23189f08d871d9c23186c28f3f1e7c231845511e51e7e476845713e91e6e470845311bd1e5648a845714b91e2638c87728f0f04748518b668f0723e409489fc81e7176c3a187450e3203ca3b8c0e917a51d8e2308762860717ec181476d8e52102c541476b8bae150a3b4c56713b91d9e4818455120d1d96487845714811d8e22989188ebb0484156822f02c91d6e0db89e48eaf06d43a94755851a280a345c97d0f2207cc4e945118a2201c445444c989921a2c480473d90ee1cf239ac735125d1d4e49081bf12cd1cfe39f8b770fca29a22bcc5bb2081155e06d8556850b035414240ab8b2e02aa09dc3e50af1016e02d813a8bef16ec67840f38b6e03ca143c0591e6d03de02f80f6816f114405b40ab8bee02aa0c2c28703091d3e071898a897f12fc26b473f9236210c0df89608e7b1f5448446c388ae28a2209c6c3082624ea258c5af0961168616a88788503021414042438b4217cc57089770486234a39cc5f315c2100457d47378e6e257422a89348e6f115c2318ab48a73339429c846315750a76454829d116513de2328efa860713dc181846308ae2aa239ac45112611ab6356890508be240a356c46108c6289a181c5f909ee1ab4181473188c625b2397c72f128a117456b472f88b211844b347299562159457c47218e422ab423189448d6f204c35b45518aa226ac22e88dc8a7333944b2452f8a72118429743678b5a0d9a392ca8308c624a215ec2bd1131148623285208e471c8c49b845512bd1c8e2318457156d1c767018bf706963992180c71d06011c86230845f126d1c762d083d889c7138c35d43678b6211f41b386588e2f170c2e08a3a8e1b349c78981ff07aa3b72384c11705851c1e261915305f6147237fc5d303b2184414182c68df32c842b28ac08ddb23442b3886c8af3044c6d045399352118c46f452f88be2372296c5790a5a269c2978a9c8a5b14e429689cc8dd30a6407e46e1843a1b6a186c4c30baa081c2938315061a340435345798af2) (ReplayFast.packedGroup 6 0x5c7ca86cb0c9a000437c8087029a355c1a28d5a810f2cbc67d40018002021c6098b93029e2de2043d03d01a61d5404386bb0ffe2e545bd8c050212063c0bd837d0a02051c19185570e5a3e2c2ba8263183a0c1c4104557807a05ec043863b0c363fcc2ab81d30fba16f460646bb86822dd40a78b8e8003000435d8b628c9b1ce43a987550c9a2d8c1a08b5e8eab2e941a08ba08c9b1d541a08b950c9a2dea3aacb750c9a2e3a3a9cc0318262e8c5b08b9316f20fbc0bd883e8e731ce43aa87530ff60d2464447559aea0d246bd47538ea60d246aa864d19f11d4e6ad864d1a0d1ce61a783450ff635dc6ab8cfb0c9b1df43268f308e6f0f342d7851f1dca0e7413d8ee68e6b0d9c464458f940e0a344df44b187c616bc29f85e8839f030c06080930122023c2d885af06b6073c21385ed0abe163c25882af16b1073e05f80b5039d1a5e0d986b90d2e034228ac5cf0591104e3dd8076863b0c745de422d88262112115c22d0a2a30241158bd48a2b08d41148e30845b39645f4822d1c290a0e1418515203d0a46071824f1fe606d414847318b161ca60df8327864e1e4450f81f113cd1afe48e86bf036e29aa361c753036e1d5c53744f9844a088c5fa8ec31c9904f63a187410e0a3aa409e421981b213e201dd0fb043200ea305c13119750e2632986cd07e60e243d48b3c88df1b0c394885e85bb182c16e846f044621441f78b8888df2f1c1f78b8685bb07ec11782291a5d056665287ef08de0b740ac8b8488df1fbc2378b688e530a34436472793fe0a3452f46c3851a222a305c6c307de34c43058b8a8e4b220c457471b93761c263aa8a628df3056c1a78155194500be00d802e84ef09dc77f46e186822faa361c8511bc5002e764800a8d77053c5a846ad997e2edc0a68d248d17173c2f64659973e35cc1a28d708c8b32045ae83451905188e44e88cf065622da219c5af0865188670e83891c4917ae29f85ea8c3f271c1468a0c8c2b20ec629460f9c9236dc77f45998ba6138435d45818e1216ca04fcfeb013d15ee2e785ea8ad3173c3224565827e323a2adc4c5000515461e5805519ed153e1268e408a73077c01d452f836a252a26bc5bb132913461108d430411133614689dc83ef07dc79d898483ef07cc0fb899688bf17c45f9436786ce213c0fa885c858700b416144338b62390a207c621068d0b6e2e982da86cf07dc6b0409f9e5a027a193c4d50d150c064068a4e85b70b94160416b82d6156c121c245006507be2b589dc827b3efc16d912281e703cc228845712cd03ce580845d12bd016e01a805b157e02ae01a805b015624cc296845f148e25b41508121119102ae01a805b0e6200d402d852d08be04f405580f30b8607742fa81ef0542048430f8681160507be5258681147d03ce2968a390542048445840ab8a5a04f44a6896f0b8607742fa868112b102a62eb840f06c901ee35c85d30b02183c89a84810c29016e02d845f00f6375c2a880f280f7090c517405b80b602ac121852d08be28bc71983010ba60d9c4f985c30af5016e29687470e9619843a086fb0e861c642df85ff0156090c22f843309a2135c71984cd0a721f1c0fc81ef07f61ce44f588630f9212fc0da80a91d0612ac0b2807b05ae037c02d8475064e460a26bc52d13aa1d1c3a686c910e606d4349898c89a3287471989e2886714b4219445f806a1342055c52d01561ab471985488157090c296803509a210cc0558e33054204a44f840ab81562632219c565120509860948c1a84870984121843308b6118c2e9852d08be28ac71988f488bf0d9c3914261848610cc231845508be2aac340893c848715a4296843308b6118c22a824309ae38cc012852f04c21cdc03c8ca684c3009429685990a5a25dc4b887470baa1d0c13086a88a5f23cc47b85d509961aa226bc4630ad214b448986c30e8e1d0c38c802509ae153c25c85d50d51090e121852e8b33255c653436787960d9c2d94535899642da219c56901e714b407940ab8a6a275421980aa81e716d407985990b2e44122bdce330f3e188c4fa45659c6623b229cc7470e861c6429c87872149153e5168463121915263b3845f08c223b2150c2a10b2e168c5b345398e8e04f43a1879f0fd61b0a290c3e90afe3f0226cc12509b107ae26981ea84a717ec12944338ad228ba181ce33130902ae0f980ab0e360772180ce3313f1090e81b86ac806b090c18083030986175421985d705920b9401a8e428867186455c857b0db61f843de430384860c0418185d7059217542618e430ef61b82181c3030486175418085d7059210cc2618e43043a14b436d8b090f4d0c0e1218303060110ce2ea84c315721ebc36d4303a2160f2c66886da860327b42eb83010606090c180852d0bae0b242198ce7085e2d3469044338cb210cc1d980b305320b2478b8e71103a20144d3430193da175c1648f17053214b4180842f103913060f88de088173e447ca84b2873710bc26043098f6212da16dc56f1e15090e12185391a35090e29c82db0a5a14843b582430bae0c241cd840a8613174c18486a88a731dac16d86b90ba60b9489a86ff0a9218d2290c76b19cd13062a1841b859239e21cdc39b03960ecc29c838d1a4221645a1440b9a9e16d42ef8d210a9e1d0a174c72303b90b6e3b582e9098214b416d841b0a4217cc0ee87250816)) (q (ReplayFast.packedGroup 6 0x11470f81c917a60a1c08540458096388401b8e1d07da388c03e8bd306920fb40258e2100fa2f4c6da8c6f006e38740298e2301620cb431686330ca619f4380804507ae04d408781111a7a35bc1f78292808b0fb47118045092a02c47dc84251a7a0fac0878f911c4a0f1c035404b806e012a035cd6f056a364a025ce1d07da388c1a08287151900de0298057006e3b045e94037806e0cdc7104037822631bc01b804b05f60fb47118045092a02c4035836b06da387c04983971d722f843df805706fe0e047128e2908fe0dbc19f406b81620fb4711834f065a18dc37786330cfa18bc31d80d5008a12541d3837f07020dec7128e291c3e0f1c049806b1ade384c15a82111b25044e02b8f1880970bec1f68e230162015c07f810f022234f46b7818f022631bc1d681410cba1bbc1c58db51c42015c02583ed1c46011424a80e1069e034a089c2fb021e34f40888d6f031e044c07f83ed1c46011424a80b1075a050432b8ee10cf618cc15a8d931eba2f4c196834f06a63884713839106710fb61f38130877701f45e9438b81062f4a069c36b06e6034c1d3432f9c1a0a147094011831207441f780110ced039e19680d520b100463668653065e00440a0400780ae001c1318e290b36386a022c0e7008a085471140e78856011605880e71c420f9c7118045071622521d6c3ed07590e2e1c58e1d05f6039c71083e71c46125c1d6d0391c49011602b834f00890e2e1f38e2301ce38841afc341033d0ca61bf84970f7d0a1e1f583ef1c4a3e6c69e4045808a2f4a0e4c0570089039e07383b282170d24085417986920fbc085d02b0659039e1eb805701ce364c1f38e2300fa0dc45e98e1f02160eec70e410b8162015c1a482f902163b1c71240e781620f9c1b88e231c3e3b241f284471c4a039c6b784371172224c20288ac816305e46c9832917a60a1c0bc8d9300ae02c471084ad0a36072219ec3371c390ca605882bf80fa3882058c0b102f2364c15f80e906522f4a15fc0b101d20afc70e81791b26067469e81a11c4a0fcc1d187e515190ca67ba901319ae006c0a681491a790afe05880e917a610cc78a850705a2389a058c329016205e46c99051057d0ca60bc829f9b26015c0ce81c68163015c0418bd30162388c276815b19ae0a060878fc88163015c0418bd301620316039819e816305e46c980571ffa38941bf83291c4e020c5e980591c2631bc06d808507460a7c3f280b11c5209940e58495018a0a041d58dd106d613946c540c58326031214fc03701b61f9c31b86ef053e0eb2194c05701062f4c168c351033d0a7e24a81ca850f388c276815b1f22335a13ecf931a79086632f816484230e041bf8e290d0a38920bcc1791e2e2f4a106c057010505e603481b102ba388c0ab8cd7041a03d6087860681a70dec70f405780ae067a062c1970c01015e4ed80571e2e1f9202bc0d301f603bc07c80f51c2631bc6c98bd3010a00dc02c82871c520a7c02b80c500ee10a46e8827d05120cf472f81791c3a0844272870b0c761514706819904be387c1c18f8a82f30a1c71480fb1c2603d45e980ef18de0a7c02b842901620cf202bc29f050e38a407a8bd301f2364c0778c6f01f6384c1d180d30c5a18bc318863b033e09f4144805719ae0ca419b8bd300b2021470e86210696014c3a782191c4e386c706848f1ba23fcc0bc82d11add0ca65e982891c4600dc253903b1c3a0d2c0298e2707660dac194809d1ba2092c27284791c190a261a983491c4e02c470e427d831a0d7c7128e2303870d2404cd03b1c3901ae3e583290496374413e8e0c80af18cc33e862f0c7618b402c8b49169605f402b875f0dfa02640e181c1050a374422d82891c1a09f47d1806b1c3d0d7e0c6818b1c4a0d7c70d429f81ea2f4c07c8d93017208340ab829e85230b44706428781f6384c13280f517a601640778c6f006e021407c8d9301a60cdc70e838b050e388c1a4862b0c5a186c3894287866e38741c580fb1c26099407a8bd300b203bc6378037010a03e46c980d30172187c3c98f8b0c6218ec1488211050e01d4106829f9f42335a108c055067a139414f8210852302145e980590e261a947c5863b006e384c68f8dd105220a1a30fc0f91b26186e0c381890c0335bc3738d3c84230c6c108836b0dfa335a2fec8a3037a20f21eacf131a4e0f5228cc5d30a321f122f5c201053237b22dec5cd0bd11326264888f124a048451145b991be263c0908856870f1b0c1c345af8d7e206a2bac3ff19b9157632785230ab90bbe2dc82ee83330dc475a81990766386418b8a711efe42ba1f0c0dd1e510aae09283e10555155e3ca80828a3b38dc72d822918250b7616e85a6863b007482d4319863a0c641a58343176d0c666dd8351176500ae00c802b063114063e987ce897b10d424444b1930e12c45248ccf13bd12c64e48a49141d10fe1858034860f15bc300909f06ae10fa0eec5fd193a0772130c5cd0bd5067e52c8899134e28944f7828d03e2067c49441a98d5e1bcc0d441cf8de61abc230826083530aa42d48c9e833f048462f84bc829f1754261830b061e0c4c28e8fa50351042630f8a74810f1f746fd834f06822f1a000c4b1039e0f2c39b81cb026e1a8c2138ebf201600047fa8ed3075e0c44236819f0b2a16bc40c4001884e13a41e783cb07ae20b4257827b0bfe) (ReplayFast.packedGroup 6 0x1b4c7708142802b34f470e800d1c3e00dc66b80b117a600e40218015007a3d1200ac043006e335c5e98039002234f4080800d1c3e387417c838300be001c6c9808b01621f941a48e23023638a40228e25032e2cf400a86550cba074c36e86d706ba0cd42a38f230ae61b4406f8d151c2501160038ec91b25010e5e980111a7a38740038d9307e60fbc7128e2300863b243f24043806e335c01c800d1c3e38741c180b1008638840708fb300ed010e70e80071b26003470f80b11da6010c21a8375067631bc36f86310659010e0038d930952015c6e9403d8da61b5c7708637014a39ca008cd3d007a38841b58e1d008631bc0038d930022003470f80b1008a05e47114045800e41a46c9404381da00f61b5800d1c3e001c6c9836d18de013c0504011a0162f4a003c0570022039c637800706d64202003c01101ce31bc00380590ee1001e00380111c42126c072800d1c3e0e140c6808b0756010c02285891c52099401e8e12808b00440738c6f008a03a43f240458c62004471080e5006e335c0588f171c7a2f4a021c011000e388424d80e5001a387c3758ece807b09740954011800e063401b8cd7016200440218d3d008a158c32b8ee10cf618cc031825d014e070403e8bd3007a01d2031c007008634f4022803719ae04040068e1f070a063404580b10da20b3c06e8e131d862f4a022c3f30679010e03e80431ade011421a8838808b0cdc70e807d008635bc022800d1c3e01f45e980dd00b200440038385031a022c05883e11f16125436e833b06d60eca022c1a3011e015c12e80d1072a38a4138826b0522386a021cbd301ba00dc66b80590022003470f8007070a063404580b1086e14ec1908f350cc6191c33b825d038200f6145905f1c25004601b81c919ad001e0068e1f1c4a001c1c18098800f001c7128011007a018c710403d807a38a40038e2300220a241dd4011807a38a40338e1b0316001c7118e25001a387c045803719ae015c0088bd30072037431581030c6609a433e852300d60114637849d01d9004603e803719ae389401e8e2900ae019c70d8095015a010c1348523034e35bc0bb81ab1a7a001c71180b11c4212740088098815b389402f8098812b039415f4043807a38a40338e1b0316003470f808b00ae1c4c33b806b008631ba035c18b006e335c058817d01ce01ac0568e12807b019c70d818b000e388c0068e1f011600dc66b827101a631bc01e80d701ce02541dd810380b2040a04ac0071c46389404a81c317a502560698c6f01ce00dc66b80d700ce386c138818b1c4a003470f808b2076387402f8f8b0c76403404a875e81a7001c71280d300c603b2081cf1b0c55034e0338e1b04e2001c7118e252076387402f80d301db36d471040d3801a387c045805701ca127481886ef01a64202033c0670776019c0038e2301da0d2419e40ed806e335c01c8e25035a015c03383930c9e38340038e230c5618bc31d8db518de05f414290671c25019e0038e23006e335c0588e21093a019c5e980390f7d019e07380ec80c7388c1a08098800f389481d800700c6039c07687e480c7389402b8062800f389401b8cd70162015c1068bd30072037403b862f0c76001c1c984a7076a0dac1ba81ba800f02c401b8cd7041a2f4c01c80dd00ee18b432980071a7a04040c48f64800f38940738c6f009e02347108a8d207638740068e1f07060be4058803719ae08345e9803901ba01dc31686cd0662172431b86ef0c62017c1fd808b00ae2d245a58007030e062c6b78e1b022a166c15d8e291f5a13c401981d30c2e041408385ab0791001e046800d1c3e0e0c02f808b0e26001c70980670751039e01b8cd702fa039a076c0e918dd036e2c3848881ab10d41b4406786d603b2032c03719ae03fc080827c801b003401b8cd7016201946378edb1c3a064471080e701b605f40bd8d931ade402c5e987e5082618b406a8d3d0712019c71240d5822a3e4a032c04f00ae32c2006c00d18de0dcc0068c6f00ae4202006c03719ae00346c9817d0282039c712806503d235ba032c00d1b2600dc66b817d01ce040c0c38113026900367118093006e335c058820d17a63b6c70e8349065a00346b7817b02da012c073400d841a0d5c0c98e25088a3b4c1ab820d032638942228bd31c463b6c70e8349073203547108f3d1da234f41f7837d0162015c24a81c51c4a019412e800d032a0b3470d41c586fa0e247cb414186ae064c01b8cd702fa050407341939c46387c01b8cd717a600e405881910652388204acdd1049e384c04a87d504e604ae02b829a81cf00dc66b81c51c42036c01b8cd7007a02c478b8bd303fa387c1b690d101ce18f43f283510ca20bec713812b07ae110c7728fcf032507f678b8edb0fca067a0e8c3a5033d071608081030c01064e5e98dd10162384c68f81fc83230dc40e2416d806e335c0bd81030c5a18bc331863b02da00dc66b817b00ae064c0c88e251c360e6433f864b065d07260be8db518dd07161c78057076d044e33c8665022504d601b8cd702ee388c09a814117a506ee37e8c6e82830bf40248798826b00dc66b8187038a38843c68e2520763ad470e8435069206ea089c04b02d901ae0718fde809710d475a4045806e335c05881ab0342069c69e8d931ade05dc0e8403787da388c05880371c3a012c7108db518de)))) (q (q (ReplayFast.packedGroup 6 0x349c0ef85d50d0d093e27485310a86394a126c3110b2908ee6a3860c82f312042ae4169980a179c60440e99176067c58689bf00e603a45208a67140e0a642c781f115d2103426c8ad302d22c04213885317d905a62958465188d03a62298ad302d22c0c0748b0108b63432074c8bb033e26fc039845315a605a45818b0d084e02944298ae9160a1ecc07441699482067c0bc8ad3117610640b482aa82f3067c520823b084e2c0445d89bf0a6e07d40cf817914cd08ee533823b16022c3452086050a4e067c45d89bf03ea05e60bc8a06847729040b48ae9033e22ec20684d5137e214c0398201179508c6296822f9482281c7198b02844b172c161860f0581036606c8bec835304940d442238496093c6ed418598e606141268de084232f6c60484f5184508365e68e05068a37fa06ec1bf15ad011606e804518c9081629682bd0bbd02163f487cd010a1f6c0f880e0810b1f6c0428089851a0382042c7a5010a022412b86a10d620ab4090878e83fb14146db41f78bae00da0f9c5d70a5a38cc08d41ef803208120f4c09101260304061829681c7210c3564087810e140411182250b4e1b8443740dd81ba038c5f741e1948a21f439e81b711fd07760fb8a0c83b714b43b08d0f1a41075e2e085db0e861d24357871f09320a9a0eac7350fa21f8c0f9812283a7067c1d981da839b076c0cf41c98b161ca439a41c58d9615fc59683e8838701cc2068b7a838302ec7cc41a18832067a01cc1a1007228e20d0c1f5034106ee1ff819e835b2e5460c83f3180906ae38e819e834f14546b241a38b6e135a0d0c1f11401065e03e80f902b1064e2a9858c8323140c81c8c52831b09e413b418b844e03820c4c0af05ba1c920c3c187106e217c0de8868830f20bc3ad88e882f717f44404179851a01cc0df82390c4e1a4a0b6c25f03ae434a0b4c1f501c1048e2dc8123024a23620a5cd1f01c1007e029801f025a318c0a1c4e11b35050605d82eb00f61bfa082c10510b504d62d687f68257133c23b411b804a294a087c10f0815038642d899711ca268c090810511ca06d409580e11366109c08d85cf1aca149c09a86a909c2271c26f8984826b23944df845713a217c44dd84af08e20fe40b3813505c63f341fa413585a6261411d85f70306096433a89c7061e211a08dc4270f86172c34086050d1e26fc232848305ca0fe412d8eff02ce0b1c282806681c3239408d86c108c2038426c89ba82372394379911d1375038647281b505ea26ec230811b01c104ae47289c308ba072c0da812b055a1ad43398823130a17dc59c8733168104ae22e812b05ea1b0433786af10460aa42d185f7130904ae4c2811388ba093c1288cf2820b23944e78997024204144d9852d134606d408989c308ba10841508cd50956046e12889848227273c08987430e8e176c2a689d08227265c4e786af055a07b402d810d861e00da083c12108ba334a082c8e5132e15f44e741038b6a0772080ca4f0be62e32076c7d7178903a61958efc81cf15dc4e840e588de216a070cc590b461d6206fccef0bce341a06ccbe70bce2fba06bc3431979034e3ef83dc81630c3c01a40ab86d602aa056c2c905b5029e65982e5207e045c28c40a58a7e16f2050c4c3103e01dc38640998dce02ec13f8062812b1324086832b10e9022e0a58b8e80ef015427340758c8a19640bd8b7280d739546fc822f17fd019e87d82d280cb15b439d406385c20b4a02fc517139628440f88a4a80af11842ec404581ae03646d44025947a009451a840110121d0c379890f223a21f2012c52d004a016c4878a2f008a291422d87b513ba013404b8d23144a0ecc1d28b371a4101166cc804514aa17c42968025145e1ed4371890e808b01143408a40808b011452a90970e8a009421a85b5080d01160128a2f08aa17d42a687b5199900961878a4703de009452a8045144100966cc87ad0eca0f2c84b87430e320c3c5238b550ee600945278535149901164878045036a21f2022c045148a174c02b87650cb611f429683fb0b42184a02bcd99008a291451e854d121e0dac3ec87db0bba29443a1874d0e0a1b2417982d504c6184c232847d148217d41e28439199a10ec1fb838305f205a44ee8769051e190a022c90f08ba06f451e81d504de1d3423286c905e60b546224043899a265a01ecef917fd00e64c881f313b100de1008037141a291c164803c806f031c01c81f7006e277402188170e85010e2ed85c3140500de01c80c7008607dc1008299008a28842668036808b00e40638e3280870c0c4cb403d8532042426089c680730a642b08201096200de1648de0802b282c589400d844e07840068015184608bc7054015846a08c45e7400d9cc62fc41198dee800f005417d8ee5073a389419b8e2119fa3c541068bd3000e364c0068e1f0162019401b86e7086635bc283844f086e389c1a88892806f00541ce8e25041a2f4c19b8e2101c238a41bc800d1c3e022c0588d3d032e00dc70982651d7900de0038d93019e3afa00ac011000e0a7a008ce1d000e364c02b8d3d00220fcc1f78e251ffa388a008c0150022003470f8e1d006e195436e833b086a00e471284371ade001c6c9819b104e05d201cce1d001a387c69e80391e8a001c6c981a100ae073476484a91c420d0471140379a7a00dc66b80b1028500e601b8cd70162) (q (ReplayFast.packedGroup 6 0x1cc24080c100c5002600480bb0016021c88f8c470902172c2418083031a0bb434b8241044a05042b785e70022052408b8333001a0382004c009002e002c2f38c470902021c0cf84271e2e40bc100813101da07545b940178012002c2138131188e021c0cf82011e2e40ec00b87d10122075429b820c80130024189800b188e40ec2138131010e067c34085cb1e2e0284268801701221c34055c299044d00260058c472076109c09884a9010e1a042e5853f09ca13840088f1709a20022043c00b094e311a00dc4e10b65002e302800b1e2a0bec0c8400b8c0a1ae42e5800b04b6052431a801b09c24122005c0871dfe1f14765860500161414141809da1f61b2c16940879d960abc158800b813a172c0cf8f1705320384043829905ba202c38488b3001608ea04fc9dd025227fa04ecfc70c0902560ac80e48123048c3e0407984520382008c5cb0d7218d2004c19f0bce2dcc076801100121f0404a84f880e71a04241817880df3eb4631406d83de007c1d784b680d31a0401f404784020a6434e823b00be162c398871b08a2102422f403f9176067c0348b0b12be29040908047092a01e4211807314ce06d45b683b914a2177474181ed04c61d0c3a0874b05460a94055866f0d5e1bec330875d02c605940af803f00da01bc0ca817f02de199c3358f350cae024435e809f028e0c8c16f8475230501ce211895f1482048429982050e861d2c38c866f0d5e1fac3878661023e41540f681f90156035c0b1816502be01bc0398091097e17ec0c18181013a063c41a863880e718f433386cf02fe063c0b7406992be01a402380f300e6099c1e78f17020a040c0ac80e9026e1a8c00086491b6a1552081cf9508d903a603980f3008e1504304407381d201a402380f3021e046403285271e2e040c0da8a410bfe04143a8816b00e61e8c5e586a303ea40bc7fc81ad15cd05ae03480f3020a03cc02380650a4e290409089bd09be25fa08cc40d15d10416023830f01d217fc11f410381e6040c082840d14c1041602380691482019478b899d00e62fe428a831d003e46141878bcb03ea2992081ca41024201a45308f1703862672079c0e1026229040908069008e01cc079841915a503ce4298b7a80d301a44af80d7836a299a034c06900e60382034c047084e04c4520810300d217942f380d716d21a8c7ff8145002d035e805807d0136331406b8cbe80d332ec3518fff00d2402c5b8406980d240bc5b9404794ce2c044af81bd01e604140238ae9033e101425087150d92163c17a4105820a17fc0748b0a820b04140cf8013040a1d2c388852d14ce2c044af822f083a12946864105961a257c58082050e961c4422e8a67037a428457441038242049449e410189a600b400e816a81531d0c3a686af0d920ab40bb869281332b5c3fc8a4480cb069c1014017902a1b5408c40138ba6004c00b82e506b618440f481d901321bfa009c1cf0152131400b872f0ba61dac0f68025020616cc032884b00260f52032c2050e861abc00b876b03da00941568129054e16a4054872f0bae1bcc11683d880af13142eb876b0a86019200bc033002e076c0f982050e8602a439785b5020207cc10287430a5a015c3c48ade80af07cc10287430de61c6429680a9002e04143978ef500ae315c4a841f38152005c082872f0a5a08143a187190de6084401281f30786015c1ec85a509b607b40fa805b0d1a23820f9c1f313fd084600b81db8152175c082872f06c9073e05481db03e6073c01241db8a5a1adc0ed4105882e0412054c2050e861a042da8231015225141088ad2815308c40548c4708ca00cc10287410df61d0c29686810b6a2214012805704aa17d46ec4255833e25242ba895a846317ec0548c4708ca00cc10287410df61a041188ad315ba2b3c1e2819f13da3c1a118c0251936212401282050e861bcc094829c839f27fc501847b11f502a61028743046217ec01280a9105615ac0e789fe8463081434087430b6a1e1439585f5046109463a18204849f10bc20d421f9d2a3a7421b8d7c842317d43d041e98c260e8430841db92da009402b8ada830b00cc2a1414f89d60842045c08b033d046667c8b7506a233fa081c52d0205038e2ce82a70e2d022e071826d06320d441a1808b16e901de3ba87f104aa01d61a4819e80cb01dc7c64033804a0af408c8075006608143a186af006a07b415385a30e8a14b42da872100ca24dc02b8aac8233046403ac4c3016244242ea85b3079e175c164802300e9046608c8033829e175c16480328233009415e82050e861bcc296803503da152417b884b00ae160a019c5d7006601d2081c1030b2e168c7af4105883a2b5a042c08507c1027e04286468123021430e40758baa130c72140338dca1514282824f033e04142938035016200cc0478091004e023404981e922060b4c6d0844b05aa0ae41bb83a300ea108c20b878080eb023404785df1a421d243a686d90d920d5404f83db22e62002019c545020a00d418984ff016210fc2ea85b30a0a067c285821d00660f4408c85811b363c5c03a409f8f3620cc568876280eb0b8c16a8035049e0a6410f8251064a06141d78075013e09d425a418596120af4023872f03b501d61d7864500ea061447d425185963c3a127c2e5226904160cf8a190236158414c8831020a07c41278de11646) (ReplayFast.packedGroup 6 0x36e1af886e8153144405440d18b8a171c57a40c1824e33b2059c147119102c66ac88c2815b1a2401540a983960e1c30540a1824a06a410c4087810e369c462408788e2021a04fc0c517e9025e71d81651c61024e52f80dd02f502460628083175d021e23488ae810b080414c886f0b4e0b7438d80391bca319c0858bc280f716dc2dd81a305ba28e2039c29901c2072c0c440719d0a3a5c03a8c1480d3004c2f485cd0399013626e80138026013201bc08f0125004e009803680b73b6c0154059804a047c06d8057823e00ae012802a80270c3c009405581963c12009c11b0162015c07482ef015a02a400980710ace0152009c0570122016c03485fb03764604378870300e60d5c5b580590026046a039c5fb0122015c0dd91810de23aa402d8069098a427c2af856f0c5201642e984a30236027c16580c12252184c09384f680d3131455c85fb00d2047c02c909f0abe06ec18583130b8e15bc8c086f11d5201ec301405b8122015c2628ab90bf6016c0598073023e427c2af856f06160c4c0768059094603042e481271df601ee232802b01ee090a039c0b300ae17ec02d809108ce460437881790305004e02b8073085a0b140988013024a016c04281b703963302039c097009a174c21784b3096e120c1d8807305ca0d6c04382d300f61b9c37f4097858a10bc2e9809f0262025c7648d070142402c5bd40a182ca40ec67d40978c2638d482740878ba206cc20f80d105ce1842026c08701420a6402a811b01c202142dd81f1047a025c0268b4682cf059c2328016829b2f14699814d1995065603a8dba83271e8c5db835f176506460cd8fca82ab2de4685816319f1054e6a58e7102aa054c5fb8f5d1b59063e6f3818d82822f0a0c2cdc91b8610dc6b44183818217240938efa812f025c14c80a1166a08f2049c093007d06062598309024505fe0888fca82f31c0c75484cb00b602440bc83570ab2128c2b7834700b105d660f880f174d045608a8dbb1b96058c5db4115822a05940b58bbc822b2ecc1688dc0818f12dc259807d1faa0562025c52702ea031c2e68d650f6e012a06bc79d02c6035a082c1c90e7e078437a838c8097031c08a83e300960e4c29381750b9a359428d81990a26041401f411580960e4c29380c702ea17346b286050a361242025c3370a4e031c0ba85cd1aca072c0258527018e05d42e68d65070d012e082807d002e012c0bf811502c636e421b8d66822b2e6c21b8bb4820b0cdc29380c702ea17346b288290332146c274859f020a05c47e580ff022a044403e838702fe361c0c1816303021cd46c44183976a2ecc3c58b8482ff2eec0b18dbe820b149c06381750b9a359428d859f02fe081c08283bc8303058c8c4417f8a4e031c0ba85cd1aca0c441d940c7818e0c340ba417980b63a7c048417582e603840ba814707660c3c58c4177804a0fa20bac52700ca03040b9c15f01c105c61c9851282df07ec03a85a682d70d0c0cf4165868a067a0b1c34b033d057e298819e828f14dc0cf4141869e067a09ec40d033d049e195819e824710d4249403f889a00fa08fc363007d04660b8803e8227110401f410d890a00fa082c173007d03de1e9803e81e709fc0c940ed87fa03b2006c2ff001903b622c840e81d303b408680e881af035c0798c75049231ea079c2230a9d03b60438463010903a602b84610109038e6d585e71b79035e6ed8c690496378a008c1bd0021004e00988d48183004c59140b18026200a056c013102502a600987fc8143004c2b0409f80260e7a048c01315f9021e0098ac4810b004c4bc407180262c9a02dc013162901660098b2a80af004c571405580262862019c449007d00961e5803e802700940fb805501c207c410287430d5e0ab415382a3054a16742d4874d0d921d0475487490d2a1c1434f852d00261314019854700b6015c1b5830f042e01c401f8785010a25ec490813d051a2b44349823905ae0b643bf805904ae19a4239408581c207c43a186af054e0a8c15285a9055a1d3436487050066004c094812715ba297c5728ad10d2602a416b82d9037210f418380f703ad015e01980130ed601342eb8055053214b42a180570592321202dc013098a00cc3b585390bae02b202ac0130066038402a876b142623ec18781ed090e027c1a6405580b607b401980e1142623ec24387430d5e0ab4090886c806b284c1468a78806700cc0fb4013806a07dc187801300aa343c07085b5010a08143a186af0e56168c2f98a171a061a62042c2510bf2343c4bd8e2b15c900d602a801303ee00d40f68ac7010a039c10287430d3e20444bd40858026015456382050e86285c4f0857911f9015629685f10b7e01540428ce705d102160fb852d0bae0af4019830f0735015602a81f70bae02c4042405583ee139402a852d0bae0af412780e103fe077c14c852d0aa214547b58dae810b061429685d7057a093a02cc0590109004e0fb8087002602c40f685d30bae154415e811b006608143a186af01c61c8c01f85f519ce305a043c30f002500ae223803e802f0fc401f4011802217dc67940118bf6094c41186710ce61ac436382ad02260bd2006c3e50f55002e27f85090b6500260058c47001212a4043800d22423c5c374400d8016109c004802b188e120424180d10016311c00484271de61a0424181750b96))) (q (q (ReplayFast.packedGroup 6 0x6fc0648e69104a36aa01ec0ad0856001c18780508043004400380ad11862c44215812700421fcc78b809f01c1008609f8525162639b476d90431cde0c3c1ac802a8023001c5778aff15ea02a453188b3037e038406280a3002215bc2b88af9098a1fcc78b803b0079004606880ad07f602dc012801702a61b9c09a4007812a004445888cb117a049c23580e1000e3c547344007815a10ac08b84bd00aa410c0128f170412361c5fa9151000d004604a802115e629dc58b81bf015a10ac07080c50146026406f8010814702b423288250125008604a80211342298c53480c5024e11ac05190431e2e2fd2010c0ad0856045c05784bd00aa009410482c100421b9c10740af815a10ac04a8099015e26dc0af80c51e2e15045fe40af824e037c235802b1e2e270418f809e813302646d881bf13822bb4062812701472fec04d8e688133402c7738bfb091a03147348127136d02560568af5161e29cc58d88c7037e11ac4e280c50126402c4128bfa812736c45d886ab0105021673f8e8f086e35e2034cb1707663674030405d84021cd40728de080a30ecc3f68060807315040a3403584360772019c03501c100c60f88a14803b04fc0198db6802b259c0e88936800700c4122801d005200b43368015017a01a405c80bb0006042c00485b3004a144c6234031803a025401c8069017a02ec2c69135002a0a6402e80b9006206040284039816201a42a0801d005200b42638015053202f402e80b905ca054c01281231c6a00c618783b30145005605880690a8234b401883b10e5e02c4272808503d600e45228ad7002a02641774085805a01a405884e5022e03f4696803106e20ec400e8029098e43ec15782b30abe1bfc042403980ba0a6405884e51a5a00c41d880e1015e169c20a8092806302c405e803100d20cfc02e84b701b6144401c40db870e004a058c1210a2a04b204ac0690099021607780fb00d202f405d859100ba02e4016801d0266052410a809502b231ac73087f510d501a60588029005a00741b081110062087405e80690b663b940778107017206640068635032e021407040b1803a00c40148069020e00b41b0811100ba02f405c8ee5093e12dc2d9800d004a144c0388025022218d40ac80b08027149c0c9814102ca004a06ac299029501a605e80311dca04aa02ec031017a3b9407880f900ba0734095805d839604ec06d80bd017603e402e849f0b220074014802d098e34b407580b900620ddc1fa806902020352034c11302a5017609d80f901b602f405c8195061e0174034816680bb03e407880db017a02ec34d807100ba00ac34182450ab501c6038819f180e0d7c60c419f8282059474541958a8204ee0758107093e3344082c00d0001036e00481ca81870384029c05301b6169a034c12300a30c740bb403980c201e409d806900a2145409083e509f600e2029c51d10de01d4312403980c201e4028813b0a2a00e4034812107ca002c66880530186072c08240c389fa40bc06186a6820b01a403c808100a200e4052810f1dae132c0824185870e06120c5c295031504ee01c842b00f2067c028c07900c21454034812100a21502087cbb7032a371a028c051024101a601c8fbb00f100e603c803901ee04c201cc07900d200e4070406980c2020403485150a82014602984e1200900e60408111014a04840cf8167021e12dc09d903b00a2002c163905105ba00e20cfc0a503490146272805080731c6c01c8de681c7039439a8de68027038c00941938326004a004c00900250196032801281b30364009416982d2004a052c0a50025029e05380128333066400940018002004a0c7c615002506262b48012830715ec009417b84c2004a097c12f002505e62c9801282cf09ec009415d84ce004a0adcd650025055e6af801282ab341400941539966004a0a3d1750025050e3028012825b17bc00941218bd2004a08fc5e50025046e2f18012822f173c00941118b9a004a085c5cb0025041e29f801281fb17b400940f7884e004a07ac10903ea1334193405d81be017457f40df88e2119c58b4079802603dc68580df00f233e403a80f480f33c5407b8d0b01362de42858cdb205e3f3c03c8ce881ef03f407b8ce91f9e40ba07ec5271e2e055207bc0e1046a03d678b8b788123318c0bb403383ce00ea010c033007e0e64010406180c20242067c6070426004c2f0814280c3004c07a8f1700c2054c06784270261033e06781cb1b5903d600980cf1b5a067478b8bf71f220524677811702b639c407a8427039503d600985cf0b6615ec270802e819f3c5c5fb815d02ae161473880f519dd02b6345801281230394287405b819a02f40678393015900de81d805a8023004c008829901ce009401b80e11e2e0244074826117ce3c5406286231c9903a60098515063a0f9c187801f0db601940e940918026004478b829901ce00940708267061e072c1d9884d224203f404888d680bf38245e680751bfd00460088177004a15fc78b8521025a044401f83710402017c0738299031e03da008c013084e072c4268b1701c2017c1008d850bce363c0a38a4b1196284453b8af312de06f422e81210812004407485a30d6a0aa207bc20100be039c14c8de881db149c025806881d319cc38881071c7e3ea40b340dd8262144445480e11e2e0314393829916dd) (ReplayFast.packedGroup 6 0x5dc013802903361b9c0e2807902b2021c28d80708053009c171803b005200040ce8067058d00a601080271f8e0064066806321b60fa41e781771e2e00a402e81030a36008400980530eed00a600c80cd00c60b8c0078021007606bc16384bd03ca20b41268fb0804f00841f483cf02ee003c78b8149038e05640c08087097a01c42778fc701ca1edc39a8dea80333c5c01d8021011e00a400c8027011a02d405f8305029207bc0e3815900ee1dba028c01300a2004200fc021007602ec05c801f00d901e601083e9079e05dc0e28191096501d6045804b04d901be1f3812080370094010811705fa0dc400d809080d70094010857f02ee2cb400b403d80d600f474282d1180d01ae74d8c1f02ca3a3a030c00100bf3c5400f4031870e0452017c02f00be018401084e90ade038414c804d1e1e427c78b90fb063e00c4062813d0e3645345e8403185320384010887d10da07c47e3816f006101a62668a2080c300bc274806110fa03840108299009a21b407281f109ca05e2030c05f005e008429384e90ade038402680c51e1e427c78b90fb063e2f6427a806080bf3d342b88a4f005e008429384e90bfe29ec0708a15018a0a340f882390d221a5435786c5055a1a4c69a811d024a06c429280c70f7100c65df84f5178d00be018802f0a2203840af806900be12ec06288c880d3038443e80c50a22017e0d28f1716fd00c6070802f0ae213a4018830115be234407080c5024a057c78b813116fd00c60af84e90ade3c3c84f84c521f60a6418f8f172156053c115837109ea025a017c0e1005e15c4274829902be017c1fd806900de18640358031060101be27480e102be017c1fd8069022e138a035c6191bda0a3450a406981c2057c08b84e9006a17ac237871b018a049c064806e80bf01940708f151e2e07341d9830f040200d402f402f81c2045c01784e9019100be0178a5f02be28844458125018a06840348061010233fa017c88b09d2057c5318127027a01ac03280c50ae229ec5108a6f08d600bc53a81f500de410c04d8c1e80df01847b58dfe80d73c547464069824e298a003c0e9000d01860b4800680bb0acc0034055823e001a01dc11b000d00863bc8006803f008418780071eba00043518ff5039a046c00f402180023d7401d802080a3059c06f8070807701447ae83e5000203e41b8804b1d92190401d803e80a30f94290403b8a8200ce10f817500ea0212010c54103990006088803b020e000403780070076041c0008e1909161de402883e9006610c2000c0070076000401040238532039439a80e3031a05e2000c00700761de4000900b0046041c7ba820105320adc006800b0185008e01d882900aa014407c810702220dd401181051f22002c82782c680ab001c01d87791d920ecc7d883f480a3001c01d8021a0161de400e8131004221b201dc03b1ffe072c02886a3205d0146032900b0262144403c804f809e05ac1688b74809f2dfc0b28cfe807b05ac0b18c14800b035c002403b8222048201cca5f011227fa010c2990042000400e87e301c203145bd8b6f03421c9a000c3e90622404c0004021820e00841f483cd063600ce0278000804700040ae4021820e0c5a009c013021d003e01180210286045c17280a702ae44d416385b109f603cc0074023800e00840a182af226a07f408b85051e2202746224021800e1de40708f170046008400481cb026214440198cc516d208cc65a4021800e008c78b80e10ef20f8c01080aa8047045c1998d272212008c053403380120e1a017c0070ef2045c27186188043001c1578283226900760988511003a008414c808901c2031478b8b6e80430074070828d10fa07c428881310042080414c8cc88043001c43e851101c207c415686b50dee007414681310a2a0a6459d884901ba07c423085290dda13142d983bf07bd007644580e10a2228840f882ad0d6a1bdc52f8a63223a2482003c0ad000e051c00e8599004100760568007003a0086004842a803b02b400383e30072045c6c38f17028e14f427f80d4800f3c5c01780e1003a001c0a48f8100ba08040628bc501ea2f9a003c007003a008408e818900660a6402e81d5029900ce0c48a08803b001c0c184e501c200cc0bd802103120a6468f801d007601ac3dc88cd024a031418080e717cd00ce2708182805f001c0c1802f02f6138401681171c7239242c0402f831200ba010c0e1000e060c0568021007a05ec067803280430a6405684d5040200840628051064e07d4266812f19c501466658081178900ce14c8ce31e2a00cc060871a807b060c05682990212033c671400780a23c5c003811700c200f42d88635019a146c02a4061886600f601e802103963c5c08b80e1018a2ec439f81e103ea361c5e2403d800e041c261805100c200f2028cf17000e01440838069000e0144083802080a3072c78b8007022e02b4054805100d203840598db30e7e0f8c1b38d871bed01a60e580ad042631da028c30f061a05440284061819a3c5c28d902f03550156056842b022e05140d583e3001500f608b863480430a6402e401194c61c94441852e800f001c26a85410305001e056842b000e00441878068802300f4010801108d601540938a79037e038406280930146402c5fd405580220084235803d015a10ac0038117061e0ecc03081d114b6)) (q (ReplayFast.packedGroup 5 0x400e88fa800f11840da80a0800b045c09083fb01c2031400080e1022e00e44ff81f1055a1acc35a86af0d2a1984360823702c20bc41058138800707c406940018006002c06680011dca001c85c400180022194001cf17001a00060058111000600140ad800100610036003800d00160444001830f1b0e40bc05e8fcf0106062a006c00b0222001c001800f001a0a54383400d8006002c088800f205e02f40419081006e40ec76d800502b6000453881491f9606140068003001604440ad80010fda005413682d10fe1003e007800b000e345a007c0050006002c088815b000229c4245803100160444003804907790016001800d001604440ad87b70002001c1d981c106d60c4419b8d8720be3f0c03e804b008a10441de802d0b66132c1238005030e33146d48d8f18ca367c020863f02d90036001800b022201ba005c00b00060192005cf17001a0154064800b0002000c0098115001e12f401e80df0021004e00783b306d6146c00580170016146c0b8800100061edc0cc804b070e004a00bc1710002000c1eb86e702fe3f2c03a80ff009636d40438c951b9a13cc689400d8016001c00181430afe0fa425e8b2d0019004e6e68dc5086e35b2006cf150016000c0e680ed002e00ca005c00b0056004c006401786e20eca009c7b703310036006800b00560c7c00b8001000604540e683e70dce00442d7808b024e0064009818f00ae1fb200cc1731d0d004e00181cd001600ac18f8001022a213400b86e707ce022c01e888d108216bc0178011024e0034027817d0fda01641b98564801b002c015831f0002000c02d803080170004001800b073a016c08683a1022a004442685af024e00bc7488e8905a2302a005c007001600fc0078491063e0004001851b0061002e08c800f0921000600080070016017c1f4400b81ee072a003c1550007008478b8019001a001c001800b0002018421883150099002e0068007001e004c00f86ab00d602e47d080211e2e0f9400580508027008478b800d000e000c05e80b90032003c01d817707d20604091824d0b6218d40ac8087076601c2006cf17004200ec78a851f0a0e051400080a5079e03340a4800d02b23f1c011400d9e2a0f9428340078076009c18e80070002413c0e38137033a1e5a003c0270502009c08e80191e2e0084293800d0036009400983e5000e07843bb873f02a612e403f4025801a006c01383e50017003c286806b09de00842bf815309c2078c0078f17009a002c29a807300f63384023401b801e008441683f503020714012801b007d0036013831d0076008406582e3058e0884052800d0015009e0078f170042) (ReplayFast.packedGroup 3 0xe1000200744f488fb000203740018021053200140948131000e2184675400788de152c0628006800b03840028003001a041c5264005801601a40af8005148a0024274800f14aa00bc43e80c500223aec7618c1c802339842ab80d8800b1254510887d037e00040018021001e04c40e580051981003e000887d034228d2006ca47001a0a6426a82011442010c0018021006a219c6f4400d800228d2005c02100070004001801d10d9000e000851100050016000851080070004001801d13b9000e000800514be298c1e0840301c2000c4f4400581c200140d080c5000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26159 : (runProg 6 (evenMask 217) (s26159,get4 s26159 0) p26159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h84 h90 h91 h93 h94 h98 h100 h107 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s26159 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4580 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5279 u86 86) u107 107),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2245,Z6852,Z2245,Z2245⟩,⟨Z3231,Z7557,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4828 u76 76) u96 96),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R Z5659 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2435,(R Z6994 u28 28),Z2435,Z2435⟩,⟨Z3491,Z7822,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5820 u56 56) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2644,Z7158,Z2644,Z2644⟩,Z3729⟩,⟨⟨(R Z675 u30 30),(R (R Z5066 u84 84) u86 86),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u7 Z1987 7),Z6747,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2865,Z7399,Z2865,Z2865⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2261,Z6882,Z2261,Z2261⟩,⟨Z3323,(R Z7592 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4859 u76 76) u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R Z5703 u100 100),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120)⟩,⟨(R Z2477 u64 64),Z7046,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3530⟩,⟨⟨Z452,(R (R (R (R Z4988 u56 56) u78 78) u96 96) u120 120),Z452,Z452⟩,⟨Z1765,(R (R Z5863 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2663,Z7193,Z2663,Z2663⟩,Z3795⟩,⟨⟨(R u71 Z740 71),(R (R Z5121 u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2023 71),Z6772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),Z7437,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4744 u76 76) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u29 29),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2332,Z6899,Z2332,Z2332⟩,⟨Z3382,Z7636,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z325 71),(R Z4885 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5744 u56 56) u120 120),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u57 Z2518 57),Z7078,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨Z515,(R Z5015 u78 78),Z515,Z515⟩,⟨Z1823,Z6295,Z1823,Z1823⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7223,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3858⟩,⟨⟨Z779,(R Z5172 u84 84),Z779,Z779⟩,⟨(R u57 Z2086 57),Z6794,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z7472,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4772 u76 76) u86 86) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5617 u96 96) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2367 62),Z6942,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3437,Z7729,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4913 u78 78) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5785,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u98 Z2589 98),Z7105,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3666⟩,⟨⟨(R Z570 u28 28),(R Z5036 u78 78),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1903,Z6726,Z1903,Z1903⟩,⟨(R Z2771 u125 125),Z7290,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3880⟩,⟨⟨(R u65 Z843 65),(R (R Z5207 u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2162 u34 34),(R Z6819 u28 28),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3105,(R Z7512 u28 28),Z3105,Z3105⟩,(R (R Z4434 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5292 u86 86),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2249,Z6867,Z2249,Z2249⟩,⟨Z3254,Z7562,Z3254,Z3254⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4834 u76 76) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,(R (R Z5673 u100 100) u107 107),Z1184,Z1184⟩,⟨(R Z2448 u107 107),Z7017,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3503,Z7826,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4945 u78 78) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),Z5834,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2648,Z7164,Z2648,Z2648⟩,Z3756⟩,⟨⟨(R u7 Z710 7),(R (R Z5072 u84 84) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1995 7),Z6751,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2872 u120 120),Z7404,(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4702,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R Z5365 u90 90),Z976,Z976⟩,⟨(R (R Z2289 u100 100) u107 107),Z6886,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3337,(R Z7596 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5709,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2487,Z7051,Z2487,Z2487⟩,Z3547⟩,⟨⟨Z459,(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),Z459,Z459⟩,⟨Z1771,(R (R Z5870 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2668,Z7199,Z2668,Z2668⟩,Z3806⟩,⟨⟨(R u71 Z748 71),(R Z5138 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2053 u56 56),Z6778,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2947 57),Z7442,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4124 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1077,(R Z5406 u90 90),Z1077,Z1077⟩,⟨(R (R Z2344 u110 110) u125 125),Z6906,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3388,Z7668,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5754 u107 107),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2542 121),Z7084,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5021 u78 78) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1827,(R Z6409 u28 28),Z1827,Z1827⟩,⟨Z2735,Z7245,Z2735,Z2735⟩,Z3862⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5181 u84 84),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u57 Z2099 57),Z6801,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),Z7480,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4232 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z4777 u76 76) u86 86),Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z5632 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2404,Z6952,Z2404,Z2404⟩,⟨Z3446,(R Z7751 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4924 u78 78) u86 86) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1595 93),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2613,Z7123,Z2613,Z2613⟩,Z3689⟩,⟨⟨Z603,(R Z5040 u78 78),Z603,Z603⟩,⟨Z1923,Z6733,Z1923,Z1923⟩,⟨(R u62 Z2789 62),Z7302,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5244 u56 56) u86 86) u96 96) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6832,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7518,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,(R (R (R Z4459 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4619 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5302 u86 86),Z940,Z940⟩,⟨Z2253,Z6872,Z2253,Z2253⟩,⟨(R (R Z3259 u125 125) u128 128),Z7577,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1203,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1203,Z1203⟩,⟨(R Z2452 u107 107),Z7027,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3509,Z7832,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4950 u78 78) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u98 Z1756 98),(R (R Z5844 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2655,Z7168,Z2655,Z2655⟩,Z3762⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2010 71),Z6758,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2876 u120 120),Z7412,(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R (R Z4040 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4724 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,(R Z5376 u90 90),Z983,Z983⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6890,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3353,Z7616,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4870 u76 76) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1373 91),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2502 u110 110),Z7065,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3566⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5005 u78 78),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1788,Z6029,Z1788,Z1788⟩,⟨Z2676,Z7204,Z2676,Z2676⟩,Z3822⟩,⟨⟨Z758,(R Z5153 u84 84),Z758,Z758⟩,⟨Z2071,(R Z6783 u28 28),Z2071,Z2071⟩,⟨(R u121 Z2961 121),(R Z7450 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1089,(R Z5414 u90 90),Z1089,Z1089⟩,⟨(R u62 Z2351 62),Z6912,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,(R Z7693 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1487 93),(R Z5759 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2550 121),Z7091,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨Z551,(R (R Z5025 u78 78) u107 107),Z551,Z551⟩,⟨Z1837,Z6714,Z1837,Z1837⟩,⟨Z2757,(R Z7255 u28 28),Z2757,Z2757⟩,Z3868⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u121 Z2126 121),Z6807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),(R Z7491 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4787 u76 76) u90 90) u100 100),Z160,Z160⟩,⟨(R u7 Z1149 7),(R Z5637 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2413,Z6964,Z2413,Z2413⟩,⟨Z3454,(R Z7759 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4928 u78 78) u86 86) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5800 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2625,Z7138,Z2625,Z2625⟩,Z3707⟩,⟨⟨(R u93 Z641 93),(R Z5047 u78 78),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u98 Z1951 98),(R Z6738 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2836,(R Z7355 u28 28),Z2836,Z2836⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z875,(R Z5258 u86 86),Z875,Z875⟩,⟨Z2204,Z6838,Z2204,Z2204⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7524 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4662 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R (R (R Z5310 u56 56) u86 86) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2257,Z6878,Z2257,Z2257⟩,⟨Z3318,Z7586,Z3318,Z3318⟩⟩,⟨⟨Z268,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z268,Z268⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R Z5694 u100 100),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩,⟨Z2461,Z7039,Z2461,Z2461⟩,⟨Z3519,Z7844,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4983 u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u98 Z1760 98) u100 100),(R (R Z5854 u56 56) u120 120),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2659,Z7188,Z2659,Z2659⟩,Z3776⟩,⟨⟨(R u7 Z725 7),(R (R Z5086 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2018 71),Z6762,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z7419,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4054 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u28 28),(R (R Z5384 u90 90) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2316,Z6895,Z2316,Z2316⟩,⟨Z3372,Z7624,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z320 71),(R Z4876 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1384 91),Z5732,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2507,Z7071,Z2507,Z2507⟩,Z3609⟩,⟨⟨Z493,(R Z5010 u78 78),Z493,Z493⟩,⟨(R Z1814 u100 100),Z6111,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2686,Z7212,Z2686,Z2686⟩,Z3830⟩,⟨⟨Z772,(R (R Z5161 u84 84) u107 107),Z772,Z772⟩,⟨(R Z2080 u120 120),Z6789,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7468,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4761 u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5595 u56 56) u96 96) u100 100) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u62 Z2360 62),Z6928,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z7716,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1563,Z5772,Z1563,Z1563⟩,⟨Z2582,Z7100,Z2582,Z2582⟩,Z3656⟩,⟨⟨Z559,(R Z5030 u78 78),Z559,Z559⟩,⟨Z1879,Z6719,Z1879,Z1879⟩,⟨(R (R Z2766 u118 118) u125 125),Z7275,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3876⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2157 u34 34),Z6814,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z3092 u64 64),(R Z7502 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z4793 u76 76) u90 90),Z164,Z164⟩,⟨(R u71 Z1165 71),(R (R (R Z5644 u56 56) u96 96) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2426,Z6980,Z2426,Z2426⟩,⟨Z3470,(R Z7764 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4933 u78 78) u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,Z7153,Z2634,Z2634⟩,Z3715⟩,⟨⟨Z654,(R (R (R Z5054 u56 56) u78 78) u120 120),Z654,Z654⟩,⟨Z1977,Z6743,Z1977,Z1977⟩,⟨Z2851,Z7381,Z2851,Z2851⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z884,(R Z5267 u86 86),Z884,Z884⟩,⟨Z2212,(R Z6844 u28 28),Z2212,Z2212⟩,⟨(R u62 Z3182 62),(R Z7530 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4594 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R (R Z5282 u56 56) u86 86) u107 107) u120 120),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2246,Z6864,Z2246,Z2246⟩,⟨(R Z3232 u64 64),Z7558,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z4829 u76 76) u96 96) u107 107),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2437,(R Z6996 u28 28),Z2437,Z2437⟩,⟨Z3498,Z7823,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4941 u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),(R (R Z5825 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7160,Z2645,Z2645⟩,Z3733⟩,⟨⟨(R Z678 u30 30),(R (R Z5069 u84 84) u86 86),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u7 Z1990 7),Z6748,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2866,Z7400,Z2866,Z2866⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5353 u90 90) u100 100),Z971,Z971⟩,⟨Z2262,Z6883,Z2262,Z2262⟩,⟨Z3326,(R Z7593 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4861 u76 76),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u57 Z1244 57),(R Z5704 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2479 u64 64),Z7048,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3531⟩,⟨⟨Z453,(R (R Z4990 u78 78) u96 96),Z453,Z453⟩,⟨Z1767,(R (R Z5866 u56 56) u120 120),Z1767,Z1767⟩,⟨Z2664,Z7195,Z2664,Z2664⟩,Z3799⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5124 u56 56) u84 84) u96 96) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2030,Z6774,Z2030,Z2030⟩,⟨(R u57 Z2944 57),Z7439,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4745 u76 76) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1049 u29 29),(R Z5397 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2334,Z6900,Z2334,Z2334⟩,⟨Z3384,Z7639,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5747 u56 56) u120 120),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u121 Z2535 121),Z7079,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨(R Z517 u27 27),(R Z5016 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1824,Z6331,Z1824,Z1824⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7224,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3859⟩,⟨⟨Z780,(R (R (R Z5175 u56 56) u84 84) u120 120),Z780,Z780⟩,⟨(R u57 Z2089 57),Z6795,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z7474,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4773 u76 76) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2368 62),Z6943,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3441,Z7732,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4914 u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5786 u56 56) u120 120),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u98 Z2596 98),(R Z7118 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3668⟩,⟨⟨(R Z571 u28 28),(R Z5037 u78 78),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1905,Z6727,Z1905,Z1905⟩,⟨(R u62 Z2777 62),Z7293,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3881⟩,⟨⟨(R u65 Z847 65),(R (R Z5236 u86 86) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z2164 98),Z6822,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3106,Z7515,Z3106,Z3106⟩,(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R (R Z5295 u56 56) u86 86) u120 120),Z917,Z917⟩,⟨Z2250,Z6868,Z2250,Z2250⟩,⟨Z3256,Z7566,Z3256,Z3256⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4835 u56 56) u76 76) u96 96) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,(R (R Z5676 u100 100) u107 107),Z1187,Z1187⟩,⟨(R Z2449 u107 107),Z7018,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,Z7827,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4946 u78 78) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u98 Z1744 98),(R (R Z5835 u56 56) u120 120),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2649,Z7165,Z2649,Z2649⟩,Z3758⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1996 7),Z6753,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2873 u120 120),Z7406,(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4712 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z977,(R Z5366 u90 90),Z977,Z977⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6887,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3341,Z7612,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z308 7),(R Z4866 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1312 u28 28),Z5710,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2489,(R Z7058 u28 28),Z2489,Z2489⟩,Z3550⟩,⟨⟨Z462,(R Z5002 u78 78),Z462,Z462⟩,⟨Z1773,(R (R Z5872 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2670,Z7200,Z2670,Z2670⟩,Z3818⟩,⟨⟨(R u71 Z749 71),(R Z5141 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2054 u56 56),Z6779,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2948 57),(R Z7446 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4749 u76 76) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5407 u90 90),Z1079,Z1079⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6907 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3390,Z7672,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z330 71),(R Z4893 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 (R u93 Z1475 93) 94),(R Z5755 u107 107),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,⟨(R u121 Z2544 121),(R Z7085 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨Z547,(R (R Z5022 u78 78) u107 107),Z547,Z547⟩,⟨Z1828,(R Z6411 u28 28),Z1828,Z1828⟩,⟨Z2740,(R Z7252 u28 28),Z2740,Z2740⟩,Z3863⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R Z5182 u84 84),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨(R u121 Z2115 121),Z6802,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),Z7481,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4236 u86 86)⟩⟩,⟨⟨⟨Z155,(R (R Z4780 u76 76) u86 86),Z155,Z155⟩,⟨(R u7 Z1145 7),(R Z5633 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2407,Z6955,Z2407,Z2407⟩,⟨Z3447,(R Z7752 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1597 91),(R Z5795 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2619,Z7124,Z2619,Z2619⟩,Z3691⟩,⟨⟨(R Z620 u29 29),(R Z5041 u78 78),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1924,Z6734,Z1924,Z1924⟩,⟨(R u62 Z2790 62),Z7303,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z859 u89 89),(R (R Z5247 u86 86) u100 100),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z2194,Z6834,Z2194,Z2194⟩,⟨(R (R Z3119 u122 122) u128 128),Z7519,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4640 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u27 27),(R (R (R Z5304 u56 56) u86 86) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2254,Z6874,Z2254,Z2254⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7578 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4841 u76 76) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5689 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2453 u107 107),Z7031,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3510,Z7837,Z3510,Z3510⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4951 u78 78) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u98 Z1757 98),(R (R Z5847 u56 56) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2656,Z7170,Z2656,Z2656⟩,Z3763⟩,⟨⟨(R u7 Z720 7),(R (R Z5081 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2012 71),Z6759,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2877,(R Z7413 u28 28),Z2877,Z2877⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4728 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R Z5377 u90 90),Z986,Z986⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6891 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3355,Z7617,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1375 91),Z5725,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7066,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3568⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5006 u78 78),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1790,Z6031,Z1790,Z1790⟩,⟨Z2680,(R Z7205 u28 28),Z2680,Z2680⟩,Z3823⟩,⟨⟨Z768,(R (R (R Z5154 u56 56) u84 84) u120 120),Z768,Z768⟩,⟨(R (R Z2077 u100 100) u120 120),Z6786,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7451 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1092,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1092,Z1092⟩,⟨(R u62 Z2354 62),Z6914,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,(R Z7695 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z334,(R Z4900 u76 76),Z334,Z334⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z5765 u56 56) u120 120),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u121 Z2551 121),Z7092,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨Z553,(R (R (R (R Z5026 u56 56) u78 78) u107 107) u120 120),Z553,Z553⟩,⟨Z1838,Z6715,Z1838,Z1838⟩,⟨Z2758,Z7258,Z2758,Z2758⟩,Z3873⟩,⟨⟨Z811,(R (R (R Z5195 u86 86) u90 90) u96 96),Z811,Z811⟩,⟨(R u121 Z2128 121),(R Z6808 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7494,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z4788 u76 76) u90 90),Z161,Z161⟩,⟨(R u71 Z1158 71),(R Z5638 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2415,(R Z6972 u28 28),Z2415,Z2415⟩,⟨Z3456,(R Z7760 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4929 u78 78) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5806 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7140,Z2629,Z2629⟩,Z3708⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u98 Z1957 98),Z6739,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2838,(R Z7357 u28 28),Z2838,Z2838⟩,(R (R Z3982 u76 76) u86 86)⟩,⟨⟨Z877,(R (R Z5259 u86 86) u107 107),Z877,Z877⟩,⟨Z2207,(R Z6839 u28 28),Z2207,Z2207⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7526 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R (R Z4502 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R (R (R Z5311 u56 56) u86 86) u120 120),Z956,Z956⟩,⟨Z2258,Z6879,Z2258,Z2258⟩,⟨Z3319,(R Z7588 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z269,(R (R Z4847 u76 76) u100 100),Z269,Z269⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z5695 u56 56) u100 100) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2463,Z7040,Z2463,Z2463⟩,⟨Z3522,Z7846,Z3522,Z3522⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4985 u78 78) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R u98 Z1761 98) u100 100),Z5856,(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2660,Z7189,Z2660,Z2660⟩,Z3778⟩,⟨⟨(R u71 Z733 71),(R (R Z5087 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2019 71),Z6764,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z7420,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4058 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5385 u90 90) u107 107),Z1023,Z1023⟩,⟨Z2318,Z6896,Z2318,Z2318⟩,⟨Z3373,Z7625,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1386 91),Z5734,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 Z2509 57),(R Z7072 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩,⟨⟨Z497,(R (R Z5012 u78 78) u107 107),Z497,Z497⟩,⟨(R (R Z1815 u100 100) u107 107),Z6127,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2689 u56 56),Z7216,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3833⟩,⟨⟨Z773,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z773,Z773⟩,⟨(R (R Z2081 u100 100) u120 120),Z6790,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7469,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5605 u56 56) u96 96) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u62 Z2362 62),(R Z6936 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,Z7723,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4908 u78 78) u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R Z5776 u56 56) u120 120),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2584 u34 34),Z7102,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3661⟩,⟨⟨Z561,(R Z5031 u78 78),Z561,Z561⟩,⟨Z1893,Z6720,Z1893,Z1893⟩,⟨(R (R Z2767 u118 118) u125 125),Z7283,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3877⟩,⟨⟨(R u1 Z825 1),(R (R Z5201 u86 86) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2159,Z6816,Z2159,Z2159⟩,⟨(R (R Z3093 u28 28) u64 64),Z7505,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z166,(R (R Z4794 u76 76) u90 90),Z166,Z166⟩,⟨(R u71 Z1167 71),(R (R (R Z5647 u56 56) u96 96) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2429,Z6985,Z2429,Z2429⟩,⟨Z3471,Z7778,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z4934 u56 56) u78 78) u86 86) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5813 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2640,Z7154,Z2640,Z2640⟩,Z3716⟩,⟨⟨Z657,(R (R (R Z5055 u56 56) u78 78) u120 120),Z657,Z657⟩,⟨(R u7 Z1981 7),Z6744,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2862,Z7388,Z2862,Z2862⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨Z885,(R Z5269 u86 86),Z885,Z885⟩,⟨Z2242,(R Z6845 u28 28),Z2242,Z2242⟩,⟨(R u62 Z3191 62),Z7547,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4542 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4598 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5284 u86 86) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2247,Z6865,Z2247,Z2247⟩,⟨(R Z3233 u64 64),Z7559,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4832 u76 76) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5665 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2441,(R Z6999 u28 28),Z2441,Z2441⟩,⟨Z3500,Z7824,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4942 u78 78) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1700 65),(R (R Z5829 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7161,Z2646,Z2646⟩,Z3735⟩,⟨⟨Z705,(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120),Z705,Z705⟩,⟨(R u7 Z1992 7),Z6749,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2868,(R Z7401 u28 28),Z2868,Z2868⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4699 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z973,Z973⟩,⟨Z2264,Z6884,Z2264,Z2264⟩,⟨Z3328,(R Z7594 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z304 7),(R Z4862 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2480 u64 64),Z7049,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3545⟩,⟨⟨Z456,(R (R Z4992 u78 78) u100 100),Z456,Z456⟩,⟨Z1768,Z5868,Z1768,Z1768⟩,⟨Z2665,Z7197,Z2665,Z2665⟩,Z3801⟩,⟨⟨(R u71 Z745 71),(R (R Z5134 u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2041,Z6775,Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z7440,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4746 u76 76) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1067 93),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2336,Z6902,Z2336,Z2336⟩,⟨Z3385,Z7641,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),(R Z4888 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5750 u56 56) u120 120),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u121 Z2538 121),Z7080,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3617⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5018 u56 56) u78 78) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1825,Z6335,Z1825,Z1825⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7243,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3860⟩,⟨⟨Z783,(R Z5178 u84 84),Z783,Z783⟩,⟨(R u57 Z2095 57),(R Z6796 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z7477,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4774 u76 76) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5626 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2401,Z6944,Z2401,Z2401⟩,⟨Z3443,(R Z7749 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5787 u56 56) u120 120),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u98 Z2602 98),Z7121,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3670⟩,⟨⟨(R Z572 u28 28),(R Z5038 u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1919,Z6731,Z1919,Z1919⟩,⟨(R u62 Z2780 62),(R Z7297 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3882⟩,⟨⟨(R u65 Z849 65),(R (R Z5240 u86 86) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z2171 98),Z6826,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3107,Z7516,Z3107,Z3107⟩,(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4614 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z921,(R (R (R Z5300 u56 56) u86 86) u120 120),Z921,Z921⟩,⟨Z2251,Z6870,Z2251,Z2251⟩,⟨Z3257,(R Z7568 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4837 u76 76) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1193,Z1193⟩,⟨(R Z2450 u107 107),Z7020,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3506,Z7828,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4947 u78 78) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u98 Z1746 98),(R (R Z5836 u56 56) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2651,Z7166,Z2651,Z2651⟩,Z3759⟩,⟨⟨(R u7 Z714 7),(R (R Z5077 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1997 7),(R Z6754 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2874 u120 120),Z7407,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4720,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z5368 u90 90),Z980,Z980⟩,⟨(R (R Z2291 u76 76) u107 107),Z6888,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3351,Z7613,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4868 u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5714 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2498,Z7061,Z2498,Z2498⟩,Z3551⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5003 u78 78) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1779,Z5957,Z1779,Z1779⟩,⟨Z2674,Z7201,Z2674,Z2674⟩,Z3820⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2055 u56 56),Z6780,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),(R Z7448 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4750 u76 76) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1082,Z1082⟩,⟨(R (R Z2346 u110 110) u125 125),Z6910,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3412,(R Z7690 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R Z5756 u107 107),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,⟨(R u121 Z2547 121),Z7088,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩,⟨⟨Z548,(R (R Z5023 u78 78) u107 107),Z548,Z548⟩,⟨Z1835,(R Z6555 u28 28),Z1835,Z1835⟩,⟨Z2741,(R Z7253 u28 28),Z2741,Z2741⟩,Z3864⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u121 Z2117 121),Z6804,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7486,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4243 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨Z156,(R (R (R (R Z4781 u56 56) u76 76) u86 86) u120 120),Z156,Z156⟩,⟨(R u7 Z1146 7),(R Z5634 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2408,Z6957,Z2408,Z2408⟩,⟨Z3451,(R Z7753 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4926 u78 78) u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1598 91),(R Z5796 u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2620,(R Z7130 u28 28),Z2620,Z2620⟩,Z3694⟩,⟨⟨Z621,(R (R (R Z5044 u56 56) u78 78) u120 120),Z621,Z621⟩,⟨Z1928,Z6735,Z1928,Z1928⟩,⟨(R u62 Z2792 62),Z7305,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3974 u76 76) u78 78)⟩,⟨⟨Z864,(R (R (R Z5249 u86 86) u100 100) u107 107),Z864,Z864⟩,⟨Z2196,Z6835,Z2196,Z2196⟩,⟨(R (R Z3120 u122 122) u128 128),Z7520,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R (R Z4480 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4650,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u27 27),(R (R (R Z5307 u56 56) u86 86) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2255,Z6875,Z2255,Z2255⟩,⟨(R (R Z3261 u125 125) u128 128),Z7581,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4842 u76 76) u100 100),Z247,Z247⟩,⟨(R Z1207 u56 56),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2454,Z7034,Z2454,Z2454⟩,⟨Z3512,Z7838,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4981 u78 78) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u98 Z1758 98),(R (R Z5850 u56 56) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2657,Z7173,Z2657,Z2657⟩,Z3764⟩,⟨⟨(R u7 Z722 7),(R (R Z5082 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2013 71),Z6760,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2934 57),Z7416,(R u57 Z2934 57),(R u57 Z2934 57)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4733 u76 76) u78 78) u84 84),Z35,Z35⟩,⟨Z989,(R (R (R Z5379 u56 56) u90 90) u120 120),Z989,Z989⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,⟨Z3357,Z7622,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4874 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1376 91),Z5728,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7068,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3569⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5008 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1791,Z6059,Z1791,Z1791⟩,⟨Z2681,Z7210,Z2681,Z2681⟩,Z3824⟩,⟨⟨Z770,(R Z5156 u84 84),Z770,Z770⟩,⟨(R Z2078 u100 100),Z6787,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7454,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1095,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1095,Z1095⟩,⟨(R u62 Z2356 62),(R Z6922 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,(R Z7696 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨Z2560,Z7096,Z2560,Z2560⟩,Z3649⟩,⟨⟨Z555,(R (R Z5027 u78 78) u107 107),Z555,Z555⟩,⟨(R Z1844 u34 34),Z6716,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2761,Z7273,Z2761,Z2761⟩,Z3874⟩,⟨⟨(R u1 Z814 1),(R (R Z5197 u86 86) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2131 u107 107),Z6811,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7497,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4790 u76 76) u90 90) u107 107),Z162,Z162⟩,⟨(R u71 Z1161 71),(R (R (R Z5640 u56 56) u96 96) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2418,Z6975,Z2418,Z2418⟩,⟨Z3458,(R Z7761 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4930 u78 78) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7143,Z2632,Z2632⟩,Z3712⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5051 u56 56) u78 78) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u98 Z1963 98),Z6741,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2848 u56 56),Z7378,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z879,(R Z5260 u86 86),Z879,Z879⟩,⟨Z2209,(R Z6841 u28 28),Z2209,Z2209⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7527 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4518 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z958 91),(R (R Z5341 u90 90) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2259,Z6880,Z2259,Z2259⟩,⟨Z3321,(R Z7590 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z270,(R (R Z4848 u76 76) u100 100),Z270,Z270⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z5699 u56 56) u100 100) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2472,Z7042,Z2472,Z2472⟩,⟨Z3524,Z7849,Z3524,Z3524⟩⟩,⟨⟨Z440,(R (R Z4986 u78 78) u96 96),Z440,Z440⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z5857 u56 56) u120 120),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2661,Z7191,Z2661,Z2661⟩,Z3780⟩,⟨⟨(R u71 Z736 71),(R (R Z5119 u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2021 71),Z6767,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7427,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4741 u76 76) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1044 u29 29),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2320,Z6897,Z2320,Z2320⟩,⟨Z3375,Z7627,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R Z4883 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1387 91),(R (R Z5735 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2512 57),Z7075,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3611⟩,⟨⟨Z500,(R Z5013 u78 78),Z500,Z500⟩,⟨(R (R Z1816 u100 100) u107 107),Z6149,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2691 u56 56),(R Z7217 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3840⟩,⟨⟨Z774,(R Z5166 u84 84),Z774,Z774⟩,⟨(R (R Z2082 u100 100) u120 120),Z6791,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3018,Z7470,Z3018,Z3018⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4768 u76 76) u86 86) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5609 u96 96),Z1129,Z1129⟩,⟨(R u62 Z2364 62),Z6939,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3430,Z7725,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4910 u78 78) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1578 u27 27),(R (R Z5780 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2585 u34 34),Z7103,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3663⟩,⟨⟨Z564,(R Z5032 u78 78),Z564,Z564⟩,⟨Z1894,(R Z6721 u28 28),Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),Z7285,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3878⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5205 u56 56) u86 86) u90 90) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z2160 u34 34),Z6817,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7508,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1169 71),(R (R (R Z5650 u56 56) u96 96) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2430,Z6988,Z2430,Z2430⟩,⟨Z3472,Z7787,Z3472,Z3472⟩⟩,⟨⟨Z386,(R (R Z4936 u78 78) u86 86),Z386,Z386⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2642,Z7155,Z2642,Z2642⟩,Z3722⟩,⟨⟨Z663,(R (R (R Z5060 u84 84) u86 86) u96 96),Z663,Z663⟩,⟨(R u7 Z1984 7),Z6745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,Z7393,Z2863,Z2863⟩,(R Z4006 u76 76)⟩,⟨⟨Z887,(R Z5273 u86 86),Z887,Z887⟩,⟨Z2243,(R Z6846 u28 28),Z2243,Z2243⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7548,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4602 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5289 u56 56) u86 86) u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2248,Z6866,Z2248,Z2248⟩,⟨(R Z3234 u64 64),Z7561,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4833 u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1182,Z1182⟩,⟨Z2443,Z7002,Z2443,Z2443⟩,⟨Z3501,Z7825,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4944 u78 78) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1701 65),(R (R Z5832 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,Z7163,Z2647,Z2647⟩,Z3754⟩,⟨⟨(R u7 Z707 7),(R (R Z5071 u84 84) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1993 7),Z6750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2869,Z7402,Z2869,Z2869⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4700 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,(R Z5363 u90 90),Z974,Z974⟩,⟨Z2280,Z6885,Z2280,Z2280⟩,⟨Z3333,(R Z7595 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z305 7),(R Z4863 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5706 u56 56) u100 100) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2485,Z7050,Z2485,Z2485⟩,Z3546⟩,⟨⟨Z457,(R (R Z4998 u78 78) u100 100),Z457,Z457⟩,⟨Z1770,(R (R Z5869 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2666,Z7198,Z2666,Z2666⟩,Z3803⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2052,Z6777,Z2052,Z2052⟩,⟨(R u57 Z2946 57),Z7441,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4112 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4747 u76 76) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6904,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3386,(R Z7650 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),(R Z4889 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5751 u56 56) u120 120),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u121 Z2541 121),Z7082,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩,⟨⟨(R Z519 u27 27),(R Z5019 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1826,Z6359,Z1826,Z1826⟩,⟨Z2719,Z7244,Z2719,Z2719⟩,Z3861⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨(R u57 Z2097 57),Z6799,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3030 57),Z7479,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4211 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4775 u76 76) u86 86) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5629 u56 56) u96 96) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2402,Z6948,Z2402,Z2402⟩,⟨Z3445,(R Z7750 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1594 93),(R Z5790 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7122,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3677⟩,⟨⟨Z599,(R (R (R Z5039 u56 56) u78 78) u120 120),Z599,Z599⟩,⟨Z1920,Z6732,Z1920,Z1920⟩,⟨(R u62 Z2781 62),Z7300,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z5241 u86 86) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z2177 98),(R Z6829 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3117,Z7517,Z3117,Z3117⟩,(R (R (R Z4458 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4618 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u27 27),(R Z5301 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2252,Z6871,Z2252,Z2252⟩,⟨(R (R Z3258 u125 125) u128 128),Z7571,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4839 u76 76) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,(R (R Z5678 u100 100) u107 107),Z1196,Z1196⟩,⟨Z2451,Z7021,Z2451,Z2451⟩,⟨Z3508,Z7830,Z3508,Z3508⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u98 Z1755 98),Z5838,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2652,Z7167,Z2652,Z2652⟩,Z3760⟩,⟨⟨(R u7 Z716 7),(R (R Z5078 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2007 71),Z6757,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2875 u120 120),Z7409,(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4722 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R (R Z5370 u56 56) u90 90) u120 120),Z982,Z982⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6889,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3352,Z7614,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4869 u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1372 91),(R Z5721 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7064,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3564⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5004 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1787,Z5959,Z1787,Z1787⟩,⟨Z2675,Z7202,Z2675,Z2675⟩,Z3821⟩,⟨⟨Z754,(R Z5149 u84 84),Z754,Z754⟩,⟨Z2058,Z6782,Z2058,Z2058⟩,⟨(R u121 Z2956 121),(R Z7449 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4751 u76 76) u84 84) u86 86),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1088,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1088,Z1088⟩,⟨(R Z2347 u125 125),Z6911,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,(R Z7692 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z332 71),(R Z4897 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,⟨(R u121 Z2548 121),Z7090,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨Z550,(R (R Z5024 u78 78) u107 107),Z550,Z550⟩,⟨Z1836,Z6713,Z1836,Z1836⟩,⟨Z2744,(R Z7254 u28 28),Z2744,Z2744⟩,Z3866⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u121 Z2119 121),Z6805,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7490,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R (R Z4244 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z4783 u76 76) u86 86),Z159,Z159⟩,⟨(R u7 Z1148 7),(R (R (R Z5635 u56 56) u96 96) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2411,(R Z6961 u28 28),Z2411,Z2411⟩,⟨Z3452,(R Z7758 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4927 u78 78) u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1614,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1614,Z1614⟩,⟨Z2623,(R Z7132 u28 28),Z2623,Z2623⟩,Z3696⟩,⟨⟨(R Z625 u29 29),(R Z5046 u78 78),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1949 u34 34),Z6737,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2825,(R Z7322 u28 28),Z2825,Z2825⟩,(R (R Z3976 u76 76) u78 78)⟩,⟨⟨Z873,(R (R (R (R Z5255 u56 56) u86 86) u100 100) u120 120),Z873,Z873⟩,⟨Z2198,Z6837,Z2198,Z2198⟩,⟨(R (R Z3123 u122 122) u128 128),Z7521,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z943 u27 27),(R Z5309 u86 86),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2256,Z6876,Z2256,Z2256⟩,⟨Z3317,Z7584,Z3317,Z3317⟩⟩,⟨⟨Z267,(R (R Z4845 u76 76) u100 100),Z267,Z267⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5691 u100 100),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2459,Z7038,Z2459,Z2459⟩,⟨Z3517,Z7843,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4982 u78 78) u96 96) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u98 Z1759 98) u100 100),(R (R Z5851 u56 56) u120 120),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2658,Z7181,Z2658,Z2658⟩,Z3775⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2016 71),Z6761,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2938 57),Z7418,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4052 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4734 u76 76) u78 78) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z991 u28 28),(R Z5380 u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2310,Z6894,Z2310,Z2310⟩,⟨Z3359,Z7623,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4875 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1377 91),(R (R Z5729 u56 56) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7069,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3570⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z5009 u56 56) u78 78) u120 120),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6083,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2682,Z7211,Z2682,Z2682⟩,Z3825⟩,⟨⟨Z771,(R (R Z5159 u84 84) u107 107),Z771,Z771⟩,⟨(R (R Z2079 u100 100) u120 120),Z6788,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7459,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z4758 u76 76) u84 84),Z88,Z88⟩,⟨(R Z1097 u30 30),(R (R Z5594 u96 96) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u62 Z2358 62),Z6925,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z7714,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1562,(R (R Z5771 u56 56) u120 120),Z1562,Z1562⟩,⟨(R Z2581 u34 34),(R Z7097 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3651⟩,⟨⟨Z557,(R (R Z5028 u78 78) u107 107),Z557,Z557⟩,⟨Z1871,Z6717,Z1871,Z1871⟩,⟨Z2764,Z7274,Z2764,Z2764⟩,Z3875⟩,⟨⟨(R u1 Z817 1),(R (R Z5198 u86 86) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2136,Z6813,Z2136,Z2136⟩,⟨Z3071,Z7499,Z3071,Z3071⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z4792 u76 76) u90 90),Z163,Z163⟩,⟨(R u71 Z1163 71),(R Z5642 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2425,Z6978,Z2425,Z2425⟩,⟨Z3469,(R Z7763 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4932 u78 78) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1659,(R Z5810 u107 107),Z1659,Z1659⟩,⟨Z2633,Z7152,Z2633,Z2633⟩,Z3713⟩,⟨⟨Z653,(R Z5053 u78 78),Z653,Z653⟩,⟨(R (R Z1974 u110 110) u118 118),Z6742,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2850 u56 56),Z7379,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨Z882,(R (R (R Z5265 u56 56) u86 86) u120 120),Z882,Z882⟩,⟨Z2210,(R Z6843 u28 28),Z2210,Z2210⟩,⟨(R u62 Z3181 62),(R Z7529 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z961 91),(R (R Z5346 u90 90) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2260,Z6881,Z2260,Z2260⟩,⟨Z3322,(R Z7591 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z5702 u56 56) u100 100) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2475 u64 64),(R Z7043 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3528⟩,⟨⟨Z446,(R (R Z4987 u78 78) u96 96),Z446,Z446⟩,⟨(R (R u98 Z1764 98) u100 100),(R (R Z5860 u56 56) u120 120),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2662,(R Z7192 u28 28),Z2662,Z2662⟩,Z3789⟩,⟨⟨(R u71 Z739 71),(R (R Z5120 u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2022 71),(R Z6769 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2942 57),Z7432,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4742 u76 76) u78 78) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5391 u90 90),Z1046,Z1046⟩,⟨Z2321,Z6898,Z2321,Z2321⟩,⟨Z3378,(R Z7633 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z324 71),(R Z4884 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5740 u56 56) u120 120),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u57 Z2515 57),Z7077,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3613⟩,⟨⟨(R Z514 u27 27),(R Z5014 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1817 u107 107),Z6151,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,Z7222,Z2694,Z2694⟩,Z3854⟩,⟨⟨Z777,(R (R (R Z5169 u56 56) u84 84) u120 120),Z777,Z777⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R u57 Z3019 57),Z7471,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4771 u76 76) u86 86) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5614 u56 56) u96 96) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2365 62),Z6941,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3433,Z7727,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4911 u78 78) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R Z5783 u56 56) u120 120),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R Z2586 u34 34),Z7104,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3665⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1897,Z6724,Z1897,Z1897⟩,⟨(R (R Z2770 u118 118) u125 125),Z7287,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3879⟩,⟨⟨(R u65 Z840 65),(R (R Z5206 u86 86) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2161 u34 34),Z6818,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7510,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4422 u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4797 u76 76) u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R (R (R Z5651 u56 56) u96 96) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2431,Z6990,Z2431,Z2431⟩,⟨Z3489,Z7821,Z3489,Z3489⟩⟩,⟨⟨Z387,(R (R (R Z4939 u78 78) u90 90) u96 96),Z387,Z387⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2643,Z7156,Z2643,Z2643⟩,Z3725⟩,⟨⟨(R Z673 u30 30),(R (R Z5065 u84 84) u86 86),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u7 Z1986 7),Z6746,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,Z7398,Z2864,Z2864⟩,(R Z4010 u76 76)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z5274 u56 56) u86 86) u120 120),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2244,(R Z6847 u28 28),Z2244,Z2244⟩,⟨Z3211,Z7550,Z3211,Z3211⟩,(R (R Z4578 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26159 ok26159)
