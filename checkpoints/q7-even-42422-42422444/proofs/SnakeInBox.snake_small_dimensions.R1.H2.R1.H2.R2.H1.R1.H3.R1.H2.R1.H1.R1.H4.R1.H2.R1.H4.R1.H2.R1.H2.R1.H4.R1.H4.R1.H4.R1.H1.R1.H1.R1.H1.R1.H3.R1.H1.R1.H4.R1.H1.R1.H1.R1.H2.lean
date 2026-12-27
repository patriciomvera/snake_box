import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s15691 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 720658412878430230) (lf 155659) (lf 155659)) (lf 62126769446953) (lf 131407277777123) (lf 9060565078)) (node (node (lf 81605370723245044590002182) (lf 108864000294982) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 106115288670369) (lf 8523800631) (lf 819240)) (node (node (lf 18143619768341) (lf 7305631310497920057364) (lf 18143619768341) (lf 18143619768341)) (lf 5436465223) (lf 3424567) (lf 12885491776)) (node (lf 11476967587) (lf 48933972287513) (lf 3408255) (lf 9371900858127027437632))) (node (node (node (lf 1335435) (lf 882790198487318554) (lf 1335435) (lf 1335435)) (lf 34638307680279) (lf 1908841) (lf 12885426200)) (node (node (lf 1187857) (lf 936857583271673926) (lf 1187857) (lf 1187857)) (lf 14161633475) (lf 69826438225983) (lf 14227767340)) (node (node (lf 88521223397525) (lf 7231844337501482516506) (lf 88521223397525) (lf 88521223397525)) (lf 16040714439) (lf 3424597) (lf 14227783764)) (node (lf 56628540153895) (lf 69825498701911) (lf 126452897726488) (lf 7114244168))) (node (node (node (lf 13221601413) (lf 765702105733611556) (lf 13221601413) (lf 13221601413)) (lf 12953526455) (lf 69826572574827) (lf 123151745466392)) (node (node (lf 1543675923) (lf 5682263784414951669772) (lf 1543675923) (lf 1543675923)) (lf 98531217821735768159698950) (lf 3482023) (lf 5771952172)) (node (node (lf 10805829787) (lf 8560181053094384680996) (lf 10805829787) (lf 10805829787)) (lf 14698586323) (lf 3440993) (lf 126458467762266)) (node (lf 11745452195) (lf 53332690018385) (lf 7516520459) (lf 7517061206))) (node (node (node (lf 9664798854) (lf 972868788104658982) (lf 9664798854) (lf 9664798854)) (lf 17114341567) (lf 1657386792662138960) (lf 10469802012)) (node (node (lf 85771907383428) (lf 6051225687487578062860) (lf 85771907383428) (lf 85771907383428)) (lf 12175256455500754599946) (lf 3490073) (lf 126450951569452)) (node (node (lf 123705863954589) (lf 8560289140584953397286) (lf 123705863954589) (lf 123705863954589)) (lf 972894631594852500) (lf 3342703) (lf 17046683760)) (node (lf 4228243495) (lf 6913040483) (lf 1035927979182309430) (lf 972854494453497868)))) (node (node (node (node (lf 548899) (lf 792716006916489238) (lf 548899) (lf 548899)) (lf 105564995960976) (lf 131407277777063) (lf 123154362925152)) (node (node (lf 1433745) (lf 122058139828318) (lf 1433745) (lf 1433745)) (lf 106115221553312) (lf 2023607) (lf 105559827677224)) (node (node (lf 1261056275853262868) (lf 7969885233938512265236) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 6375989323) (lf 3227975) (lf 123158187999296)) (node (lf 12013854883) (lf 1794139) (lf 9059893259) (lf 981890278997311552))) (node (node (node (lf 1597603) (lf 1044919785072951322) (lf 1597603) (lf 1597603)) (lf 101717107957927) (lf 62129454243913) (lf 15033171992)) (node (node (lf 3288604689) (lf 1071965572093034566) (lf 3288604689) (lf 3288604689)) (lf 55531042054213) (lf 1720444884026638398) (lf 819244)) (node (node (lf 87971467575444) (lf 6493992592248802672672) (lf 87971467575444) (lf 87971467575444)) (lf 62127843434569) (lf 3408215) (lf 14227947604)) (node (lf 819750800901554310) (lf 123710025195727) (lf 9060057128) (lf 139646433361992))) (node (node (node (lf 1105927) (lf 891802895300214820) (lf 1105927) (lf 1105927)) (lf 12752142506) (lf 140203773452495) (lf 7517011992)) (node (node (lf 10403094675) (lf 6272559594774731063308) (lf 10403094675) (lf 10403094675)) (lf 126457663250566) (lf 3244301) (lf 116554004594732)) (node (node (lf 10671579287) (lf 8781650068370359042084) (lf 10671579287) (lf 10671579287)) (lf 981901281160872082) (lf 3391845) (lf 15033204832)) (node (lf 26941055131661) (lf 1585320401457315920) (lf 119852807585803) (lf 1035951067114553440))) (node (node (node (lf 352267) (lf 792727002032767018) (lf 352267) (lf 352267)) (lf 17114325175) (lf 811059) (lf 139648446742556)) (node (node (lf 116558702747780) (lf 6051252709085342334988) (lf 116558702747780) (lf 116558702747780)) (lf 14027415749) (lf 3162407) (lf 139646433361964)) (node (node (lf 123708011454621) (lf 999903583229689918) (lf 123708011454621) (lf 123708011454621)) (lf 52232775720983) (lf 3457393) (lf 954863184077553718)) (node (lf 12819243183) (lf 15504007331) (lf 1008911878707740736) (lf 720657313366802452)))) (node (node (node (node (lf 1204357) (lf 909809597228335126) (lf 1204357) (lf 1204357)) (lf 105564995960976) (lf 135805726941351) (lf 10469212184)) (node (node (lf 1695883) (lf 972881982244192318) (lf 1695883) (lf 1695883)) (lf 5033746499) (lf 16577798361) (lf 126450682888232)) (node (node (lf 14698127515) (lf 8191093041535610290198) (lf 14698127515) (lf 14698127515)) (lf 7449862223) (lf 3490121) (lf 12885819456)) (node (lf 55528357437477) (lf 122610245001371) (lf 1105944) (lf 1035933474525855808))) (node (node (node (lf 4630618117) (lf 101165808287776) (lf 4630618117) (lf 4630618117)) (lf 135802505339063) (lf 62129454227497) (lf 917528)) (node (node (lf 10805715085) (lf 972891877848842320) (lf 10805715085) (lf 10805715085)) (lf 14295801989) (lf 140204243271902) (lf 17046683692)) (node (node (lf 2214846491) (lf 8560036935707285307424) (lf 2214846491) (lf 2214846491)) (lf 12396716473473078771728) (lf 3391835) (lf 15033172054)) (node (lf 8486322024707295297670) (lf 140202833862815) (lf 105562176487464) (lf 1035944470044786772))) (node (node (node (lf 1122439) (lf 1044925282631090212) (lf 1122439) (lf 1122439)) (lf 532525) (lf 131407076245678) (lf 10469343260)) (node (node (lf 14161207443) (lf 7231790286609372577804) (lf 14161207443) (lf 14161207443)) (lf 57729259987013) (lf 3244303) (lf 1144030862041055276)) (node (node (lf 14966579351) (lf 909828290939273254) (lf 14966579351) (lf 14966579351)) (lf 1531270608053633044) (lf 3424615) (lf 15435874404)) (node (lf 26941055082509) (lf 123710025179297) (lf 1105992) (lf 666609719791747084))) (node (node (node (lf 1400971) (lf 101166882029616) (lf 1400971) (lf 1400971)) (lf 9371810785588483047582) (lf 2023603) (lf 6711246888)) (node (node (lf 84022336846697872777953286) (lf 828753600296828940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 13624713357) (lf 3326247) (lf 12214517814)) (node (node (lf 8265006124671624773776) (lf 8781650085962545086532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1777753) (lf 3506547) (lf 1035927977370370102)) (node (lf 16040452267) (lf 1603338648727093284) (lf 9060401224) (lf 101165002981396)))) (node (node (node (node (lf 1204359) (lf 1044917586049695766) (lf 1204359) (lf 1204359)) (lf 1499315) (lf 8781695141208057757862) (lf 360472)) (node (node (lf 1433759) (lf 972885280779075652) (lf 1433759) (lf 1433759)) (lf 15235326147) (lf 16510681272) (lf 139646433361960)) (node (node (lf 18143888236565) (lf 7969885235038023893014) (lf 18143888236565) (lf 18143888236565)) (lf 13893198023) (lf 3293521) (lf 819272)) (node (lf 11074289796) (lf 120410617757850) (lf 116557292929048) (lf 1144019866924957760))) (node (node (node (lf 10000343173) (lf 972865489569775648) (lf 10000343173) (lf 10000343173)) (lf 7010591510958326464662) (lf 61030076604459) (lf 7516782616)) (node (node (lf 14026940553) (lf 999917873659625560) (lf 14026940553) (lf 14026940553)) (lf 56630687899719) (lf 3227907) (lf 981890277923356716)) (node (node (lf 2080595991) (lf 7305703376888051138596) (lf 2080595991) (lf 2080595991)) (lf 123159329751184) (lf 3211615) (lf 917590)) (node (lf 57727649128485) (lf 1144037465621479582) (lf 123154362794024) (lf 119853881704534))) (node (node (node (lf 79174032212100) (lf 882796795557085222) (lf 79174032212100) (lf 79174032212100)) (lf 69823350956087) (lf 62129856913489) (lf 116558702215196)) (node (node (lf 1220629) (lf 7969660049559096819724) (lf 1220629) (lf 1220629)) (lf 48933703852101) (lf 3227925) (lf 119853881704492)) (node (node (lf 53330676293657) (lf 1071957877524906022) (lf 53330676293657) (lf 53330676293657)) (lf 117112149942421) (lf 3441003) (lf 15435956326)) (node (lf 4228259887) (lf 123709958062240) (lf 100064618414134) (lf 101164466110476))) (node (node (node (lf 9887652990688889487364) (lf 972874285662797872) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 4362477601) (lf 135255098540210) (lf 589864)) (node (node (lf 86871553228934) (lf 7305604288900155785236) (lf 86871553228934) (lf 86871553228934)) (lf 1712269) (lf 3244337) (lf 126456051843126)) (node (lf 2885984291) (lf 53332287348809) (lf 3219847) (lf 1144019866924679232)) (node (lf 1450033) (lf 57731273252903) (lf 123154362794070) (lf 972858892500008980))))) (node (node (node (node (node (lf 286731) (lf 738672811387944982) (lf 286731) (lf 286731)) (lf 91880723694654925561987088) (lf 128108608643239) (lf 9060614230)) (node (node (lf 1187979) (lf 111063023550538) (lf 1187979) (lf 1187979)) (lf 106115624272048) (lf 7986667575) (lf 917544)) (node (node (lf 48929945346069) (lf 7674566191972782178324) (lf 48929945346069) (lf 48929945346069)) (lf 6376005711) (lf 3350935) (lf 116561118134336)) (node (lf 12013838499) (lf 53332287234073) (lf 3441023) (lf 981890277923536960))) (node (node (node (lf 1597579) (lf 891797397742075930) (lf 1597579) (lf 1597579)) (lf 34638307581975) (lf 62129454243941) (lf 589848)) (node (node (lf 2214731789) (lf 972886380290703430) (lf 2214731789) (lf 2214731789)) (lf 15235375299) (lf 1720444884563640414) (lf 704556)) (node (node (lf 88521223397517) (lf 7305631313796454940698) (lf 88521223397517) (lf 88521223397517)) (lf 16040845519) (lf 3473749) (lf 119860995244116)) (node (lf 88858040197222780681601030) (lf 69825364451415) (lf 126453166161944) (lf 7516897352))) (node (node (node (lf 11074183301) (lf 792723703497883684) (lf 11074183301) (lf 11074183301)) (lf 12886417590) (lf 69826572574823) (lf 139646433148952)) (node (node (lf 3422724115) (lf 5903624713299868942348) (lf 3422724115) (lf 3422724115)) (lf 113263053914246) (lf 3514795) (lf 119852807815212)) (node (node (lf 10805829783) (lf 8560226089090658467876) (lf 10805829783) (lf 10805829783)) (lf 14295916739) (lf 3490145) (lf 14630600794)) (node (lf 95668988559498) (lf 53332690018337) (lf 1105964) (lf 1008926170010091610))) (node (node (node (lf 9664798852) (lf 999890385868931110) (lf 9664798852) (lf 9664798852)) (lf 140200686117039) (lf 1657386792662138928) (lf 126454307012636)) (node (node (lf 116558702747794) (lf 7231817308207136849932) (lf 116558702747794) (lf 116558702747794)) (lf 14698537163) (lf 3211553) (lf 126451354222636)) (node (node (lf 123708011454623) (lf 8781695105466144456742) (lf 123708011454623) (lf 123708011454623)) (lf 117112082825364) (lf 3375473) (lf 100062672257078)) (node (lf 7449468967) (lf 7181475939) (lf 100064618741814) (lf 1044912088491556876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 101165137199126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12886352046) (lf 135805324288167) (lf 126453166162020)) (node (node (lf 1695889) (lf 127555697967208) (lf 1695889) (lf 1695889)) (lf 1597507) (lf 17114783975) (lf 105560632983592)) (node (node (lf 1269787) (lf 8191327227616722354196) (lf 1269787) (lf 1269787)) (lf 7449731147) (lf 3260743) (lf 12885721152)) (node (lf 15235080355) (lf 52232909840411) (lf 9060401163) (lf 981890279399964736))) (node (node (node (lf 7158066364012550996100) (lf 738678308946083872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 101717107957911) (lf 62129454243881) (lf 819224)) (node (node (lf 5436088337) (lf 936859782294929482) (lf 5436088337) (lf 5436088337)) (lf 55531042021381) (lf 140204310388959) (lf 15435874348)) (node (node (lf 87971467575436) (lf 8560027928508030550048) (lf 87971467575436) (lf 87971467575436)) (lf 62128917192777) (lf 3424599) (lf 14227996756)) (node (lf 1035923583015338118) (lf 140202833862875) (lf 9328492584) (lf 1035944469373567060))) (node (node (node (lf 188423) (lf 936838891574001700) (lf 188423) (lf 188423)) (lf 12752142490) (lf 140203773452463) (lf 126451354222616)) (node (node (lf 14161191059) (lf 6493920523659648335884) (lf 14161191059) (lf 14161191059)) (lf 1035941177349128326) (lf 3326221) (lf 981901273039798316)) (node (node (lf 12819095707) (lf 828759099599880230) (lf 12819095707) (lf 12819095707)) (lf 1744981) (lf 3424613) (lf 15033253984)) (node (lf 3020251173) (lf 1585320401457315872) (lf 9060565036) (lf 9371981940512506298464))) (node (node (node (lf 614411) (lf 101166479376426) (lf 614411) (lf 614411)) (lf 17114325167) (lf 1666396739890462770) (lf 85769423978524)) (node (node (lf 30238650343447) (lf 7231844329804901122060) (lf 30238650343447) (lf 30238650343447)) (lf 1712331) (lf 3211559) (lf 105565330604086)) (node (node (lf 123708011454609) (lf 999907981276201030) (lf 123708011454609) (lf 123708011454609)) (lf 48934106488855) (lf 3482023) (lf 981884780365398070)) (node (lf 16040468655) (lf 57731139018789) (lf 105562176782400) (lf 738671711876317204)))) (node (node (node (node (lf 1335429) (lf 936831194992607254) (lf 1335429) (lf 1335429)) (lf 12886352016) (lf 131407143297191) (lf 2953117720)) (node (node (lf 1302663) (lf 891820487486259268) (lf 1302663) (lf 1302663)) (lf 13356277955) (lf 16577667257) (lf 126450683117608)) (node (node (lf 14698143899) (lf 828753600967917590) (lf 14698143899) (lf 14698143899)) (lf 14027448519) (lf 3195211) (lf 139650862661696)) (node (lf 11074289796) (lf 122060489244874) (lf 1138712) (lf 1035933474928508992))) (node (node (node (lf 4630683653) (lf 882793497022201888) (lf 4630683653) (lf 4630683653)) (lf 135802102669479) (lf 57731139051561) (lf 17046683672)) (node (node (lf 11879456909) (lf 999913475613114448) (lf 11879456909) (lf 11879456909)) (lf 116561454579844) (lf 140204243271870) (lf 981884780365135916)) (node (node (lf 2214846487) (lf 8560081971703559094304) (lf 2214846487) (lf 2214846487)) (lf 101553901350691461298454544) (lf 3440987) (lf 819286)) (node (lf 26940786663461) (lf 140202699612367) (lf 4832165899) (lf 9371981933915436531796))) (node (node (node (lf 1237127) (lf 765703205245239334) (lf 1237127) (lf 1237127)) (lf 532509) (lf 139654017433774) (lf 100066027552796)) (node (node (lf 12013756563) (lf 7305577262904345001996) (lf 12013756563) (lf 12013756563)) (lf 48933703852103) (lf 3260687) (lf 119852807929900)) (node (node (lf 14966841503) (lf 936849888703545382) (lf 14966841503) (lf 14966841503)) (lf 1531272257522401300) (lf 3457383) (lf 868452)) (node (lf 1433647) (lf 123710025113761) (lf 14228185172) (lf 738667313829806092))) (node (node (node (lf 1663115) (lf 882802293115224112) (lf 1663115) (lf 1663115)) (lf 1581121) (lf 1859795) (lf 7113900072)) (node (node (lf 84023517438318590189256710) (lf 7969669061156398088212) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1663117) (lf 3408169) (lf 119858981978166)) (node (node (lf 1008911880453079184) (lf 8781650092559614853200) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 53332287348821) (lf 3252619) (lf 105558888218688)) (node (lf 12819226791) (lf 1892455) (lf 123154362794056) (lf 882786899952435220)))) (node (node (node (node (lf 1335431) (lf 1071939183813967894) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 9076843046387410583718) (lf 4832198680)) (node (node (lf 1695903) (lf 999906878543347780) (lf 1695903) (lf 1695903)) (lf 13624729795) (lf 16510550200) (lf 12214255660)) (node (node (lf 18143888236557) (lf 8191327228716233981974) (lf 18143888236557) (lf 18143888236557)) (lf 14966972619) (lf 3342673) (lf 15435874376)) (node (lf 11074289796) (lf 1826911) (lf 9060401176) (lf 1144019866925006912))) (node (node (node (lf 11074084997) (lf 999887087334047776) (lf 11074084997) (lf 11074084997)) (lf 9076653869361651925158) (lf 1630363545429098570) (lf 116554004594712)) (node (node (lf 11879587985) (lf 1071975467697684568) (lf 11879587985) (lf 11879587985)) (lf 98530627489893313900199942) (lf 3260675) (lf 105559827677228)) (node (node (lf 4228112411) (lf 8560081973902582349860) (lf 4228112411) (lf 4228112411)) (lf 5839167571) (lf 3318163) (lf 17046683734)) (node (lf 1333122667058085924) (lf 1144037465621381278) (lf 9328951336) (lf 123152013983830))) (node (node (node (lf 79174032212100) (lf 891803994811842598) (lf 79174032212100) (lf 79174032212100)) (lf 12953575607) (lf 62129856913457) (lf 10469687324)) (node (node (lf 46731190542357) (lf 8191020978444014092300) (lf 46731190542357) (lf 46731190542357)) (lf 57729796874309) (lf 3211543) (lf 119854284357676)) (node (node (lf 87046200935750735069642768) (lf 7674737338654227218470) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 119311307415701) (lf 3457387) (lf 139653412798566)) (node (lf 7449485359) (lf 123709957996704) (lf 100064618528822) (lf 882782501905924108))) (node (node (node (lf 10537279629) (lf 1044931879700856880) (lf 10537279629) (lf 10537279629)) (lf 106115691389105) (lf 2023543) (lf 14227767336)) (node (node (lf 100065692762246) (lf 7674539170375017906196) (lf 100065692762246) (lf 100065692762246)) (lf 1613965) (lf 3309873) (lf 12214681654)) (node (lf 2886000675) (lf 53332287348761) (lf 3416479) (lf 8043735284817523802176)) (node (lf 35737416605737) (lf 61029808136231) (lf 9060515926) (lf 999880490264281108))))) (node (node (node (node (node (lf 548875) (lf 747680010642702358) (lf 548875) (lf 548875)) (lf 91882494582086001678942224) (lf 135805726957799) (lf 123154362826848)) (node (node (lf 1187975) (lf 114361558433872) (lf 1187975) (lf 1187975)) (lf 106115624272032) (lf 2089207) (lf 17046683688)) (node (node (lf 48930482233367) (lf 7969732111551181389844) (lf 48930482233367) (lf 48930482233367)) (lf 7449747535) (lf 3195205) (lf 12885606464)) (node (lf 15235063971) (lf 15101272277) (lf 3473791) (lf 1035933474257289280))) (node (node (node (lf 1335443) (lf 936833394015862810) (lf 1335443) (lf 1335443)) (lf 11437512784544503578662) (lf 57731273498697) (lf 14227767320)) (node (node (lf 3288473613) (lf 999907978054975558) (lf 3288473613) (lf 3288473613)) (lf 1613893) (lf 1720444884563640382) (lf 14630469676)) (node (node (lf 88521223348365) (lf 7674566195271317061658) (lf 88521223348365) (lf 88521223348365)) (lf 1712209) (lf 3490133) (lf 14227898452)) (node (lf 88859811084653856798556166) (lf 105785658228184424395685918) (lf 9060614168) (lf 126451354222664))) (node (node (node (lf 13221666949) (lf 101166076723236) (lf 13221666949) (lf 13221666949)) (lf 12819259547) (lf 69826438324327) (lf 1144037459110920216)) (node (node (lf 1812127763) (lf 6051198665889813790732) (lf 1812127763) (lf 1812127763)) (lf 1035941177349128326) (lf 3178765) (lf 7114129452)) (node (node (lf 12819112095) (lf 8191327236412815376420) (lf 12819112095) (lf 12819112095)) (lf 14698569923) (lf 3514795) (lf 14630649946)) (node (lf 26941055131685) (lf 53332689952801) (lf 9060401196) (lf 1144034160576069722))) (node (node (node (lf 106507) (lf 1044926382142717990) (lf 106507) (lf 106507)) (lf 12819292335) (lf 1657386792259289136) (lf 10469851164)) (node (node (lf 116558232961156) (lf 7305604284502109274124) (lf 116558232961156) (lf 116558232961156)) (lf 14698504387) (lf 3244321) (lf 7517061164)) (node (node (lf 106113677893777) (lf 8191327243009885143088) (lf 106113677893777) (lf 106113677893777)) (lf 118761551593620) (lf 3408241) (lf 100063074910262)) (node (lf 11879702699) (lf 7181492323) (lf 105562176553024) (lf 1071933686255829004)))) (node (node (node (node (lf 1106053) (lf 882787999464062998) (lf 1106053) (lf 1106053)) (lf 11879694480) (lf 128108608413863) (lf 126453166194790)) (node (node (lf 1302667) (lf 130854232850542) (lf 1302667) (lf 1302667)) (lf 4765294659) (lf 17114783927) (lf 119852807815208)) (node (node (lf 10671595675) (lf 7969714098252183502870) (lf 10671595675) (lf 10671595675)) (lf 6375989319) (lf 3293511) (lf 126456722931776)) (node (lf 12013887651) (lf 1558297154224275482) (lf 9060024344) (lf 9371927879724791709760))) (node (node (node (lf 1409392645) (lf 747685508200841248) (lf 1409392645) (lf 1409392645)) (lf 105015777091751) (lf 57731273269289) (lf 15435874328)) (node (node (lf 5436219409) (lf 972888579313958986) (lf 5436219409) (lf 5436219409)) (lf 11953940559313576148996) (lf 140204310257855) (lf 868396)) (node (node (lf 86321998758028) (lf 6494001599448057430048) (lf 86321998758028) (lf 86321998758028)) (lf 12396644407632502259728) (lf 3490135) (lf 139652204838996)) (node (lf 1035927981061849222) (lf 123710025195679) (lf 1105960) (lf 116555346788436))) (node (node (node (lf 319495) (lf 972867688593031204) (lf 319495) (lf 319495)) (lf 12752076954) (lf 139654017630414) (lf 85764860084252)) (node (node (lf 10403111059) (lf 828743704692031500) (lf 10403111059) (lf 10403111059)) (lf 44535120453701) (lf 3162383) (lf 116555346772012)) (node (node (lf 14966579355) (lf 882806693175001126) (lf 14966579355) (lf 14966579355)) (lf 1531272257522516036) (lf 3457381) (lf 15033303136)) (node (lf 24741897609229) (lf 1585320401054597152) (lf 12214919222) (lf 1144037459111051360))) (node (node (node (lf 1155211) (lf 891806193835098154) (lf 1155211) (lf 1155211)) (lf 17114325151) (lf 2023651) (lf 360488)) (node (node (lf 47830836387863) (lf 7305631306099873546252) (lf 47830836387863) (lf 47830836387863)) (lf 14027415693) (lf 3227943) (lf 12214403126)) (node (node (lf 864779649745649808) (lf 999917876880851032) (lf 864779649745649808) (lf 864779649745649808)) (lf 52232641372183) (lf 3359091) (lf 100062269718582)) (node (lf 11745452199) (lf 1603338648727339076) (lf 1035933476472012864) (lf 747678911131074580)))) (node (node (node (node (lf 1597573) (lf 972859992011636758) (lf 1597573) (lf 1597573)) (lf 1466419) (lf 9076870068535266394310) (lf 327704)) (node (node (lf 1433735) (lf 909834885995774020) (lf 1433735) (lf 1433735)) (lf 13624713411) (lf 15638143161) (lf 7517012008)) (node (node (lf 8043492070650799079562) (lf 972878684648833046) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14966989007) (lf 3178833) (lf 704584)) (node (lf 1351842) (lf 122060489244826) (lf 100064618266648) (lf 9371981922920320254016))) (node (node (node (lf 4630814725) (lf 891800696276959264) (lf 4630814725) (lf 4630814725)) (lf 105015642841255) (lf 62129453998121) (lf 116553870278680)) (node (node (lf 10805715081) (lf 1044949471886901328) (lf 10805715081) (lf 10805715081)) (lf 47834058006599) (lf 140204243140798) (lf 100062672109612)) (node (node (lf 4228128799) (lf 8191327234213792120864) (lf 4228128799) (lf 4228128799)) (lf 15101206735) (lf 3473755) (lf 15435874390)) (node (lf 57727112241189) (lf 1144037465621479630) (lf 9328721960) (lf 1144030862041235540))) (node (node (node (lf 1368199) (lf 792724803009511462) (lf 1368199) (lf 1368199)) (lf 368669) (lf 1144045712428351662) (lf 105563585773596)) (node (node (lf 14161240211) (lf 7453151215494289850380) (lf 14161240211) (lf 14161240211)) (lf 57729796874311) (lf 3293455) (lf 7114244140)) (node (node (lf 1318945) (lf 999900283486847014) (lf 1318945) (lf 1318945)) (lf 119311307530437) (lf 3359083) (lf 917604)) (node (lf 3288719403) (lf 123709622460577) (lf 1106006) (lf 765688911594078220))) (node (node (node (lf 80999653353768227677749252) (lf 891809492369981488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 4362592305) (lf 1859763) (lf 12214255656)) (node (node (lf 84023517546408279781031942) (lf 6051225691885624573972) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1712325) (lf 3195179) (lf 123157516910646)) (node (node (lf 1335331) (lf 8781695136252470034526) (lf 1335331) (lf 1335331)) (lf 48934106603593) (lf 3449251) (lf 105560230395968)) (node (lf 16040452263) (lf 61029942616135) (lf 126453166161992) (lf 891794099207192596)))) (node (node (node (node (lf 1597575) (lf 747682209665957914) (lf 1597575) (lf 1597575)) (lf 1466515) (lf 9076870068535266164902) (lf 5771722776)) (node (node (lf 1695919) (lf 1044942874817134660) (lf 1695919) (lf 1695919)) (lf 14161600707) (lf 15571026104) (lf 12885426220)) (node (node (lf 15944730714125) (lf 8560289131788860375062) (lf 15944730714125) (lf 15944730714125)) (lf 16040714443) (lf 3375445) (lf 917576)) (node (lf 1351812) (lf 53332690034775) (lf 123154362794008) (lf 116554004594760))) (node (node (node (lf 13221568645) (lf 1044923083607834656) (lf 13221568645) (lf 13221568645)) (lf 9076653869361651826838) (lf 1630363545429098538) (lf 116555346771992)) (node (node (lf 14027071633) (lf 1044957168468295774) (lf 14027071633) (lf 14027071633)) (lf 98531217785703672605851654) (lf 3318163) (lf 105560230330412)) (node (node (lf 4228112407) (lf 7969849213937586257956) (lf 4228112407) (lf 4228112407)) (lf 6107603027) (lf 3342687) (lf 123159932829786)) (node (lf 1400875) (lf 1144036915530023070) (lf 126453166161960) (lf 139646433263702))) (node (node (node (lf 79174032212100) (lf 909818393321357350) (lf 79174032212100) (lf 79174032212100)) (lf 12953575599) (lf 62129856716849) (lf 119857237147676)) (node (node (lf 83418980732527781374738436) (lf 8559955859918876213260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12101532535098123534404) (lf 3227927) (lf 1144034160575987756)) (node (node (lf 87046201075363972919787536) (lf 7969885243834116915238) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 118761551708356) (lf 3285391) (lf 917610)) (node (lf 3154468903) (lf 123709555343520) (lf 1008906381149601846) (lf 891789701160681484))) (node (node (node (lf 10537246853) (lf 104465953783870) (lf 10537246853) (lf 10537246853)) (lf 106115691389089) (lf 8523800679) (lf 704552)) (node (node (lf 100066162565254) (lf 6051252713483388846100) (lf 100066162565254) (lf 100066162565254)) (lf 114362766885004) (lf 3326257) (lf 12214730806)) (node (lf 3422904355) (lf 48934106505241) (lf 3359103) (lf 954868681233039424)) (node (lf 62125695672361) (lf 108203214782563847118798918) (lf 126452897726550) (lf 1044916486538067988))))) (node (node (node (node (node (lf 548883) (lf 765694409152217110) (lf 548883) (lf 548883)) (lf 91882494649641645491159056) (lf 131407277777095) (lf 1035951068658057312)) (node (node (lf 1302673) (lf 118759604944984) (lf 1302673) (lf 1302673)) (lf 106115624206496) (lf 2023655) (lf 981890277923356712)) (node (node (lf 48930482233365) (lf 7969876226739257507860) (lf 48930482233365) (lf 48930482233365)) (lf 5302214727) (lf 3162439) (lf 119859653066816)) (node (lf 11476983971) (lf 15034163412) (lf 3506559) (lf 105560230510656))) (node (node (node (lf 1597587) (lf 972862191034892314) (lf 1597587) (lf 1597587)) (lf 105015777091763) (lf 57731273498665) (lf 704536)) (node (node (lf 5435957261) (lf 1044943974328762438) (lf 5435957261) (lf 5435957261)) (lf 55531042021443) (lf 1720444884563509310) (lf 15033172012)) (node (node (lf 720662262378037388) (lf 6125057710773940551712) (lf 720662262378037388) (lf 720662262378037388)) (lf 53331750412361) (lf 3359063) (lf 126458065109076)) (node (lf 100617059360931) (lf 105785658223678075989245982) (lf 10470088732) (lf 139646433312840))) (node (node (node (lf 13221798021) (lf 882795696045457444) (lf 13221798021) (lf 13221798021)) (lf 12819194011) (lf 110621361574202983892762670) (lf 126450683117592)) (node (node (lf 10134659219) (lf 6124985642184786214924) (lf 10134659219) (lf 10134659219)) (lf 126457193447558) (lf 3195149) (lf 139646433034284)) (node (node (lf 14966595743) (lf 8781623046772594769956) (lf 14966595743) (lf 14966595743)) (lf 14698569875) (lf 3375461) (lf 139652607492186)) (node (lf 3288703019) (lf 53332287299617) (lf 119852807585799) (lf 1144037459110953056))) (node (node (node (lf 221195) (lf 1071947979906990118) (lf 221195) (lf 221195)) (lf 12819292319) (lf 811091) (lf 10469900316)) (node (node (lf 954848892909928580) (lf 7674539165976971395084) (lf 954848892909928580) (lf 954848892909928580)) (lf 981897982089117834) (lf 3277089) (lf 139646433312812)) (node (node (lf 123705863938193) (lf 8781650074967428808752) (lf 123705863938193) (lf 123705863938193)) (lf 52232775721031) (lf 3441009) (lf 954863183674900534)) (node (lf 11879702695) (lf 15504007363) (lf 105562176667712) (lf 675621317093015572)))) (node (node (node (node (lf 1138821) (lf 891795198718820374) (lf 1138821) (lf 1138821)) (lf 105564995960976) (lf 131407143526567) (lf 139647037456490)) (node (node (lf 1433739) (lf 891817188951375934) (lf 1433739) (lf 1433739)) (lf 5033730115) (lf 16577781943) (lf 6711476264)) (node (node (lf 10537361555) (lf 6493992586751244533782) (lf 10537361555) (lf 10537361555)) (lf 7449731143) (lf 3342663) (lf 12885770304)) (node (lf 15235113123) (lf 1558295504352788506) (lf 9060057112) (lf 105560633278528))) (node (node (node (lf 2483134469) (lf 792721504474628128) (lf 2483134469) (lf 2483134469)) (lf 105015777091735) (lf 62129454227529) (lf 868376)) (node (node (lf 9731940489) (lf 1044946173352017994) (lf 9731940489) (lf 9731940489)) (lf 14295802051) (lf 140203773386943) (lf 917548)) (node (node (lf 87971467526284) (lf 828753601639006240) (lf 87971467526284) (lf 87971467526284)) (lf 12396716465226540187664) (lf 3359067) (lf 14630469718)) (node (lf 1035927981531652230) (lf 140202833862863) (lf 100064618266664) (lf 116555749441620))) (node (node (node (lf 581639) (lf 999889286357303332) (lf 581639) (lf 581639)) (lf 11946770586) (lf 139654017630382) (lf 10469310492)) (node (node (lf 12013723795) (lf 7010429357724455305228) (lf 12013723795) (lf 12013723795)) (lf 48933166964805) (lf 3211535) (lf 116555749425196)) (node (node (lf 12819095703) (lf 891813892429758502) (lf 12819095703) (lf 12819095703)) (lf 1531272257522515988) (lf 3506533) (lf 139653010145376)) (node (lf 3288703013) (lf 123710025179345) (lf 12886007872) (lf 139646433362026))) (node (node (node (lf 1269899) (lf 936842190108885034) (lf 1269899) (lf 1269899)) (lf 140200551833759) (lf 2023635) (lf 116553870049320)) (node (node (lf 47832447000599) (lf 7674566187574735667212) (lf 47832447000599) (lf 47832447000599)) (lf 1663173) (lf 3309863) (lf 116560447045686)) (node (node (lf 1008894837821505680) (lf 1071978769453793374) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 103367511432038939215151126) (lf 3391859) (lf 981884781439172662)) (node (lf 12819226795) (lf 1603338648727339044) (lf 105562176880704) (lf 792714907404861460)))) (node (node (node (node (lf 1138823) (lf 999881589775908886) (lf 1138823) (lf 1138823)) (lf 1378131176212152338) (lf 9076870068535266394278) (lf 4832165912)) (node (node (lf 1695879) (lf 936856483760046148) (lf 1695879) (lf 1695879)) (lf 14161584323) (lf 16510681304) (lf 139646433312808)) (node (node (lf 1286173) (lf 999900282413105174) (lf 1286173) (lf 1286173)) (lf 16040730831) (lf 3244369) (lf 14630469704)) (node (lf 11074289796) (lf 122060489179290) (lf 9060286488) (lf 105560633327680))) (node (node (node (lf 9463472261) (lf 936836692550746144) (lf 9463472261) (lf 9463472261)) (lf 105015642742935) (lf 1908966) (lf 7114129432)) (node (node (lf 11879456905) (lf 1071971069651173456) (lf 11879456905) (lf 11879456905)) (lf 56630151028807) (lf 140203706269886) (lf 100063074762796)) (node (node (lf 6375612447) (lf 828753601907441700) (lf 6375612447) (lf 6375612447)) (lf 15101206673) (lf 3490139) (lf 868438)) (node (lf 57727649128487) (lf 1008928926708908190) (lf 9060401192) (lf 119853479051350))) (node (node (node (lf 1630343) (lf 101166210940966) (lf 1630343) (lf 1630343)) (lf 1564735) (lf 1144045712428351662) (lf 10469572636)) (node (node (lf 7748434236364146507923) (lf 7674512144379207122956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 57730333745223) (lf 3326223) (lf 7516897324)) (node (node (lf 53328528777241) (lf 1044936279760633894) (lf 53328528777241) (lf 53328528777241)) (lf 119311307530389) (lf 3391851) (lf 17046683748)) (node (lf 3288719399) (lf 123709958062288) (lf 864791193073483830) (lf 792710509358350348))) (node (node (node (lf 9887580933094851559428) (lf 936845488643768368) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 35738356162593) (lf 1728691) (lf 12885426216)) (node (node (lf 819742003734659206) (lf 7231817312605183361044) (lf 819742003734659206) (lf 819742003734659206)) (lf 14027366541) (lf 3178801) (lf 12214632502)) (node (lf 2617548835) (lf 48934106603545) (lf 3187075) (lf 105560633049152)) (node (lf 16040583343) (lf 61029942616103) (lf 116557292945492) (lf 936830095480979476)))) (node (node (node (node (lf 1204363) (lf 101165405634586) (lf 1204363) (lf 1204363)) (lf 1499191) (lf 9076870067985174806694) (lf 12214255640)) (node (node (lf 7600842271574581133446) (lf 909835985507401798) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 15235342531) (lf 2089087) (lf 589868)) (node (node (lf 18143888187405) (lf 6051252716781923729434) (lf 18143888187405) (lf 18143888187405)) (lf 14966972615) (lf 3391829) (lf 17046683720)) (node (lf 30239724216359) (lf 69825498701915) (lf 9060515864) (lf 126450683002952))) (node (node (node (lf 10000375941) (lf 747687707224096804) (lf 10000375941) (lf 10000375941)) (lf 9076653868811560468630) (lf 62129856929895) (lf 116555749425176)) (node (node (lf 14027202705) (lf 5534689831825006821388) (lf 14027202705) (lf 14027202705)) (lf 98531217821735768226848774) (lf 3350935) (lf 105560632983596)) (node (node (lf 6375596055) (lf 8560172045895129923620) (lf 6375596055) (lf 6375596055)) (lf 6107619411) (lf 3375457) (lf 14630551642)) (node (lf 10994466657705893576714) (lf 1843297) (lf 7516520455) (lf 126451354222678))) (node (node (node (lf 9195012228) (lf 936839991085629478) (lf 9195012228) (lf 9195012228)) (lf 12953575583) (lf 62129454063665) (lf 123155772080156)) (node (node (lf 117108525670533) (lf 8781316788803793485836) (lf 117108525670533) (lf 117108525670533)) (lf 1663051) (lf 3277079) (lf 7517012012)) (node (node (lf 106113677910173) (lf 8191327237512327004198) (lf 106113677910173) (lf 106113677910173)) (lf 118761551708308) (lf 3309935) (lf 17046683754)) (node (lf 7449468971) (lf 1859683) (lf 1035927978913873974) (lf 936825697434468364))) (node (node (node (lf 702640716170477700) (lf 107764488667204) (lf 702640716170477700) (lf 702640716170477700)) (lf 106115691323553) (lf 8523800663) (lf 15033172008)) (node (node (lf 819742003734659206) (lf 7231844334202947633172) (lf 819742003734659206) (lf 819742003734659206)) (lf 5436465227) (lf 3277107) (lf 139650191573046)) (node (lf 11208532131) (lf 53332287332425) (lf 3383707) (lf 954868681635692608)) (node (lf 62126769446957) (lf 108203214782563847118798886) (lf 126453166162006) (lf 1071938084302340116))))))
set_option maxRecDepth 524288 in
private def p15691 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4b2473c11f0232239a4b7c44112dd28b60f68187035506360c6818f08f128ae23c818f049d28a60bf81aa87870f0c1e388b29153051404f47ff8176051c04f47e586420b2203ac04b00d610e43f288a910ce1ffc052802d03920a440bd80c100e914c6298838c944f090c24d4a25864212c2511c07103de027a4dbc04b136d06fe023802a82f305e40e681be861f0c3c1fa82bc9443027404580590355287e22e8206941f052406680fe84270c64507420b842602241054a1d84b60864124457b8af60a2250dca19074214743bf84a28af715ec1ee43e187c20fba50cc33b06e60d3a074c33b01d1285e1b983a113ae28561e585218a86161a074c37313ae0d3c290858281c703a400880e2942707bc1384a1186820d72507c29b059528362a2855894170d041af44678a3e15241f68467069928261a08362940f05a41424a0582220e5206fc0df06c5280e1a083929403059c0b0809e871f0cf41c74003809a143428484ef09a2000c0d2430b80d60c2c26649ff80da02c404f49fd85260b0a4fdc1e904f627a24fcc06f075e0eac04f8019022903c609e822301e127d61498570853f0a7c14e847884ff07a405d827f041127ce27681a293d302fc10849e7802226024c9c1eb0419262e10c824e8aff097c04f457b83d2054c4fa457582a615d2271c15b00ee131c271457985320aca2bbc1a500120af22bac1f7131515ce18f82c889b313642644571863e0b0a2b5c4cd0af5158614682bc8abf12bc0fb827085330a6414b8478847b00e44c04239847211c411e455d80ca27ca0cec04d0339156e18189e68aab07644f440c583c203122a8c0431325134e09984d280bb015c02e41938086064a0d1c04d034501e60328078857b013c15e42bb809e0aea160c04f05810afe02782be834b01340d240f3809603ca078c04b01e10b8603582e080ef019403b454b8aea1542295c5750a5514062ba85008a8b15d42a544d98ae61362266c5770999150e2a285428a6f151429b452d8a8a14b2292c5450a4914462a285108aa715ac2ad454d8ad6154a29ec56b0a9914ee2bf85548a07140c2b0451b8a0614f2282c5030a3513fe29d855e842f157410b44e78aba139a25dc5790a0911ae2b8846a842f13fc10b400b8976002a4eec05513b9268e03889a2933b01c44ce497980ae25e20d4c055035106c602a81b0835b01540d641ab80aa06aa0d7c055035d070e03881c281fb014c07e40ff80a603fa07dc05301f503e602980f881ab01bc06a411580de0452163c057058d0b2602b82c8931f0a6c4c7497780aa25da07bc14300a603da03fc06d00fd080e0ec80a904ee080a4fbc14707a205ba165c057059526d61d086d289a7030408080f08103134c0404037806e01444da49838076261a25cc03b13050186043809300c101d600584b900e927d605f8315013d12e625c84c880b3006c009805893e7131403c49f1816e27be028806080c700f403149ed88ba0cba289c5790a2527ae03881e5013d26de04089b701e50b9e03982e6827701540f3809e818b04ec03380c5044603d22bdc515065d135e26b8080897315cc25c44cd899a02020cec19d034915be2bd856f08d527a613b820693cf0f1419949e580a6054407c450f8a06143a262c4c5010106060c08192899f133c04049bf82fe26fa4f1c33f073a0e324f0c39d0f8d06fe03481be897f12fc28d49df8c5e1ca406d866493bb079c0d445318b0215ec29844d589aa02024edc52d0a8a161a28fc57b0a3d27660b4828693af11fc1d084a6824b02c409249d5801e26524e9c317013d271605789c49377014c0a789ba93a300ec4ca49cf80a202e403044ed8ae613b202fc0510072017a07ac04b010226dc07a44c78af2131a4e6c9b90409272e3bf85468adb11ac2b6854689eb13ac2bc84f4939305a414449c3809a270a4e3c08100ee1316266857709892716036803700fd1b8e22086e2897f020425f84d689a3134404045098ae614224e1c17b0349270601d898089f713ec04044dd8ae613724dbc4dd0ae6134227dc4d309be03c225ec4bd09f504960368125136d26fe0f98055045a06a2283c5770a0d03de06380f68adb15fc2b6498d80e62632277c4bd09dd26f62c085578af6155a4ddc22f01ed06762778081097a13520cac195002606724dcc08109ee15dc26649b7807e01fa2b4c35b01c913062608568936b02bc02e418b8312062c23c49b38912090424d46df84021b7a4d8c481094d14862ba852089c3121425944c3898613824d7c37d102926b628e852f8afe14ba4d5c16907b926a628e85278afe149a4d3c24b049a086c0e149a580f6059c09549a3831e07c40e149a182ca01ec095499f89060dec077836e933b07b40e1457d894611842be857f0ac5266e1ba833b06992666125824f00e206040f781c2932f0984125499580a2017a4c9c0e1004a0662274c4e90aee13da4c8c08b013605ba161c0570585137e2ae84de830b024404b802a8307060c0c28478931f015c18c82c2931b0c6c173498b8646027a4c4c0cb0691261e05a8980930b121424d498380a202dc02e498180a201724bfc0bb12fb0a04108497b865a0ee628385770a290ed61dc809b07690b1602883130589016e02880b900b525e618982c28a9315ec2a4477f8afe15f206ac0d502291b3e3bf82510d9d25de0c381ed0361) (q (ReplayFast.packedGroup 6 0x8343ed806b060e0fcc43980a311cb06cc53048bb890a125a3fdc05500a2075c0ea88528c0707240e888408bcf180c2f381ff0b8918160288057114a22e4167889b05a60bd445945ed8402165c02b80510bda0f3c44488a5092a22f416886048c0f07242ae46058bd6226a2f6c5970bda181430382cd00a21fec2f5887e8ff701442f584951139181e2f680510b2e221430284951169181602882d505a217ac44b45ed8b2e015c02888a10bda0b6c2f588928bdb014402b8881092a229a2f5c35b14dd179600e800d0565175e02b805512ba22ec4ad45978b2e015c02887f48b2f01443fd820100a2014c3f387f10bae1fa42ef87f9079e1fdc24a85968bbf04142edc36b0b35175e1e883d30a171fe416987f689bf142c28484df09a2000407945b994ee2282236c2d1112d107630288648833107423684188b5b024c2c8c08502e5150e09988be81bb047c06e44d989b2248c08e88ec89b3047c08c88e4895b09f40b944ab80aa01444308053102a1234255848b095a176c2ef8890885b150c1e540dd80ee136406e42018126021402885ad0402164421684950b72175c0b985dd059a21fc1ad85e313d1177624a8a688baf015c028888100a2007400682cd056621fa2e6ca810bb916e60498591010a05cc100842d092a01442f288308b2f015c02887fd05aa1fd2216c5d101261644042859702e616b404b805700aa014c2e68917077617642f585b101de175c216841b083a11d4257823e8b63015c029805110320b54407442d812602140b985b1085a16e42ec442d812602140b985d902b217ac21686068bb3015c028883d05aa20d2216c05700a210b22d8c05700a216c42f385ed085b10b415c88a68b2f16b44f485968b5f121424c45918b2208e6100805500a616bc24a85d904b608e22f8c05700a21fd416687f28bc7014453d45d98b5e178c2ec8a850be1178e10085af092a16b453f832b0c06178c542c0ef04021254541c05300a2202a53fc5dd14fe17e2540c32b0bc529fe029805101de202a2d7c5e90b5d177e11185de8bd3122412084988b5f08042d6805300a217442f485ef05aa20642d780530bde014416a8819059a227402a8865003a003400d8199056621441ad81b30ffa21ec0808281107917be02b805500a2003400d885b114e17bc536c1b514d7066442445ef80a2015c02985af101d173602b80510b9a22922f4c5ad00a2126448b8a6b0b9b0b5445e420184022554049808500a222e454085cd02e6179441c45cd80a6014440a89b30b5e26cc02a805110c2014c40a800d0036066442681b310f209ec44882230b99080602889550b5a021402a8053001a006c5328a8114da08044d9881510c216bc0cc884d036621e413d821193261382100c9e9012602140b98051107202542dc85ef0bd20844304820110f117be19581590bdd299602888b893d3167419585a49177015c02a8051102f0b4c42d45f3836621e22edc05700a222ec1fd88a28b5b176c2d685f312aa163402888b100aa01444308095001a006c4f488168be7176c049808502e616b404a8051001a006c0cc85f312aa299445888390b7206cc4f4887894cb0144426496b9012040c3f745f38be6015402888608bb716b402a80510bb6255443045db8bb625564aa85f38be617e41c185f08be70dec1be85f292ab16742cb83790b35245e04b809314fd176e2ed82410b5a014c028800d003620542d78a65102f21e40d98199109917f602b805300a222e440b836b1149176e2d68a8100a6015c02a896d12d6245c4aa836b0936121c24485fd0bb606842db4a81812e024c24d8a7f890a0eea53dca7b0fe2014c0288a7d8202202a53dc051106129e640981010fed29be00c800d01c929b604b8093077516e62dc81590b6129ae02b896a8c0b06cc43d45d78bba05642eb45e58be6165c0ac85e48bd717e40ac85e68b5b29ac24a85ad048217ac53b805300a216bc40945eb94d6125453b800d0036066453645ad812e02142d68a6f0bd6181419c859700a222d4219859e8c0b01440ac85f314ee181445a4a77812e021419c45eb812e02142f2833900a217ac45a4a6f812602140b98097067229ba2f5c4330bd51816219860494eb0254042821094e7098414345a78b4e1642538c05500a609a410c823e94df014441b4a6d80a229b4425805500a206d442f4a6d80a222d22d0c5a10b2e0ae42cd45af8b1a16dc07785ae94d7025c042805106722212534c05700a22202533c00d0036066229fc3c90a4e14fa532c095010a0832531c013035129860eb819c8293052407c41e382ee078c0d24a5f86ba039252ec03d1329296e19082ca94b312342594a57831606a2437c1c9038621ba26ac04b027e13522a9ca0107b514d62a985348e4b03e411f45d38c56198406d87248b4f169c06d85d294ab01540d58021013d294e24584b094a3122421b8496949f0aa41f6c3e307d9159e2a28566948b0e745224a4d80e601b4011800f05660bf2525c19107e1292606c834e948f121c24c4a4581de245a521c77f094911ae2358a418a4a0d3251fc0e5025928d6036806f146928f647e811b118928ee0c88a3987c60fba51bc07300de0eac1cb4a3582d204aa518c07300de28c24d4c48301de0ddc06d836f13520d3a519c06d00de04aa518c341073128be200847881ef01b4037812b01ee) (ReplayFast.packedGroup 6 0x5740ad8273022e046413889f9103d067e028805510ae067c2c642c180a2014c405813300aa215c02484e509a2056c0f081dd023221f42fb886a81eb29dc07a807500a20f541e9888711120d9c2cd40f580a2014c40580751062177c2cd888706da0f3c44440dd84a20812062c1690b4d028e1df80dc80eb015c028803100a6220440780c100ea031441a8101026603cc26e84e5061203d445082c1014617b2160c3bf00a2015c029880f026604040ad811f0bd903d61df805100ae014c40781330182040407984dd09ca021400680ab02b6045c08f807f0fb903761e2820080ef047c0518076818b015c02880dd1146014c40780c1058216e42d6805100ae014c407827d111e04f402a885b050221d40eb822305b202b419380f5018a019441181230fb90c9e19383290c110b0602b805101ba228c1ea82c085b3015402b805110b6014c4078093010a27dc0b6816f114a0a0413e83d5027e21d444788a103ae02b411183030b1603d206ec05100ae014c40781030b3501d6018805100ae014c40788810612037445083a511460da416c88a511260f7402a805700a2216c029880f01b2025c04a8093010a006c4bf85e510ea282c0eb83bd05de0bec1e081c3113e1f7409e813910da223c41181c9095e27e42e5811700e90f06028805711420254024801b07ba25fc43a80ad05de0bec0e1889f0fba21b417f802d0c0d0e96028805701ba0c2444082c1870a12542f282c085ef047c27140dd8612014402b8053101e00c41d28835020203740288057114e1694217859e81bb00c4028805700a6203c18483a5106a040406080d90bba228c1ba859906ca0bdc3ee802d014603721d2c05100ae014c40783d307aa22941b488a28613014402b80311102014402b8053101e024c04289551146080424a8a7711420c2441a8173048217ba184c101078a1672018c03114ee0f0402b805106120c36440887f059a2212184c3c1095a0b0602b8051056f068c44988a105b6229a0d1c46d113a0b3445a40318782068c15b809500ae014c02880490036142c18484cb0582224c41a880f0fea0f5409f88a1024a0c0c3ee8031014e25fc43a81d70aba07240e1886c8583014c02882c1101a20cc1b683d508da165a160c05105820f54168849510790b0614682cd061a0efc04b809500a201242e285d7106e04fc1b681250fbe25fc43b84d70a1e146c16083a507e60fec24f8455116d135e03281d7014a135a265c3090782068c02b8051110221fc41882cd07aa2212184c50b077e0f0415b805700a204dc184888110fe0c34166828d110a17ac26582f90fb1132e265805100920194051803109ae07840ee887d10d601dc08d85f7848e207a2f5c05100ae2204029880b06da0c3404b80950a1e146c16083a507e60fec24f845511190c2628583c1056e17ac02b8051112617dc3ee8031014604dc0aa839b06120f6a2fbc155073617c617c83da8bdb0be43ee4309812a021402b80510092006c17581c3113e21b418481dd0aba072410688748bd7068c1c282b703460f04029805114de1fcc3f382d106da165a2ebc05300a22034166881288db0b5423645c580a217c43fb459780a212541c2889d0bee0aa42fd456980a6014440682d1092a2062285c3c10346015c02a805110b6215c42c82d1092a219203cc1d100f112fe1ea8a7687870db42cd43c18346006400685690782014417a87f6866312fc19843c187860f0416a80510ffa12b624a81a28787015c02887f50bd6068a1e0c1a300a217941ad87f083470adc1cd805500a6014400d83c30b2e181428583c1061a171443c88b1102a218405681d706da162c0c984d5109a13bc0bb81b30346088c44883d70126021425685d68b8b0e6c1eb89548783015c028839b00a62284451880f07820da41eb85f88b2f0f0c15b809500ae014c028800d003617b443c88a3102a0db417c85c50386165c3f045ed856e0f0c04a805700a60144006801b0bda21d4407836905f217140e185970fb917b60288367059e0bd44398051012a003400d82f90b8a070c3ed8597832e180a285c05700a2142c3fa43c380ae01441e186051102221c16782f510fd0f0e15b839b0b2e0f6453b83c312aa175e0298051107222c440a83c506da17e21e1ca770736015c0298051106a228c1e1880f06d217e22cbc095010a25f22c7c17b033905e60ee817885af07744e142b78bda08042cb805700a20b5c30282b71146175c45082d91126014402b801b03262124029880f1142025402483dd12fe21d417782fb015a075c44f87dd05fe00bc0e8858f0ab90ade3028051012a0154029804900361fec40a886111620b3444c8193109a05dc1ee897f10f20bec05681d703661f8401781d1056e163e2c780ed0b891fee302805100a60b4c1678813112e0dac028809500360f744bf887705f6171443787de8c0b015c0288881110e0b4c44242d7840217b430282f505ad16a60eb817703a20ade2ae8079056e132427681a485af299c1e98095010a015c02980510092006c16b88a3102a20e44268899026600d417582f9115a08340e187e1060e21e43fd80a30c06157216bca6707a60b5c02880571092015442d8095010a006c17c820d03861f7443a8603036616a216bc095010a01540298051059e0b5c42c880d1066211c44e817702660bac17c8895086e))) (q (ReplayFast.packedGroup 6 0x864124824b00ea043408787248a3704b409482e313fd143e06c81550251143610c82690495142e10c8269049103d629585328127024c07a43a5873e0e92280c3e908f113fe03a824889f7093c12584f383de070a273c3a30f7513960c886848087011c021836289c70864244847889b7027c0e1825f049111a623486ac889b0fb4520854e87ff0ffc22644d789fe1432269c2510e0d132e02382b289931324384447d888a11f425144c984a21a9a263c707097f094435244b78d62094438944ad802a2602255c0db0c650ff635082550cb103d613080f481030204463425b87fa153a11dc219143a096c244824100ea08ea236c3a109450f9612a86608227044c136839508de12d20f3c3e5088a079a234c2510e1d118612886a888ab01ec51f42f185e21c3a227c4850961113632882510ca90ffe12982550d390ff6292835287f711c44cb43ef84d2123425a42f185e21d7a1f0c471049d03d607a84b4878705040a2824c8783121c20f43a587421eda06fc2b101bd0dfe2ac854507d90d9e30083a10c1d0cc629d85628653009c00a80e4864f0a8c17343098a6e161c25142f78a4a153a178c2590df50bb605e83388127098404942e98aca118216cc32b08c10b0623e844309450ad62438414855b1e5c2218790851f110422287a484e7110422287c8847303bc4d74231888211143d84225888211143ac4223878a0cc2101c9ad0699079e15c83fc83c30aa44cd41bb8ebe275c39b400d801a17420d1ca0d07dd067e2178a4e832f0dfc1b98714812712dc25a848b0125062624284b482e302b450f40a388fe286a03cc0bb014500be017807882bb0cec4d4415b8156156a0a4c0a90aa9029e0c480a680ff0bfc03f4033829a00ca09fc1eb12fd03360668148827b09644d8405d816e017208bc111072d03d6238824881e305a41ed40ed82220212075c17f035103160f381ae8183109c0c881bb07c2152427940a7845206b2051c28102e1025e0e2820281270c740f88450810b0d041ca407f851e0b8203bc40714b501d60c3899c80a702d44f74035806a0b6c1f582ac8093193c32881910cc10106226809d089d00c622184a50b0614042a5822508d20ffa016c04100fd00664f7899501160054161400d80ea003400c805300a2205416982cf10260bd4406401980320034078807505ea15a200cc053001a014440980f1092a16c2006c03100ea03c400c800d005a0404028849503460c9425f807705a220ca016c0750092003400c80f100ea014424a81a30b360f3c1b6889b05a222f2006c01901e21254016801900ea00342f2838504020db42fd8077086616da03bc051116a12fc41e400d801a0efc018810100ea01261e18200801b00c40808019003a00342ce8385056500b601880490202028c055813300ea0b54028802d010a01da016c02d05ed021600c849501e102060bb88e48093012403a82d5003203c4028849500ef0bec3f1404980ea006401880f1005a17941c2800d003602042d6828113d2065c24a80a705aa0154028804910ca21ec03b8850810312542ec407782ee075c0d980790b52132407589f280cb0e241db4057825e0452019c39102290066018801900ea040c2ed40198062030403a80510032015c41c813300ca0c0415a8307116203cc45684db05d2131c44c803300ee0bb43f040658032014401880570b1220e402a886101e201d4032821f044622440408051107222c405183dd0b390206099805500a221840608097010a01244fd887903ae02a404089b709ce0db42fe8339012a024c0428051077e05740ad8273022e046413889f9104d01962c4813300a2030404a80850092019427d80a9041a21e2032c05500a221840eb81e110f2224413d8a7480af006407880750062014406288b1059a0c0444c819f00ae03d4032813d01da2242032c0c100a2012427d806500d61f8417888ac81eb014404a80ad01e903b607880ed046229c40288075018a22c416688990062036404b8093027e29942f28a0b077903b602b80190b29015e049821f01e200c4060801900a203144588075060203b404a805510c2088c448827104720b3444c83d70956157c06c80570b42107c2f2847306bd08e60498051006203c4060801900ea0314458830101da16420cfc05500a2218404a81d701eb25fc43c40ed80aa01444308049050209f443c889103ae02b4111813d0b1213ea062c01900ea29dc02883d3078622e200cc05100ea00c40498085020220e400c8899059a22c4062817307a622e41b685d4818b036453b8365018900660288031020220e402a886101e20364049808505ea22c400c817304fa2244111805500a617941af85cd08de11dc11f401980620364028810110720bd404b8093003203b40b483d70bca282c1af83bd022a11dc4cb40ed80ea014401880f1020220e417a88b106020154430809501260214024816d022e25fc43c81d7015a0bec2f387e101da019401689c681e300c402880f101ea2a0c081888681eb0144029880b0062036407885e300ea024c04280510baa0db444483d1047205ca078c05100a6202c03a83c301e2014407a860511120f4410040f180a203d44428075060200c4029880b0182015442b80950126021402488310b1204cc05580a30b3a0b0426e80f109a603cc43e821f06da22240cf808109ce) (q (ReplayFast.packedGroup 6 0xdba0ddc35f024210ea0b9c1bd0aae10f20aac78104a21b42074c44101d104f60b985650a92155c51c81cb087903de1bf843c81eb120c07780f507190106020874900821d2c0aa80f70b1608ec020874f0e7a1a9c398874d04e60e8c22081cb027a06ea139c7310e9a0bc41d183eb0cfd080623f833f074614c4253410f804a043a0ddc6f50e9e17743a641558222010407b8569070611cc23b89a10baa092c12784fb04ae097c12e81bd00ea006c04f82e3022e0e6c191831f0782055416c874e82ab09cc2ef87cc827b26f421e40f780821322076c19107d503a60c884311472159c0b94041808203b4074875701ee0e9439f823b0e661d4c37b862b067e267c29685870bba1d5207bc04104761204076838308de11dc1a08347022213ec00d80130496097412f8257007e0cc407281550936146c1b881170736285425340e981d204f407683b5008208041b3875f047603dc1cf82f10eba1cdc37d85b70c5e14b4295837b01de161c2a0891b07920f2c0dd84a308b2055412b891d092a0a12100c0e9027a03b41da804106120e7c100823b01ee0f3422a84410d5e0644341445585e20e7c25185810b06155c295843d03961a8c34d85cd0c310f361cf823b05e2065448883cd07d61ce437e80ef0c610fae22084310946272c51c43cd8c2a19d4077867c861303a407683b5008216a4100823b061203dc0ca891109ca1ac2198c24b09f609f4012803e81ef283c07d80fd01ee2684012821d0132026c26d43098e761bfc0778632827b03b407487430e8a1d1c2d2844106121614260813d0e2d0c262ee830881d301040768111070611cc23b83410baa093c12584fb0036097c12b8075037a04444d08a2305c6045c1cd8575063e0f0413a83310e6e1ca450b850f01d10cc611282d9887a26f425442758ec21d7c358875b084610fc0b983310879071e37482510f35068e2b2858108c609d4254417387c6118c0e381cf034610f209ec42f05b10106020810b079a0fac0b9859f04a21154352813d0d450c2618487b90ed61104299825709510c2623f89d70946095c22085330edd05ce38881730e0e1714234847f13c61104184413d88fe278c29b8587027a275c2518257088214cc35a448188fe12043b64455873e26d2178c47f09021bc20b9c39f0ab101061f5804102e6086407683cd076a16a422a8257049a269c0f281f10112027419c82f1096e096434d84e30df9115607683cd008211a41f5821d043203ec0b9845508d20ed404c808701360ce422984b704a21a7c24886ae89c711040ff8966896f1c4438084918656169a22ac5a9076a176c22a824312d111560fb824312de16c21f5c0ed096d0106230824b01da13ec127818f09fe138c2f18145025600942c6801300820bec52f4041849603b427d824f031e13fc27185e3028a04ac21d8487004a03ec4cc83cd076a124424982fb008216a4234845507d513fe1e6858d09f600a4012834906ae13ec00980ed079a0ed44ca84fe887b0f8c21e44ff8b5a16a445c4445888a1b8a1f5c97112920fac4ba44558b62089421f875a887728ac27d43cd822203b41c1847709f6004c1a383410bb10e0e0888399140a0b8c29d83ba81db03b42b481110b1505660c8861481db13fc076859f08760944352869f0d361864195838302b20f342a0852b0bca1a8a21dc7010e0e1bac388862106560e0c382848301de0e7419f853f06dd0b963c787770f161a2c154833d086611320f7c0b5025d03b6242811108760d040768a310732037c1cd82e50402165c0f7443b89fe12141c38a26876f1384191818883df0ecc2ea84fb049e092c009801b004a07bc0c6826d013e0d0422a43b387660b8c1cb40f581ea0dba1c7c31b076d0d461c7853508750bde1a882f707d91186230870a8c0f1214513460584a21b62301c77d04a21b32300c4fb049e00940148349031917f617b83f08bf71b2c128877a807f04a4095803f01c917e60fa8a568bcf179c3ce837b0c6917de04583ba8bdf034407d45ed83fa118a2f5c3a30a5e0e322f3c379070618ea2f2c33f073a267a1b3c3670401178e1278a130495177e21f87ca8bbb110424084a28ad309842b445db84e2269a018c4810061005e125824d002e086c04a45d981ca16322ebc6a10b370944381453b811a14ea00bc06f002e166a02ac05500ea165c1244095812a14322eac06f004213ea2e7c2510b9d162e24282610aba138419183b7011a162a2e8c31b063a113a2dbc7370c5e1bec2db85cd867e267a2e5c2510e01171635185b984a21c122dbc743073a1cda2d8c7390e8a18c452286fc8b5b16b4311837b0e2916b61c183790c4d16a62d28747073a1cea2d3c44112e616961d0839f0e5d168633b82510cd9025604a81c28b3f1abc12887108b1b16341258145025116760f280b30419166e125824d00e2165a2ccc06f00e209320b9c083011a05cc519450d8b2e00ac087c10f09f513fe286810f0a1a13fc08680f88b2f086c10e802a8ad30934125807108e215a22cac09d011608321fdc3fb0ab9164612284b48b1b04a409680b102e5162e0a6853a8b1312142ae456984c2269c126856383e212ca27fc21904d2123427f823e8abf09244d184788abb098425a455b82ca0a1a2acc3a10f0515562378355092d152e20d84170a8b0c84161453b8132054c4d345338912) (ReplayFast.packedGroup 6 0xef4085809d06460c7c1af836504e211bc2398343054a0ac42aa824900aa10840de841f024603da0ddc341027a0bbc1ae41a38016166c2e583750b71067e1ba83810c4d05f600583710c0d058608683bc802f005c30e83750c35005e1c083770d81002e0058017012b01041c2804102d20f741ec82f505f2043c1ae812b08ee0d040908261012904f608883988243068c076410b82c204842f140178216005c2388219144d005e020810b002e002c0be813c831f01040bec53304ce09940f2817d03460f620bec04104ca099c244849b045a17540dd847314a200341988a0107ae0c8c18f83c082e70bd41ee413d8082002c0858017003a03b4088810d077a027419a8323063e09c41ee8249024201d40e1835f06ca063c2aa83c1086d048e1128274803b01042f1853b02c2007200bc10b0082002c09e809508ee0d7c1ae80df055e0bd400b812107b9025602085d500fa092406181c103e212cc237835d01be0abc04a40c38186048a076c0ed02420f6209ec10b04d204f42388a26827b09b413580410baa0034091c33107ae0f741d78a0082270a4c163410b80820e1400540ed86ca0bd41eb40c38036070a00ec5f10255002e00e800a807f090c24c401d8082086410e80c301da042c0b4803f02221ca439b875f0df618bc00e87428217030c23440ed8082086410e821b08ea11c4234816904c20a1414389dd0245030e0208219043a086c23a8471042a044c0b4803f021609140888285050e277409180ed02e6030c19e813d0e721bf400e863081870cf40be80c30e3d03b639587210dde1cb435087230cf60e8c24180ec824713841db81eb08a2083403d8337025e0f740728495002a152a089c041043208542eb811302460cf40cf86af02fa1a7a0cfc33d0b9605f42cf412387c6134c36986b30db6048c361417387c61cbc3a286f30e2e048e19d84830ada067a089c21908e211dc0888a0507320bcc09583d1144d03c62a482e8803b0e8c078400b803a002a087c10d0a7503d623f81cb094503c619d848301de03d41b7810b0a5204a428f8a4880170104087800b024608ec01f810b022608040e3833d02e60aa41a685230a3a14f4297838d07360e8c07887c10daa0c9421783f1067a0d3429184c1039e11920b9c7a10ec605cc31b41c78f5a1d9c0e3863c84031ed437387cf0f4e0cf4154842f069a148c29e8a4b0d2d044e00581130245068e1de8155866a0f7201fc04102d200fa089c3e30476068c089833d040211ec243820302aa0aa4226834d08d6109428e87bf0ee21dfc29383a306de08844d841558f460a3c0aa4203867a05f422081550d820d1c3cf420182260cf411d83890c02042c061820105521134219868284031e8c3b2863902e70e8c07a40c3867a05f422080c30e29044e089847b090e08c40aa86c902e61eba089c23b0712180408581130f5e1da431f81c787460cfc07a41a38e5a0cf409e817d0e3d048e00581230c06071c23d84870402080c37286bd0d8a1b54370842f05520e8c22184670345080e19e8203042e0aa4085834d0496094428e8257055a290a0e3c603067a0e24300810b0402085c36281c70da9085e19e820305520d34128851d0bd61e1a101c2510ee908063cc82510dcd071e1d182a904060e3209ec7a90552113421986988247002c091813d040211ec24381c7042e1b5c2228154842f0cf410b82a9089a094421287928403002c09e81230712180408581c7043e1b5c35f820104ae096429986b6843f0e2412882e4842f09443bb413d82460cf40be813d08f6121c10b844102aa1b041a382510f09085e3638347042d04f6091833d02fa0e24300810b027a1104061877304a21b0209ec33d02fa1b1c19e817d0279085e128879482fb0aa4217844c827b09443bc41238d9e048c23d8487027a11040aa86c902e70d1c3d541558746030c251810b0b0205cc127413d8da20d1c3d941238712180408581550227110406186c9027a10bc3ce40c388fe0e8c19f85310945002e00580c30e861a943a2874701d2110409e842f0d19030e088824b04ba097c0f2400b8246044c10f853304ae099413381e5054618141f182510b8e172436e86d30db6110423f833b094a160428f85570ade0d341a7843d05560a9c061817d042e002a089c113097e0a8e3c6878b0f121ae407486868247048c299826504ce17ec0f2c5d50082044427d89a50036027c17183a9022d048e2fd8113821e010408885e302c200fa03ec26d021a092a00ec1130082043c242801d02d20984143824903ca070c014834906cd00761bf81130082043c2ea86010216043400e836708f209ac1ef82df0d5a1a842e186af067a0a8c03e86ab084610fc226812306a10b7e02085d5021e044c300801d06ce09ac23c85cf064e167a091c2a505be048a193c10d0082044c2ea82a300fa094438783470e1901f6020810d06620fa4286807d07060ebc5008327025e0114091438389620f6c2248a0085470a64151812286ff044c020810f0baa1214300801d098e09841b3c55f09650d1e211843f02790076086846f0692007414c82a1024609ac2b1824882470cc417e812300f60f6c1d7809e86630cdc19a809e822701042ea81110756092c27d811304d6006c4d283b3013d0c26220832b085e15f2178c45f13990b66088824a84e70abc1b141cb93b6)))) (q (q (ReplayFast.packedGroup 6 0x101c468828b006a237215dc3f9092a2372100c1eb13a504c610082ba8103014c46180a902620204179c9d1118908d62b8829b05260bf411a857085d300a40e981db054a232a0c3c1b5036e231425c88ca815702ac0c341df8152061e46180530fa100a603087d0804327bc3e8401b830e232401480210036077c46f82e90aea236c1b688d30826296a174c1d505d2232a177c9cf11ad08de0998135117e08dc46740ff846e03fc07bc0cf01ed0ba605b87d0859706ac014808b05950b1611a82c485c3270446240018a2e145426e8000854b014405b809e85330a7c4bc424f853625e20dfc299037d02b605682cd009e0bfc035851709a2085c12f845f11b901fe13a89f111960bfc055804f00d6097c03f88db026e0f142668515049d01fe03f8131826604c445f80cd118101fe12f804f00d60bfc05584cf0a26133417f806b13a2231404088d3054a0efc52e89ef11a2021c045806500fd02062b983f3081a0202152c2ff0a2a297446882cd0659097e0e981d503ae076c46488c704be237a13ac2cd14ba2342127c3010659016602c808b00520b0a11ec0ad08be0cca102c1c503660812104c22d11990676034858e81bb02a409b83f7036e037403480671192091c46040dd83ae06740ba817b09e62322052c98f11a901d60ed845d015a0c0402782d50412037405281b703721f4446688c7118a260c4df88c3119e04d403a830f000a15aa03ac20901ba02940dc88c50fa223344c188c3036e231c4df88cf026a02b40ed8301009e1424268806900ea232206ec0dd036e06e43e888cd118e23144c189bf118609dc46740dd8412076c22e80ad01b9082616a830109fa14141044235802a016a0eec405145d073630c865101b61a820e4c301078e0b4c19941b1802a0b2a003c9b70402001c15d41799116215c0da8844827312ac3344091905606d44164023854a024401180911085048e05c823c81230a940dc81b510a9008e0db883e803f007c04880230585023e2388475082901ce51e88f480e323a448f811d11f901be26c827480db05e403687d3038a1f5a036c1c9039a210a00fc9d5003e01c4037898a803f08d4036808d003e003c010812300e60fe42f085a301fe16f40cc82e101de06d44014073811e024422b808f004206c4039885d00e20772091c08f004206c40398071024604e442e81dd849e219c1fa860c8273127c0468073003e01c41fc860b0bc20b8407f81390b4603bc40388111036077418382910872111c26b830e85c30fe42ff412382460fe430585f5027310cc2de4123811e00840d8808d003e048c07f88048247023c01081b1093e04e40918862827301bc40e813900e62174148830706da0e2c1d385390a260b82127c8530872219a11ac07100de0f84038806f049e166404780210842106c11a85d4849f11d412741d18a120af20bcc7d510820744434406d80da0ba2091c4af0b3101b60078021084205e42f48199109201b43ee807110da073409185ab037221d20bcc3f3011e00840d4885b001e29ac038886d036a05e427a82d682f301c4436806d02f21f72174c2ef05d2109c21285b485d3023c007802105d216ea177c5bd011e003c01082e9835629b442d42e589161402171c73906561c5216fc67f0e9206443534047808e066401482b2855f05a41ec4259815a096211fc48f047d0ab60a3814107f50aae23c841f0317062c0f98235846a06a2153c1f3045a295a0dec32303790a9620e8850819703240658394838301c40f881c085470a8c08e811911d50a8e471811f124109d613a88d2851f23dc08d88fe84eb240408d88f884e31bdc0c8869a84cf2024082887884cb21340828802846706bc0d582330315009601280e084bf061c20481aa822b0e2408a415182a203f212cc1db13720292128c101119908c601d819883db061c0f681a88443121c0d7809901f903960a18128807300e4072400981fa03ec04389e68007000c15e80050012067210fc311088d08761d583948437031c07d421983ea06ba0a7c14f01f9085e17f832e8337011c0cd40f1888203c451c42158a9a1612108c24d050e05040e04209815a27b2101c0b507b905c6080883c814b076c0b8402f814a00ba100c04b09bd07961f382c2839f121425881f70311072e245844b0965071e1d883da838302f44e940d381a604520dec1eb0ffd06ee13184b303d627620d1c3ab07b5065e2088478831f05a4097417d927a05f44a34185906229f43f8412180e604820bec4a1128905ce18a83ba8247020c047820882430a5401540f382421fe2000c0f300021332090c815021f040441c410b83e606aa06fc0df108903de068847881bf037c43840ed83ea06aa06fc1b310ad030e0cb85e680fb0e74321401d808a039200bc25d0afd002e005801700820dc40b483d9021e0f7419a801d077a044402ac2f902550076020816907ba0cdc1308211050d005e005801d002e0dc402a8219031d005e234800b00fa005c2eb407d801600741b8805504a21c4c33b80e90e21015610c85d50082142c1348a5900fa07c4061401d82fa002c1b88041003a0154237847106be0d74085817280ab0dc4513401d803a002c00b86a0803b05f400581a308d20dc402081bb003a11dc10d821d01be0d7415782f5030a0f5c08783bc803b0dc402081bb0baa007408680ed0242) (q (ReplayFast.packedGroup 6 0xe0f5820e80031f4401983f30006000401a88ca80030bbc001803307e6003c469805911be000446e801f00a200a418082d508be00840fa809f063a0c9c46a851705220742001c03307e6003c469805911be000446e801f00a6230c0288307011202dc05c88cb11ae0c0416a8003118e104400281b9118a233401d80eb02fe08a411b802b032e06fc14582a111a20af446a850901590016019805911be000c4638411081e000446e80b7119602e446b845f001e234c16a830100a6230c0148005117e0cbc11e8519097a052407f88ce800b000c463800111ba02dc46580b911ae117c00788d305aa0c04050803307e6013c02988c300a20c1c0998007047a145c28c85150a1212f415e828d057e0524002829111a2233c26688d5007a006c09040078066016446f80b911ae02dc46580a101160fcc00788d30002237402988c300520efc1e288db000e076446784af0775001e09982d50602013c0038507099a001415e400788be13dc13c82068007003c469800111ba02e446b82d5060202dc46580a10116022401983f3003e014c46180a903ae000c0034033801e234c00088dd003e014c4618033118e0fe402680890116028405b80b90152232c46b800703ae0c0416a8003865e150c001404d801e234c00088dd0066231c1fc805911be007c02988c300a200a40268021119608040f5833311ae027c46a830105aa0c8c14888db057a0ee40ad4021918e000446e801f00a200a402e8021013d017600088dd036e003c46983f900b2237c02988c303e207dc46488cf05ae13a40a4404d801e234c00088dd0066231c1fc80351196117c1774035801e234c02c88df0002237400f805311860144014820103d60ccc46b809f11aa02ac18082d506460a4446d82bd078a25ea019c05911be014c46181f5043228b40768a29046e232400988c5130201a400788d3009e000446e80a1016e02e446588d703aa07140dc830105e1003e02c88df0fca000446e805911be003c465804d0172235c22f81df003e014418383f30826231c0eb81b7006613e427e84ed0a0a06940ba8177118a00ec01582930536234446a82db042d00ce02e88c900b2237c00788cb0002237420988c7036e0fcc02680b911ae117c02988c3006622fc03380351189019e01d818080bb016446f800f1196000446e8413118e06dc0eb83f3009a02e446b845f03be0b5c27684f9040a0bca026c05911be003c46583210002237400f805311860144014809f03a607d40f881f7118e232446781b702f601341f981a509da13e404b82e0809b014c461805911be07dc467813503e22324034800f1196000446e81f5118e06dc02681d303be0b1446b845f029213dc26682ff11aa0a6c52d40598002237402c83f511a60fdc46383f300ba0224165405d8002237402c83f307ea234c1fb88c7130228840d8405985de01644698001061d016602c83190626022c03182fc80b3000446e805900ba232c0db81b9118e23140bf823080bb016400088dd003e00a405b813b030e231a02cc00111ba007c014805d118e016446580b70275016602e88c700b2014c4618209119e04d413b89cf11ae0c1400088dd08b6235c2e085bf04b1017600088dd003e0ba402988c3046a236c09b8067119e01d446581df08b601740a44075846a236c03388cf0942014c46181370622000446e801f05d2014401480b713d6232416b819d09e202ac28188d7043e10e412788d480cf0c4400088dd003e014c461802901ba232c0f482a480bb013400088dd003e014418384f909ee13b418581a503c623540ba88c5053600ec015403380a6230c1838149062a233a003c1d706020b541fc823d0a2e142427685768003000446f800711a601dc00a8994800f000446f89f11196097c4e788d70156014c461805d117e04cc025830100ea2364003825114ba274446888c5059a00cc268850903560a3415d88c6806701a42d988c90366231c2048a2c800f273c46b8053118601fc46a805d117e0c1c003836d11b6020403388c1025e00ca040c0531186017445f89cf11ae02ac4f888cb04be0c04099804b09a2142404086170356274446381b3118902064e7827511ad001e02988c300ba22fc4e788d7015627c4465825f060204cc0408275000d02064f888cb04be017445f89cf11ae0c0402988c3026602ac0028275026101d61808133020a0b4c1b580a5000a001a000c9f11196097c4e788d70156014c461805d117e04cc025830508ba0204469807511b204140e4836b000101d64e7807511ad029608282d30659020605289cf11ae0c144f888cb0446020446d4223939e235c055830500ba22fc02589f11196097c02988c3026611741114333863a07ac152432f80a6230c18383c513ca236a196c13306d604c2146c301059a158203ac8d300ea0cb446e41ab860227bc52e89950112234400982cd051a06ac1f982bc865b1254466432780a6230c180831d0646235446d807f04ea0f1411e88dc8043022c01043159376233202ec30700b9080605f8200861f23744f88075119508260f9820903510c1e3e88011132902a601481b70152232a181c0cf0495065e207819681530a943e8405d805203e2007c321005207ac152800f00b900d60eb80a902ee069427584ef097600d446d830309aa029603580a4806b0c842b989f50586) (ReplayFast.packedGroup 6 0x8ac31681b10c2a10cc318861903fa0524314832b08ca15942a48a3b014505260e5838502c605241ee83b1037d08ae30c8631068e028a07dc22b01f50a5e41a816b8202203a0acc1590c55005e00b824882c705ac0b181cb00d2027a10cc2db0fe507de06d86ee83c31bc437f83a30de5054e0a98074807300dc01c41db834200ba0d8c6250c56189c3118615086605640f04133941e05442f78394817319f40c886a2816f06c4057c3ab02f607dc25a40a185120864142406b87120b9a025c9c505f900be42b89ef008a02e44a9808b052e00bc4ab82db009500be14b8147005e2562025c9fd129900be05c8953060a0a5c050808b010e263c4a882c300d6009c00a8857130e02dc05780f9125e252c4788913005e076c025813309890a5e05c895310ae253c1668a5d129900be01789d1126d02e605c885681e703cc10841ff83fe0b1c01380fb10290a461aa82b2804b004c0124251907a20d416a8836841f083c430416582ca027a08cc11904a10a3e426884b05a62122146c30d008909463c7868903fa1aea119c37d1099088e37a86ef0de200d430f41f591460da4407419783ea08cc0cb8409045201ca01cc12f0256032401c4137910622241c5881e820f041c09b87bc842b20cc1688834806b0dcc1d0833b0069051e20387e4820f04dc11140f3842a03cc0d9825106d62012079c84906d6200a075c145028e062206ec0f301d60374083880081d703ac3f4428b928a25940d9895e842b08541b58808807700ec108410b80b20a6408542838bde0d7a13cc215059e21ca12dc25b1179080e4f780b9040508f61698876842b094449c41ff85920b1c04584ac83f715cc3f284b0823304640fd86de823319c40ff869482170c7c1ed406f847a113a000c00100de0b3408c89250232239c47d40ed821603b4270401f803e0a12109c57304260b1c14e839283cf11fc23e821503cd09de1d0827587921484160415982b21862068c02901a1089611280a283d709c433a402b83d600aa019c033141509ce0d781f3050509be0e682550091099e128884884cb00840e681fd03c906ee23881ba84c71a9412a865c82eb05d44f7425f8cbe0954353425b909e06d44314259856e0112129c037139e0bf2128c85b036621d20e5c2630395093e1048286847b073c228400185460a3c0004237828a12d211ac101101908c619183bc845f0f3c175839282e305c43fe422393c21f12110c5950241087e1c588ae843b1fac0d987ec811b054c046417182e2206210cc1e90419085e42d82cf10b1081e1038612842321842f9884c840f19c4339864d040e19ba107c81710bd0826044809902dd081e06d82a904b6293a0f0c2a90bfa0782102c99105d903fe13480fe840318a4195862283e307c431041ef93de00dc02f81ee83e3094c308414f81f6283c0a7830281cb03f4507821b01c9078e23881e282b70a5c0ad41eb868609ca0e2c599038903d623780f483c711dc0f1821c828703f40a78143050905fe245817e821f11dc2388a57021d04de1d2813683cb193c12a866c83c70eac2c841df8132021c10641d9875a0f6a0ebc2d50fed0726246826f039104de09b87c283a3021c2fb41a58832105c18f81e481af112c224809e8197054448a40a582d228d405282ae808b07440d286568067032c022402b81ae00cc01541d5828603f20e9c1910e3107261d884b4829312140a4844e81eb11cc23b80f4811b023404c809b0296051402a81c883a3095434f40678756024a006c00d00cd05260068148812f003404b40a5801a02920e4c00d0aa500160068004838300340e041c5801a084200bc00d002d06fe0068330837b00344ff41b1801a28020d5c00d0ae9027e006809e8057003401541a580161c620cec22f029d061e21b85ae830312141c2817f801a0eac51b814902f70eac25840938aba11bc049839282ef0eac1ec40f781ee03e208fc265105500c60d0842b0061041640281b3100500ee01d8267020a09940d988048123024441e411d81de243200ec35b0039046e243849a81ab0f94354408f86820352033c2610b32019a039c47508e211dc20d85f9011d01c603880728233046408e811b12050466000811911dd01c6038811f0232238209cc5a902721cf20bac0b50511056e1ac8988829312d41ec809707ad04ee05f899282731d3c1d18730826f139c3e3413584c20922098c3ab14a500860108630824302fc19c410f88e211d420b40ff891a0eac25a40f580b2107a075c1050fcd039e09c872c817b009c00a80e6812f02f404b40e189120882001c0bf00050376081810e81a30a4c14e836280370e4400d404581c2038c0228a10818f0e141eb40ad83e606ba007c147001d02ae1c2835e81530e1407c80c701a20d7a052c57b140d028e051800b0ea5028e33282550d59025e18b8004810325dc124407f83221d5202ec35b00b901de0d781f30491019e13080670ab901d608883bc80d3122c1d784490961019e1428283037a12ca02ec04506520aca02cc29f05850146331872701b618b2027c48b096901361718730807b00f421184290d1d00f6348842f0d2500ee415882f036620b201ac47f08da03d40518587020210b2019c2b106c500a6013801501c1008639580db0ccd007e0b780bb0505006e0a6838e801f26441dd400782a60eea002c1f71151))) (q (q (ReplayFast.packedGroup 6 0x24ec4f8885080cf019c15b406184c207145398061038101de0638679006605c412882d502d61fd2036c06d0cd9001e19184af000d01d60c280c680df052c0a6818880cf12541864063870a0002030c2ad14e5015601e8682803b0bec095812f01920072024c22709c1010e07d80c6806b0974127403394f220da018c28f041e06cc108823d04cd00be00086068053010c0cc401b8036109c21586488037191c218864a801f0b7c0ac8157009100263f681b50fd500060048203005200bc06389b30002002403b80dd0502019c0ca800f003608cc376402980120654017805f1366000403b80c700ce003c08f828100361bb434d837d0065006e07782390062243a007c2710472074c34f4009801e017c00780610012003c0148035018a006c2b4403582e607441dd80630636012a014c00f006e0024096801b0189003e01789b30012054406380670052037413e8195006a0104104800f035e22ec20484e0805301040ca8001136600240a880b7018e019c014802500de0202004c041001100ce017806713660a04092821103da01b2004c093005e00244d980010266031c05b837b00ce00cc07180dd04fa08244c880f108a6065402a8075039a06442e94093801226cc0008133018e02dc1bd806703de00cc02f80a3012601540e680210ba603a407340098082000401780c7016e0dec03389b30012086c012819300be0204140820903520842040c37b023e012413881570239002600080c7016e0dec4d980810012025c052858902710296485891b020224d204bc001005e031c05b837b00ce26cc140820901e2260c4c3813914c60a2a040c001005e031c05b837b012e03740788080812f06740c48081827222e203bc1d502a20f6203ac90502fa039a037c067000200bc4d98281041226440d482c301e5019e0f2800b0d0101560ca88f3120a03bc0f54001800219f2018c71d03fa1a7a000c031005e26cc06387330e72000410d805f0aa202e4351811f03fa0a04421400180021c5439980550e42067c15487f914ba241a02ac001005e031c39c89b305060d9452e80dd05021fbc0fe86a2800300c432d80c70e2a036406d872100aa297401b89ef0032000202ac9b3005e036406380310cb6036c390828300aa065401a4055805e00c402a8487092e26cc20181ed00ce17bc05f847880cf036401780c70cb6036c3908a0b01ba09f4124824d0786034a01ac0dd050200d2000c9cf06c2021c05a808f000101564d987350de2068435180c10e6500d60818210806300c401a8497090e1cd201ac0350081014605c8732806b05a44d58155055e28d402a8437029a06fc0e5807480631ce401a88bb0e76125c23889b30de206841f9842b088600c412b824904960b644bb810d12c608c4157813912c1013e4bb80a700ed00d61f98436805f013c01a849d084226144d9802f0de21bfc376805103ce028a028c9b30de2261437f80350dda03ac05b82b9023607841098203026607d2017c0c71366261408d849b08e200bc01a804f00de014439d80670cf90146077805080df1c7c33c80678062076c12b8080809f00d408d89b3009e1bf2028c2b906fa07fc48c821b1211013e04b8682809b085c430403580a200d408d8727093611bc05589b30df2013438d8203009e031a028c0b7009a261408d875b0742126c23d871b0ea2028c1848758806b046c39a89b30236126c237802f130a1d6c37c80350cc61be41a580c701c603bc0ae837711e60e6c1d18a0f072a1d0201ac33b005e029405b83a114321474293899f018d00be08d8985005e019c0ba875b0e4e014405280b7018e089401a4051805e046c0ba805080cf00bc026c11b0e6900be24d80d908de0d7c026816d1366046c033802f034219ea026c04d130a05b434281a1023626cc037404d82da126c02680cb0186031c1bb80ef03b6038448a40c3814a030c32740cb809a029432d80c381b6031a026c0cb0e7202dc1a5849b08de261402680c304ea0e6c2d486a304aa281432d40cb82da26cc05b83730742031c07780cb12d905d624d846f01b20d7a0b6c49b01b211bc1af816d023626144d986530dfe1be405286fd0886088a0b6c9b303ee031a068c0d1058504161d88237038d040e0b6896b020604120b6c21d0fdd05162038571089d04c60d98846822f045c098892d037224c2098c1b5036624ca08bc929124e06dc49540ff94f20b6c11a87f281d70de407540fb8cf6036c32740eb865609da067c2151079005e2ea8016818b297412940bf819e03ea05bc04104bd02be4f88174812f0684037c02f00cf0314139404f843608e2002c0ff000a05fc03383ab0262060451b8069089601bc04f80af017e122c05b804f012e06f405a81e300b2090c1b8844b0b5e108420481dd008a0d1418682910996004c06f8207038601b205fca37000a04c4225806f037e068a057c0bb017e068a037c00501d607641d5804f02960bac1cb4005800a068c0bb833500de11bc117406f815e11440bd4005800a0eac0c4400587560014045806e800b05140338a37075606c4002831d022e05b20d8c3ab089d052618f8a2481e3261413e8188818f18ac0a4863101e2080407883250c66189c23f81b1018e18cc31586310c2a0e6c051815907d503c631586310c2a10c431980a302b203c20a4c149001607c20a4c6230b26) (ReplayFast.packedGroup 6 0x240088001000e12541208355003201cc17280b8803300040038493002205244fe40098012077c000801106aa001c2498009092a29741208099035e004c04a8087005a008c00c400980220bd40008011000e0654120804f01fa044c52e849506b60254031802103f201e403480770012003c00d80808043001c0ca8241009e02540318035000e090400080fd0022044c52e849509260d6c1aa809500c6008c03b8991037a0066036818d0385004e0c1819a800f004417a801114ba001c0088a470096044c44040118022001e0038436802317a404a8063004200dc02f8995139e27bc4f880530032274401880130022022404381150352079408b800f00e2009405380ab0cd5009649f894300ba2502010c0010bd20254010846f090e124c1b1888b004a064c0d6817900a900862f48095007600ac12c898f01a20c7c00a809b004e00a40108362805702540318205012a018c2f4803901a2011c19c8121032a003c0448a7308a600bc20c802a807317a40318095013a26441898317008e00bc20c8063012a16540ca800f0057008c341803d10a1009e0008063012a264404d834300720d5c04780270ae20962013c029131e174401580270066007a01dc21b0bde0d8a017c1af14ae11cc15a402b8056015c02d88928057227402e88a6805301bc014802b00922092015c05701a500a645980571135009e44d88b300ba229200fc01f00fa191200fc3a3073e190200ac039005d001e0008063092a001c110828900820812006c99101a1001e000849500f6001c146898f081a051c006806305fa04941b180f500822642003c00d000e01ec000849500c60d5404a816f132227dc0a0806b007500360038001092a0282003c07b0002125404180890116001c1ad828d131e0344021807505f9001e000849500c6001c04580870112020c00f80430509001e045807b000212540318487001a0744003828d131e0164161829d005e091409b40078002125411d814300c6121c03d8355002a001c122824708f20fa401480270512037c058806c804f02ec01f401583160052003c08b13fa0d540418065004e001c155847507d200aa032c08b010e0194035c137052a01aa03dc001092a02ba025c88b00b62212024c8ab071622ca021c15f02c900860648114802f018c00b89df002e018c0e6800301ce008402180a7088217b42b285491476174a00bc0d9002e05a42f8818e802f03640b48129031e005c04580b30ab6000c0a9401781b2005c0b4818f00ea00041e781ef02d204a40668a35035609ec12084950926065402481a5004615cc03b4049815a0a9c0f9810f08e6042c15a401781b205a4094818f050e16742ca820d029a012400b81bb009501d614480b3014101be45e821f105101a641b883500b620f2033c05b052d018602680ab0d05011616e804480bb0b34022405b85aa011202bc2db00890136217804480970e241de4049822202d2023c0cf0089002604881710012040440181b5100900fe0ca805d14ba06140ac884480770e5405a4039868202d2018ca09016900be1c980b4804f021405a4005800201140318169146a02dc50389c9011a00e400281e9037d00764c785451406113c08340158806102c23c400587b60e1400e8015056e15c41948005018d00764f280270185005624a8385002a019c2b880bd00e900561c2800300ce263c2b8831f053a04f41948161025100160b8803301fe0b6c4194003802a0014044802f070a000c526803107a2007401c80c0803b00bc01883d10039001601783850006293401883d1075e0ec4002809f002a007403d82fd025e0ca44c64015807600bc24a8031075e000c1c28015032a038c422826f0fe100ee017838501c600c41d78003008a065400a803f13ea00ec04b403f832a038c062803b8ba6010c137843310a100560028a5d132a012c00a82e6806300bc1f78485096a000c1c2803114ba011c02e83db04fe00ec01f82430126211413788710016046201dc003005e0e141ed8a4d090a12d40b1827d030d00c6017844f000601140188495028e0c3402983da80630fbc242855d007d000e001802f070a038c1e781cf090a12d41ea826d146606fa001c02f07aa000c17c812e800700c40178485079e12d42278003039e01841f7803e806300bc1e7844f070a1254018400384c2000a018c9cf027621c413287f0805f00bc02488bb0062044c14981448063261402481c9090a00c405480f9017e00442bc403180de016c13484e10312261445d804914ba07240ca803b07a604fc0b3804d00620112026c4e1076e1024065403b80b609a42708985009229740ca8001000a0f7400180c7007603740ad819680932614000824311761214026804903f5013602d80010416261412181c900ae06540268044809301a4203804900b1032e07681a714a901364c28001048622ec026822d0452032c21b405b8002168202bc05307ba016c09180370022015c093806f80020ffa02bc00500de015a069c82107162252065c48509c2100420480f7047d03163fe82190fed030e2b880668183121408280c100d2035c04f826b09c10306022843703f60ada026c04d0422099c13c82cf026102e609a81cb038502de0b4801c816b098c005873e815710cc02240a7886a0112052c2a90089025e3fe81d70fe9024e24a87f08103)) (q (ReplayFast.packedGroup 3 0x151c2a7877f0986144429283530e421cb423f8441021201141b684a28023001c0008387002e1ce4395833b014a0bdc051400f8d060004055807f032a07bc428849510890036003867b014a1a02004c04d014e1a02003c01105ea001c120814f003200240088001000e1254249824106aa0254031800f132208240068a5708a61062007c019002200040038a5d092a124c120835b012a018c0098077052627d40ca8015109e003c41d401580ee031c0b8801d009a1a0a009ca5d06b60d5400d898f13fa0a4c4fa8015013a004c00f817101560072009c01314ae096a00dca5d00d2065400780c702e200cc03387ea8033) (ReplayFast.packedGroup 2 0x1800b00021182001c3ff0003001c0008003001e031c1c381ef000a125412080e5016e0654004889d10a20034028827101de2062007c0030eaa003c357400381aa031c03080110006029400383fc8007001c0008387002e000c1b880a307da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15691 : (runProg 6 (evenMask 217) (s15691,get4 s15691 0) p15691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h110 h124 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s15691 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6749 u4 4),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1200,Z2640,(R (R Z4606 u107 107) u117 117)⟩,⟨⟨(R u7 Z317 7),(R (R Z6841 u4 4) u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1649,(R u57 Z3031 57),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114)⟩,⟨⟨Z547,Z7075,Z547,Z547⟩,(R u7 Z1984 7),Z3575,(R (R (R Z5340 u26 26) u90 90) u100 100)⟩,⟨(R u65 Z843 65),Z2257,Z3882,Z5616⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6771 u4 4),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1353,Z2666,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨Z334,(R Z6864 u4 4),Z334,Z334⟩,(R u65 Z1703 65),Z3231,(R (R (R Z5198 u26 26) u86 86) u90 90)⟩,⟨⟨Z679,Z7299,Z679,Z679⟩,(R u71 Z2022 71),Z3710,(R (R (R Z5373 u26 26) u90 90) u107 107)⟩,⟨Z926,Z2407,(R Z4030 u76 76),(R (R (R Z5676 u100 100) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6794 u4 4),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u124 Z1427 124),Z2827,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u1 Z389 1),Z6885,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1791,Z3335,(R (R (R Z5249 u86 86) u100 100) u107 107)⟩,⟨⟨(R u71 Z733 71),Z7550,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u121 Z2115 121),Z3760,(R (R Z5392 u26 26) u90 90)⟩,⟨(R u93 Z1060 93),Z2459,(R (R Z4179 u84 84) u120 120),(R (R (R Z5811 u107 107) u117 117) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z6814 u4 4),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R u93 Z1583 93),(R (R Z2899 u54 54) u64 64),(R (R (R Z4946 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6918,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R Z1893 u38 38),Z3437,(R (R Z5303 u86 86) u117 117)⟩,⟨⟨Z788,Z7630,Z788,Z788⟩,(R Z2186 u122 122),Z3825,(R (R (R Z5416 u26 26) u90 90) u120 120)⟩,⟨(R u7 Z1146 7),(R u57 Z2509 57),Z4352,(R Z6727 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6753 u4 4),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1229 u84 84) u86 86),Z2646,(R Z4662 u120 120)⟩,⟨⟨(R u71 Z321 71),(R (R Z6845 u4 4) u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1658 u94 94) u128 128),(R u124 (R u121 Z3048 121) 124),(R (R Z5121 u84 84) u114 114)⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z7154,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,(R u7 Z1992 7),Z3645,(R (R Z5345 u26 26) u90 90)⟩,⟨(R u65 Z851 65),Z2295,(R Z3895 u76 76),(R Z5628 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6777 u4 4),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1369,Z2672,(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z6868 u4 4),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1726,(R (R Z3235 u61 61) u64 64),(R (R (R (R Z5202 u26 26) u86 86) u90 90) u114 114)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7400,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z2036,Z3718,(R (R (R Z5378 u26 26) u90 90) u117 117)⟩,⟨(R Z964 u84 84),Z2429,(R (R Z4122 u84 84) u86 86),(R (R Z5706 u100 100) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z6799 u4 4),Z88,Z88⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2868,(R (R (R Z4891 u76 76) u114 114) u120 120)⟩,⟨⟨(R u65 Z418 65),Z6889,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1816 u100 100) u107 107),Z3375,(R (R Z5268 u86 86) u107 107)⟩,⟨⟨(R u71 Z742 71),Z7565,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2131 u107 107),Z3776,(R (R (R Z5397 u26 26) u90 90) u114 114)⟩,⟨Z1079,(R (R Z2475 u46 46) u64 64),(R Z4223 u86 86),(R Z5844 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6818 u4 4),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u93 Z1592 93),(R u57 Z2946 57),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6932,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u102 Z1951 102),Z3498,(R (R Z5311 u86 86) u120 120)⟩,⟨⟨Z800,(R Z7738 u28 28),Z800,Z800⟩,Z2196,Z3829,(R Z5470 u120 120)⟩,⟨(R u71 Z1163 71),(R u121 Z2548 121),Z4442,(R Z6733 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6758 u4 4),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1233 u84 84) u120 120),Z2657,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z326 71),(R Z6852 u4 4),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u1 Z1672 1),(R u124 Z3105 124),(R (R Z5133 u84 84) u100 100)⟩,⟨⟨(R u93 Z635 93),Z7212,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u7 Z1997 7),Z3658,(R (R (R Z5349 u26 26) u90 90) u120 120)⟩,⟨Z877,Z2336,(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z5643 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6783 u4 4) u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1374,Z2679,(R (R (R (R Z4796 u26 26) u76 76) u90 90) u120 120)⟩,⟨⟨(R u71 Z362 71),(R Z6874 u4 4),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u102 Z1756 102),(R (R Z3258 u125 125) u128 128),(R (R (R Z5207 u26 26) u86 86) u90 90)⟩,⟨⟨(R u7 Z707 7),Z7421,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2054 u38 38),Z3735,(R (R (R Z5383 u26 26) u90 90) u107 107)⟩,⟨Z969,Z2437,(R Z4138 u84 84),(R Z5780 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6804 u4 4),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u62 (R u30 Z1515 30) 62),(R (R Z2874 u117 117) u120 120),(R (R (R Z4921 u26 26) u86 86) u90 90)⟩,⟨⟨(R u65 Z428 65),Z6893,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1821,Z3385,(R Z5276 u86 86)⟩,⟨⟨(R u71 Z749 71),(R Z7591 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2161 u46 46) u58 58),Z3787,(R (R (R Z5403 u26 26) u90 90) u114 114)⟩,⟨Z1088,Z2487,(R (R (R Z4266 u26 26) u90 90) u100 100),(R Z6713 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6829 u4 4) u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1604,(R u121 Z2957 121),(R (R (R Z5067 u84 84) u86 86) u114 114)⟩,⟨⟨Z514,(R Z6961 u28 28),Z514,Z514⟩,(R u102 Z1957 102),Z3506,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩,⟨⟨Z808,Z7816,Z808,Z808⟩,Z2242,Z3840,(R Z5500 u120 120)⟩,⟨(R u71 Z1171 71),(R (R Z2586 u54 54) u58 58),(R (R Z4478 u100 100) u107 107),(R (R Z6738 u4 4) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6762 u4 4),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 (R u93 Z1274 93) 121),Z2662,(R (R (R (R Z4768 u26 26) u76 76) u86 86) u90 90)⟩,⟨⟨(R u71 Z330 71),(R Z6859 u4 4),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1695 65),(R (R u124 (R Z3119 u122 122) 124) u128 128),(R (R Z5191 u84 84) u120 120)⟩,⟨⟨Z653,Z7274,Z653,Z653⟩,(R u71 Z2016 71),Z3694,(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z2346 u110 110) u125 125),(R Z4010 u76 76),(R Z5649 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6789 u4 4),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1388,Z2735,(R (R (R Z4846 u76 76) u100 100) u120 120)⟩,⟨⟨(R u71 Z367 71),(R Z6878 u4 4),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1773,Z3321,(R Z5239 u86 86)⟩,⟨⟨(R u7 Z716 7),Z7515,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2081 u100 100) u120 120),Z3752,(R (R (R (R Z5387 u26 26) u90 90) u107 107) u120 120)⟩,⟨Z983,(R Z2450 u107 107),(R Z4162 u84 84),(R (R Z5792 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z6810 u4 4),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1560,Z2884,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z440,Z6897,Z440,Z440⟩,Z1829,Z3415,(R (R Z5288 u86 86) u117 117)⟩,⟨⟨Z777,(R Z7596 u28 28),Z777,Z777⟩,Z2171,Z3805,(R (R (R Z5409 u26 26) u90 90) u120 120)⟩,⟨(R u7 Z1137 7),(R (R Z2503 u110 110) u128 128),(R Z4322 u100 100),(R (R Z6721 u4 4) u28 28)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z6835 u4 4),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u30 Z1620 30),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z7061,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u118 (R u102 Z1966 102) 118),Z3547,(R (R Z5322 u26 26) u90 90)⟩,⟨(R u1 Z817 1),Z2247,Z3868,(R Z5597 u100 100)⟩,⟨Z1182,Z2623,(R Z4594 u107 107),(R Z6744 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6750 u4 4),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1203,Z2643,(R (R Z4610 u107 107) u120 120)⟩,⟨⟨(R u71 Z318 71),(R (R Z6842 u4 4) u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1654 u94 94) u128 128),(R u57 Z3034 57),(R (R (R (R Z5085 u26 26) u84 84) u90 90) u120 120)⟩,⟨⟨Z550,Z7077,Z550,Z550⟩,(R u7 Z1986 7),Z3613,(R (R Z5342 u26 26) u90 90)⟩,⟨(R u65 Z845 65),Z2260,Z3883,(R Z5617 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6772 u4 4),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1358,Z2667,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100)⟩,⟨⟨(R u7 Z336 7),(R Z6865 u4 4),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1704 65),(R (R Z3232 u61 61) u64 64),(R (R (R (R Z5199 u26 26) u86 86) u90 90) u107 107)⟩,⟨⟨Z680,Z7300,Z680,Z680⟩,(R u71 Z2023 71),Z3712,(R (R Z5374 u26 26) u90 90)⟩,⟨Z938,Z2413,(R Z4032 u76 76),(R (R (R Z5677 u100 100) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6795 u4 4),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z2830,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u1 Z395 1),Z6886,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1813 u100 100) u107 107),Z3337,(R (R Z5250 u86 86) u100 100)⟩,⟨⟨(R u71 Z736 71),Z7559,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u121 Z2117 121),Z3762,(R (R (R Z5393 u26 26) u90 90) u117 117)⟩,⟨(R (R Z1072 u86 86) u117 117),Z2461,(R (R (R Z4190 u26 26) u86 86) u90 90),(R Z5817 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z6815 u4 4),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,Z1588,(R (R Z2900 u54 54) u64 64),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6924,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u102 Z1899 102),Z3470,(R (R Z5304 u86 86) u120 120)⟩,⟨⟨Z794,Z7632,Z794,Z794⟩,(R (R Z2187 u110 110) u122 122),Z3826,(R (R Z5450 u100 100) u117 117)⟩,⟨(R u7 Z1148 7),(R u57 Z2512 57),(R Z4358 u120 120),(R Z6729 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6754 u4 4) u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R Z1230 u84 84) u86 86) u120 120),Z2648,(R Z4676 u114 114)⟩,⟨⟨(R u71 Z322 71),(R (R Z6846 u4 4) u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1659,(R u121 Z3055 121),(R (R Z5124 u84 84) u120 120)⟩,⟨⟨Z599,Z7167,Z599,Z599⟩,(R u7 Z1993 7),Z3647,(R (R (R Z5346 u26 26) u90 90) u114 114)⟩,⟨(R u65 Z853 65),Z2310,(R Z3939 u107 107),(R Z5629 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6779 u4 4),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1370,Z2673,(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114)⟩,⟨⟨(R u7 Z343 7),(R Z6869 u4 4),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1732,Z3254,(R (R (R Z5203 u26 26) u86 86) u90 90)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7409,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z2047,Z3719,(R (R (R Z5379 u26 26) u90 90) u120 120)⟩,⟨(R Z966 u84 84),Z2430,(R (R Z4124 u84 84) u86 86),(R Z5756 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6801 u4 4),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2869,(R (R Z4895 u76 76) u120 120)⟩,⟨⟨(R u65 Z422 65),Z6890,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1817 u107 107),Z3380,(R Z5269 u86 86)⟩,⟨⟨(R u71 Z745 71),(R Z7578 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2136,Z3778,(R (R (R Z5399 u26 26) u90 90) u117 117)⟩,⟨(R u30 Z1081 30),(R (R Z2477 u46 46) u64 64),(R (R Z4238 u86 86) u117 117),Z5846⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6819 u4 4) u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u93 Z1594 93),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5044 u114 114) u120 120)⟩,⟨⟨Z499,Z6938,Z499,Z499⟩,(R u118 (R u102 Z1953 102) 118),Z3500,(R (R Z5314 u26 26) u90 90)⟩,⟨⟨Z804,(R Z7751 u28 28),Z804,Z804⟩,Z2198,Z3830,(R Z5473 u107 107)⟩,⟨(R u71 Z1165 71),Z2576,(R Z4446 u114 114),(R Z6734 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6759 u4 4),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1234 u84 84) u86 86) u120 120),Z2658,(R (R (R Z4751 u76 76) u84 84) u86 86)⟩,⟨⟨(R u71 Z327 71),(R Z6856 u4 4),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1689 65),(R u124 Z3107 124),(R (R Z5178 u84 84) u114 114)⟩,⟨⟨(R u93 Z641 93),(R Z7217 u28 28),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u71 Z2010 71),Z3663,(R (R Z5351 u26 26) u90 90)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z2342 u110 110) u125 125),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z5644 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6785 u4 4),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1376,Z2682,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z363 71),(R Z6875 u4 4),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1762 u100 100) u114 114),(R (R Z3259 u125 125) u128 128),(R Z5214 u86 86)⟩,⟨⟨(R u7 Z710 7),Z7442,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2055,Z3737,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114)⟩,⟨Z971,Z2441,(R (R Z4143 u84 84) u100 100),Z5782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6806 u4 4),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u62 (R u30 Z1516 30) 62),(R (R Z2875 u117 117) u120 120),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u65 Z430 65),Z6894,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1823,Z3386,(R (R Z5277 u86 86) u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z7592 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2162 u46 46) u58 58),Z3789,(R (R (R (R Z5404 u26 26) u90 90) u114 114) u117 117)⟩,⟨Z1129,Z2489,(R (R Z4274 u26 26) u90 90),(R Z6717 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6831 u4 4),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1606,(R u121 Z2961 121),(R (R (R Z5069 u84 84) u86 86) u117 117)⟩,⟨⟨Z515,Z7049,Z515,Z515⟩,(R u118 (R u102 Z1960 102) 118),Z3509,(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R Z809 u76 76),Z7847,(R Z809 u76 76),(R Z809 u76 76)⟩,Z2243,Z3854,(R (R Z5589 u100 100) u107 107)⟩,⟨(R u71 Z1172 71),Z2613,(R Z4486 u100 100),(R Z6740 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6763 u4 4),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 (R u93 Z1279 93) 121),Z2663,(R (R (R Z4772 u76 76) u86 86) u100 100)⟩,⟨⟨(R u71 Z331 71),(R Z6860 u4 4),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1698 65),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R (R Z5193 u26 26) u86 86) u90 90)⟩,⟨⟨Z654,Z7287,Z654,Z654⟩,(R u71 Z2018 71),Z3696,(R (R (R Z5358 u26 26) u90 90) u100 100)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z2401,(R (R Z4014 u76 76) u107 107),(R Z5651 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6790 u4 4),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1389,(R (R Z2740 u54 54) u61 61),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u71 Z368 71),(R Z6880 u4 4),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1787,Z3323,(R (R Z5241 u86 86) u114 114)⟩,⟨⟨(R u7 Z719 7),Z7520,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u57 Z2086 57),Z3756,(R (R (R Z5389 u26 26) u90 90) u107 107)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z2452 u107 107),(R (R Z4168 u84 84) u114 114),(R (R Z5796 u107 107) u114 114)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6811 u4 4),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u93 Z1580 93),Z2885,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨Z453,Z6898,Z453,Z453⟩,Z1830,Z3424,(R (R Z5289 u86 86) u120 120)⟩,⟨⟨Z780,Z7613,Z780,Z780⟩,Z2177,Z3806,(R (R Z5411 u26 26) u90 90)⟩,⟨(R u7 Z1139 7),(R (R Z2504 u110 110) u128 128),(R Z4334 u107 107),(R Z6723 u4 4)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6837 u4 4),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1637,Z3018,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z7063,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R u118 (R u102 Z1969 102) 118),Z3550,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩,⟨(R u1 Z823 1),Z2249,Z3875,Z5609⟩,⟨Z1193,Z2632,(R (R Z4598 u107 107) u114 114),(R Z6745 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6751 u4 4),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1205,Z2644,(R Z4650 u114 114)⟩,⟨⟨(R u71 Z319 71),(R (R Z6843 u4 4) u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1655 u94 94) u128 128),(R u124 (R u121 Z3045 121) 124),(R (R (R Z5087 u26 26) u84 84) u90 90)⟩,⟨⟨Z553,Z7091,Z553,Z553⟩,(R u7 Z1987 7),Z3633,(R (R (R Z5343 u26 26) u90 90) u107 107)⟩,⟨(R u65 Z847 65),(R u124 Z2280 124),Z3884,(R Z5620 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6774 u4 4),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1363 u28 28),Z2669,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z337 7),(R Z6866 u4 4),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1712,(R (R Z3233 u61 61) u64 64),(R (R (R Z5200 u26 26) u86 86) u90 90)⟩,⟨⟨Z689,Z7302,Z689,Z689⟩,Z2030,Z3713,(R (R (R Z5376 u26 26) u90 90) u114 114)⟩,⟨Z940,Z2426,(R (R Z4038 u76 76) u120 120),(R (R Z5699 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6796 u4 4) u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1485 93),Z2836,(R Z4888 u76 76)⟩,⟨⟨(R u1 Z398 1),Z6887,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1814 u100 100),Z3372,(R (R (R Z5254 u86 86) u100 100) u117 117)⟩,⟨⟨(R u71 Z739 71),Z7561,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u121 Z2126 121),Z3763,(R (R (R Z5394 u26 26) u90 90) u120 120)⟩,⟨Z1077,Z2463,(R (R Z4218 u86 86) u107 107),(R Z5827 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6816 u4 4),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u93 Z1590 93),(R (R Z2904 u54 54) u64 64),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6925,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u102 Z1902 102),Z3471,(R (R (R Z5307 u86 86) u117 117) u120 120)⟩,⟨⟨Z798,Z7727,Z798,Z798⟩,(R (R Z2188 u110 110) u122 122),Z3827,(R (R Z5451 u100 100) u120 120)⟩,⟨(R u71 Z1158 71),(R u57 Z2518 57),(R Z4422 u100 100),(R Z6730 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6756 u4 4),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1231 u84 84) u86 86) u120 120),Z2649,(R Z4696 u117 117)⟩,⟨⟨(R u71 Z324 71),(R (R Z6847 u4 4) u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u1 Z1663 1),(R u121 Z3057 121),(R (R Z5130 u84 84) u100 100)⟩,⟨⟨(R u93 Z628 93),Z7198,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u7 Z1995 7),Z3649,(R (R Z5347 u26 26) u90 90)⟩,⟨(R u65 Z854 65),(R (R Z2318 u46 46) u61 61),(R (R Z3978 u76 76) u84 84),Z5631⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6780 u4 4),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1372,Z2676,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z344 7),(R Z6870 u4 4),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1735 u38 38),Z3256,(R (R (R (R Z5204 u26 26) u86 86) u90 90) u117 117)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7412,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R Z2052 u38 38),Z3722,(R (R Z5381 u26 26) u90 90)⟩,⟨(R Z967 u84 84),Z2431,(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z5757 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6802 u4 4),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z2872 u117 117) u120 120),(R (R Z4904 u84 84) u86 86)⟩,⟨⟨(R u65 Z424 65),(R Z6891 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1819,Z3382,(R (R Z5273 u86 86) u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z7589 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2157 u46 46) u58 58),Z3780,(R (R (R Z5400 u26 26) u90 90) u120 120)⟩,⟨Z1082,(R (R Z2480 u46 46) u64 64),(R (R Z4254 u26 26) u90 90),(R Z5851 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6822 u4 4),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u93 Z1595 93),(R u121 Z2955 121),(R (R (R (R Z5057 u26 26) u84 84) u86 86) u90 90)⟩,⟨⟨Z500,Z6939,Z500,Z500⟩,(R u102 Z1954 102),Z3501,(R (R (R Z5315 u26 26) u90 90) u100 100)⟩,⟨⟨(R Z805 u76 76),(R Z7763 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,Z2207,Z3833,(R (R Z5475 u107 107) u114 114)⟩,⟨(R u71 Z1167 71),(R (R Z2581 u54 54) u58 58),Z4450,(R Z6735 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6760 u4 4),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1235,Z2660,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R u71 Z328 71),(R Z6857 u4 4),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u65 Z1692 65),(R u124 Z3117 124),(R (R (R Z5180 u84 84) u114 114) u120 120)⟩,⟨⟨Z647,(R Z7253 u28 28),Z647,Z647⟩,(R u71 Z2012 71),Z3689,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R Z2344 u110 110) u125 125),(R Z3990 u76 76),Z5646⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6786 u4 4),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1378,Z2685,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R u71 Z365 71),(R Z6876 u4 4),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1770,(R (R Z3260 u125 125) u128 128),(R (R Z5218 u86 86) u117 117)⟩,⟨⟨(R u7 Z713 7),Z7483,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u102 Z2058 102),Z3738,(R (R (R Z5385 u26 26) u90 90) u107 107)⟩,⟨Z974,(R Z2448 u107 107),(R (R Z4144 u84 84) u100 100),(R Z5785 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6807 u4 4),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u62 (R u30 Z1520 30) 62),(R Z2876 u120 120),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R u65 Z431 65),Z6895,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1824,Z3388,(R (R (R Z5281 u86 86) u107 107) u117 117)⟩,⟨⟨Z758,(R Z7594 u28 28),Z758,Z758⟩,Z2164,Z3801,(R (R (R (R Z5405 u26 26) u90 90) u114 114) u120 120)⟩,⟨(R u7 Z1132 7),Z2498,(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z6719 u4 4)⟩⟩,⟨⟨⟨Z268,(R Z6832 u4 4),Z268,Z268⟩,(R u30 Z1608 30),(R u121 Z2962 121),(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨Z519,Z7054,Z519,Z519⟩,(R u118 (R u102 Z1962 102) 118),Z3519,(R (R Z5320 u26 26) u90 90)⟩,⟨⟨Z811,Z7852,Z811,Z811⟩,Z2244,Z3861,(R (R Z5594 u100 100) u117 117)⟩,⟨(R u71 Z1174 71),Z2619,(R Z4496 u100 100),(R Z6741 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6766 u4 4),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 (R u93 Z1280 93) 121),Z2664,(R (R (R Z4775 u76 76) u86 86) u107 107)⟩,⟨⟨(R u71 Z332 71),(R Z6861 u4 4),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1700 65),(R (R u124 (R Z3123 u122 122) 124) u128 128),(R (R (R Z5195 u26 26) u86 86) u90 90)⟩,⟨⟨Z657,Z7290,Z657,Z657⟩,(R u71 Z2019 71),Z3707,(R (R (R (R Z5360 u26 26) u90 90) u100 100) u120 120)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z2402,(R Z4022 u76 76),(R (R Z5663 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6791 u4 4),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1392,(R (R Z2741 u54 54) u61 61),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u71 Z369 71),(R Z6881 u4 4),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1788,Z3326,(R (R Z5243 u86 86) u117 117)⟩,⟨⟨(R u7 Z722 7),Z7535,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u57 Z2089 57),Z3757,(R (R Z5390 u26 26) u90 90)⟩,⟨Z1023,(R Z2453 u107 107),(R Z4172 u84 84),(R (R Z5806 u107 107) u114 114)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6812 u4 4),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u93 Z1581 93),Z2888,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z462,Z6899,Z462,Z462⟩,(R Z1842 u4 4),Z3425,(R Z5291 u86 86)⟩,⟨⟨Z783,Z7614,Z783,Z783⟩,(R (R Z2183 u110 110) u122 122),Z3823,(R (R (R (R Z5412 u26 26) u90 90) u117 117) u120 120)⟩,⟨(R u7 Z1141 7),(R (R Z2506 u110 110) u128 128),Z4342,(R Z6724 u4 4)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z6839 u4 4) u28 28),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1638,(R u57 Z3029 57),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z7068,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R (R u102 Z1972 102) u110 110),Z3551,(R (R (R Z5324 u26 26) u90 90) u120 120)⟩,⟨(R u1 Z828 1),Z2251,Z3880,(R Z5613 u117 117)⟩,⟨Z1195,Z2634,(R Z4602 u107 107),(R Z6746 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6752 u4 4),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1207,Z2645,Z4654⟩,⟨⟨(R u71 Z320 71),(R (R Z6844 u4 4) u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1656 u94 94) u128 128),(R u124 (R u121 Z3046 121) 124),(R Z5119 u84 84)⟩,⟨⟨Z559,Z7148,Z559,Z559⟩,(R u7 Z1990 7),Z3642,(R (R Z5344 u26 26) u90 90)⟩,⟨(R u65 Z849 65),(R (R (R Z2290 u76 76) u100 100) u107 107),Z3885,(R (R Z5621 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6775 u4 4),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1368,Z2670,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩,⟨⟨(R u7 Z338 7),(R Z6867 u4 4),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1720,(R (R Z3234 u61 61) u64 64),(R (R (R Z5201 u26 26) u86 86) u90 90)⟩,⟨⟨(R Z699 u94 94),Z7398,(R Z699 u94 94),(R Z699 u94 94)⟩,Z2035,Z3716,(R (R Z5377 u26 26) u90 90)⟩,⟨Z954,Z2427,(R (R Z4058 u26 26) u90 90),(R (R Z5704 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6798 u4 4),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1487 93),Z2851,(R (R Z4889 u76 76) u114 114)⟩,⟨⟨(R u65 Z415 65),Z6888,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1815 u100 100) u107 107),Z3373,(R (R Z5257 u86 86) u100 100)⟩,⟨⟨(R u71 Z740 71),Z7563,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u121 Z2128 121),Z3775,(R (R Z5396 u26 26) u90 90)⟩,⟨(R u30 Z1078 30),Z2472,(R Z4221 u86 86),(R Z5842 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6817 u4 4),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u93 Z1591 93),(R u57 Z2945 57),(R (R (R Z4949 u26 26) u90 90) u120 120)⟩,⟨⟨(R Z491 u90 90),Z6927,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1923 u117 117),Z3472,(R (R Z5309 u86 86) u117 117)⟩,⟨⟨Z799,Z7731,Z799,Z799⟩,Z2194,Z3828,(R Z5469 u117 117)⟩,⟨(R u71 Z1161 71),(R u121 Z2547 121),(R Z4434 u107 107),(R Z6731 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6757 u4 4),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1232 u86 86) u120 120),Z2652,(R Z4718 u117 117)⟩,⟨⟨(R u71 Z325 71),(R Z6849 u4 4),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u1 Z1666 1),(R u121 Z3059 121),(R (R (R Z5132 u84 84) u100 100) u114 114)⟩,⟨⟨(R u93 Z631 93),Z7204,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u7 Z1996 7),Z3651,(R (R (R Z5348 u26 26) u90 90) u117 117)⟩,⟨(R u65 Z856 65),(R (R Z2320 u46 46) u61 61),(R (R Z3982 u76 76) u86 86),(R (R Z5640 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6782 u4 4),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1373,Z2678,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z6872 u4 4),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u102 Z1743 102),Z3257,(R (R (R (R Z5205 u26 26) u86 86) u90 90) u120 120)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z7413 u28 28),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R Z2053 u38 38),Z3733,(R (R (R Z5382 u26 26) u90 90) u107 107)⟩,⟨(R Z968 u84 84),Z2435,(R Z4130 u84 84),(R (R Z5758 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6803 u4 4),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z2873 u117 117) u120 120),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z427 65),Z6892,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1820,Z3384,(R (R Z5274 u86 86) u120 120)⟩,⟨⟨(R u71 Z748 71),(R Z7590 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2159 u46 46) u58 58),Z3782,(R (R Z5402 u26 26) u90 90)⟩,⟨(R u30 Z1087 30),Z2485,(R (R Z4262 u26 26) u90 90),(R (R Z5870 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6824 u4 4),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1598,(R u121 Z2956 121),(R (R Z5063 u84 84) u86 86)⟩,⟨⟨Z503,Z6941,Z503,Z503⟩,(R u118 (R u102 Z1956 102) 118),Z3505,(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R Z806 u76 76),(R Z7767 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,Z2212,Z3835,(R Z5484 u117 117)⟩,⟨(R u71 Z1169 71),(R (R Z2582 u54 54) u58 58),(R Z4458 u120 120),(R Z6737 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6761 u4 4),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1256 u26 26) u29 29),Z2661,(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R u71 Z329 71),(R Z6858 u4 4),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u65 Z1694 65),(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R Z5189 u84 84) u117 117)⟩,⟨⟨Z652,(R Z7254 u28 28),Z652,Z652⟩,(R u71 Z2013 71),Z3691,(R (R (R Z5355 u26 26) u90 90) u100 100)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z2345 u110 110) u125 125),(R (R Z4002 u76 76) u100 100),(R (R Z5647 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6788 u4 4),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1384,(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120),(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨(R u71 Z366 71),(R Z6877 u4 4),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1771,(R (R Z3261 u125 125) u128 128),(R (R Z5219 u86 86) u120 120)⟩,⟨⟨(R u7 Z714 7),(R Z7491 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u102 Z2071 102),Z3739,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117)⟩,⟨Z977,(R Z2449 u107 107),(R (R Z4154 u84 84) u107 107),(R (R Z5790 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6808 u4 4) u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1553,(R Z2877 u117 117),(R (R (R Z4940 u26 26) u90 90) u100 100)⟩,⟨⟨Z436,Z6896,Z436,Z436⟩,Z1826,Z3390,(R (R (R Z5282 u86 86) u107 107) u120 120)⟩,⟨⟨Z771,(R Z7595 u28 28),Z771,Z771⟩,Z2166,Z3803,(R (R (R Z5407 u26 26) u90 90) u114 114)⟩,⟨(R u7 Z1135 7),(R (R Z2501 u110 110) u128 128),Z4318,(R Z6720 u4 4)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6834 u4 4),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1614,(R u121 Z2963 121),(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z540 u76 76),Z7060,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u102 Z1963 102),Z3545,(R (R (R Z5321 u26 26) u90 90) u114 114)⟩,⟨(R u1 Z814 1),Z2246,Z3866,(R (R Z5595 u100 100) u120 120)⟩,⟨(R u71 Z1175 71),Z2620,(R Z4554 u107 107),(R Z6743 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6769 u4 4) u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1341,Z2665,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z333 71),(R Z6863 u4 4),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1701 65),Z3211,(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100)⟩,⟨⟨Z663,Z7293,Z663,Z663⟩,(R u71 Z2021 71),Z3708,(R (R (R Z5362 u26 26) u90 90) u100 100)⟩,⟨Z922,Z2404,(R (R Z4026 u76 76) u114 114),(R (R Z5675 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6793 u4 4),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1393,Z2826,(R (R Z4865 u76 76) u120 120)⟩,⟨⟨(R u71 Z370 71),Z6884,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1790,Z3328,(R (R Z5244 u86 86) u120 120)⟩,⟨⟨(R u7 Z723 7),Z7544,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u57 Z2095 57),Z3758,(R (R (R Z5391 u26 26) u90 90) u114 114)⟩,⟨(R Z1044 u29 29),Z2454,(R (R Z4177 u84 84) u120 120),(R (R Z5808 u107 107) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z6813 u4 4),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u93 Z1582 93),Z2897,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z484,Z6900,Z484,Z484⟩,Z1871,Z3427,(R (R (R Z5300 u86 86) u114 114) u120 120)⟩,⟨⟨Z787,Z7627,Z787,Z787⟩,(R (R Z2185 u110 110) u122 122),Z3824,(R (R (R Z5414 u26 26) u90 90) u117 117)⟩,⟨(R u7 Z1145 7),Z2507,Z4350,(R Z6726 u4 4)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R (R Z6840 u4 4) u28 28),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1640,(R u57 Z3030 57),(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z545 u107 107),Z7074,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u7 Z1981 7),Z3559,(R (R Z5326 u26 26) u90 90)⟩,⟨(R u65 Z840 65),Z2253,Z3881,(R Z5614 u120 120)⟩,⟨Z1197,Z2635,(R Z4604 u107 107),(R Z6747 u4 4)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15691 ok15691)
