import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31052 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726475) (lf 118759067680816) (lf 90117)) (node (lf 53330676293657) (lf 112155286781996) (lf 53330676293657) (lf 53330676293657)) (node (lf 6912860231) (lf 1080980467258097748) (lf 6912860231) (lf 6912860231)) (node (lf 1630363545429098538) (lf 138003205521478) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1400971) (lf 126453166161978) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 1008905279020417076) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 16442785800) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7453232278088559411208) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 8855247886883911794712) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 8855301946572114755638) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 1130522263792844822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211535) (lf 118756651761676) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 9150404801462079504412) (lf 101715094462601) (lf 101715094462601)) (node (lf 434221) (lf 1080990361923141690) (lf 434221) (lf 434221)) (node (lf 123710025195727) (lf 1130522264866586662) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391829) (lf 10335338522) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597575) (lf 981870490002604060) (lf 130854232637510) (lf 1597575)) (node (lf 15235113123) (lf 1035933474257109036) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1008926170412744794) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 1103503968992739416) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 116557292945492) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 864790092957876276) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 138001058463756) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 936849886690279432) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 864774698452910104) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 1035927976967716918) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1130514567479771162) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 107762072190996) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 918820091662532636) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550622) (lf 954868682575216704) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212121) (lf 16443064362) (lf 123710025212121) (lf 123710025212121)) (node (lf 3514795) (lf 107756837699616) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 123151745122315) (lf 114361960628286) (lf 2483200005)) (node (lf 1368103) (lf 8456421420) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 126452293779558) (lf 1679437) (lf 1679437)) (node (lf 202317723713616) (lf 828743704423596040) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695879) (lf 119856096428122) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 1080962874132316212) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1130494775867523092) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 7674755336560062316552) (lf 2007261) (lf 2007261))) (node (node (lf 7822230218758660702340) (lf 9150593950447406153752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 105561572507706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 138002265882656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 882806692101259286) (lf 3309867) (lf 3309867))) (node (node (lf 2214830107) (lf 8412724189696705167388) (lf 2214830107) (lf 2214830107)) (node (lf 4765294659) (lf 8486529200181396406336) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 16443179078) (lf 15369789603) (lf 15369789603)) (node (lf 3309935) (lf 936838887815823396) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 98963160465419) (lf 122058944790596) (lf 319495)) (node (lf 11208532105) (lf 131948912394284) (lf 11208532105) (lf 11208532105)) (node (lf 121510062301325) (lf 1130496974085505032) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 84671522357256) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 9150287705672744402968) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 981884780365168694) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 1130534358286712852) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 882782497342226444) (lf 3350935) (lf 3350935))) (node (node (lf 711652314142883974) (lf 1080949679992438812) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526425) (lf 7114244154) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 137999715713060) (lf 15101305045) (lf 15101305045)) (node (lf 3342663) (lf 114359276273686) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 981883680853491756) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 1008922871206690900) (lf 117111747289283) (lf 117111747289283)) (node (lf 56631493189671) (lf 16443228222) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506553) (lf 8191327237512327004198) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 864774700399067160) (lf 12752191550) (lf 286731)) (node (lf 87046201075363972919787536) (lf 123151745237036) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973270597) (lf 119855223881814) (lf 5973270597) (lf 5973270597)) (node (lf 16175177933) (lf 2056262) (lf 16175177933) (lf 16175177933))) (node (node (lf 80999653353768227677749252) (lf 9060728890) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 1080962874132086836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 1130485979237498892) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 6494019600652427411464) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 7084369463003828371480) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8855392018564662329398) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1130534358420930582) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 82473304375316) (lf 3326223) (lf 3326223))) (node (node (lf 119307280490633) (lf 85767678803996) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356244535) (lf 136347495776314) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269373598) (lf 1130534359494672422) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359063) (lf 11140382752) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 1116978478555529244) (lf 972891881070067792) (lf 1335443)) (node (lf 55528894341157) (lf 105561572507692) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1035947768177016922) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 16846143582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 1117009265149542484) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 8855355988668131672116) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 1130514566540247052) (lf 132505178579089) (lf 132505178579089)) (node (lf 25233924214) (lf 1071957875511640072) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516339658901) (lf 954846689658306584) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512784544503578646) (lf 100064014712886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901657) (lf 16845586458) (lf 8120901657) (lf 8120901657)) (node (lf 3244321) (lf 7969930269934786052116) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 8486457122796149047324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1035933474257289280) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 1130507971886301232) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457381) (lf 114354578571296) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000343173) (lf 9329000492) (lf 130854635290686) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 119855223881772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104460) (lf 136347898544234) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507191877809) (lf 7969660047360073564168) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600842271574581133446) (lf 1035951068658057312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 8855464075059188760628) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130500273425743892) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 114358336749576) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 30238247673875) (lf 1035911485635477528) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526455) (lf 1008918473160097850) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350171) (lf 138003608223776) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260721) (lf 12349259798) (lf 3260721) (lf 3260721))) (node (node (lf 86322065875085) (lf 1035913684658733084) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 8855473088855513284672) (lf 13624713411) (lf 13624713411)) (node (lf 195719848542276) (lf 138003206307928) (lf 195719848542276) (lf 195719848542276)) (node (lf 3441009) (lf 118758262374436) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 100064618299446) (lf 999913472794427462) (lf 1368199)) (node (lf 12416589989) (lf 131949851967532) (lf 12416589989) (lf 12416589989)) (node (lf 8707854109071898132620) (lf 138001058430984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 855758700152094728) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 954846689523761176) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333661712) (lf 100062672142390) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9002984002601856041108) (lf 1130494776001740822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3383707) (lf 7969759128750899150860) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 7527082315773431414812) (lf 1253401) (lf 1253401)) (node (lf 9150449853405433594008) (lf 1035947767908483130) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14832803997) (lf 1130525563267301412) (lf 14832803997) (lf 14832803997)) (node (lf 3162443) (lf 101165404782618) (lf 3162443) (lf 3162443))) (node (node (lf 6375858207) (lf 98963160465452) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 116556688965716) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219110) (lf 138001863196740) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3416479) (lf 101166478835754) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035911486239457304) (lf 972885284000301124) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 131948912001068) (lf 2885984291) (lf 2885984291)) (node (lf 5973270537) (lf 123153758814294) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 1130525565817438282) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479126669) (lf 105562445103168) (lf 112710479126669) (lf 112710479126669)) (node (lf 95668988559498) (lf 7822284277342989189172) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712209) (lf 137998104789004) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 7231916385199915925512) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 1026904284635545624) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 100062672371766) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 1130494776270176282) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162391) (lf 9932374036) (lf 3162391) (lf 3162391))) (node (node (lf 972861642219094152) (lf 85769020981276) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705591) (lf 136347898544186) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1130507971483648042) (lf 1843297) (lf 1843297)) (node (lf 3473755) (lf 107764488110112) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 3892674567) (lf 14497022040) (lf 1089541)) (node (lf 12148056227) (lf 1008922871206674476) (lf 12148056227) (lf 12148056227)) (node (lf 120410416455883) (lf 119855224012890) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235982) (lf 5682227753418909384712) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1302673) (lf 126452897726550) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 8412670159695316156468) (lf 7449485359) (lf 7449485359)) (node (lf 1080978823360118928) (lf 16845471756) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905708437720) (lf 104462731952136) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117110136316053) (lf 954846692342661144) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505339063) (lf 105558888153146) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930329) (lf 137999849668640) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162407) (lf 7010456384819777716246) (lf 3162407) (lf 3162407))) (node (node (lf 711654513434574986) (lf 1026906483659030556) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362477601) (lf 8265123235300205346880) (lf 4362477601) (lf 4362477601)) (node (lf 123709823844560) (lf 1130514568956166192) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457383) (lf 999917870841004064) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 8456077323) (lf 13153910852) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1035953265466703916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 1130484879457419272) (lf 130306155323595) (lf 130306155323595)) (node (lf 1085498367919390896) (lf 675614715594063880) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 126452897923174) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 9150620987438333214772) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 134700107087892) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 130851011411976) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 85765799641116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 1026937269984591930) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 1130494776941264932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522871) (lf 7674728322658879438870) (lf 3522871) (lf 3522871))) (node (node (lf 990878240020267148) (lf 9150666010240467468316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 1080969472141819968) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 138004682702958) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391859) (lf 12349390886) (lf 3391859) (lf 3391859)))) (node (node (node (lf 684626317392527492) (lf 1035927978913873974) (lf 14898937926) (lf 684626317392527492)) (node (lf 101166882275492) (lf 8486322028001467220020) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465227) (lf 137997836664840) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 936823494652723208) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1116976278525018136) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 7527136373262611120182) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 1130507970141470742) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 12349177868) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 8486313007608072929308) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 1026943867054456890) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 1130496976098770982) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375437) (lf 909828290133966874) (lf 3375437) (lf 3375437))) (node (node (lf 12819095703) (lf 100059450884140) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 1008922873220038740) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365720846502) (lf 1130525565414785092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441023) (lf 7969849217236121141290) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 85771235459100) (lf 114361557975110) (lf 1335429)) (node (lf 11476983971) (lf 954868679756480556) (lf 11476983971) (lf 11476983971)) (node (lf 5973352457) (lf 126450951569494) (lf 5973352457) (lf 5973352457)) (node (lf 69826572574823) (lf 1130525566220091472) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918813498284261508) (lf 954875280248963148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 8486367063997741006900) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1103475376589717516) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 855785093397463048) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 83571339903000) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296319124) (lf 8486529194683838267446) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288981) (lf 1130507970409906202) (lf 6510288981) (lf 6510288981)) (node (lf 3293463) (lf 972878684514615316) (lf 3293463) (lf 3293463))) (node (node (lf 972878684850651272) (lf 864776896133988380) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115691372719) (lf 8855355995265201438784) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332287299617) (lf 1130517867088445482) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375457) (lf 122058139484192) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 105557411594251) (lf 7969876249829001691198) (lf 4630585349)) (node (lf 15369412773) (lf 119852807929900) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 1117015861346893920) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080995317645164718) (lf 7231754255613330292744) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433739) (lf 1008926172358901850) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 954862085505450036) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 134700106776596) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 936823494653034504) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283269) (lf 1116976278525362200) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 1035933474257109050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204568) (lf 138001460477984) (lf 136354006204568) (lf 136354006204568)) (node (lf 3309863) (lf 999881586956828694) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 85770363387932) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953567416) (lf 8412724209487914467392) (lf 12953567416) (lf 12953567416)) (node (lf 7181492323) (lf 16443113520) (lf 7181492323) (lf 7181492323)) (node (lf 3457387) (lf 7969786163542802956324) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 918833285130780683) (lf 8191291225207982391364) (lf 13221798021)) (node (lf 15503646887) (lf 125352782102572) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 137997836353544) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 693629111553441800) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 702645110525100056) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 864791188308705334) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531272257522401300) (lf 1103500665894404116) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 828747003226963980) (lf 3252619) (lf 3252619))) (node (node (lf 87421443301523) (lf 85767678689308) (lf 87421443301523) (lf 87421443301523)) (node (lf 136902151184565) (lf 119852807929914) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305051) (lf 1130500274499485732) (lf 15101305051) (lf 15101305051)) (node (lf 3162439) (lf 936831191234428950) (lf 3162439) (lf 3162439))) (node (node (lf 2214846487) (lf 98959939239980) (lf 2214846487) (lf 2214846487)) (node (lf 5704884293) (lf 1117004865827684428) (lf 5704884293) (lf 5704884293)) (node (lf 1099004218327990436) (lf 1130517868430622782) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408249) (lf 11140644902) (lf 3408249) (lf 3408249)))) (node (node (node (lf 352267) (lf 112155286781963) (lf 118761215164496) (lf 352267)) (node (lf 101166882259080) (lf 918833285130829876) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 1103500665089097736) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 7969732104954111623176) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 7822230218754297856024) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880016) (lf 8265006136212335362102) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 65426780905495) (lf 137998776188950) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 9395814412) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233353) (lf 819740897981153308) (lf 48930482233353) (lf 48930482233353)) (node (lf 483357) (lf 1080989262411497530) (lf 483357) (lf 483357)) (node (lf 69825364451415) (lf 1130511269750145062) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490125) (lf 8191210137324945391642) (lf 3490125) (lf 3490125))) (node (node (lf 53328528793629) (lf 100062672109612) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026937276964839556) (lf 1035944470984310868) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1108016365720846502) (lf 138002265882694) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 105562176487435) (lf 972878686393663536) (lf 105562176487435) (lf 105562176487435)))))) (node (node (node (node (node (lf 155653) (lf 810731504870522904) (lf 909831590682116158) (lf 155653)) (node (lf 87045020344130017658339344) (lf 116553870164012) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6912925767) (lf 1117009264277127252) (lf 6912925767) (lf 6912925767)) (node (lf 1630363545428901930) (lf 134705073340486) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1663115) (lf 7114014727) (lf 1663115) (lf 1663115)) (node (lf 32438747488291) (lf 1026919677798334516) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 16845438984) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 7674593206973476683784) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 9150395792063801491480) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 9150449851752004452406) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1130525562327777302) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 122055186694156) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507017) (lf 864776894657544220) (lf 119307280507017) (lf 119307280507017)) (node (lf 434205) (lf 1117019159478976570) (lf 434205) (lf 434205)) (node (lf 123710025195679) (lf 1130525563401519142) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424597) (lf 114359544709146) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 1008892087498440732) (lf 936859785516154954) (lf 1204363)) (node (lf 8338730055520019054755) (lf 105560230330412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 8855446081551400173658) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833839) (lf 16443441240) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385041) (lf 1008922873824018516) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 7822338320538517733428) (lf 3288703013) (lf 3288703013)) (node (lf 132506252353743) (lf 1130507969470382092) (lf 132506252353743) (lf 132506252353743)) (node (lf 136356019617974) (lf 972878683709308936) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117108525670547) (lf 9150449835259330035736) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 8855473083357955145782) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 1130517866014703642) (lf 8120967257) (lf 8120967257)) (node (lf 3293467) (lf 936830091722801172) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 8486421093999130017820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935485086) (lf 981890277923536960) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212113) (lf 16845717546) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375461) (lf 936856480001851424) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 125351036813323) (lf 8191327250706466537534) (lf 4630683653)) (node (lf 30239724199971) (lf 1008926169741606956) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388921925) (lf 9150666050922397696102) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723713584) (lf 7231790284410349322248) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433759) (lf 1117012563684425818) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 98964502921268) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1103475377126588436) (lf 5839151123) (lf 5839151123)) (node (lf 1941725) (lf 111059801817096) (lf 1941725) (lf 1941725))) (node (node (lf 7822230220957683957892) (lf 8486529178191163850776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 954875276826345530) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275530) (lf 138002668584992) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 101165136658454) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 9150611967044938924060) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 9150611986836148224064) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 16845832262) (lf 15504007363) (lf 15504007363)) (node (lf 3342703) (lf 999889283538534436) (lf 3342703) (lf 3342703)))) (node (node (node (lf 581639) (lf 1080962874132037643) (lf 130855037943876) (lf 581639)) (node (lf 12416589991) (lf 136347495776300) (lf 12416589991) (lf 12416589991)) (node (lf 130306155323533) (lf 1103478674856214536) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056437) (lf 747672307484590088) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 702645113209454616) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 1008906378532044854) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 1130488178931875862) (lf 121510330671253) (lf 121510330671253)) (node (lf 3482023) (lf 999876089398689804) (lf 3482023) (lf 3482023))) (node (node (lf 819738705199775878) (lf 1116978477548273692) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711688377) (lf 8456421434) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 1130514568150859812) (lf 15101305037) (lf 15101305037)) (node (lf 3408201) (lf 8191327228716233981974) (lf 3408201) (lf 3408201))) (node (node (lf 6375596059) (lf 1008905279020367916) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 116555346788436) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 16845881406) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539321) (lf 118758396592166) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 918817895927611416) (lf 1071961177267748926) (lf 286739)) (node (lf 87046201075363972785569808) (lf 125351036928044) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4765294601) (lf 1026943867054456918) (lf 4765294601) (lf 4765294601)) (node (lf 15906676941) (lf 138004682096710) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 918839882200645639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 1116991671687921716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1103466580496564236) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7231889363602151653384) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 819738703521300504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 819754100241744018) (lf 9150539923744552026166) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106603545) (lf 134700509429786) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178773) (lf 828747003763834900) (lf 3178773) (lf 3178773))) (node (node (lf 119309428007061) (lf 981870486714007580) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356244527) (lf 8456585274) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 1103478677137915946) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490135) (lf 11408850976) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 999913478834339920) (lf 1597587)) (node (lf 10773348927599370608674) (lf 1008918473160097836) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 99740291179273090748661770) (lf 8855473103149164445786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 1130534363252768862) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81605370723245044590002182) (lf 119855827861590) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 918833288486420532) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 1130517865075179532) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161176) (lf 7231979435594699227144) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525703317) (lf 8486457120597125791768) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512780695877238806) (lf 1116992771602710582) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 1130534358689366042) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 114359142055956) (lf 3277089) (lf 3277089))) (node (node (lf 87421711769747) (lf 8855392004271011168284) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592305) (lf 105560230510656) (lf 4362592305) (lf 4362592305)) (node (lf 123709958095064) (lf 1130511270421233712) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506533) (lf 118753161953312) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 131948911886347) (lf 936856480001867844) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1035951066443415596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495237412451287052) (lf 1117024657439916144) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507057660081) (lf 8191020976244990836744) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 9150611980239078457396) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1103486372243030036) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 8191327221019652587528) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 30238650343447) (lf 1116976278525526040) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 112157300195386) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066907) (lf 2007072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 1071957876451164182) (lf 3309873) (lf 3309873))) (node (node (lf 86321998758028) (lf 1080949679992946716) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161584323) (lf 1035933475868033088) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542244) (lf 138003608961118) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457393) (lf 936849888703545382) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 954863185621057590) (lf 13959299142) (lf 1122313)) (node (lf 11879620745) (lf 136347898544172) (lf 11879620745) (lf 11879620745)) (node (lf 8707854107422429315212) (lf 1130507969201946632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 882780298318970888) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 83568655433752) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 1080963973643714614) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 1130496975025029142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 7822230220953321111580) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228341803) (lf 119853881704506) (lf 4228341803) (lf 4228341803)) (node (lf 14832738461) (lf 16443015204) (lf 14832738461) (lf 14832738461)) (node (lf 3195211) (lf 882790193923620890) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 1080962874132037676) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 1008922871877861460) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238163494748198) (lf 1130517868833275972) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359103) (lf 909828291207708714) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 1080947482513244184) (lf 13154844740) (lf 1106053)) (node (lf 2886000675) (lf 136347495383084) (lf 2886000675) (lf 2886000675)) (node (lf 5973352517) (lf 1035953265466703958) (lf 5973352517) (lf 5973352517)) (node (lf 69826572574827) (lf 16443326538) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112710479093893) (lf 981890277923356679) (lf 112710479093893) (lf 112710479093893)) (node (lf 11678343306) (lf 8043645206227906461748) (lf 11678343306) (lf 11678343306)) (node (lf 7583965263) (lf 1103472078054785036) (lf 7583965263) (lf 7583965263)) (node (lf 8523800663) (lf 7453277314084833198088) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801155093) (lf 83569997725720) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 100064014549046) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901719) (lf 1130496975293464602) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 855785094202769428) (lf 3211543) (lf 3211543))) (node (node (lf 972878684850667668) (lf 1080949679992553500) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823216705583) (lf 918839882871832640) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 1130511270018580522) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490139) (lf 12348604448) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 3892674571) (lf 1071975470918910040) (lf 872488965)) (node (lf 15369281699) (lf 1026937269984591916) (lf 15369281699) (lf 15369281699)) (node (lf 120410282221763) (lf 1080983765792981082) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436235950) (lf 630578716770140168) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433745) (lf 126450683002891) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8486457135990288580660) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 1130534357749841932) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905708437688) (lf 7453367386077380771848) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516339626117) (lf 981868287690981400) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841239) (lf 981890277923356730) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 138000118136864) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211559) (lf 8191048005539336503318) (lf 3211559) (lf 3211559))) (node (node (lf 8043492070650799079562) (lf 1035913683047989276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 8412697187890150195264) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 1130517867491098672) (lf 1859683) (lf 1859683)) (node (lf 3359083) (lf 14496235552) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 9329164332) (lf 7674755369545411149892) (lf 13221601413)) (node (lf 12282290339) (lf 125351439925292) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082829) (lf 1130485978969063432) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507124760752) (lf 7969669054559328321544) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5435957261) (lf 136348770959466) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1035926878798266420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522515988) (lf 137998641971220) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 864776894657429532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136901614297241) (lf 116555346772026) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 1103475378200330276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244351) (lf 7969876227838769135638) (lf 3244351) (lf 3244351))) (node (node (lf 120956816359564) (lf 1080949680932519964) (lf 120956816359564) (lf 120956816359564)) (node (lf 1017928978064244931) (lf 1116998269160849472) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307497435301) (lf 1130511271360757822) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424627) (lf 8191210143922015158310) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1138699) (lf 105557411708935) (lf 15972810822) (lf 1138699)) (node (lf 96768164659336) (lf 8855256909476329340980) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465223) (lf 1103492968507588616) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 972852292208558088) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 83571339788312) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 7822284278442500816950) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 1103489670912180246) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 1071957875780075532) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 8855247889082935050268) (lf 48930482233367) (lf 48930482233367)) (node (lf 532539) (lf 1117015860944044090) (lf 532539) (lf 532539)) (node (lf 69825498701911) (lf 1130500274633703462) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391821) (lf 936849887898239002) (lf 3391821) (lf 3391821))) (node (node (lf 14966579351) (lf 864791188308672556) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878448541828) (lf 9150611997831264501844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857387704486) (lf 16443277380) (lf 130857387704486) (lf 130857387704486)) (node (lf 3473791) (lf 107763548586026) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 810733704162213916) (lf 118759604551750) (lf 1597573)) (node (lf 12013854883) (lf 105558888153132) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061658427460) (lf 126452293746774) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 62129856897103) (lf 16443375696) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 918820095555379338) (lf 1026932874287022156) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288703019) (lf 864790091615698996) (lf 3288703019) (lf 3288703019)) (node (lf 7584096337) (lf 1130496974353940492) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 882806691161735176) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 7822284261949826400280) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 1026920777712959542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 1130511268944838682) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 12349243412) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 8043645193033766928412) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 954868679890862144) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 1103500667370799146) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408225) (lf 1507360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 116553870049291) (lf 107764890763326) (lf 1409392645)) (node (lf 15369281669) (lf 125351037157420) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 1117018060370149476) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 7453115184498247565320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 1008926172627337306) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 1008905279020646452) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 137998641659924) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 972852292208869384) (lf 2056429) (lf 2056429))) (node (node (lf 6641530511650192507012) (lf 83571340132376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 105560230330426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007576) (lf 138001863180320) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326247) (lf 8191102048734865047574) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 8486484144393913319452) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 8855446067257749012544) (lf 12953567408) (lf 12953567408)) (node (lf 7181459523) (lf 16845766704) (lf 7181459523) (lf 7181459523)) (node (lf 3506539) (lf 12349374500) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1105927) (lf 98965106901044) (lf 114362363281476) (lf 1105927)) (node (lf 8486322024707295297670) (lf 126450951569452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 1130493675550572552) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 828747002958528520) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 8412417942723020161048) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 918834384642457654) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 1130525562193559572) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 7231817308207136849932) (lf 3285391) (lf 3285391))) (node (node (lf 100615582834835) (lf 1026906483658686492) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 123151745466426) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 138001058660388) (lf 14832853205) (lf 14832853205)) (node (lf 3211591) (lf 972859988790263830) (lf 3211591) (lf 3211591))) (node (node (lf 4228128799) (lf 864790088797028396) (lf 4228128799) (lf 4228128799)) (node (lf 6778626117) (lf 9150593979034708475980) (lf 6778626117) (lf 6778626117)) (node (lf 9003074083391570215076) (lf 1103500668712976446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424633) (lf 7674755353052736733222) (lf 3424633) (lf 3424633)))) (node (node (node (lf 614411) (lf 119855827861562) (lf 122059750096976) (lf 614411)) (node (lf 1400875) (lf 954862082686664756) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130522262853320712) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 90169080578056) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 810731501582188568) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8412580088802280210486) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1130514567211335702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 111060070252556) (lf 3260685) (lf 3260685))) (node (node (lf 84122774184073) (lf 7084369465202851627036) (lf 84122774184073) (lf 84122774184073)) (node (lf 532533) (lf 1117018059967332410) (lf 532533) (lf 532533)) (node (lf 105784551419033653416149022) (lf 137999849930790) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178833) (lf 7674728324857902694426) (lf 3178833) (lf 3178833))) (node (node (lf 53328528777241) (lf 1080963973643681836) (lf 53328528777241) (lf 53328528777241)) (node (lf 5839052867) (lf 1080980466318524500) (lf 5839052867) (lf 5839052867)) (node (lf 61030076801099) (lf 134704133701702) (lf 61030076801099) (lf 61030076801099)) (node (lf 112159246352395) (lf 12349472816) (lf 112159246352395) (lf 112159246352395)))))) (node (node (node (node (node (lf 286725) (lf 819738704125280280) (lf 972881985465417790) (lf 286725)) (node (lf 87046200935750735069642768) (lf 5771837484) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 119853881704534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 138003608223814) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155085) (lf 7114014731) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 1035926877187293236) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1130534357481406472) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 8191102041038283653128) (lf 2007221) (lf 2007221))) (node (node (lf 14161207443) (lf 810731504266543128) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 918834386655871030) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 16442900502) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007063) (lf 918820090991296540) (lf 119309428007063) (lf 119309428007063)) (node (lf 368669) (lf 126452293746746) (lf 368669) (lf 368669)) (node (lf 123160269373646) (lf 16443031590) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473749) (lf 8191327230915257237530) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335435) (lf 1035913685531148316) (lf 972888582535184458) (lf 1335435)) (node (lf 1351717) (lf 1080969471201902636) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 9150593986731289870426) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 16846094424) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647185) (lf 1026937272333533268) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 8412634130898297126964) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 134699570216972) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 999900281473581064) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283283) (lf 864774699795087384) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1035927978309894198) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288921) (lf 1130522264061280282) (lf 6510288921) (lf 6510288921)) (node (lf 3178785) (lf 972858889278636052) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 9150503880653881835548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 1008911876090413120) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025179345) (lf 1130534359763107882) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391845) (lf 999906875724562464) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 126453166161964) (lf 118760007204926) (lf 4630814725)) (node (lf 56628540137507) (lf 1035947767908483116) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921869) (lf 1117019159881777254) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792661942320) (lf 666607516339306504) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695903) (lf 119855828156506) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 9150593965840568942644) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1130496974890811412) (lf 14698586323) (lf 14698586323)) (node (lf 137455329968348) (lf 7969930263337716285448) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7822230220957885309060) (lf 8855464059666025971736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 112155958018106) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 134704670638112) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 936849887629803542) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 1035913683316555804) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1026926276613275712) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 138002266783818) (lf 15504007331) (lf 15504007331)) (node (lf 3375473) (lf 11006427172) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122439) (lf 1116991672695062580) (lf 13556596806) (lf 1122439)) (node (lf 11879637129) (lf 8456585260) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 1130500272620437512) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 792708304429383688) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 810731499300421656) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 1026920777309962294) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 137998775877654) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 9395503116) (lf 3514795) (lf 3514795))) (node (node (lf 819742003801809030) (lf 85770363043868) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 136902151184537) (lf 1008926169741606970) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304989) (lf 1130517866685792292) (lf 15101304989) (lf 15101304989)) (node (lf 3457353) (lf 118757322850326) (lf 3457353) (lf 3457353))) (node (node (lf 4228112407) (lf 1026919677798285356) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1080980466318360660) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1130534361105285182) (lf 65427854647335) (lf 65427854647335)) (node (lf 3187075) (lf 122056931524646) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 83571944112152) (lf 107764488126532) (lf 548883)) (node (lf 1335331) (lf 126450682773548) (lf 1335331) (lf 1335331)) (node (lf 5973352519) (lf 1080987063388209238) (lf 5973352519) (lf 5973352519)) (node (lf 131957302001868) (lf 1130517869235929162) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 81000834017446539126980612) (lf 918839882200645643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 98964502691892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1130488178260787212) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 7453250292487068925960) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 864774695634288664) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 954863185017077814) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 137999044313114) (lf 6510288983) (lf 6510288983)) (node (lf 3195157) (lf 101165002129428) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007049) (lf 1008892084880883740) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823350956091) (lf 1117024657037197370) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269275294) (lf 1130500274902138922) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359067) (lf 11811553312) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 98959536521227) (lf 13960151120) (lf 1597603)) (node (lf 10773348927598900822020) (lf 112158642372652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385855918090) (lf 1035947769519194202) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192058063) (lf 16443621486) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187979) (lf 123154362794070) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 954862082821095476) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670284) (lf 1130525561656688652) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 25233924184) (lf 7674701293364533772296) (lf 25233924184) (lf 25233924184))) (node (node (lf 99516071190661) (lf 8855392002071987912728) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091751) (lf 918839882200645690) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493337) (lf 134701180551200) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195173) (lf 118757188632596) (lf 3195173) (lf 3195173))) (node (node (lf 120407194837147) (lf 9150539909450900865052) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592289) (lf 1080969471202082880) (lf 4362592289) (lf 4362592289)) (node (lf 123709958095056) (lf 134701986136112) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359079) (lf 573472) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221568645) (lf 136347495268363) (lf 972885277557702724) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 1117015860944044076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920055308) (lf 1130480481410842632) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990160) (lf 81372987424776) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1140957193) (lf 1117015862219309152) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1026919679543509044) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 1130507970007253012) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884563509310) (lf 118756383326216) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47832447000599) (lf 810733698323677212) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184567) (lf 1080976068271767610) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 2056224) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 8191210135125922136086) (lf 3391797) (lf 3391797))) (node (node (lf 120956816408724) (lf 1116978477548781596) (lf 120956816408724) (lf 120956816408724)) (node (lf 15235326147) (lf 1080969471202246720) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 2007224) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3482023) (lf 972878685722574886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9739988966106397196292) (lf 100064618528822) (lf 999917870841004102) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 819754092120686644) (lf 12416491657) (lf 12416491657)) (node (lf 8707854109071898083468) (lf 1103489669972656136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 74771488571400) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1008889885857513496) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 1116992771199549494) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834291348) (lf 1130500273559961622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 810733700605444124) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341787) (lf 1080983764853276730) (lf 4228341787) (lf 4228341787)) (node (lf 1826911) (lf 16845668388) (lf 1826911) (lf 1826911)) (node (lf 3260747) (lf 882806692369694746) (lf 3260747) (lf 3260747))) (node (node (lf 12819095707) (lf 1116991671687872556) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 8855446078252865290324) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 1103500669115629636) (lf 135805726941351) (lf 135805726941351)) (node (lf 3383707) (lf 972878685991010346) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 1116976279532273688) (lf 1071964475802632260) (lf 1138821)) (node (lf 11208532131) (lf 8456192044) (lf 11208532131) (lf 11208532131)) (node (lf 5436383241) (lf 1080989262411497558) (lf 5436383241) (lf 5436383241)) (node (lf 62129856929871) (lf 16845979722) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 702640716170477700) (lf 1035933476472012864) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11476942986) (lf 8265006135112823734324) (lf 11476942986) (lf 11476942986)) (node (lf 6510223437) (lf 1130493675819008012) (lf 6510223437) (lf 6510223437)) (node (lf 8523800631) (lf 7674638242969750470664) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 1080947480969297944) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 981884782781349942) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 1130500273828397082) (lf 5973401625) (lf 5973401625)) (node (lf 3227927) (lf 101165002440724) (lf 3227927) (lf 3227927))) (node (node (lf 7969822186296669536392) (lf 1116978477548388380) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 96111964126363120197550110) (lf 8265060184905422045248) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 138000118366250) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277151) (lf 114361557975072) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 9328607276) (lf 14899675230) (lf 1409359877)) (node (lf 125906229436579) (lf 1117009263874179116) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416439491) (lf 9150612004428334268512) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317645164718) (lf 6124949611188743929864) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695889) (lf 136348502523990) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 8855392017465150701620) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670224) (lf 1130485979774369812) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1121531563521802424) (lf 8191237149027105013768) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670533) (lf 1008889885857857560) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1008911876090232890) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866671256) (lf 138000520839200) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227943) (lf 101165136347158) (lf 3227943) (lf 3227943))) (node (node (lf 981871590655615114) (lf 1080949679992782876) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115624272048) (lf 8855419045659984740416) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913040483) (lf 1103500667773452336) (lf 6913040483) (lf 6913040483)) (node (lf 3391851) (lf 14898937888) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 98959939239947) (lf 111063828348996) (lf 11074183301)) (node (lf 15503515811) (lf 1080989262411497516) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849541) (lf 1130488177992351752) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506990543024) (lf 8191029983444245594120) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2214731785) (lf 702645107706527768) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 1080962875072053300) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1130514567077117972) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3219847) (lf 81373255860236) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279848181766) (lf 918820090991181852) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526453) (lf 1117009263874179130) (lf 12953526453) (lf 12953526453)) (node (lf 9224362949183415074970) (lf 1130496975964553252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277119) (lf 8191237156723686408214) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 1116978477951549468) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 954875278302806092) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 138001460543550) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3252619) (lf 7674728331454972461094) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 105557411708939) (lf 114362765934666) (lf 106507)) (node (lf 101166211170440) (lf 819754096684089396) (lf 101166211170440) (lf 101166211170440)) (node (lf 6376005711) (lf 1130514566271811592) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 999873890375434248) (lf 2056371) (lf 2056371))) (node (node (lf 3422740499) (lf 810731499703140376) (lf 3422740499) (lf 3422740499)) (node (lf 16174686353) (lf 864791189785149494) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 1130511268676403222) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 107761535320076) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 9150395794262824747036) (lf 48929945346057) (lf 48929945346057)) (node (lf 483381) (lf 123153758814266) (lf 483381) (lf 483381)) (node (lf 53332690001951) (lf 138001058676774) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440973) (lf 972878684917268506) (lf 3440973) (lf 3440973))) (node (node (lf 14966841503) (lf 100061329932332) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1035944469642133588) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135255434215590) (lf 16845930564) (lf 135255434215590) (lf 135255434215590)) (node (lf 3506559) (lf 11409080362) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 85771235573788) (lf 122058139484230) (lf 1204359)) (node (lf 15235080355) (lf 1008911876090232876) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658411016) (lf 131949851967574) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 69826572574799) (lf 16846028880) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918820095354028164) (lf 1080976069815566412) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 26941055131661) (lf 8855301945472603127860) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 1103478675124649996) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 101164197134344) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190675) (lf 864774697110732824) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 9150611981338590085174) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 134700509741082) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 882786895523250196) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 864776897476165660) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144030826654) (lf 8265096213702441074752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315872) (lf 1130522265135022122) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440993) (lf 130854232637472) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 5771722763) (lf 12751257662) (lf 2483134469)) (node (lf 125906229436549) (lf 131948912230444) (lf 125906229436549) (lf 125906229436549)) (node (lf 981896882577490058) (lf 1080990361923174502) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1974385) (lf 8190984947447971807240) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 1035947770123173978) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 1026919677798563892) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1103472078591655956) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 999873890375745544) (lf 2056413) (lf 2056413))) (node (node (lf 7822122132367603810436) (lf 8265123213309972791320) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 1080969471201902650) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554264) (lf 16442245152) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195179) (lf 828755799991205910) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 9150566931048665137180) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953518256) (lf 9150593972437638709312) (lf 12953518256) (lf 12953518256)) (node (lf 15504023779) (lf 1130534360165761072) (lf 15504023779) (lf 15504023779)) (node (lf 3244399) (lf 882795691616272420) (lf 3244399) (lf 3244399)))) (node (node (node (lf 73735) (lf 1008905281637974068) (lf 8191327254005001420868) (lf 73735)) (node (lf 11879637157) (lf 1080990361923141676) (lf 11879637157) (lf 11879637157)) (node (lf 130306155323589) (lf 1103473177297993736) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 7231817306008113594376) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 8486204919017992585240) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 954863182198292534) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237829) (lf 16442884116) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293443) (lf 792710503452639244) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488019) (lf 1035913683047645212) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 125351037157434) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 1130507971080994852) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 999881586957139990) (lf 3227975) (lf 3227975))) (node (node (lf 6375612447) (lf 918833285130780716) (lf 6375612447) (lf 6375612447)) (node (lf 6778691653) (lf 9150611993433217990732) (lf 6778691653) (lf 6778691653)) (node (lf 1099008066820014244) (lf 1130522266477199422) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3449251) (lf 8191291208715307974694) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155211) (lf 119856096297018) (lf 122060286967896) (lf 1155211)) (node (lf 32438747504683) (lf 98961818337332) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 1103503963624030216) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 6494001586253917896712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 8264952076524132401176) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 8486367065097252634678) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1130517865746268182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 114358605185036) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462613) (lf 819740899860201500) (lf 101715094462613) (lf 101715094462613)) (node (lf 532525) (lf 125352782102586) (lf 532525) (lf 532525)) (node (lf 105785658228184424664121374) (lf 1130514568285077542) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342673) (lf 107762474844186) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293661) (lf 100064014286892) (lf 53330676293661) (lf 53330676293661)) (node (lf 6912794691) (lf 1117009263874359380) (lf 6912794691) (lf 6912794691)) (node (lf 61030076604459) (lf 138002668585030) (lf 61030076604459) (lf 61030076604459)) (node (lf 116557292929035) (lf 114361021104176) (lf 116557292929035) (lf 116557292929035)))))) (node (node (node (node (node (lf 548871) (lf 83571943882776) (lf 999903583229689918) (lf 548871)) (node (lf 87046201075363972919820304) (lf 119852807700524) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436399685) (lf 1117012562409111638) (lf 5436399685) (lf 5436399685)) (node (lf 16175177957) (lf 2007110) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217805837) (lf 136348502523962) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831861283) (lf 98963160514612) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 1130484879725854732) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 91268592222216) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 819738698957897752) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 918834387998048310) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 16845553686) (lf 5973401685) (lf 5973401685)) (node (lf 3293455) (lf 7969669061156398088212) (lf 3293455) (lf 3293455))) (node (node (lf 101715094446217) (lf 954848888547131420) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 131948912394298) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 16845684774) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490133) (lf 11006148640) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 85771235967004) (lf 13557497930) (lf 1597579)) (node (lf 55528894275619) (lf 1116998268757737516) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 1008926171754922074) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324271) (lf 1103512765085892696) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 385055) (lf 1117009264881107028) (lf 385055) (lf 385055)) (node (lf 3288702989) (lf 8486421107193269551156) (lf 3288702989) (lf 3288702989)) (node (lf 123709085556881) (lf 137998105100300) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161176) (lf 12349145096) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86321931657349) (lf 9150503878454858579992) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578662) (lf 1080963973644107830) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 1130525562596212762) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 9932685332) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897477251082) (lf 918820094346887196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015575691422) (lf 1026926274868330560) (lf 105015575691422) (lf 105015575691422)) (node (lf 123709890961617) (lf 138001058758704) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424613) (lf 13153894432) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9463472261) (lf 7113900043) (lf 8781623061066245931070) (lf 9463472261)) (node (lf 56628540203047) (lf 119853881704492) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104516) (lf 1117024657037197418) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723467824) (lf 7674512142180183867400) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695919) (lf 119856096591962) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1008905281033994292) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1103478675661520916) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 8191291192222633558024) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 1035911484293300248) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 981896874993221690) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558295504352788506) (lf 138003205521440) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 972878684648833046) (lf 3244337) (lf 3244337))) (node (node (lf 2214830101) (lf 8855473069064303984668) (lf 2214830101) (lf 2214830101)) (node (lf 5570617411) (lf 1035933474525855808) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 138002669437008) (lf 1876069) (lf 1876069)) (node (lf 3408241) (lf 114360215797796) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 98964502642699) (lf 972891874627551302) (lf 1237127)) (node (lf 12416508041) (lf 1117024657037197356) (lf 12416508041) (lf 12416508041)) (node (lf 8707854109071898132676) (lf 134702523547656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 101164196823048) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 83566776385560) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 1035927976698921014) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002018649834406036) (lf 1130493676490096662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 7969732107153134878732) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 810733698726395932) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622809) (lf 1026940568519524410) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 1103500666968145956) (lf 14832804045) (lf 14832804045)) (node (lf 3490121) (lf 122055857782806) (lf 3490121) (lf 3490121))) (node (node (lf 6375596055) (lf 1035926877187244076) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 1117009263874195540) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219142) (lf 134703328313412) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3219847) (lf 7969786166841337839658) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 1008889888475185176) (lf 936856486981271620) (lf 548899)) (node (lf 2617548835) (lf 7114014764) (lf 2617548835) (lf 2617548835)) (node (lf 5436399625) (lf 1117015860944044118) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 1130522267282505802) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 105562176667712) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884532267569981440010) (lf 7527136372163099492404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 134699569905676) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 93467615510536) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 83568655548440) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 981884780365398070) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1130493676758532122) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 972858889278324756) (lf 3227925) (lf 3227925))) (node (node (lf 828746454143238280) (lf 1026906483658801180) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956087) (lf 131949851967546) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610177917086) (lf 138001058709546) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391835) (lf 104465953177632) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 98965375057964) (lf 999917876880851032) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 116554004594732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99740291233317385788735498) (lf 1080983764853407834) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 16846274670) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187975) (lf 123151745466379) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 8265096207105371308084) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 16442818572) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775325369) (lf 8191210127429340741640) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108257235077) (lf 9150539907251877609496) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091735) (lf 954868679756480570) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026649) (lf 137999715434528) (lf 136903762026649) (lf 136903762026649)) (node (lf 3309861) (lf 122055723565076) (lf 3309861) (lf 3309861))) (node (node (lf 120407060603027) (lf 954848891365916700) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 105561572687936) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958062288) (lf 138000521019440) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408231) (lf 13959299104) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000375941) (lf 136348770959404) (lf 999906875724578884) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 123153758814252) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 1103463281693196296) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124990128) (lf 828744803935240200) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214731789) (lf 126450951569419) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 8855473082258443518004) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1103489670777962516) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 122054918258696) (lf 3162371) (lf 3162371))) (node (node (lf 47832446984211) (lf 819740897712635932) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639129) (lf 1117004865827602490) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 138004682096672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359031) (lf 882787995034877974) (lf 3359031) (lf 3359031))) (node (node (lf 120956816408716) (lf 85770363551772) (lf 120956816408716) (lf 120956816408716)) (node (lf 14161633475) (lf 105561572851776) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 2056376) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359091) (lf 999900283486847014) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10268778629) (lf 1008906381149601846) (lf 14496235590) (lf 10268778629)) (node (lf 12416589961) (lf 819754093999734836) (lf 12416589961) (lf 12416589961)) (node (lf 1695823) (lf 134699301781512) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 909801896485847048) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1026904284635430936) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 100064014319670) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775721031) (lf 138001058545686) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 972878683977744396) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 8264952078723155656732) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959775259) (lf 119855223881786) (lf 3959775259) (lf 3959775259)) (node (lf 53332690034775) (lf 1130534359360454692) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342667) (lf 101165405093914) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 98964502642732) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839618) (lf 9150593983432754987092) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135255904018658) (lf 1130522266879852612) (lf 135255904018658) (lf 135255904018658)) (node (lf 3408255) (lf 12349423658) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 83571944439832) (lf 111063023042630) (lf 1204357)) (node (lf 11476967587) (lf 918839882200645676) (lf 11476967587) (lf 11476967587)) (node (lf 5973254153) (lf 1117018059967332438) (lf 5973254153) (lf 5973254153)) (node (lf 62129856929839) (lf 1130534361910591562) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7526974222789667537028) (lf 105561572507659) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95668988559498) (lf 8412580087702768582708) (lf 95668988559498) (lf 95668988559498)) (node (lf 7583965261) (lf 1130494775330652172) (lf 7583965261) (lf 7583965261)) (node (lf 7986798679) (lf 96766150443016) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 1116976278525132824) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319140) (lf 1008906380545622070) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882073) (lf 138001058578458) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 936849887495585812) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667656) (lf 85770363158556) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 96114251527134608856825886) (lf 8412634137495366893632) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332689952801) (lf 1130514568553513002) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 118759604551712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 105557411594247) (lf 15973417070) (lf 2483101701)) (node (lf 12148056197) (lf 116556688949292) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 1035951068054077536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957436039342) (lf 6493884492663606050824) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1302667) (lf 9060728918) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 9150539922645040398388) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898653840) (lf 1130488178797658132) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 136905573990584) (lf 107761266884616) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117110136348821) (lf 1080947480969527320) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 1026926274868150330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554264) (lf 16845832224) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260711) (lf 972859988789952534) (lf 3260711) (lf 3260711))) (node (node (lf 981870491076804746) (lf 1116978477548617756) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115624272048) (lf 981890280339488832) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181475939) (lf 1130525564072607792) (lf 7181475939) (lf 7181475939)) (node (lf 3441003) (lf 7969759141945038684196) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 98965375107124) (lf 7969930296323065118788) (lf 13221666949)) (node (lf 12282355879) (lf 1117018059967332396) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 134699301470216) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 82472499068936) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 702645108646051864) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 1116991672091082804) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531270608053633044) (lf 1130517865612050452) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 828744804203675660) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 954848888547016732) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288703129) (lf 116556688949306) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956382669815962) (lf 1103478676735262756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 107762206408726) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 819754091852234796) (lf 2214846491) (lf 2214846491)) (node (lf 6778560579) (lf 9150539935839179931724) (lf 6778560579) (lf 6778560579)) (node (lf 1099008066820260004) (lf 1130514569895690302) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375481) (lf 936839987327451174) (lf 3375481) (lf 3375481)))) (node (node (node (lf 221195) (lf 112159246352442) (lf 118760812511306) (lf 221195)) (node (lf 101166882275464) (lf 864790088797077556) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449747535) (lf 1130517864806744072) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 9127067656) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 7084360455804573614104) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607889) (lf 8043645207327418089526) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 134700241305622) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 972854491232124940) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 810733703289798684) (lf 18143619751945) (lf 18143619751945)) (node (lf 483373) (lf 125351439925306) (lf 483373) (lf 483373)) (node (lf 69825498701855) (lf 1130507971215212582) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457357) (lf 12349292570) (lf 3457357) (lf 3457357))) (node (node (lf 999903581552459926) (lf 1026920777309929516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 8855473099850629562452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135255904018598) (lf 1130534361507938372) (lf 135255904018598) (lf 135255904018598)) (node (lf 83571943604235) (lf 8191327239711350259754) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1335431) (lf 85770967367708) (lf 1507398) (lf 1335431)) (node (lf 12013887651) (lf 1026926274868150316) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 136347898544214) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 1130534362313244752) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 139271) (lf 1117004867103031372) (lf 139271) (lf 139271)) (node (lf 3020251173) (lf 9150449850652492824628) (lf 3020251173) (lf 3020251173)) (node (lf 123709085573325) (lf 1130500272888872972) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 909828288926007304) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235091) (lf 8486367048604578218008) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296204436) (lf 1026920779055136822) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385241) (lf 137999044624410) (lf 5973385241) (lf 5973385241)) (node (lf 3244315) (lf 7969876226739257507860) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 864776898818342940) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550638) (lf 9150539929242110165056) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401054597152) (lf 1130525563669954602) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490145) (lf 12751192096) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 119856096297004) (lf 7969903271426765963326) (lf 4630618117)) (node (lf 1026919682161262724) (lf 136347495612460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 981897982089117834) (lf 1117019159479009382) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856716849) (lf 76974940848136) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 1035947770391609434) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 1035926877187522612) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1130493676355878932) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 9127378952) (lf 2007277) (lf 2007277))) (node (node (lf 7822230220957885309074) (lf 981868290106933272) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 1116998268757737530) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 16844898336) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 855785094336987158) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 981870489130188828) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1008911878103760960) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 138001461477438) (lf 15369789635) (lf 15369789635)) (node (lf 3285391) (lf 7674728330355460833316) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 1026919677798285323) (lf 118760409858116) (lf 188423)) (node (lf 12416508069) (lf 126452293746732) (lf 12416508069) (lf 12416508069)) (node (lf 114912724033677) (lf 1130494775062216712) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666396739890462770) (lf 7674539163777948139528) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 8855139800492854706200) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 100061329965110) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510599237781) (lf 16845537300) (lf 121510599237781) (lf 121510599237781)) (node (lf 3318163) (lf 101164465258508) (lf 3318163) (lf 3318163))) (node (node (lf 6715326495144419672198) (lf 85769020866588) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614280857) (lf 126450683002938) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853149) (lf 1130511269615927332) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 10066903062) (lf 3260743) (lf 3260743))) (node (node (lf 2080595991) (lf 954862082686615596) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1117004865827848268) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (node (lf 3473785) (lf 114360350015526) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1269899) (lf 123154631229498) (lf 1269899) (lf 1269899)) (node (lf 58827026571307) (lf 981883680853540916) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 1130525561388253192) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 7231871349203642138632) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 8486313005409049673752) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 864791191127326774) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 1103500666028621846) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 8191327223218675843084) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507029) (lf 8855256896282189807644) (lf 119307280507029) (lf 119307280507029)) (node (lf 532509) (lf 126450951569466) (lf 532509) (lf 532509)) (node (lf 105785658223678075989245982) (lf 1130517866820010022) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375445) (lf 972862187813519386) (lf 3375445) (lf 3375445))) (node (node (lf 35736342700049) (lf 105557411708972) (lf 35736342700049) (lf 35736342700049)) (node (lf 5839118407) (lf 116556689129556) (lf 5839118407) (lf 5839118407)) (node (lf 1630363545429098570) (lf 134704670638150) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9060401163) (lf 8191327243009885143088) (lf 9060401163) (lf 9060401163)))))))
set_option maxRecDepth 524288 in
private def p31052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b4003915a908b214c4248621108929a63108a68a2b7373c15b8079059a097c1968267073e0e9c1d481f503e245c48b9915b1922322464a827d189945ce69a8d5918ca09f4676515b80f20a74068915aa2e3120c8b7c4811c0945b68888da2a2d71c540a8516981da03cc8878d12a2cf01b4001815085cb0b94055515d8bfa37128a9c08905c21bdc8a8c7e70e89001e003825f000e0b3403e91511c5e45740ea81f503e207b41de839f0642098467791531b4d45968b080aaa2a7450c8a950a7a14e02aa8b1c7d50e292f265e88bcd0c422f228b0c71522bf1f54381515398d2017c15880d71a6e345c8a9817101e6429e38290a702a1457616690f285cb1c1c17286df8dbe1d2a8adc2b1220a017c8acc06319f1450e03b80791a25001e1668007228544be31089e6a1ff344c0ef8cea98b7356c14c8d8e948f1f943884007859a01f48a88e2f016207540fa81f103da368c03c82b7000e35646738d0f1a5e35a406d8483148e43fc0b88d5b04ce316a523c07d037606f404a804f197d001e71782cd00fa45446d182b700f207c40fa81d5000e34d46768db7090609f45238c64a1ff017c8974a4784ce369a13ec05f006e03540b8809f80da02ac87f86ea800f38bc166807d22a2001c6d1821103da07c40fa81d5018a01a433886690532027c19685ef04b5027e523807d0d72027c06d80df04fa350c88f8d40a2af13dc0ab4a47856e01e452387430da21bfc8a9ccef1b96017c24180aa948f0adc03e86b905c618fc6778dc700be09f488f8dc48e431efc390427d856e01e435c847d0bfa291c145873d0daa1c0405580db1a1a15046a440078052443c01680190d760b3403e91511c5e1ae41298255073e43d41d383a90132025406281d503ea07c422081bb087e0ef4133864f000e09f46768ce719c633ec68182990bfa1504523427d80be454c2fe827d14ca298430c8a5a84fb11f413e82991ad909f669a8d1518ca36dc0b880d504f9001e0038ceaa2ab02c48794d5f9abe316c2058d60a2a70adc03c8db11ac63504708829901b6120c88240079a6636346898d9f1b2e036c158807701e6120c2a08006a2a3086414b514f8bbe10128a6c3b322970cb41cf5149a1560b828a3c2ad00c202ac882870307521b641cf8735064209228a2c2cd22870e9c1d1832d077945063f28730a27f0e9c89083a2a27b085c14b513b8916163a3b6c0ab0e3a1b6e3f38700800f069438e87210daa1b6c380876d0156001c21451378e421efc3b6427d81e6017c03c86b9225a02ac13e827f1716068c5b5871b0ae21b443928204a25b03cc02f912c904f036c89b481d8d7a01f403f81cf104e0a0440e5139874603241d4846f226f080c89ac0ab21fe1c920dac6b900fe06d287ed0fd037e01f46595133874e0b0c1de50f78cea19a40338069067a43da898c6d10dd601b2897c0f3015644b637f87010e061b4436a86d90e4a1c7438a8205034a15bc0a9510f83da43b2200c0db221e018410187250da21bfc39880ab04961004705512b849244a638b87bf0e6d449e0a8806d224b1c443f286ea8e1b1f9c38651238fda1f3a890c349077944460409110a23f114c21d511d818e163a88dc7190426092488cc6df0e71445e3f787b58fd21ed288ac739222702ac36f8706a20f1ae4883511185920a4a887c1d50d72075c0ec8d2b1a12443603f9106a217084c12451098b1e38aa883c101037144161709103815644063a190ff8fca1bfa87ec1bb037a06fc6708cb321f7013c04a50f988fe382a87bc0bd017e0e9a87ac0b10fe702cc1d347cb8fe6190c371c6e30f9543ce1de83a2a1e3038403850ef8d121ba436550ed8d7243ae03f81b8a1131a2484443a18d121aa21cfc3a101860e7a874c2d10c7603141d150e78d760e6417987518c9e1954244863a8dcf148c24d90b6843b1b9c3a8421b8436087433e50e58cfe0d8c35950e386f2256a870c4d30f0e1aac372c6e50fc11ba637487eaa1bf024423650dd8d161a9a86dc6890d991d363f4874ca1b31a1486c46e98dd21f5c355434d8d3e19fc1a686b289f71a5c20184faa1b30c0418c50d783ea0e8c063858c943f287c1b98a0aa1ab19fc35946b18cfe1ac2869c6890d55434634a86cc8e9f1fb43a750cf8b3643363c087e90f35432e09581cca193157436250c7829a0ca23e9c7d30cbd1e0e3ee8782a18b041c33e50c38766194a3c6c7ed0f19430627d877f0f131fb43c450bf87760bbe17b82ef019142f62b58091039d42ee338866521210b1e1638290a1731fac3f687c4a16f1a9c25bc59b0fb61f743ce44ad895a02d425b50b589761342859c01700560fc2858c081042e42be1648290a15b1a141aa8316a1571cc43f28742a153103475f50a78f7e1c5a852c0bb018200ba851c64d0caa0b14266c48f019103fe07f84cca143158c23646b78cfe1ada84fc487096942762d186c4a13731d42a08c7ea12f1a1411c85dc8b13020c1e490968b0b16240628584a13301940748070a12f113c2428436a12b08f411a802ea12719cc33390918ad61b12847c2cb0525423635485cb21171f643d2c7e90f49151e2118546a1131aa436587d7181b1fb43f54beda1122fb42848c0ca113143c28d8be4a10f1a3c3555085898e1324017508385b6191a840c56f097e150a5d2c5130a462e925edc49709362f6a83fc4030835) (ReplayFast.packedGroup 6 0x1bbc036520da20e2e2c33a8669076e0cec59d8ae924170e3c6df51f9a22247cc8738d131a2e46fc19791f912263434904cce302e23152873d1f303da439c36c8da6a40f1a4c2b986cca40b36fc901c25f04c6357414c8da8a40346e46eb51fb80fe47ea8ffd1f323fb07b41d351fb852a0a4c01480c321d935b61148d6ca3f309bc1368d150532343a883c1eb220d47d603f86b923e947de03f86b9006600d46518ccd23eb03ec0e481b6a3e70b448f8c2c303f147be30c8e2ea1cf07b488386750cd20b540fc82d10db20e9c1d190e7067945de0b8816d19751fae3f687eb21b545a668985fd1a41426e84d8c54a1e7195431b42e985d20b548bb82e922d20b540fc82d10cea19a419e81f121e547b6338866923ad47ae24480c8a3d30aac1568d70a3cb123c2c5516985aa07e41de91e4a1cf09648738632a2af017c6cf8d9522d2079c8ab51e5873e096487442e9a2220b5435d81f905a20cbc36c80c503aa07b40fa863b0c6e450c31e86550922478c1338259235e0e7c1d482e90e8e1f5437791e919d6314c6728d03055601748f29102a3d346bc02f91e71a66352469f82ab08fe440a8f3c05f1b460aac8818e2923cb11fc23d8c7123a237e28f1c6710cd217d28f0c47f1af50cbe0f8832f074d477e0709198a3bb03ec88750fb816202dc87d4c87a3ba477c64381bd1919477e0e281bf196d477665d8d0d038632428edc0db192132fe65f816b19cd47661d3834b0745475e2fa863aa3ab35040ec8cfaa37746ec67181d719c9474e0ea8d3303ae0764689910719d546de0a880f301de32da8c3d187236e326a8e8d1b919f200cc8e7c17100d9473635c843b237211048e5c0330115472610985e304a14696030910b234a093a8e2c0ab237b211488551b58faa1cd28d6cceb198a31848d0c16d02a1461e152829d1aa945ce394916d8faa1bba8a3c061236901ce039807700f234446b881ed22e543fe2fe8d7c987b12046bd47bd80be02ac8b0815685bf03b407982de85171ae414541f9800e07e46c3428b89ee163c6c141f983f2001c14591788da3037c055428b851645b471780070d7619c4334864f0be238548d691a1235a1ef43689197119f0a046d146d18da2368a3dec0830d720b2414b802d087e031436cc3a30dab0d241d3428b83f2341c003828b1b0d0b7e8878d108517001c33486711c5e36ec8b69147073e0c840fc82df00be17e403c82b10426442c39986d50e7a0a2c35d864f23820b6c70485e318790b7e8c391bd00be0e7c1908e2f05621ae43388669010617e48e280c7059210fc6b88d95005612042f1910f178e233c12790ff0e6a1b6438187bd01560b7c31451c58d72020c1d180c503ea10fc0168297238a35c28c3c6b919f633ac04182c9052e0e8c01680c5087d451e8b681f9000e1ae48a3918719f633ac04191c8a30f451c8b681f91b76001c71786b90ce219a48de80830bf2461c6b891c985920a5c0169179087e0d248e3c0c5074d461e33a866923920cf48c391c6a3931ae4041805f056246fc1a491c7018e0b2421f8d951a6600ac1df84810bc6036c0ec910f1642251c0a684050eba450c8c651c78d72020c1d380c503ea10fc0168297238b36546cf91c38bc613dc60c51bda222365a8a3c07903f236ec0038e2f1b0e341c6a681d901b6451c2408e08a3731ae4041843b194e114c6fe51af81b6035c62c516d9b7646f4717916d237246bc23e807b1b76451c0ec8d4ca3832f1c5e48619179d46fe1b0834f073d451e109829b228d46f606d8d4ca37707640ef8d0ca37307e468351b7853232528dac03500d946ce6be85e31bf107e60fc91aea3631f9c37b5103a2060b8a8d7c0071b0d07e60fc8e2f235b178c70451ab8642442a8d4c0db1a61469e60687a2a247197c89187a286df0dbc5b551a58bc636528d1c0e52337014404a515fa32a4662525c07900c2084c8c0828b0e661f9c39e4845a2be1cd20fccdbb23360a6c0fc46d1a2f630f2143c613185907e60fc919b00f2001c33486710bf207c48838dbb1c5e1aec35c8a45141a296c52f91a1050e17f43128651223e35f4690819f228e036c6a041f9a33601e400391890cd219c42fc81f1220e38bc6dd82b10d7a1aec35c81cf2346469414e80d1148a283452d86d12342257414380c70ca206744228d111a1a292c0fc9146a34b01e464b8c8d1922460406d81d72229211635c8845148a283452d91a112ba17f4252819d087634828d1c6b908de11dc24184812322329c6fe8e05010610ec14e858b094a468652d8a5f1093184c42446d185621ae45228a0d14b6297c30986d0a33f075c0df80ab0116467637f87e50de9466e0f88da305920e8c1d3832f0779466603e80470129465e5c2861316fd465603386bd232601c40bd81cca3271af4023804903a1447e242911ea32311f42408df8a31f1d84370c0ab0dc21c228c6c6d923171c0c05551878592363a368c1f1220e0e8c1d383a906420b9c3a186d10dfe1cc4055824f230d462603080631af5461e0cf8d10a30b092c8c1c20d052d4606109824aa2ff037469a511f80fa1ae488f517d81aa34d28bdc281170145e633a8669067a45de1de839ea2eb0f1427b8404a2e743b4164917180520a5a8adc4811b5d441e03f910694d31ae42c74007859a001c0ea913e90a718fc70e484994ba29a453040079c5e)) (q (ReplayFast.packedGroup 6 0x30c05e825b0c7608546b74d0780f648bc67a81ed03aa0314061921b0c7601ec917805d0bbe45d46ea8d3f1a0e365290dcde51a9e3694683c2b504f933d68838d06962b031405b86b9087e33e41e4840b19e921d60f781ed220e0754061805d10ea2c546728cf11a06035415c925724b202ac38187d50e6a030c05b910b0492460c6754b1580d62c5490d925381aa46bc69a521b90ea07bc88381d5018a02dc02e86b924a60ae492a921502e232ec6a491f501f632440db80750376497c39c87972435497e06180b72216092492ed1831a65495602e91670f2e1ce4124800b000a449a58ac87503de075406180b700ba494c15c9255162a35240b891670f2e1ce488582492306367a8b3c05d0de61c648b35255a4a60ae443a81d50186017406a80cd192247d491d8cbb1a6605b4077910b2252054258ad253057221d40ea80c50186017458a87bf0e0a1cdc124824f0012177c055863b21f3120c87c4b1590ea2c5492a8d4c908b21141274b158e561c5c9298875220e07b433a866904820d0406280c30d722c5492d86c715ee225c17986371a9d494e43a910703da19d43348241068207bc0ea80b700ba1ae48fb8d391bbe03540b8806d0dd61bbc37887e50faa1efc388872924aa05440aa8b1501da15cc929525b8d722c541c68ae0a4ab1cac38b81d5016e017435c817102a20554076856f24a706dc0dd8204991334cc9208d2e912f075405b805d0d7205c40a8820301da494a43ad25503360b5c0f6910700ba339467880d5057232241dd924d075e483c43a8391112d483e8838ce503da33c41d781ef1a06495c0ea80c30156441437f87e523f61d0c67582e7050218f49078b409913441c0f78d0324ae07b467882b919ca03540cd82d703aa031406180b700ba1ae492c80ab0dfe1f9437a925b191200cc92e9215196a03ec0db81bb0116110421d91fb19f633ac22285fd19fa4824684525da20e496c644803303de340c92b81ed19e20ae467280d503aa01740619259013d44c689886fea4b7441c0f78d0324ae07b467882b919ca03540ea805d0186496405586ff0fca1bac8fa8cb5006a05dc036525980f201d4675923b1911495e23f8cf8a4ab07b402e832523ee34e406a817100da1bac37687e50fce1bfc38886f7249e0acc8fd8d90a4a706ec0db524f83da34e40b881ef1bbe075402e924f199a03bc0a984f71ba9494623d80aaa49f07b469c80d503de377c0ea80c5016e017435c91f501f6328c0db8075037602ac23d847508fe47346eb524d9b520c94676524b858647f2924c0f303be01e41b88325034648a4923d1630e3d49166b68b3a8db7004405586db0da51d063cb8740a4870b1431d523fa47e34aa920c217245948fe1b88da4a47b0afc6b847618eae1d8291dc07d052546768ce80aaa4731f9c91bc701015548d6162864ca467035469851b78d7246dc0a8807f01da06da918cd8d06e236a2917c081043132860dd81bf0dc23282916c081052948560b692149a0345cc101417982f23402915d16d0df148a60798150a44f0dc4144522583da0b0c1d1522380f20a22910c373150d487e87680fb03a5482e03f86bd0d72005c02a80512415487688386750cd2063c8ee833aa4371c1c37e80ab08ea11ec23f91cd1a81486602e80d503b2080c0a891630e51485e87680fb220e45dc65a921582ee33928cdc7410efb1e5c37e46e180fa038c8cd42c78dc21df210cc219058d484e3a0801124231e5c36e520fa20e03140f786371a061b1c684520d802e011c905c1d3036d44d689a82069a8f1efc38241799a8e33940bc8c529a8f05d40b98c589a0334046a3817118f548263248636a1c312f429090e08dcb1b943c34a6587660e7a3c7c7e90f1d1f6e3ee87da94c31c1c05549f99a32441c678478ba20e345a3c0c78b0f421fd216cc7e90f010b5e16b82d914c229944fc520388fe3752532ca651bc542b635d80c90c6e039432a4a65a20e42b490186750cd20cec1a48a64a15b0ea45324d6d875242b46b68b8aa4070eec8f74a65941e29941c68a2293f3298416c82d71a3227e45078a65071a288c1a483b693f327e468c51efa15a2cea4fcc9f9141d439e030910b0492460c6894a6185b20b5c87382e91a290b6616b86750cd20b648f98a651a52441c8ff81ed0db20e8c19e82f304b2298431991ef14b547e61d98d1685b334a450786750cd2441c16c82630682378c4fcca65072227e2856d0ad07120e445e750ad96520e3457f42d9a20e283c33a8669067629944fc83911b7d0b5e33a866906ee2e2c16b82d923e642b488391ff03da1b641d1833d05e609645c38b7f0c6647ba856c2d905ae0ddc68b8d0d23e646fc137832f2412244a16cc2d706ee2e2c33186750ce21aec16c8d191a2e09a468785d716ee08a454390ad068a2cec6b6c38f15d11d4612e833885b32e2c33a8669220e0b6419d8ae90772482c59d42d98cc619c435d82690bae2ddc1be8b3b06aa35b454342d786ee2e2c33186750ce219a435d91f91a52441c90682d71b520eec59d838f15d20d041a2825f150e35642eb822916ed0b5e90682d716760d541c08a8685af48348838b8b0cea19a435d82db170e0b5c1c78ae90682096412b875085af0b6416b91fb220e22144418cf11b22480c14c829d1aee3574651821304da47d41478c6b199a1cfc8fb816d0faa) (ReplayFast.packedGroup 6 0xe4c6888d7703820554688817101aa075406180b70e3d225e0aa8d1102e203540ea80c3016e06fc38fc71f06e20a4c6b8471f81e601dc44b81a2872705540b880d503aa030c02e86bd064a346403b80f3072606ec0e782030e521cac91d87d50f7e364438a87050566054c05583ff1ba90e4e192899687170ea41c58321073e0e4c192871f132f051c0aa81f70d7222bc6ec89971ba6105c6ee8cf58b4a16124cbc1551a3203cc03b814703ee05c406a81d5018a02c402e899702a61c443f286f50e4a33d41028591095e110422f91cb194533d605880b7037a06fc6668ca3009e304622f8096932f1ae44cb85848e3f0554190839f064a3464079814703ee05c406a81d500ba1ae40dd871f040a1ca43ea871502a616144578dd9132f16946ee84f31ba922be2078dd48e3f0554190839f028e07dc35c871e912f1ae438e87e70e4e081438fc5910b090e4e1d4838b06420e7c0b880d502aa075402e86bd1a2235dc03b80f307120e3c6ba8919072606ec0e681a30256062c38f871d16ae36043ea87e70e2a1c9c0a9850504090e4e0aa8d11016202dc35e8997037a06fc0fe8cc1192e2dd4027818b012e36042d8845f082e35e21c5c17102aa075402e838b049a344491487110fca1bac1c94759806e01b21c9c0d5016202dc02e806d006200cc04a8c96849b05c406a815503aa1d641268d0f24820e4c689424d82e203540aa81d5018a030c02e820f24aa459c15d87971a561ce4126487582e2035415692548eb301740b881d524521c5c3df87370e221f9437580d5018a030c3ac925500da0aec00280370eba093612685df0c751d766d292411add1d660b881d501aa0e4e159925487170e2c35e8155039e01740b881d5072648a438887e50dd61c5c3df873702e203540ea80c50186017492a806d05660aec002824d2476177c31d8da4872705c406a815503aa030c92a82b32476344a1c5c6bd02aa073c0dd817101aa051c0ea805d1a2201dc07992290e2e1c543df87d50e0a1c7c0d181a5071635f488f8d7b081e35fa1c5c07703aa19d433485411b0607d41a08d771ada0e2c21280aa82ab07bc43a81551a0e360a0aaccf503de48bc3ac827d0eba055213ec6bd00f201d403d8d331936365c6ca911f09ee16b46cc8597115d05563ac922f04fa33d40f781ed03aa01740aa8d911a6603540b8839301561c0c44b87d5000645aa1c9d22f1a66031406186bd057a0abc6d28d8d0c6e19242d68d991b2a165c27b8c1107262d6a44bccf5245e34cc0b880d52261055667a81ed220e075405b805d0d72225c0aa921502e234dc69c890f19760ad401980fb015606dc37f81bb0fca1bd4044829d1aa9055644b827d19ea07b40ea805d02aa000c8fb8151056a45920aac89704fa33d40ea80b700ba1ae40aa81b701da449a44bc06b01aa46bc06688971a690556035815524a607b40aa91e703aa482e02e809ea3cf0ad41558da882ab1d6467a819b05ae07bc0f681d5018a030c02e86bd02aa225c89880ab056a0adc1428d391bca18dc32485ad1bb237548bac59709ee2d6a898c05d2261243e64891f51975225e0cd82d7018a030c06a80d91a86324488f890f1a8105560dd819b05ae075402e80cd02aa09fc04f4155819a1d6413e8cf503da075402e80890df21bdc3ea87e70e2a1c040aa80ab09ee0ad46ea4759a45e09f467a81ef03da075402e8ddf1a92367c06a8079056a1d6405586ff0e061f943ea87250e2a225c1d78dcb04c636da3acc1ef018a02dc35c917484fb33d443a81ef03da075406280b70d721d646c18ddf1a9248bc6cf8dcb00f20ad412f8d6904fa45d68ba91cf9c2210fc70283c9081637c28bac4791c09453e2fe8e108eb321d43ac8d079a0e47ec6b84d0790ea1d7c8f08cf51a6205c40f68d772466075402e8079056a027a3afc033006a325c8fa8cc08eb31d643aec47f1c111d6667a81ed00ba341c3ac87e50dd61d7c01b875d229e34e23aec75f006e341c3ac87e50dd648bc67a805d0eba34cc8a7c0d5239d357615e8da48ebb341c3ae87d50e06075402e806b00f20ad48ba80ab01aa46bc6aac2631a69243e2fe92091a9d1d7e683875d0faa1c0c0f681d500ba1d7c12f8d551aba34bc03c82b5229d1d7e683875d0faa1c0c91781ed03aa363c3af807922ea35723afc1ed19ea48bc6c78d070ebe1efc38b875d0faa1c0c3ac87e50dd61bd4190819b05ae07bc88381d5018a030c05e806b0d76085412d825d121e371403d85fd24b218dc31e8655092245d469c924f1b52035413f91e6a2eb017415a8d37229f03540554d5f875e0b9a487ccf503360b5c06280c3016e01ac35c86710cd21aec21d843f0bde11040158637036e195448781bb223e13dc6538075019a472a487c6bb0caa198c33486b32416441c06280b70d7a1ae4338843b087e447c22784a5005617540db823f03a604a429d8179121e23ac1408d8e9a0f341c8a78d5f04be373a6afc0c5016e01ac35c8d63087e0f246af4d55a45e363c12f8d54a29f33d402e81ed0642341c8a7922f22ea368a8a7c0c5018602f405b86b91bae10fc6ea802d077e13dc8a7825aa2eb01e467a81d5056a09f46a64d07a45e33d40cd82d703da075403d8d070bfa364469982bd1b1e097c13e8d549a0f0c8467a805d1a0e486c2ef91751ac2097c6e152599ade097c6e8521b818a))) (q (q (ReplayFast.packedGroup 6 0x30c8f6800082f302ac1d7910105cd000600081f102f2322664482bb057a35da644cd89057237920bcc1791c5d1c7e17983ba8803102c6fb4179880200040f8817902aa1c7c6c18ddf1a4e32246cf837122de32246cf821302aa349c03b81d5018a02dc02e86b901561c043f3873d051e17f48e74c8982aa349c03b81d5018a030c05b805d0d720a5c016820d087e384423e8c118e8e178c70247d1875e2eda38fc71f0fa12c561e489bf8816346a3e8c1551a511c7e24184010002075406180bd016e017403b80ab0dfe1c0c3f287d50dd61cd438f87d11a6234cc6448297072a00a492f81690642058a3e8c4830802075402e807701561c7c3e887050f7e1e5437f87e50dd600040f880c3016e2c5460886c7137e150464ac2931b2d304606180b7052636424dfc40103aa15f46ca815501861af435c923b2482073c4df81fb037e0e5464a4b1588021c7c3e8800103e21ae433886690bf22c546bb8d7d0d8e15045bac36d16dd2c5624181d500ba01dc05587030faa1cd406180b70bc646144cbc6b91b22365c363854118591f4606280c3016e1ae421f802d07920a5c3becd930816365238fc4830802075402e807701561c143df87550e061f5439a86ff0fca1bd400081f1018a02dc35c86710cd21c7c21d843f0bf211043be83c90922447c3e88b15132e329c0df91cc962b01dc6bc8c97007206fc045499780ba225e2f191808fa334fc2058d3a8efb35340bc80010d7a16b405b80c503e2120c0ea805d00ee02ac38287bf0eaa1c7c37f87e50dea1d4c3638371072e2e145ba81fd0b2e47342f18d7e8ea722bc6ec471f83aa1ae40ab87530e3e375a3a9c6c706e20eb41cb41578d72055c69c4401800207c40bc815501861ae406a80cd01b2343469c8d491a9e32446a1923b223e34cc0abcd4106e217f42a08b6a8003000405b80c30802055a3a3d1150495100600081791a06495c674840102aa338c03b81d5018a030c02e82b30e8e342431d86370bbe092c39c87970e0e02ac06b80d919da192467e4747800205e4681815519c61ae458a8cfb0e3f15041b7c5fd06dd0b7e33886690bf22dfa0bcc00103e633a40fa8cf119ca19d43348341018a030c33881791ada093416f840102aa338c03b82b901aa0754062805d0e3e1ce43cb87070de602ac21284770902474467d471f85721c7c1254179800207cc674840103ea33c415c80c5018601740bc824b0bbe18ec684871f8bc633e2200c0c3016e0834109829719d505e60f9800119ca03540aa8ce300ee33a40fa8cf10572075402e87390f2e1c1c05587350faa1d4c39f80c5018619c4334817919d6084c1b88397051e189416fd1d71a1105e606180b70525055e1498cea8003000416f817902ad093e06280c30c7618dc2ef863d0802093a0abc157000234e2388c5fd1b21186e15680c5018618ec31b85df0c7a092c200d0ab05cd055e000871f1a92100416f81551a1a055c30d80c5018602dc02e8d37076634d406b87111a9e18ec31b85df0c7a0b9c3a387d50e6a092c8c0925c8eb30a5c69947118c1e07e2200c00102aa100438f87111a191c7e0fa8d388e2300042008d490752055c69c46ef8fd21f4432f415785be00041cf832102ae186e15991111a65055e02e80f303aa497c39c87970e32055c27b8d3e88030b7c0008179828e05541c38d0d02f207da1c5c0890efa1ce20bcc3250572051c0ea805d00d60e2c0bc840124510e2e03b86b91a7e0e2c67a8d4288031c5c3df873724bd0e2e0ea805d01b211cc05587030faa1cd492f42df800234c2126c6b924b60e241c78b6e83831ae457b8bb707222cca039c579166100061c581c100020934039832114ca35d2039c24d0716070400081f51b06478416f807302aa34440b880d503aa0314061805d245248643888717037e1f943df8c970e4a1c1491d8209015635c42cb82b71afe48246c4424d8382031406186710cd2475c0fc400183ea05c406a805d0e3e0934394872b0faa1efc37787150e6a1c143a4806d02e2075402e800302a605c40008db709ee36ba000c033000a000401880d503aa0314061805d055a225c17380ab049606ec31e861b0c6e1002126c71f03ea05c406a81d500ba082410181bb049a1c4438b87e50f7e1bac3a187050e6e01b40188001000a00cc01c88971b6e165c3ac489783aa031405880c3016e0ab417380ab049618f430d80950c6e32ca3acc0b1016e327c6d58c111b6509360ea80d502e2080c0dd8209132e0934190839f0e3e0ef40fa815500ba225c6878d270b2a1d64692815301da03bc65b8055062a062c09d4997849a0c841cf871f077a05c406a815503aa030c05b805d072a1bac37787e50faa1c4439487470412080c44b8d15055a0b8414c82931a25225e0dd81f503aa03cc0de81bf02a61d6465690fb19b51d6635c856f0ae646fc49f471f849a0c840fa817101aa05540ea805d14ca345c6e580f30e3e356c1ca86eb0fca1c440a984f71b851c7e0aa8d1700ee05c406a81d5018a02dc02e92411942363c101912d05661cac05587bf08ea11ec23f86fb239a37121cac05d0eb107061c5817102aa07041ca8d1901e648640dd8996872b07540e0839502e2035415c9254872b07040a3815503ee0e2c0b88d111aee03cc44b9219192e06ec0de90fb19810e4e1b883948383051c0aa81f70716) (ReplayFast.packedGroup 6 0x1d0c31e829b05c5028e0d082cb014506862a081e300ee000402e82830342122431b863d0c921bdc1728dd71b2e36c41d180d705560ea4173874b0f2e1c1c055847f1bf10b9635c919e8343000435e86b90d762d6c0d0808305c906865ad863703420a0c2a080010d7a375c70683a3225a0bbc2d68d410b2e21fa896c6bb0ca90bbe17783b321ed2d6e0d082830a821af42468df9239e472c89684f70ae216b45ad42838a82068400086b90506122431b86f71b4645548cfc083087e00841df51558002122431b86490dee45548cf80c900d247b28cfd19f1b610a0e00086bd0d721aec1418083091a0b9621d843f00420b928cfc07d19520a7441a51559b62365c1c380e51a820eec856cca909530a746aa43bf8d72020c8e8843a85cb03241e490ad08d90a0e2a082828147028c6ca428382aa37e20d0c19d03420a0c17284a905a20efc6ef44a99a0600041df8ddf074e0e8c19083a91b023522172c19d033e01dc02e82e5233e124425482a9058a0b4416584211b22480c6d480cd00660a748ce80888953467c24480010d7218dc8aa8083087610fc25491c5804203228aac2e50a820a0c0d0819d0002472c8aa8dd6a33f0b9435e86b90d76467c041848d087610fc1e4846d010a471416888af0841471635d919f01061ae4246843b0d7a10fc1e4846d0042000406490ad81c642b28cfc2e50a820a0c0d0819d0002472c6eb82d122ab0e9c1d18321075236046a0428385060efc6ef82d1065e372a847ce1900ee11c437b8d9f0566471237bc08105250efe1b88d9f05ef0204847428380ce0b941418dd505a200041d1832f0a82473c041848d019218dc17b915485070b942a081a1033a067c03b800100ba1ae423f919f2402124424492050842375c0668033010610ec21f8441077e022c37c86f70faa1f9c36b870100220a0c0555205891219c433482d1074e18ec19a85f4a403150417286bd0d721aec8e78083091a10ec21f83c908da021490082d1081e1082900c6bb0a82473c04186b9091a10ec35e843f079211b403380010192038c2078dd9065e45528e7cdd705a2473a8cfc06700021ae48cf84891af2365c6c8808308760b4431b91d1895203228cfc06700021af435c86bb23a2020c246843b233e10fc6c883c905a20cbc23680c901c645528e8cd971bae0b248e7c32f1b890b962a0837105ca36546fc919f81020b2c14b802d0d72123421f51278bbe1d1a172c371014711fc2a0807700ba1ae41728491091235e46cb8d330786020c21d80d5006611048cf82a9055e028c31b4d79891219c4334808104320b2c8eb42e58a821af435c86bb02aa020c246843b087e00b41e4846d010a103c1e182cb052d05562078e0c8003030c062815505ca035c06680d9000234546468d23223e48248934d5b8c6e36bc3248dfc9a7738ac27b8d08994332cc88f8e1e8843377c6ec8ca30a82356a1e1cd9f193636642a0911f1b2d055e1b884f716b1028e6c686491b31000617280d701aa000469a8d7905ca03540668c9101b2350c88f8d41000248bc6998ca11a9e17f435c8d3901460dc41e18b6b1a76108422f8b4a81470b9406a80cd192203646a1911f1a8200049178d331942353c2fe80d71a6a028c0aa91431a72055c1b88d4903e6339407991cf04ba34ba8e7c05d006e0844909828e99430b9406a80c50186328431b4de59a12379407983710351473638480aa851b0dc42fe828ca397340c2a08cfaa38335746c882b71bc946fe20583c91ba54646220843aa2df34cc0de8cc4a2d7103c6cc516782da054a8b2c05d02e2054a172c00105ca452e1318dce851b0e14146512d8d722dbc5b1854109ee33ea893c001245e055488ac2d722d234aa880cca91966150487dc5fd085d357615a8d5c9b27102c6c94df7881e38726bcd14d1a6d2f468a68dca979b17f4147828d00160e140d148cf856a0dc4006800f0352109c14742e59b760b946a642e989ee1ef2172c001018a030c1748637000e0b941d78de285cb0ba400080c5018618dc00383bb05ca233c9178d2502aa2f445e68d2b1aaa36925e6c155000248bc8a181d500ba2f325e8c155000248bc8a181d500ba37945e6d1050c3b185430e8bce919f378c16d80c5018618dc000922f02aa233c59d91ef247e09648e048cf85b603140618637000248bc4678b410c26369414c9258919f000491788ce85cb000406280c305d218dc00383bb245e055435c82e51af22f445da8b3d179a0a046d28d131b221b1c0d0819d0722367c0f98ceb1b0305c490c4d79a45e0ebc9028d9085cb000491780c501860ba431b80071a4a0eec0aa81d500ba1af417283af1af2346404281bf039e2582172d14305ca2f4459e8bcd0c4a48fc6f24d79818a0ebc6f28d7908ee11f424092009af30554000922f2286075402e910285d31aec174864e9adb05c49144d0fa322382c23c8e1699eb1bfc05542e985d2343c14e86bb0002195431e8155245e450c0ea805d1c1233d46588479223e38526add11f1bad0ba600080c5018618ec17483bb1bc60ebc4ff8a29072209644f94d55875e0dc44ff4d25a3ce0abc6c84d0f8002341e9178da299eb48bc6d182ab01561bfc3f287431abe0b9c6f183a92296373a678d1431a26336e1098746996f11fc68f4ca181ae036469a86491a851d6606180b7041a084c3ac4001818a)) (q (ReplayFast.packedGroup 6 0x455e2478e0a82ab003c00086b902aa163a707c411081e383c2d28e0c9c2b0e141444155857a0ad403b81e100ba02ac38087e70e3a1cf470a8bcd001e121c0aa4cdba366336a5e6c371056a078403b8bcca23b0b148eb4e15801e103c00086b90b1e37c6243848f1c3d35866b08dd3800229a26b0d22f090e45aa15ec00f1822374c007421781021c0c3ea87350dfe1f9437582bd0002017414a8029041a085c1248d6106420c941ca8cf902d2057a6f5c3af1a7d374e0008dab8d72447437b4ca180ba0b6a608cd9500021ae42078d990ebb121c2c742198e061f5439a86ff0fca1bac6d28081043236241c38c89000201743ae82bf041e0e5414b824902d2007c0148321064a057c6844bd1864a49525c7cb8f1bf236542388d791bf92e3e23c84731b2e35e47064889855e0ae46b9485380ba35ec6ca8081059646123e0c48f0b1d0a36715828d056e120403b805d0c57084c16dc5e30e8d003e16d800f08571ae4702840b081e37c42c48e18801f0b6c00780d51a9110866c18e2b0ce219a470283ab8bf20cbe2f18b7e81470afc91d400f85b6384400780a31bbd0a366c18bd1000d028e05182db03f2068600082c303420e8a007c0a305b638ac23e807700ba078415e80ab0e021f9c38e873d001e48bc6cf85fd06e20a34147800b0345003e05182db1c5611f403b81e100ba0af405587010fce1cf46c1800f1b3e17f41b88213051d003e16d8d83014638ac23e807703c2017415e80ab0e0a1efc3aa82e51b6e0cbc31e863f1c320eac05980c7096211041b6920108fa02ac38087e70ed6184c30c842b001e1d1a1d5c08100ba0a5c1068c10865f0af405586ff0fca1d0c1d582e685cb020415f829285b7028c0008e15065e222416d82e501aa033406c8421059a463400342e5865e028c70a888905b638bc15b808321f2078c03b805d0d7202ac37f87e50dea0b940038da91baa103c6ec915708410e5e14e8dea85cb028c1978e1511120b6c00082c11b2648cc6ec914d1b8d0b6e0f1807706e20b94160921301061ae417280c7087e0f2416082b521f201740558ca10e0a1c1c36387bf0f2e1d543e08397142a2e3c315885305b636ba5c7c6bb171618443278b8e90a718ac16d840b1b550b9617280d90002020c03480cb0192121470e42e5856a1ae487c800100ba02ac38287bf0eaa374c65086c7072e467c429858905ca2e3c50a82db1b56102c6d748538d7619446d98853171d467e35d84910ca22e3c31f9191881e36ba650d0f9056a017405586ff0fca1bd47058dbd081e020c35c8ca11c3e455e14e84851bd7464490a4dd3a1f2017405587070f2e1f0400086bb1b26455c3638b8b1ba618443268b8e9ba718ac31e919e9113028c70a832f111237ac04186b9018e10fc1e491f11ba637526f5c0830d72031c21f83c904f60e1c1b882d30cd219c42fc84010d8e2e145c5861105da2e3a444ce150002222406a80d701b237ac8c6cd931a85222619780a31112463491f90f900ee078c71782b700ba02ac38187d50e6a225c0fc8d76a47f07e46ea518d814643e403b81e3065e222471782b700ba02ac38187d50e6a38540008d93231a48ce000840f240b37548dfc3a30766370a8c6d18d1bf9364e04186b91b25463615b800100ba35fc6ec82130bc60e9c19082509113028c70a832f03c601dc1b8918d0d8e2e2c33486710bf22e143088b8f0d76000417288890ca10b9624282e491131b1c5c586690d7219c42fc8b850c222e3c444808300021af435d91bf087610fc06482e5238b0f24071846ca37f1b1c5c586690ce217e45c28611171e1aec242864ca31b463406680d9194146366c48213056a1ae404190f900ba02ac38087e70e7a0a248ab8dbd08020a741e48cb308ae10f28abc6b91c16020c000840f1c3e364e24280eb238a10fa197ce15014643e40f180770002364c717832f245e36546c882cd074e0e8c9198321066a0ea46758d3301e613dc6c087bd033a2d843138b62865f364c70a80830d720cbc8ab80c7059210fc8df8dd49ba7102c6e95157865e385404182928efb184c30c9197033a2712197cd931c2a028c87c81e300ee01746d28d711b220aec3be9233231a0cba3bece1501061ae4063843f07921df2197c71500020e9c190915719d60cbc6c74d939c2a020c35c8d93018e10fc1e49205245e1df2902ce1501061ae46c980c7087e00b414a9204a427035c06c8deb9bd6447c6d944018802382a902c0a3242636926c9ce1501461ae4902922f1b2a48fc2c48d92a47f48bc6d286c706da1aec326919ea467020c00080cb019a03641e18297003e0324242923b195548160518e15010648141499212a42b00cc04652138d8e028c33486710bf236546b885e306da2e12902c08305263692900c3ab072d473e06a8d409c2b150470a519f971619c43348b8f0c2217bc5c251559c2e19c433485f923662e121dfc3bf0c6d028e0518e28a25b18c431e829b220542ae0eb8d489beb0b9c855910a83430ecc6e540a38146068406380b90a821ae470a843b089e38242058df49bd7035c0668c9e96b70a6c14440a383420b4405187528507103c6ec40a383420b3c16282a9018e02e42a081e300ee1ae40518283087e0f245ad840f082a37a25adcdfd10ff102c6f5428380ba38346d88d7d01b211d410980ab0e8e1bfc2ef87e50c62) (ReplayFast.packedGroup 6 0x3c03b805d108a38bc6028627051a121c2458d991c1a0adc5ba4c058432068400082c1074e0cd4704922f001e01dc02e8cfd19d6364c15b8cfb16eb02ac61188cf0e01189e03b86b901e613dc6028c090c4e1ef2422c0770d7a1ae42478489117616b46cc8cfd16b203cc27b8c05050a1ef210cce0903420b04917800f00ee000402e88451842470405587010fce1dac5ba8dc700ee01740d0922f058238244228c21238202ac034800f00021ae410c916f86e22dbc43e86c7019203ac70f4c21885a3872422ce09034248bc03b805d108a22ec8e080ab0e021f9c3b58e0911760684917800f00ee30842158487091637c46118e0c9177123c2448e18908b38240d082c1245e003c03b800100ba22ec8e080ab0e021f9c3b5884516eb36446ec8e2f1b26308c6eb484580ee017405587010fce1cf438e800f04320dc44224219801e1ae45ba8218917701dc2448dd91176366287dc1e124b142ae2c782508e231c446eb4e1580021ae42c78e049c13103c7044dc78e021f9c3b581a1245e000435c8d618b1e10ae00780771c56367c2158c231c21309e67c8d6d1a7d308e1e290fa851b0a346cf4b598d722dbc5b2857316b10dbe1b78dd6984348bc6b08d9e91770dc415a80ab0e021f9c38e873d108b069c0d4800b1c2909460f081e31bbd06860008251034211bc422911d058638bc2408dfd1b26343a422c46f08e629a493141a184a20b0c00083a3076643dc00786b9108a068445d8d7f01d6364c21680c91afa38bc04088c10bfa35c245dc251058600041d183b31176370a45fc42d1b8d22ee0d0884504a20b0c00083a3076643dc00786b90ce219a488e8e2f0bf2178c6e388bf01d603220d0c84504a20b0c00083a3001e1af435c849114d216b40d08d311b06165c6138c2111760bbc31b8c230c2638ba0d0ca45058600041d181a11bd338bc1798636908b37a412882c3000246fa0d0ce010922000416183a706421af42d688450341380600082c307460ecc69b484580ee017415d800f0d72165c6138c210c4221126f4c25100020b0c1d183b31bd2075c69b4de99bd2094471782c300020e8c1d98d750002094416183a7064201dc02e82bb0bc621126f4c00104a20b0c1d183b3091237a46e34845908a02aa6f4c251058600041d183b3081e370a522c1e321552316159910a8e231ae40408711118122f67178d770d7219c433485e30bf222f445f8c2916d2032415f8d9105022912216c2c5241109466f1800f00021ae4128846f0b1e10b2457c6b908de00042c58d0f1bfa16242d28de9082e3802216c42d21f238ac2409260885b11bc88e425184a210b46e9800f0d7219c433480bb018e121c247848b1be248fc6bf8e0d0bf2178c61485fd05263042128c42d001e000435c8251223a22bc6c18d7f1b121b1c0758b6f118a231c0648371247922be0f0807700ba094488e8c890156322400786b90ce219a42fc9261115e178c5b48c2d06e21b1c1728d9e915f1c043f3873d0e3a0784007807722dd09464578c8924ba078403b805d01561c143df8795001e1ae433886690bf209446c18d890aff1b1c2bf8403185909460f0807700ba02ac38187d50e6a031c05d800f0d7249942f18b69185a0dc41c886c71b3e460c128526583c201dc02e80ab0e021f9c39e871d001e45be10c8371042638540d348af885a122470e442d885a22ba3adc75b119f1f9c3b5442d885a11bc2398477223a382a216c8cf00021ae4216858e994f020c21d442d919e123c644807703c2017405587010fce1dac24580c70176003c20791571bf2329c21685fd22dd233e46788aea4c711d470248cf919e103c007911d24c31ae47028e0b0d8e2dbc1b882e51b29233e2078dd5081e003c02e88cf24b92dd63638b748aff1b1c2bf525d818e02ec00786b91c0a382c3638b6f06e245ba467c1e108de031c05d8077091a37e46bd82b901561c043f3871d0e7a1dac6538429119e45be1498d94994f02d405d8441088611146f48ca700a602620c2c0c10cea19a48b7816702c2061419c516f83c2031c05d8077005203b407c8297035206941b8916ea4b738bc89fc2d1000244fa879c0ab22c2054a0aac6bb05a243ca007c00f0d7200040aa858ea4b3066c0eb91bb1a72495e19a83a6a31b0b0c8c652138d724816041843ea32f18f45c58619170105560aa800f091e465c6ea81f90002031c0aa9205232f0554007848f090e103c6ec81f90002031c0aa800f090e103c6ec83a30766371a5c0d197170105560aa80d5242634fa929c5fd15d148fe2438dfca427055406a80cd01b2324403e80d71a6a48ec1b880cb0002484c927923f223e350a927c0690582032291fc6710cd244742fc8d411a9e34c42fe832e8757383470f85fd075548ee69980a3192148ce65580a31b31484e0aa800f090e480606c8e1c979b1c7439e8bcc875719c433483ab1afd47c616790f290ff020c35c848b087e0f24000858b10fe37be2d28411081637ba0aac6b9001e000489d8154a143020c35c843f0792008421d86bb0582364c06480e32141055600780010d720554237858ea3af0e1c6d78d3f0776467e1d78b3aa23b19c4334911c857b1ae4000846f0b1611e47074155857a0ad40f0807700ba02ac38087e70e3a1cf40aa919f179a37e28cfc155001e461600086b922ae163a893c05d224d)))) (q (q (q (ReplayFast.packedGroup 6 0x356c6028287001a11bc00086b908f211fc1268ddf1bae162c2c48dee849b003423f847910a6003c1b8824d10fe0af2126c6b91c22447c656829d140d070612681c0850f00344298c2721f238bc24088ae84f70ebc0e04217a2b636f2006c1a1001a07e40d0913f001b301442981a1001e01dc02e8d6d042e48bc69280ab0e021f9c38e873d04f60a1c0068dd5108a34946b680770d720dc45b5887d0352069c200800b01e206ec144829d053246e414a83978bfa37e2006c28704f6214c6b6807700ba30140d08217245e349405587010fce1dac37f87e50dea003c35c800d1bb238bc6118dd70106447c242839719450036143827b10a635b403b805d180a068410b922f1a4a02ac38087e70ed61cf438e800f00021ae41b8887d0352069c006800b01e206ec144829d0532100421582950c4e358214acce1196635bc02a829488571ae4007837110fa2dbc03b80b5090e121421591010d8e025467080551add100635c8b6f16d61aec32888c11c3d0a1e683821684f735b403b805d180a068410b922f1a4a02ac38087e70e7a1c746838de3059e01a442981a1001e01dc00086b906e221f40d481a7001603c40dd8289053a0a6413d848901920394658427b99ae32ac6b288c700aa02d404a42179ada301403b805d1aa2322405586ff0e021c0c3f287e70faa1bac3a1871d0e7a1cd414382171baa003c429827b108a32246b680770d720dc45b581a900160a2414e91b9080243fc6c444019ada01dc00783710352000c07686b910f62dbc000805d2216460403683210afe05a40af8de4842f0a1c6ea82871af60a1c6b6807700ba354464480ab08021bdc05f82171c1515fe35c86210c322db45b54401850e354460281a1001e1ae46d28c111c0a1b1c1dd87d11a650a1e4298d6d00ee01746a88c8901561c0c3ea87350e021f9c39e871d180a06840078c2b050e10041b88d77112e38ba200c6690ce217e400780770d722dac5b7887d0352069c5b4800b01e206ec310828919c2100414e805719660a560728094850f35446448d6d00ee01741438d771b2238bc04085e30e8e083414a4287801e354433486710bf235b403b805d191202ac38287bf0f2a1ae41438d891ae20b9c6e9857f1b050b9e06386f6850f003c6a886690ce217e46b6807700ba322405587030faa1cd437f87e50e8630144cb8d7901021bdc05982870c7a0b9c12682950642083412442878cd219c42fc800f0d7230cc2f182870e2130ce00781a110a630ac03b805d01561c043f3876b0d7210042c48e17078a30ca6bcc6b91b4a46942f18b69072230b24cbc00f0342214c6a88c2b0cd219c42fc8d6d00ee017464480ab0e021f9c3b580bb018e121c24282931b4a10ac2f18996985719a433885f90d721aec6bf86511c3e178c1438c2a9aa335446b6c1e103ae34e26a8cc271ab606848f38c05001e01dc02e86b901561c043f3871d0e7a35b46bb837110fa06a40d3800b03760a2414e8299192e468c6a84d6d8e061f5439a86ff0fca1d0c244805d2216460419085df0c6218f4173824d1bc5356e4298e1c984f309c6bc8da2986710a422084b0984f214c17b8d989843068489f4c05834236ea429c85308e611dc8c2926296b70dc41928ae090a7068442981f916b52db61c682e696b72d6c2078c051baa48bc24881a10d76214c328840f001e1ae47058d950c7e0dc45b64c0596b612440d086bb10a61944207800f1809302635c863f0d8e30ca602c6710cd2382c2fc8c0496b706848c84853881e1244000885305a20e9c5ad832d1b852d6e0d08daf02aa000416883a7064201dc02e848f1af6381415681e3222202ac8de8d9490a7103c24881a1001e01dc02e8c0910a648bc4638d25091e09446ea8d9501560dc438087e70e3a1cf40d4800b16b5214e2078c0900021ae442990ab081e375424881a10d76195403b805d081e302415780ab0e021f9c38e8853001e18c461083710352002c8938d7a9843103c60488530c6e0b2c6d14853801e01dc02e80bb018e123c1288d7b1baa0ae405586ff0e061f943ea87430e6a214c2ef86330c7a0b9c12682930642442c6ca48539af601748c08852981306846d74287850e30a2602c63f0e212dd636385e31859231e35d91f09183184c5b647118d7230cc6178621185508668f482b31ae506160c28d9c8343000416a81a10582086423787111182356c87c88af915e3812460c71108de0b0423c847f117e364c2168d0e917f1ae470c8e0d2142162a388c46f0d7211cc23892630b1642846fc421983420b0400090fb1c120684160922f00d20b5400780770336000402e86bd0d72086438883a3074e0ea41908335118e356c7178b75056e02ac38187d50e2a22fc0758d93019201f446081cf0bfa20846a081bf19512dd60008d991a6633ac075817101e6032490c807d037e326a463c07700ba365414682b701561c0c3ea8715184d22fe02e8d431ada33f2388c2191c120684160922f00d20b540078001108a356c3888e15118e22fa388cdd91c5e03ac6c987110191231e35c916e917f1ae46d28d911b321b1c07588c70191211691f8d95051a375470286278d720dc43638b6e851b382c2448dfc843338240d082c1245e003c00086b904320e9c8a68321108a22fc7178c050c4e163c14648458432068400082c1074e0cd41908e09245e) (ReplayFast.packedGroup 6 0x1ae40dc801d01f6309c165888900ba30ac6b8875f19d233046c1807902da478404f4c2b850610046088c2300fe441c00082bd0d7206e407d888916dd309e00086bb0c6e0324610865496df33e45b78cd298431af46104c239112003400086b91a4234442c7800d05ee344c109807b1a2a035c02e800f1a4e32dc893912c9823100414180010d7a1ae4577807f036a06e400e80fb1822231c16780c9184303940e94c1188022bbc8838b6d05060af435c807f000206e407d888923da0b2c2158c059afa33ec66a8b6f864a05b492a4b6d801a000435c858f001d10ae1e2847900f6222435c807f000206e407d80ed220e017405586ff0e021c0c3f287e70faa1bac36987150e6a10ac5b6828b99d23304145916696db1ae403f8001037203ec076910700ba084c0088035196a0c94885442b8d7201fc00081b901f6441c6628ceb085635c2577c00d1a511006141800d0002017435c80bb018e11bc244848f2402003c2009107037200a407d82970fa22bbc6fc8cf919a601ec01a816d013d2bbe2448df68fa3479c6928d8c88771954319442b82da451a200c00d051b1224691840f1a3d0a0e00682d700021ae4215828d1a3238bc03f81b9005610042fe8dd7087e3754242828288030a340d082bf1b210a3621580010d7a1ae435d828d0fa248bc160876b08020e5c2488083087610fc8e2924e8fa30a3400680010d721f445778083087e347c01581b895df1f442158c89051a000435c86750cd22304883876b0682163c577499780ba34246d28d8903ca0c9488d89968e6f1cdc8854aef857e441c00682d7001e225c4df8d951c0a35f467d86c7064a2bbc14089fc937f1ae403f8001037203ec0769107001a0b5c02e807b08fa17f46b88cc519d605b419281510e2e1efc38280ab01aa34ca44bc00d001e1ae403f8001037203ec076910700ba3694715899700f243e438b87bf0e0a2db405547d1851a000435c858f051a003400086b90fa2020c21f802b079243b44df47d18cd210ac33885f919120a3400682d7000219d4687840f0fa2441c3b58341057e21ec03c8b6f0bfa46cc7088cfb0d8e225a5b7c6b900fe00040dc80ed220e00340078d091a76362419287bd16db03546a747d18cd219c42fc800d0002348c6958d111a4e0e5c07586c70bc6020415f88d101911dae35e86b90ed50e5e0069114851b0e5c14680c7018210ac9178401220e1ae405d8001037200a43e886710cd217ba5b5cceb1b0234ca200c00d05ae00046918d2b1b2645a2146c00d072e2da406380bb05ae000435c8401051a347c0dc8029052e36542fe8df91b2637f25b4c0c70176003416b80010d72121c6f8848b1a4638340dc85fd00520a5c6cc44018cd210ac33885f9072e031c00680010802364c70f8d231afe38642f191070d8e33f444bc4f718351006006800f0856322406380bb05ae000435c86750cd2100488381b9068200a407680fb052e0dbc06a887b1a9e17f46a0487b8cd219c42fc8d9f10fe21ea200c46f018e02ec00682d71a563444690916900f6028c14b8c8d041a03346504397818e030405d842b00021ae43388669081e0e5c4609107037200a42f787d0872f00342078397001e10ac6448896872f031c05d800d05ae455c24583970801225e06c846f018e02ec000805d0d72230488381b9005203b407d82971b2a35ec67c8cd300f20c940b690a686df11bc00682d700ba0dbc03c80ab0e061f5438a89970bfa35f467d889719a9265e02e8d0919c2225c6c4436f88de031c05d805d00d60dbc6b88ceb00f60c940559161235923060068d1e917f07946848cfb115f17f46754897864a468243fcda50bc635c243dcda51ae233ac36383251649214e27b91668fa319d4334825b04c60cea3a9c2b91ae110ae2168753085a4804162800d00021af435c842b0fa2348c3b5c07f036a06e400e80fb0ed603223e8c42d240210ac00680010d7a1ae420787d11a3e01fc0da81b9249e03ec3b547d1885a480488e842b801a123c007846f017610ac15a8079085a000402e86b901561bfc38187e50faa1bac38a87d1081e348c45d9107037233f407680fb108b13dc8b38cd68fa30034000805d0d72347c88381b919f203ec6698481806a05b403642e9864a0ba2215c42d058a10ac91784811b311dae07181d289030034689807f081e1002216c4890859068600680010d7234646c8807f034110ae88e82c5017637dc200c00d00021ae468f81a11b290dbe00680010d7234846cb81a1a2e206e2007c1e503d2340c8838d26801b003406a80d71a6a003c00680d51c01003e00680d701aa34d46f18001001e003406b80cd01b20684200836f0582364c21580cb0d720dc45b5887d249e121c2408627229d12060d08e2e86df10ac000800f001a035c06680d90342100435c8481194638bc88f836e8aff35dc71786b90ce219a42fc8dd50bc630a2240c00f08560dc40d086b916de2dac33886690bf22da43108e2e8857003406b80d51a6a003406680d52475100635c86710cd236cc6ec8e1f24660dc43138b6b16de38642fe86211c1a2da424588bf0bf106860d08489085a003415ec0d722f90686900800d834200340fc8c2100190a5602e8df4849b0ebc599400d801a11bc00086b9049a480c143c58f1bbd09361268c05050e068400786b906e20eec6f58b32849b)) (q (ReplayFast.packedGroup 6 0x6848dd828309161daa0d0c219001b028404f800d00024512006caef013e028400082cd074e0cd419083a3075248bc3b5800d0506123c71740a184fe02840d0809f051607e2006c0d9001a0b5c8e985fd23a90a2e04f80010d720b441d183a707520c843e082838d7201fc00081b901da06d40dd910701b20a0c6c081e71a910a0e67281dd1a0502860d0809f001a344468a9111001a036405080a7013e00041cb8d1305a20e8c1d383a906420a5431e828d0c6d0556247911c81b3027c0008155051603641df800681b3027c0aa80d90516000416683a7066a0c841d183a9245e020c35c8283036a06e4154876b037603b42468b6b056e38ba141c001013e0a0c14540d9813e000406a80d9231a0af2145c15504ff068410cc09f051607e20aac09f001a0b5c00086b902aa48bc16683a3074e0ea4190833504fe48048e7821900fe06d40dc82bd037603b42168b6b050f17f4717427f813e055400082cd074e0cd4196922f050e1ae4177807f000206e407681b50376027c1d3832107460ea400682d700d6485c90e8b6b050a09fc47342ef813e00041d1800d05ae0e5c68982ab050a09fc68a842d076618dc41a82ee8767348c6868ce30d7a123c69385ad22ea347a143c09f02aa000416683a7065a0e8c14383bd05531ae403f8001037203b40da81bb013e477416683a7066a0c841d183a9245e01a402e876b242e2dac05a846f00f244e40558cbb006a44c2143c09f02aa0004141c2cd074e0cb40068d1682ab027c33a866902aa086488382bd04fb489492583b30679086606a800d1a19055604f80010d7219d4334815505520e8c1d383a9064209f403f9107036a06e419e81bb005203b41d9829704322daa13ec09f00020aa41d1800d1a220ab48fc8d1482ab068404f81f9050611bc35c827d00fe00040dc801d036a027c8ee81a105a2032461081548507027c13e91f30d7201fc00081b901da00a40da81bb220e027c02e83a3074e0a5c1d48321242e2dac03c80ab0dfe1c0c3f287d50e4a1c54101815119c909f60d0809f001a3484688827d08fa496a13ec00d1a4201ec04f800100ba02ac8888703072e344c3ea82d10e6a46ac1d341a1813e003400086750cd20b0c1d183a707661e2c19e409f801a000402e86b90506027c68c89f900fe441c0dc82bd005200ac07680fb04fa375c21f8dd5018e11bc24684850916068414b91c11bbe01e40f38845015509f6006809f13f2346435c807f000206e407d8ccd02da0a0c15e91f700f609f46bb922f0fa21004143920a880311e46ea427d801a027c4fc827d050f076469c427d8506027c6d4800d13f2346435c807f000206e407d8ccd02da0af48a386eb0fca1bfc156807b00ba02ac237847b050d027e141800d00021ae404f875f245e1f441df88530d72020c006800100ba1aec13e8e0b1b5e347c6ca80d7037201e4015843f087a11bc242848b088202ac6fe86511c0a1bfc31f8c090d8e1f9460e877b0ade127213ec6b90106000402e8401090206e415e802b01da03ec21f846f090a122c42280ab00f233ac13e8d9e908b017438187d50e2a103c67e88451c311006006910708010efe034848d059e0efc463475f8d72027c00680010ebe214e89d800e8ebf0a0c44486b9013e020c00680010ebe36bc68f8d7b01ae441c0dc80fb16dd1d7e04f828b0d72020c00086750cd2120488381b9068200ac21f840f090a122c67e8d7f1c3e386419286c709ee2c4a240c00d0803100458a921288030034242840f1a450a2e0068001091a484c01583c921da346c2058d1e813f003416b809f051648bc1cb9107117e027c145922f072e1ae403f8001037203ec14182bd220e357402e840119f633546cb803502da01e489880ab08de43e42c78e108803027c145922f072e1ae403f8001037203ec14182bd220e357402e807b080202ac237847b08fa4422200c00d05ae48bc215805d0dfe1f9437584010bfa120466244018dfe1f94375805d09023382145c28b1182441c20081e519f11006141809f0516322446086b900fe00040dc80fb057a441c602809f19120a2c46091fb0d7201fc00081b901f603b488389bf132d0a2e04f8283001a0b5c145922f072e441c15e836f117e0e5c35c80011aba343c200875f081e383c5b4858a8ebf1ae4000858f1aba017403d80ab0dfe1f94392800d05ae441c21586b900fe00040dc80fb036a06ec243916b0bfa45dc6a783af040510061cb86b900fe00040dc80fb01da441c687800d05ae0174200807b01561c0c3ea871508561d7c2fe8d3b22ce33823afc05d198a214c6cf442b915e3422200c05d1b2e33ec66a8e1100f205b427b90f286df36c46c685fd1b790a2e006828b001e10045b6428b8506027c6448aef0d7201fc00081b901f603b40149107057a0dbc2c7809f19120a0c577807f220e0af435c8001037200a407680fb06de343c02e875f01561c0c3ea87150516027c1418c8915de441c33a8669068247ec215475f8cd219c42fc807b1c2e33ec70891b309ee22ca215caef00fe441c15e86b9000206e401480ed01f60dbc687805d085621ec44b807919b50dbe063829706dd10062078b68813f0a0c00680010d721004608809f00d2231c1678d1f00fe06d40dc80c901f6308204fc40116da100400086b90b1e0a0c2008c2300fe441c00081b5057a) (ReplayFast.packedGroup 6 0x325c0278070872f028c24486b90b1e0616030800d077622240f08077049a0cd41cb837107660eac2a08d49075e036c59d842501561c043f3871d0e7a061414c8d6904da372a1d5c047077619d433483aa8767011c33a86691b6e15041d5c15f03820d040c09098872f011c04280e900ca0eec24886750cd2363469983c304f6057c1a0818100e10cd635e81cf066a0dc41cb83ab0a8235242548cac87571ae45998a07075e0a7464843978d7234d464f8db7037e15044c543358d72363464d8d331b3e06fc1d785411335093600086b918c2319462c909b06e20932051c0a31ae20dc40068d730d720eec69883af166615043e08d82865f11c4368415f8cea19a419c83b70381028e00680a311121ae41dd815f0f82069e070806103c201dc1288371065e1c043f3871d23320a0c0dd81a7034603cc8e5432f85de36cc6a18e1901b64942177c4710156037c8bf428381c2457a128c6bd0b5a1ae46c68d331b3e36641d785410b2e2ec20afc00d07761af435c86bb08d2073c3e086bd0d7216b40af8371050615044c58b4716ca2ccc503808703fa32420afc6bd0b5a363464d8d331b3e366422283af0b2e2e52051c00118c20dc435c87c104a1003600680b70186057c68c80a305264452051cd1105720184690807b03aa031406180b7085a18ec69185df08e20cbc0518297191a0834177432f9a4210b469184710186031431d85df1a22075419780dd1a190cbe15c806119e10bbe069874685d317f492242df837e25e2146c5410c4e0a3215bc5b10b090a0e6568d491c3206fc222898484a31af42d680010d72426c63f8c7718b2165c5b2419f8d722ba4570842315b5057e0af800101b1057e334800d018a447433885f9018602dc33a815f1afa385c8d98283018a447470b91b30cd219c42fc86bd0d7207cc70886c722aa30b41b8819d1b2e272405181ce82bf0034062911d0cd2030c05b8675033e0d0471782930cd219c42fc815f04a2361a0cfc669001a031488e867503e6067c137833907720a560d081c085070d0467d832515ce09fe1b88c9484a30c9414a837119d5057e0af821986e2494a0fdc0eb090e03220cfc6690ce217e400086b918be3214638909b16ea31fa006c2e50019003e8ce808c801b19c4334800d001e44540f08dd71aee364471785fd0bf237542bf85e3033e2dfa007c1fb1a32055400741fb82aa0942006c001001a036610c8c6a801b19a406c86710bf207ec88a8675001a0d041b8827f1afa33ec70b91b3064a2b9a13fc1fb01b2445433a8669001a0d0404f9143050629a4243827e852b0c9467c8d0908560cba13fc3711a1e462413f82b71b1235fc14a8d30856f0c9467c8d090856178c16f427f850e2ba20fdc0d9222a19d4334800d068236446b88ceb064a057e33886691b2a17e443f836d15cd036633a8669001a0d0406c8d191a263444671832502aa347c69384f706d62b7a06cc00d01b219d43348341013e450c0aa815f03f608661378dbe83f7055488e842d06e211bc8c486bd0b5a08648e581fb01e635f46fc8e1104fe0ba210cc6b915c22d646c183251a0507ee23785412396360c6a488bb01e60c9406e8ae301561c0438187e70faa1c7438a81a303f605420afc6750cd20d0400086b918be314c635909b16b5036633a8669068236446cb8d7119d60c9467586b902aa36546cf84f70a822c3a006c0d9001a44540af8218851b38ac35e828c85530bac06442198cd219c42fc821901ce0adc6eb8d771baa38bc45e85e30bfa0aa215bc6690ce217e4073806706e20adc6be8df91c2e178c5c08881057b0bb406442b78d72163c141c371050617f45c586c708410a0e715854105050a362d6828d1c3d0a2e8cb8b8682bf0364006846f013e450c14584872312057c6be8df904fe18ac70b415f8cd20034338914301b2086414585f9090e02d404f815f1aee375471785e30bfa15fc154cb7f033a46544e2415f86e2057c0d4c3ab1bf9057e1b886690ce217e48c4846f02be17f45e68b7f0fce1c0405580dd1a62178c69f415f88de02d403386750cd2353c06e80ab0e021f9c38e90fd034603b40788ce102f606a40af429581ba48e45e6428d8d720dc43138b650b2e353a145c28b1bae384470b83710d8e4552145c28b1bbe38ac1b885fd08410a2e2a08283050e15fa141c6271c5d086600086710cd2317c6358c75190a0dc42fe85f9065e31c20d4c26f06710036216809f0352348c68680dd001a44720d4d11d085a036404f848f001a06a413f82191a92037445d427f9c1a03746a0421986e21af42d6854116b106a66ec80dd1a7103660008c6104de363a04fc09f056a0acc6bb409f8ea63642006d189091e11bc2169143000202ac00680d9013e06a462a826f1a2d06a62478de3064200040e0909b04de37140d0c5411b95027e237918901561c0c3ea873501760b1404f90e71a21027e237918901561c0c3ea8735091e19d4334809f0672442c6bb8d7d1b0615040e04185830a0a2204fc46f231202ac38187d50e6a1c043f3871d091e000404f8371030a09bc1248c5e830b002c10981a91afa15046c140d9858a0bcc050d1e30c65027e000826f18d5003638287bf0f2a1c043f3871d08de36446cb8d131b2a36646cf8d330a82165c2bd84ef03090006000809f01b2028416683a3074e0ea41908335001a))) (q (q (ReplayFast.packedGroup 6 0x1c1c38c80ab02a203bc65d80dd19ad06162118cef02be05e61928d7482bf0614578407380be0184674400d800200340398c5504ce345a039c073001a000463582671b7d01ce13f83bb001a48bc00086bb02be31d46d88d411b2e081c1d7837116822cec03981791c2e184c3278b3c82f3011c167848f118e0a4c31b415f801a09fc91787d1077608640bc81f71a0e343c12780e92332099c10b84870ce219a42f786b90cea465419d858f034e057c90d8d4f05323552127c37103c248bc8a186710cd2099c13085ef052a09446de8d4f230e35520fbc179001a09fc1dd821903c248bc3e8806903ee093c1b8826704c219a414491430ce2343c2f78295050e03848cc86bd039a1ae40388189056d0a1e7178251851e17f48cb424f8d7619446c68da51a6636641d7863f06da2cf20fbc251051a0dc46db8d49075e093a0bcc00d04fe0eec10c81e1245e1f448a182cf050e122431b863b0c7a07dc0bc837105120964133826103820a5414b8293051f0a3c16d8d3501a2324216dc0db019e327a14bc479084a475a14ac0631b850a4e07486b900fa02642528584851f02ac37f87e50dea0a3c69a8d59193e06fc01e82a101110a3e8c3910285131af435c86bb0092011c8c9804d190e11ac4c58991084626120bccd8d1a662e3c6ca80db00c605e20fbc2cf091203a41dd922f00d20cd403e80c922be07da143c00d059e09fc1dd82190d76231c247843b04b2099c14a427fa296003213dc27b1a86034c648427b81ba033c65542198002320a10bcdcb0a82363c3138dd0801b0034694419f809a4262006c00d1bc506160cf838d160d057e1b882e881471844616400d8146003444486750cd20eec0c280b70186057c6be8db11a8201841d780db050e38440f9834119f60c9413f8ad882bf061406180b7001a028c0af81f3052619d43348341077622240d382171a6234cc6a78ce5064a086210bc1c103c201dc1d780db23de1094215805f01561c143df8755042e17f413d8d70842f07846c48da5064a0e4a0d3c36f246249120afc00d0776028c000815f18ca35cc69a82171b7a36dc03081a6849f1ae45998b3b0a8206a62fe8e2a830b00341dd80a31112078403b80010d72061463a8d7d1b62385c6a08061075e036c0d482871c220a24173858b049e1cac3df87050e9202ac30e8d5e851336c46a080db00ee1af435c8ca9039e1bdc0df80c7133e26742c586250b2244d2143c00118ea01946a08e1703c201dc35e86b921f21b1c0558bb716821bfc0ce87e5133e1c948c981cf0406038412541a99b6235041d7800118ea019470b83bb0d760b4c6cb820706e201f40708b3b168201cc0648613090e194459e4185801a028c0c281a91b56057a13dc32506da2b62127c59101c2011c0328209049705a4038415f801a0eec05186b9049635341d7815f1b1230f46c185411126069a0afc3bb02be018423e83bb034e0ebc33886690bf238142f1836d1671057e06d80611112078403b8e2b21f21504055815f04f61c0c19087d50e6a09b4124820f1add092e00086b9190a316484d8c7f075e1b1c5db41a9877622240f0807700021ae46328d731a6a085c6de8061034e36dc0d4858e83ff018412541a980c234d404080c7090e0a5c6d98daf041a037416d41a79112078403b86b90cea19a42a086c702be07045db8341030224fc10081ff0afa02ac6a38794830b00341dd80a31112078403b86710cd21aec169824f030a069c032828900fa038406484870ca246242fc82df06e206a419787010fce1cf41438213179a3622143c287051d0b7e6d28d331b320ebc31f8bc88513003405183bb049e1af40e782df0786061435c875d001a028c1dd824f0d7a073c16f821300c20dc444481e100ee0a243f3870105de06a2144c37100ee1cf45e68289053a32ca16fcd3319360ebc0df8953049b0ddc4c141a7800232146308c590bfa0dc48cf4185801a028c1dd8397049a0cd40c28335049a22240d3828d1b05093e444836f1ae636349188dbd11062e2c59d838f179a1f9c39991c91b5d028e17b800d0146093c6be8d97042601846d88d41075e036c30d424f8146031406186370c7a18ec2ef80b1017a003444481e100ee19d433483bb075607cc1a081c105be093c1b883bf008e01c40b48401084234c48d48ce9075e357c02f8b3b0e961094889442186e2078403b80610426460439c87350f2e1f54383873f051e1094055919901b606ec9248ce4880322240f08d7319da49340309181225248a21dfc00118be319462c8c53075e0c9456c424f83e6093a16fc00d077619d433480a3018a030c31d8637075607cc1a081c10bbe22240f080770d7a073c127837105be0efc1e1cd310952325a1dfc0612302084c03087390e6a1e5c3ea87070e7e0a3c1448425053a476c05542df8cea19a41a08d731a6a493416f8c9e849f22246c68d711a6633ac03083af01b60c9412743ab801a0eec35d824d066a19540c2c1851b0615041d54397801a0eec6b8818504a1028e00680a3072d0ece0328070872f365c1b88db10d720eec6a083af0f8201ce35c8b33168201cc70842079b2e42b46d840a381461224006888903c201dc00086b907760e5c62f8d711ae634c403280e906e20ebc06d887316762ccc21285410156360c37f858b0fca16443928207041206f40df81691982) (ReplayFast.packedGroup 6 0xc7218fc08308710c66041843c84b701a412d429181020a4218bc68309cd0bbe35c855085d31ae42a942e78d72155216fc6b90a9d059e0338166812f01f404b409580fa025204dc07d01350586033816085b71a042ea42b78d02177214bc6810bb10a5634085da85271a0c276428f8d0613a2145c68309c90a2634184ea850f1a1418c42838d0a0c7a13ec685062d09ee33f86b4836701fc0d941b180fe06c20dbc07f036d094635c8556813f107c04f424b8d3a1ac210bc00118f5081e0008c7483ef000463841d58002317a0e0c00118a506e60008c50836b000463541a785a247aa0d0c60b0d8905f60be8184833b340403640f180ee03c40de81a2830b03e40b1c06702c505e606b914682cb019c0b240ab8ad60732051d1510e790286023806521e1027e00686750cd2027c883827c813f0034161809f074e03141cf86b90ce219a405180a118620bcc31b8c2f0be2069c71740a181460b5c00682c3013e0282051c00d013e299468b800d013e0b0c1d380c5073e1ae4338866901560bcc31b80a282ab15cc51c40ab801a0b0c050c3a703ea29940d0409f801a44440c2800d058619a433a809f067a07c41d186bd0ce205e40e780ab05ae02840aa85f91c5e0bcc35c81b5051606744e7877d1395028616b82c303e20e8c16186b90ce219a417980a10be238bc7148541036b30c438881a78c3230a20bcc6690cea0a0c19e40ab801a19a433a809f067a07c487b82c30d7a1ae433886bb039e02ac0aa85f91c5e44542fe8d711a66326c6ca81bf0bc620944dd81fb084611a44d140ab8d7a1aec0558d0d1a4e344c88a8c8d085a11a469185ad0b2e11145a48281145502ae00682c30cd219d404f833d03e20e8c05580bb02f234cc2fe8de882f31af40e786b902f21504410887d037e326c140883e82f3367c0bc8cac81570034522818501ce19a433a809f067a07c487b82c300f6032423781a71a6235246998c9100c20acc2a085fd1c5e10b413d8d431a7e02ac22283c50e1210a43ab876e834f003416186690cea027c19e81f107460c8435c8671034e0bcc05080a38be238bc38886130145069e1618a450a82360c0d38cad00c210b4067908e830b027c06c4179837e207440c415f8fca1c6a04fc26f04310036125800d1b8901ce8858281229101c615680d122160a741c5400d849636fc006809f0496036403d819b0cea19a4883833b05ae0edc0e0842500e248bc13087d100e61f446d38d3703ca017c06d83af18b64412039c07b220e45641284071801a066c33a8669220e092c19d82d7013e0edc0e0842501b201ec03f807302f222240c28071018603140ea815f1b4e06d469b913d01b60ebc88280ab15b21c0c14087d5198a1c540d441b58cea19a4006910704960cec37b91ed03ed057e8838ce519da036c9074071a20e066c16b815f111205e403981c1084a081c032807f0d7a198c35c86750ce21aec0da81b9005203b407d81d30632038411f85d508be01c40b48cef03ca05448b0821684ff01d406882a5007a0222125c00d013e092c0008c7504ce35f41368d63041e375c444910719f6017c19282490e621f943a186750cd20d046d8819b05ae0eec6a080db075e2b64170828123f6365a125c24b04ce09b46f181858776441c03986750cd20d04125807b03360b5c44481c1084a109c211825103ca0a2406180b104fe34d46988d2f064a1d6492f87390f2e1c1c36e80ab01a2243c077818484ff0794444910700e60a3c8fa827f01b60ebc05591050dfe1f948fd91990e4a06ec143428f85b61bdc14783af230e4412147cc9f1ab23634150803d001d0a2688380731112094403f86b9037203b407d82891a6234bc65d8325041e0104124828d8022484439c42898d7201fc0dc80fb036a06ec0f28889220e01cc13f80db075e02ac88286ff0fca47ec3928287840605ac65f8299198909fe0398d7319923564926820f225606a2128d10719ca33b467381db01b60ebc882829923f633aa125c00118d6319415783bb23f601ec883800118ca46bc6298c5900be07941d7824b18a203bc0b5825103de31fc23d80ab0dfe1c0c3f287d50e4a1c54104815102a60c842b781c084a300048838c5300be01ec35c81b50376080c39587bf0e0a02ac237847b0b1e31fa125c00118c231948fa8c4d053a0dac4ff421780f60bbc0558db301b6350a0d4c0ef02d6054204fc001013e098c1328c68834f06a46cf4185808200420bcc17919dd03660008c68813f000406c800d23f6027a0afc1850381027e331800d220e19d43348341043209bc35981a707723224073809f042e07dc125816903263714883819b05ae1af433186730856057c0bc8d75094a09440e9845f09d614ca0fbc19b05ae441c07d90ed03de07dc127d15d1ba1085e10c826f01ce441c10b824b02d2064c6e280e7220e01cc0cd82d700fe1ae421581e502f235d417c80c3018e06e425a80ed0b4a093c0a8425183ca441c03981b5236e07bc127c7170f7e1cdc0fb424b840e0eca10bc0fb21da030c17c4207809201fc35e86b9241907de43d8d9482bf0704215842302be0c946b885fd1b11069e006821901ce10b413791fb013f0ee400691070cea19a41a0809f1b8a0704032910700e6066c16b86bd0d7601ec21284231b1e33bc0f2817902be11a48fa80471aea442c39c87970496)) (q (ReplayFast.packedGroup 6 0xd9c86a44fb90de21b427d886a8df701a4315c5bd0be913ee25d84fb0b361e243cc4629855a155a2a9c6770cf6088a2a5c9b10a1e270215dc20f057607fa276c2cd24ad100605a80b30c75068e2a590ea800b0dc414e80050346000c0058400800b1c8c39087410df6154c002808888030aac3ee41df87a219f2079c1df01e606f40b5862a85bb178c03d85fd0426155c0ff84ed0e760b742008628939f073c38b80fb21d5272e1a483b89393019c0328190938b1f643d285c8937f131c1f949bb87ba268e2db85c8933f15942d6499d868e43624cdc3db0b9110e62b884390cb619642ff91170d91150e71782d10c6510e62b884390a85265e1ee876e93171b0c027c1cf039a013c04c4985887a1eaa3bbc32f05b601643bb4983860a049418e45438ae2150a49fc6110b7217fa487c52d0ee5231e16a8642918b4054754840b20411f2627387c8918314bc13d48bf87aa0a3a45ec6211e95175608885d49177125c32048b3874e0eda41ac08300fe157c174419d83ae067205cc835017202dc1d383b8915f1a7486a4251817602dc041807f0cda163412848818ac6220244dcc0d0d95225e21f84d09127181c36248579e1a3c2c0df8ed2906b215c41a835506ea20ba440c609110120d642b8834911301f403f81ca90af0ddc1aa838110ad220e1c890889103020c03e84a508d121fe34d90c68bab12ec28584d2802b01f4011801500fe17540e547e38d86073a194c5b70b950876194821d0fc521f613583bc8eb701f403f8565039d08860298098843f087c110867c885f11e41e284050eb610ba43dc061041e0e2a43ac2b903d2462a2ccc0d101b638ca2cac5950b323b1a439c357025a0a0a429c1ed03612116778803b1e3520fe1be8a508fd71fac3eb48258b6e4232410d08b0d5120762db85cc8fdb0f641ee889a8e5f1cbc30047e98c861f9e37187de8fbb0a743ee47e580aa05023eec0892336488a3eac5f10df11e461c986ec888b017c87940a385560b840519222873b07ac0808166859307b4164839c887311143fa87910872184c2ff86570d911f4e07180988fa30b0c1d347c387721f0c1de47cfa49607323e6ca8d070228523e5c3650f711e4e2b087928f8707ec2d847bf8f961b2a3dcc5310d6d1e0e25d87828f6711c43fa47838a0a481c26987830fe11ec62b285aa8f5b0d8c35b47a982520a1a3d3c12906b60a1a3d0c13106ae0a1a3cfc5610d891e762b0828a8f371a24870414581f606c209fc145002e04fa3cbc6130d951e56262828a8f2716c42d583bd03f60ee21fcc4e70f6d0fbe1f7801b07f11e2e71286c48f0f115c1fc477d8ce21b123bdc0e501311de602984570eef0f241f846b18d6219ac19747738ab6131418b476f85b21e942e4865b09a11dae34086c48ed31314144476786ae0a0a3b2c2f30c9d1d7e11c82828eb319dc19782db00b20f2c1f847578d0a1b12301c6130c051d562e0802e8ea70bcc1de474b8fb21aaa0d0c68103411d263cd879d05b21f6c26986590d551d1e2e085bf005d1d0e26282de8e7f12942d6473d826e0c7239cc12b062d1cde3dd843d092e112239ac36107791cc60c581cc8c0b01ec03c86048e5f1f6c3db472d890e12ac06446058b6e1812004d18b001207fa395c56b217a0324393c07d039d1c762ae82e68e371c740ef871a8e3b1c7479881e71ef11c760f281e103d23cca38dc1e303c23d3238cc03b00be033c38c81a9148e1bd238cc1c501111c5e2b281d28c6b0b1432484890c691c5608381b08e23079419281508e1f07c40b047098b4e1b12383c53f0b0d1c1634186c48e0715a4362470180021b122ecc5d907e11bfe1a7839c8def0c0413e464b8c961b1236ec0cd0066017236cc0c7095d1b5e30486c48da70dc40f081a283f70b0c0fa81fa899b07d426640fd827a051407e827c8da303e40b341a783e2019c0d346cf840a022c8d88726833b00cc0df819c899b0b4426646b589521be2359d1730409198e2b383168cbf19fc362462b82a6491c0d246278ace1b12312c04b0765187605580988c3700a40818287047d17c68b6805c8bbb039422f80988bb7449402e45d9879a0f2c33e45d788e2166a2eac1410aff15a40e7457d855a0cfe068803d054a15ea08bc375022d0cde19b866f067d01ce03080728af701d48a9407180ea01c2007c075001d155e03087468aab01241d9455380f2489a0d4c1d9035115460ec91648a9f076443a44ef80ea4852276c2b3149513ae000909a80db1064854405d80ba01b20d1c077034509260308248811b01d404641a580ee0692044c07501111016031840482a7017c0a9415180be0542214c07b0851022e03a808a885f01ec21744e98fba1f4a273c7dd0f4d13963f4877280231f5400844a98faa1c3a240c7e519e90e2e3f2838a88f71f943b444718f421e7a222c7a10f2510fe3d08786887b1e843bc443b8f421d9a21cc7cd0f7110de3e687b0885b1f343bb442b8f9a1d92213c7cd0f510e5e3f68396884b1fb43d944218fda1eb2200c7570f850f0e3cb872e877f1efc39543938fce0e4a1d5c7e70e590e5e3e7865e80231b5c00843938da600421c5c6cf0021067606a805d03390dbe03088c486db15a486540f183ae03c21b5d1f30db1020604090ae866b020c21b409d80fa027204cc07d01310cbe34085d686371a1418d431d8d0a) (q (ReplayFast.packedGroup 6 0x3d447df8ae983b21e32522c02100260fd430583f09197000401080131196228c7ca840f1f25232e7d0840f1f45208e00080210026208c7d288cb10bb13841fa885d07e1232e0c58f98914713841fa83f10316217630585e09047162c033801d00260354411904f203a3d74270818b03b2050409e831503761e347e14823881e41ec2d3882309c24182411d06100020686010801307ea06841f8478d8d660e522c5c0010042007400981690b1613841fa83f1027a1cee340860b2121162e033858b081e2bc47a7458b8b163d440b88fa28b1716947aa81711f490806414858b04021cec46480650f1a3a9a39dc8c9081e29145b242018b162e0407b80c1017a22b42c682008b1703dc46488cb0b16228c28e8a6520dd162e42e88291046137c341873b0b16414420a8ae890bb20a441188c900ca1e3474e473b81ee2324465885d11461474299873a90bb20a42708823a0de03dc46488cb105214a4407812b0262208c1c1885c96eb3ae45b5d06b083241ba414cf2700ca06e406080af11a2103c205841116d63cb47958f211e5e16945ba47f5837e1f52313c3970fad17de724840d1c8d03de03285910bee03dc3fa8e4a81ef16444648829116e17dc07b8b8f1762162c46480650c4e14f426f8ec90b16201c3824627818202bc032801d1d8a31e473c84af100e0c5431387e497632e3c46485f700ca14ec7514b8f8bee019475385f700ca062c3fa8eca94c31ab440a40f78bee03da2f2c5bd065d03de07b8807018202bc257822500d2019413a858b00ca1794314cc810d89179600e80130ace15ac5b785e1803a004c0a0813d08771a14848414988761f8207bc065116e3b2207ac2ad00b648dc5308629072644642f285e101ea03dc124839702921f5c353881490cb0ae45e848298a46146429288a7102a04c40958865070620a25c0c4110fea41f2522c58b119229140c5853d0d06137c5c0840b14a2416a5c0c8c90a7a1a0c2c58ae9a0d6294640386c48e77030405e858d20d917de2fb873b116e29445744b75895e201c3a04b6f86b6050a574c8c915d241ac4038e070b162324837818b102214f2528c5f70e7622dc2c588c9018202bc205841114a2417c6f9905b031612bc40386270a79294620888c90e7617dc52280c1015e22dc83c84af08b6201c7118a508bef22dc06080af1e4e102c5b58f2b1e4212bc403845b14a117ce2fb866b0be52dae01080130d061a041fa8cce8e771cec78d4b69a062104480f473b9192019c5b481690a4a1cec2058b6b0a7a13845b6cf4102e23e425b5cf4702e23e5a5b4c8c900ce01945b48197102a148c8184b6991922d9629984e116b7404c5acc40b203d2c5680c8b0f8816403a583c119099e14ca3eac0330faa022a35ac1c50d692bc60b88fa0913b1a04362860b0c0e2272577c6890d912ba6291850d11692a368c7840494cb23242994a518b161b12525c0210026182430383f2948b062c270853c8f1b062c29d4117817a007484881b281e312f4268877f0f1a15140de811701e128e62ad86c48b17030405e86b90b1638a2515ca2b1c66070c72c4a2b838a06f471846b581161ad408c49f990de3a724e0c0651d4d23460328e4c86a30d4440448c982e622de3fa886c9163019c0328e56912b019473b48718c0e0b6a401c5b50b911b6e36d840f082a3c7236dc0651c8a101c721414b80ce019440141498296052436d486f881e1054806486d80ca41c42078ece90d7019c2078f5b0d3305c47d544fb8a32141c45641738fea05ca1d2c3a50a2a149445643a5901e1434406417390d60d8c27d806910da3f840338f6302e6080443580bf017a1a647d8817106a2201419283a5208521b627d817310da080403384111eb921b60b984fb040205d434c850d101d1a661b3886a8403019c0328ecb1caa13cc75e417389f621ac05f80bd00ca22b443788711d9605cc4478201101a0d4c1d2869910d9080603282011ce905ce03380651caa0d9440681731ce921c6435836300ce22dc456886b017e02f44478871112a20341a983a510da0e3c7a6489580ce080479c487189f6223c43588ad06ce203410081751f6121be03388b7017e02f403480651fc23a1479d8175101a0d941a9888f074a21b41c78fd290d701943fa8ea509f61fd48178411203913ee3fa84fa9007200c4358e4100ce01940b58e4e90d7019c40180651ccd200e401817102ee3c12401cf0d02da3cd23fac0c1017a16323ccc6b9018202bc2578807219113ee27d880300ca38a433f87f51d8e1e64403881189be1b123fac7f502e23ed2403c0c1015e12d430484ae900713ec0b485348feb019c7b3479980ce019472a8e7502d6392a34cc06700ca39541928eae89f71fd41b3852f0a062024457869909f621c234cc8af101202f4060858d0a0602fc80e8803074a401c403869908061e62403c895071e2342401c0bd0182163480e850321aa1a7440183b88f3302f4060858d00d222dc45688b10b361e6460686c90bc63f92401c387100e100c45b88031159201e46888c910071a1c2eb86cc8feb140c06080bd101e205c4018809100a163440383870fe9201e8038391100d1fd686885d78bae1fd2404c69f21a9200e357835d21ca20241bd88028fbb182431346fb8df60fd23a0c45b0d891cee03380651e863a740b88f928e472044201880c8e43) (ReplayFast.packedGroup 6 0x3c9c06080af095e00040c5889909b908b622a8415037241aa0a7c1710d66017209dc01d0026137c09e85650a7900e60dc813b1e4e00e410980bf003e0a447fa413b83422d6a01cc455007210540dc800301ee019c02d801d0026062c7af906b03ce201c2c88fad01aa05c43fb805d0dda1bc41d583bf040a06ec09d830d062a0d144068fc5100a053c11683d70725137640885e0893b181c2de82da88ab068482881b98372102c0d080671f4e05c47ab41b983422d6c00181a1081606e40c58f20837303dc0d0840b0372091627b880c8373019c7ab41a1800603dc06080af00ce0084009845503420fc427081b9081e3c2479584f7095e14b440681711e2106e6010801307e2138446841a18342000c010801d002606e427088cb03160fd40a08315065e062c3388822837312740dc400b880a002c12287bc837301940dc88a51e5630143a0449d88aa01942078e4c858f0b1c24e445588aa3c9a124c20f0491115603281f70342000c010801311450e9630c85e683fb1b9435641498292106a0d0c8a503fa0684602806501b21b120d0c00300ca06842708e411e2a103c78b41a183fa019406c81a086bf229436241fd80ca0364452800301ee008400986c309ba0fc42b1845b0aba115408b835f03fa406480b8f6f0a8222e42cb8f9286bf019406c86c30042004c26e83f1114a157408b845508b6158c7508e9f1cb6150445c85971ccd07f603280d90d860084009800309ba0fc4452855d022e115422d80f700ce103c7a290231ee613dc2a088aa8007030405780210026000c27181fd06be0e9422d83f10ac212ba1d2c065074a3a7420b900c874b10442048e9a86bf07f4271800300ca3c64751901b10ba102c80841fd8006008400e801303fa158c2b2856107e20d7c27d814306b604f21afc01d00260e940a1813d06be229c450851d11690e9603283a51c8a105c78e43a58822102472141fd89c6000c06080af00ce0194257845b03fa13ec0c883a489f701947248f2508163c7a0fec0030d7a1b0c27180c1015e12bc3608799022e11842b5856708b6110424880f700ce019400e80130bc2050c0b4835f06ae13ec2c981fd09ee394c2058f5283fb22b4450881f116a223c3a481fd0b3d13ee27d88a71141164e0328ebb1f563bdc7bf80d50fe9138e00180f70ada008400e801314d217dc2d78b750b2a164c8338fab082a21ac2cb904d101e138c1f8856b16dd164e03384fb082e10648258f5909c613c4450400381ee000c34c8b7500ca15b40338eb91d7639442c984f10b5222b234ccc2116d5000e0338b8f0d3210447b280f710522e3c34c84110ffe400400181711f651ffe0348fe28d33019c7af8b8f0ffe05d434c47ff81ee2da483784f1101a0d841ad888f06f6216a001c47f00b6079c27b87ff01ae0ab424084450dd6000c02e4b6996d22e3e0328ecd00ca2e3c4528c0517a308643624bc980ca07dc36245f78bee2f2479284191e452f26208840f1e5117de03285f71c8929a65348bc90822103c8144bc9a036106480c4b7580ca30845e84829905203da58ad051082e41ba414c829114a2c544328dff082e379a432c40b0822417a414c8650ada1b142d5880704011b3627b88ac8b2b15b403380651cda3aec2ca8e5109e222b2100c065040201b45ba84111d9108065db8c1d16d503de414820101ee1b34608840f081610446118bc920ba168c82b4c238d9a304407b840b0822309c6118c20984f22946f64c238822102c00086c5180a417a610c411183b103c83c4c1181ee1b345b580f7182241ba604c5a300023022608c6cd082e080483885a3000241447038c098d8a301606080af08ba292c25848a78a26141c45346cd81ee01943668ebf00ca2f467668065081a3b225e6c7eb07412f26010801309c62ba62b183f094d3019474e8ea3081a3a82366c20101ee1b345748bb714d22e3a3a2c3ab0e8929a653488a5015e03042588a4b21392d965b28ebe976f01947664bb180261dea574c0f700ca3b345748b8f80ca3afc0328b6588123ada58ac06518f231bc2048c6c95d308043668a6908ba229484e4a69818202f453448a58042004c341868107e92176010801308b6138c1f846cd80ca3b3a07bc20100ca03dc36685a51d9d208e2708ae88d9b03dc41480650042004c36688231c523b1c75284070316217475a48239052080407b86cd00ca16844118407114a062c29680d918ce3a6c578ca450d892ba646585e0914b01944528eb71197138452248a580ca08643824899803a004c34288988e0b1d5c00e80130e0a050244cc68302812196060806900ca0084909809f813e081a411c0f70fdb0194764478d8fda22641ed88a48d9b03dc2c5c0651d7d03de2818201105203dc03480670b161054205878d0a5a14ac4118fd71eb23ea406a817103b22054406868d0d4e1f5c606881710ca1b323c6c40b082a0f543c688238b4a41c23c6c067003a004c58a8f590316050409e8fa9062a06ec06a817103b21e347e0458b8002080441480f70042004c41185a50b42162c0c5852d11960fd4522876a8b17080407b88291046169400080210026162c42e88cb90de403a2c5c829040203dc41185a5119616842c58ae909c2416c207905095d303540008067003a004c0a0813d0d0a0c540dd86c5148a2bc42078f4f15d23ef2578c0d500ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x806078814f08163e9a078c009029e102c001816902a2030405780f10b4e12bc220845b08c20cd2078c009029e102c001800102d205440788807040203cc6f986c48403030405784af0882102c100833581aa3bd40e287d484032294403870081e3076406a803502d203bc01080130b221694296816f02be0fc4220803f01e216a4781415f83b203bc0af91630e5208140e28ef482df035400080f30bb6057e2d4906081e722942ca40f181aa176a044c4dd0d6a11e41e286f90dea12a48b1815f08f616a407884288013053c001803502a2052c0b480f302de0354044800900ba103c20580691faa00d407780c1017a1bac3768a4708f61c342d4855109f63f741fd83ff0882115c2c38fdb0a7e10a2004c00901aa103c205803501de016c82d8fc700ba083c37586ed096e291c22b855120ea0fec03d83928013016c004840f04d23ff2004c1d901aa03bc0bc82ad0dd645b452391410aa2100c1ff80088113103c77e80d5006a01740e281d901aa00d437686f123620efc044837d0405029e03a80a682df103c7d740a7841e029c1ca83fb0f21029e1078075019a0e543758a47228221ec0a983fd014e07fa079c40f0816030405e8021003a05bc2ac8563034215942d081b3066a3e8c82c8f7b20a613dc2a080f282df14b4207840b0002416c70d8af082a3053c5ba8151029e102c208905f029e05bc001815102da019408680670322091410084110816309c6044201829e104483e416f800605440b6814f0296080422a84f702dd11561008151000605b4086806700ca23240c888148403053c10086cd17020542100c0c1015e08042578441029e0544208840b184e000c0b6840f00020434034805b0d5a1f8423888651fc616242ca90771e0211e41e280110b3d0d9e238859e82df22d41b3880c82a3000c5db814f02de13cc086806700ca11520a5c003021a052c0a841738a5a20320a8c06502e63a9a008c03b00ea03bc0ec84dd019e1be437a91630022120412181508b2b301406080af08be12bc0d086c482e705cc06a8f9a896f02bc009809882e7000c01a805d16b61bac52386ed000600d40a78411021a01a4033806500b6063c3fb859502e63e5c7a38fcd0b1206a40ec80ef204a11e41e284b68b2b0194001810d00ce063c3fb86eb148e1bb40a7840f006a01a402d8f951e8a3f2c0d481d901de054c1fd83ff096f16541c9417380ca000c0868067031e229437691b1029e103c01a8411018202bc60285e1095e203c220845f0be2165c2b68173096e29822f8cf3509ba3b5a2f0c06501b21c222cbc06500060434033818f0fee1bac523814f01de165c7cc85a983ce13dc0a94597800603bc3758a470dda00d40a7806900b615440d481d907f613dc1ff83931f9e1656121848089f702bc0108013012e0fc40dd84fa8b130084009844f0b121dcc1f8458ba0a21054835414f829e3eb227dc4cf0231053e0a784eb0b1616a400180d5006a165c2ca44eb8b2213aa0a7c5a909f6162c001901900ce3d640ec80ef02ee035401a820100ba053c37685910e1a0464267853506ce14ca2d4c01d037602f400181b1037a3e022cbc1d9029d13ee27d81d90b2b019c7af44fb8b16000c01a80c1015e13ec25784410b2a165c37c84dd1df1165e0bb80d5006a17c22cac0c1015e201c257845f08c22f24341867f1bce105c2998dfe89f7162c001817701aa00d42c984fa8277169c09d45938be21ca227dc5910b16000c0bb80d5040a000c2c584fb038a3be227dc1bd037601940fb80bd015e007400980970ac6117c27d81b30b26379c09d4593815e004c04b84530ac601940fb84170b26199c6ff85a505bd164e0578013012e158c09d44fb80ca07dc68e813a89d7165c45b44dd838a1372271c07904260e4a26fc03b09bb033c0454455832220320d0c0210026158457440f78ac61b5a01fc1c50d9d00e606786b480170b6c33b828880070304057806501ee000c01c800b034212bc4038455007e137c7228065031607dc26e44df81ea00fc06080af095e201c0328e4d0316137222ac039138106860d0803907ad10160328e6b1ce2101c73643d780ca3afc1d5ceb7080e3b2218ac4071d0506e674884071d29002e01c889500720194753803900ca002c75f413b862a1b12005c0030072068409d80f7037215b42d6800b062b118c5d8400b807201940058e3e845b019402d822d239a16640678e36845b0ab411641dd88fe030405f80650ec210142ef85e30c723b4209ec0c1015e12c4303878c8277007400985a70ac2159409d818b027906e607b80f5000600e401f86c48277019436d8e4681eb15b406080bd00ce0194010801d0d72070490990ed09ee13ac455403f80ca007400986850d06313c0c58140801f1f9c320400b8072000c032801d0026002c298852b06ba0504726400b834200e40328eb7019e01d407b8003007206e40ee88b109ee11fc281806500b60f0401f800f04d23a5c72682ad0316473407a87610015003e01f8407019e11fc0ee80c1017e02bc034806500b6007c6408e4d1d9208641398e7b031604ec32584b108820a4474782b30542003a116c2b31d1106e601c806900ca3a1a01cc06903723f640dc8001000600e411683150b4e0eac6e086c48757169c00083ab19a21b121d5c00103161c1218ac22d007206e40d0800316b6) (ReplayFast.packedGroup 6 0x5b444a4009800205440a78009002614ac01f40138296054400486af0002053c0108013007100260008151001214e200ec6690d8900260008815003e00240a88503003a203c53083670fc1007e0008151003e164429d801f0b22000c0b58001029e00fe12288c8803f000c0b5800102a2052c0a780210026203c00f86af0a5600e637d8722803f000c0b58001101e054440a8539003b00040a88503029e01a40b9872309ee13e42f9860f102e004637486c880132294000800300ca00440b584eb101e0684004880b092e204c5258bd08013000c008816b000213ac3fb80dd03b2053c207814b00d20194220801d1c7e3a1c22b8ec300123a5c00f804104d239ea004c16b055a002200fc14f078a019420780691d0e000c0b581d901ba13ac00087f701de052c74b82691cf621ec39281c70409007601d803e8023053c20788948003007c0a880010a5a052c0218a450342081c1af400981ba0764077805b02f20ec4104400180022254001814f02960544000801f0086002406080bd09d622b427b858d10d900263f6820702d20024010801307ea14b4008801d07e6110407780c1017a019402d80f31c7638cc03d8479078a02340ec8e3701b60ab409d80f109ee233c71e87070851007603480651d0603cc71a4011802600841f9844107ea133c077806900ca00ec00880391cc50046009802107e6110402d8011112900260b480ef00d2019402d80210026029403a803b00123b047418e7108f20f140ec81c5019e004422083f1099e14b4297811904021c2c523838b048606a2004c0a5040e22941ea8169066a110422d83e7001200ec28180ef00d2019400e8e631d02033c044401d810a019402d80111cca39bc2cc82ad08f200740f38e750b4a299200ec05b002200ec042807501de019400e90a701e20c948d88e69011606ec4298a2a802300ec03a80ef03b2033c00884dc814b081c0b480ef018202f4034806500b61fb407983351c7638cc71a844100f611e41e281d9011a38dc06d82ad027603c427b88cf1c7a10a42d28706811b0cd422d88a50013192c00440438182008418f8151003e010c0008169000603bc0a7806900ca016c2208457037202340528e831ce207640e280cf09be004637c91b122c603c40a980a907f60042052c003007600040b480d3112a0764275803e811b00040d84043889e0cd200fc00102a205a400180ef029e0304057806900ca016c04680a70406007c44a81d9022e12bc2208453008639fc7488e39055a036c0e284df236203c2021c0c1015e12bc229844103b203bc032805b0782010c09e80a9014a03c48d884dd1c7d04f606080af095e114c0328e3f018202bc257844100d2019402d80111d0d045e0b48203112a0084060921301de16442d2852d022e0f0402181dd0f1a1a0409e870883bb0764032844108a60774052847f007e38f20eec06900ca016c0ee8e7d002238da0eec1d901de01a403280db007e38d41718e3c822f076403480651cfe3a4475a82ad01b613dc23f8444803f053c0a88001014e080c0468169000603bc05f806900ca016c00f81171cde3a047598e9303b20f0402180db055a03c427182911d1904ee0ec80db0889045e0a7814b040e054400080a7040602340b48003018202bc032813b03ba12bc403846b0d8215ac2ae8567022e28ac11688c909ee207a116c53302a10776103820302d201942d385a50a5a07740ec81e71ce9077615d86c5017e019400f8315088212941488e7700d2019474383c508f2019402d8011045a38f427b81dc862b019409e8eb68577019435f868118da11ac3c6413b88f203bc03480650576169409d8c7d18ae317463182e383ce13dc06d82ad08890aee06080af095e201c23080650c510a3633f8532840f02fc05e91d90019080e0608065004201ec1019213040d080e0dc807b00ca080c230845308c631cc3624203818202bc03284af0ff614b409d87fd07b231b20dcc0750363019471f40f18e2603c491b40a7829e00040538065011a06e4156814b080a036c0ec8169000603bc02d828d036213ac104817906c21fe20d8c0a7055a101406d81d902d203bc05e8065003a0aec38891630e52080c0dd81bd0362397a15dc065080a05a4756836103b203bc02d87f902f20aec101428d80ca0004046814f0372052c20283af0752029c15680db03b205a400180bd003a0a3420384eb1d560b8c10281bb037a06c472e42e383b203bc032805b0e5205e48b1807900ee06a47458e5d06420b22146c405075e01941468eac8577019400e81bb037a214c72f428d875202fc05e86fe840303bc240870b160d05e6394872522c61204078c3ff02a50236000814b029e000c04683d6814f01a403283151cfd023603280090c923b4403485f300ca03bc034805b04d23a1c75b8e7b0bc60f04021820f10020a3415d4009817e02bc1b082f88003053c000840b001203c404680f31f4d023607880691f1203c40a78003006a052c077808d02d2016c77280cd014e09a47c3408d81e200240a8814f0006080404680cd01ae3b72046c335088205a407780c1015e3e340bc86eb148e16a404682e31dc618f42d284b4866b03040578021002612bc29683f0811b05e437691b1006a0cd404642e382f20ab437986df05c63b9419ac0ef02f21bac5238711003e0a747cf80811f15)) (q (ReplayFast.packedGroup 6 0x4a3ddc3630ea51e6630983668f2319bc86a478d89160c7a3b9c6df0fce43723b8c5bd052d1d8630385e48ebf181c15b44bd86c20662216c4bd084614641ec849509a2111c21687848eab12643a4c6130c811cbe00c802d07e111f611d82b683cf4094819847d03cd165e39786a8872b0e542cb474189361b7a39bc52317e11ca630990888e4b148c5ce47238e462b1428c8ab68e47148c28e8aae8e27121c2188466840b081428c85230e25010610285190a4624bc0208be6840b1c8c28e82048e472f842898bee840b141c60741e7a05e40cc7a3901b1f9a3fe47f6902503ce0812389c50d17cd1c46344868f0d162c92386c5c104660a52385c5b90c221802007c497001d1c1638288fd0a2e2aea383c9eb06fa2a72382c5270a1e23ea380c5290a2624d237fc07f00fa074237dc68f0d1a2bd2359c5690d660a2a22ac45508d50afe15f82908df30f4c01746f58d02224a379c61315dd068e21181a28de3097c86a46eb8256074a374c57317451b963f483a08dbf186432046db87020dec50e46d78d261b2a368c40303811b3e1e4831889bb0dec26e46cd8c12197a2cbc597153d1ad62bc8571181d1ace144812b0a751abe1d98278839307241444695892a166a333c3811441002e095800a8ccb0e044ae4651a1161a9a31cc38112a918ce2e08233065d171612a85c5044518c6246865287a3181c1e846298c0e1932313c8211345186e25d860387ba26ec2fbc8970f55137e1c184de8be315ac86f45e195320df44f345db87060e144f745cb85fa1bbc3a545a987be1dba2ccc38114b1165e1be89ec8b2b16541bd8381145116564f7837d1541162e08889048b13198433285ee896f12dc3d545878ae61b222bdc4030a2615ec355442188421f5a2bdc7df086e179a2aec5b50d1642322a8c2b7065e0fac3aa4511a46a195227dd2430ca913e62de84cf8d42133a277c0ef027513b6179865089d7129432642bd85ea0af2271d12f13dd0f3e284895883bf0f3c0ef44df8702256a26ec3811445133e12c85f4896f10fc26c43a5890a0e92254c485063d120661a8505182d11ee246863a88db19cc36244618d4e434c346868f16251156902848508d911160f683a2872b0dd41ca443d95020dcc54a44398d024242214c695071e1b2a001c5b90d16000a202c43f0f550f461e883c905b50ffe1fc8325864a1fc20d9c1eb020206ca1fec65d09a50fee3ec86ac87f31a4430c86c887e72fec30c8bf487af0d941dc43c18c2618845fb43bf822a044c47143b1870e2f321d5c05907e90e962468650872b0dec59f4117822e065a1c5d22115350d9e3088bf886bf100c2f343358c2643ba192c7db07410c561fc85ca85c70f7440e42cb8596193a16eca8906f225ca15dc0fb0285091612282ab87060dd44c6424595020de44b7424386ea0e0c4c3422d92d60de453d42078d121a3c53a420585560b72101c565139d00161578004840307cc0b341dd81f2186a0e3c0d10af501c6030807083831a441d241b980ca22720d8c06110e906a60748554814f1a34053408d892202320d2c8651629068e3098438807700ec26e416f86ca23020afc1f109d9054e1aa875e81eb03342774065817a01940fb86b9018203d42c78e28811307bc04441518252267203ac16f02a20e04423815300f601d4425860702be210a0d0c387077505be0a8816f06ea22120b9c375070220ca0b7c153070201ec03a807910a21cdc301415382de182c0a9416f82de0e04421416f82de054c3048381109505be1c088470c0a16dc3db87b50fb6139c3e389bb0b920dec41d83d5107205bc426836302e614ac420849b02f3191c16a83bc82e71b0c0bc416f8d521a3441e415386ea21e20a8c151105a054c42c860b10be05cc430415380f601d40b78863092e11243b8842502a621820bcc28b0cda09ea0b9c6050b6e1edc15184e70b95054e0b7886300f601e40a9416f80f601d40b7415180f601d40a8886302df1824303886110b2217c0afc6050f7610f41ed844a82a301ec03c886102a2054e301886682a321843da87c70c86184c433414f86ee21520a5c69d21c904f633c85f48233191c3f386ac822f0594368819881e70dd41b988f681e301540a140dd86e60de44cc40cf93720de45b140afa04e40dc2fe8fee81530f7c40e40a78a1212ec27f40a58ac20c5a04ac6970d1a1a4c622408d881e162a036c6991d9201b4766408b8f92190a044c109034501a62e2802e80231a240084067842a096a02dc631018e18ca021c0530129010628585110a2e2fba010c04d0765007e34585b5138a1aa2001c6270d510006033814f0002000c45884111ec9000e00180670002053c00f840b081e008402080431ec2019c03281c114a1010e033804308b63d5a021c0671ec101062078067018202bc2578f60807315ac0e940038002053c001801f081600842d3806700ca07043628c051ead008603388a519e5007e00088b0801310a489b81a480070004458814f0002019c2078f608003053c00f840b081e002482d80010006007c0b6814f02a200e4010403f8ace0a2201cc003003e05b40a7840b006a00240a880ef0b2216947d380d502de057a00fc003003e05ac44a401f800205440a7801f004300fc29d401f801200040a8814f00ca0eac40685a509ee3b3a009c4bd09a10026001801f0012) (ReplayFast.packedGroup 6 0x27c30382b7065e0fb411085c104b60bbc1cac369076609d2177c5690dd5027e303809f093a0bbc34082db0ce20e52324c83903250e56430896e85df181c04f847d05e60b6c2df86710e1a1d643408861112a00041ca878d05de429401780b70b19027e3248607013e19542ee90b30daa28ac38b46d58c92181c04f86550bba1594340886c813f192430386810daa1744135825d0eee027c43047bd871a241a36ac6490c0e1a04197867110c1192630386d50c921a043bec8b10caa02c407289828dab0bcc36a8269112a14cc81843958b2a0e543de837d13391b5632486070d021df419746498c0e1b5432484f912dd192632482690a660814818464985ea088430386bd0d020cbc33c866b0bb2013447e86490a6601b236ac6070daa157c35e868110f2193c4b7860f0bca08ec10288a70b2921e630386d50abe1af4859868110f20fc401685bf06160cbc2ec825d112a1654453860f1489229e85983f1005a0c2c2ec868707aa0e5445390d2948b17cc351487985ea088417686070daa157c00c823b009a179412d827506d223f431d80c510f11b5617988b1016602c41de86d507752256391837b112922761f6889c9483131426490ea947715a437f812b0029228633c866b11411f960e981cf01f61f92515c0570281228e25091d08d6b1ad44518c2491db23b45e9486d90c21c5c0e789830d72046c49a80c510cb329c00640bd80fe43ac05e802e8f7b21b41ba8b35166615c43de4095812a2192464c23d119128761b989d890a3147442849cf9f763bc41508fee938b0f942638288933b434c3eb8c0d133a0e341ba90db13c615c44f0499d86f62762499c99d0b7e0cba318c08312650c661e88319240a128431849c193823f9c77582a11f7127064e08299054a3ba24e0cee7053a3eda4dcc38f071a27c24cec32f056e19e43e483f09333020c3038551035e073a433c1af10cd260e362921f039d1fb605887ec92df22c4200864e92d70e1c844493d83d6058243cc017024e21e249ac1ed21d523ee48b83751205019603281cf03a601fc47d80fb23ba015c0068933879200ba494c38106ea282248cc37706ea27ba47ec56b0abe181c19782b70c9a193c2df90b301d612bc1f880c500ae21e20b5c16b1e1e39240b88f0682d705ac72981771e6d05ae0b5816d1ce523ee01680290d7243ac88780c524260032253c0b1094d23e6252877a91ef0b4431d454f9f663b348008f650a9e3f8a476cb9107122caa460c8c1144d238e57b857115f11e362af878c91a3401481786c720651e3626581af05de1e3417342ef8abe21d4177831f035e4292467c1ad05dd0e961d28ca691631954458864e843b1a2410e90d291970ddc1be8b409193425445688c8914b21ec45248c982420a1a460c377167d0806100818e8e03148c3804105867a041433e48b9816602c41d148b7865e19e42df85c1063a22d6090802e915b0c0c182802e913b0f9444e4307860e22b22eec0530bb9226e5268519146921ae5278a490ade290205fc0bf0c760314852815b10d502fe05f82d1113600ba458c489095d22b6184802e9157218432790e90019229e3ec87d705b2303421486cb10da22141ba80131665227609b889c914b2cfc1c88b02914715cc60348a186720cf40f883a2913b260c18e8303005d226e0ad83368dd304dc14146c98d961b241c886e888531b2c21486c8912715a4842802f02460c5a39bc8930a3a1cda214c429071a2b8c2b88ae0913304a41414897871a0e3c56f48958e4a2e7c28c8bbc8e4b147439248939806146461c488f871224623fec7fd127a15e449a4885965e0e44579487b871e0e34576465f8aca197a43cd0eb039521d62af82de8f7b2ccc59687bd165d1ba63748b3490db2a545498a8f152215c43de486b87460cda433c4cb05dd21963458c1a90c712545544325864a2bba430c5650d89212e42585091096148448e484b9736145c48d48479096147c423485f8a5223e242ec51d10b714a449448598a2614a4475485590aa142429088ea90ab28bc28b88e890a714742898be290a3144c5cd484d873a0642425cbe70a2a24ba423c5071271210e57f8921029a2eaa420c5b7133520f61ce81cc907709dc3128270907309b40c848298e221a9a411c3550ea51fe60a68f468e0f1c1c3fc4821901a09f240fc6130fd2434a1afc61106bd205e1ac83b8894f02d42c7429b8c220a6a24fc4a7093e032240ac569062d204e04281d2902314a447640698b8601a23cdc8ed0f3628c23c0c3e1051113f63c084fc901f0abc06f9104901b08c411b802e90170d843a940a987be12dc054480781be028a14dc29b0f8e1e943da8329053e1fea3e2c381156d172e34785ca8db71a9c8458328862b1e9416c8329062a134a34dc89b0f89024e0498038887b1b6c21e44e985fa1a6c2744805a34e0ca22cec56b0d990eb690383ad0b3920061a990d48fff04dc1434315821a089418e42a3844a09f214dc5b70c860a6c15183150ff51c1e1bd87068ff31fe454e41558ae205523fec5710ae624ca374c5710dd11fee2db86008ff30e0451247f786fa28ea0efc48d03be48121c5c4dd07151fd61be8a5289b3043426c47f18a32180a3f6c0c5095d122e2458ca68fcf08e414b47db8fce434a242c485194d1f5630986e48f9304cc11e831c8f7b0f6424a8519219e))) (q (q (ReplayFast.packedGroup 6 0x4741434263826e43620abc1570f2d095e221864084a711d40f4880e829305243534247847207920abc38702ad088e17987610caa193c15b84890c761004167827104e60d840104213868643620f2c3430ded078e06f847522090786309896b07760b5437241df80b218c20dcc2d90ec506ae1128272832f091c2f441958ad21ce20b5c40b20b505761b0819682b71b8c463415985f60e5a0abc2d5076d05561a382868217156c3ca41098d3e0d4c0844073850a01ca084c53104f5041e182828681ff181c19740ed8a5a0292070c52d0b55034e27d864c81a314742918bea817f1fac869409f816602d431b40778186031431b40058c0e001411c832f0cf21f2418e8137126615ac0e88015800222da002c0150ad6110431e8005013e06e41f38076813f181c25285110c9a127423d846680ef181c00a856b000a129444085b101c218cc1f1802f0a72181c32a82f50a22193408d85ad2146123c0d5815905ca18ec2f285bd04ba17d2002c01501c215ac3038633000a0f9c04f82db0cee0a24091800b00230004017400b80fa020c23540058002002c29e801501a203842b586070c66001415b82db0cee19e433585bf0022081403b802f10ce1c4c2c681f30196435c084407780fe020c17340118c0e00542b5800505b616fc00584550a7a02841028009834a3b32002c00b002a0344070856b0c0e18cc34083e3017e004433b85bd0ba200140d782e70ef22662002c077245a19ac33c86710cee02fc29e80d301fe161410280ed0a7a11040dd8005203640bc8128f7508fe0f142a081e3001100162b581070ad6042c00288b9065a0ecc139864b0a7a01b2002c10d0b0a081429e81bb06821c6c131826700da117c4e0800510d61ad40aa879b148503fe2b58779039d034e3358679004606ac08080ff04ae034c222833a81ff0d0445c844507660bb413940d384ce095c451806c80ef0da403b80b305da1aba03bc36904b60e5417a82708023181c319800b002248b400a856b0c0e18cc07080d107c602fc26581af05ce10c4227877910ce03b40dd80d3099e01da069c607065e03b403b858d21ae030c0ae863b032a194a03bc53d06d20e7c44a90291eea3fb4777901b200a11cc03b81e10da60ad406980630ed9004600a80d1112a181c3198011002a038400583e3017e15ac07f810781f2073207fc01507c6181c319801101c2034400580bf004614f42b580cb060e041c07f81cc82130cec12f8340820f181c197853d0d02041c45c8625042e19f41989030820f181c197853d0c0e18cc9168585032a0c64083826d04be0c842a741079eea3fb47a3902f20364014812854102ad032e1b490308023005406888950c0e18cc00a80e101a2002c1f180bf01f6042408381010356008c29e85950b0a181c319922d0d0200442ef84cf06d20e7c7f690051e8e40bc6e488d100f20ad40f2867d0c5e17b4316901b1f9a032423f82130196155a008c5850c0e18cc916832f0d02056c008816b1172111416682ed23e620ec198867c82d7181c0ca81de8023183c200862502d61ff400888fa83bf194c16988a2832b09a419b415b86d21a8c6e4867c817f00bc5158888801700542b58607017e0f9c00540bf8002005407086070c6602fc16d86770cf216fc0ad8223005e429405b858d1069056e30380bf05b616fc33c86770c66005406880e10ad6115403e8091005e046c10282530216056c0ac85330b2a16141cf860705b616fc22a807d056e1274319922d032a1c4486987d7181a077c23384a101920bb4169860f002210a436488e285a7234412f82d283bf181c16d866b0cf219c415b86810632077c13488d084a7046c30382b7020214cc32442238ad6046c43381af02160b9c0ac84310b19079e0ad833c817f005405f86710c0e10e205fc0150ad602fc0e8c07f0e4d065635a88c110f6410a05fc01501c2181c31983e3005e046c2b580bf099606bc38e877903a102fe00a80e10c0e18cc1f1802f02360cbc91680d10ad61a0429982050b0a094c111834f02b6133c0ca826104d602fc0f342e58cda19bc085425382361de418c81d104d609a40808194844715ac1cf800d0d89038630383eb08f903462b586070d020bcc85d86c50caa0b6c22f80648183038404c409f8b7e0f9416d40059dfe3fdc7ff8f852086034400240158c0e1a0404f80150ad2088c060849d05ca195447c825285cb027c3408607002a15a43be40c1802a181c172809f0d0215a406086070caa128c34088ab10c20f4490942e58c0e00544b742238c0e0fb423e40c18eca1df432a84a311ee0eea00ac607002a1794135826901b2027c2b4876a802b0bd430382f305da00541118221013e15a4060868104a701944304223856e0b6c12e82691141030600a82e505ea027c1f680c1095e094c09584e1076601b2060c3ed07ca0bb417986070176030406283070746088c06083e507da02ec85288930a760d3c0ad8337866e097419786790cd60cea129c3ed05ea15a438642238b8208cc1298222802b1b54119823b013e15a430380010dd60b6c33b85bf0512048c0958015005d1bae36a800104d208cc11d82f5013e0f9437587590a06005444947598ad21c3427090308e1b02640e946eb8d02027c36a823b046609ac13480d900020f942e886a314760db4017908521891b5617682f505e6) (ReplayFast.packedGroup 6 0x28c2234c8010ff9010e2b184a50caa11a4071804288cf19ec26384c9101a1cf2021c4690086119a364c5b51335126624c8646877f122425a410f877e1b244d7810f1571050e859814289e71bf42798111021e2ada37ec92f11c20454481438d894a195216ec38d0df9059e16e83750706264a081c10302cd20f641e8a7d06f225b241ec38306ea26223eec68f0d122c4a097c6830fb9047e08f812f005d161e34985868447181c111478d80521e3241dc1890aa91e062b38780830315640c040958d4a02523a1c55b0e8507ae0f5910c8beb19a433885f500b520e6346857a8f2714b43c9478d802e1e320eec01703b9025634480948f7b1ef442346d78dae09da41ac187035118ae4fc901880d304d4091806888fb0f7c28d847c87130e24417425f8d3a179412f862a905f0bfc43f47c38aca1f0a40dc52d03291fa63f486a8903315942d845e7880e179a26cc3d509b1191636590b90c891a6e30c86910d351fe62b085ac8ed7145c3fc452b8a561eb2119c2330ed503862b080e08e7f158c39f45e78b6a179a407c563094a16c2402c9e906ee2a1a400c8011886188462348018c26186461f47fd988a312c3088c488aa3154474c47eb97d2148449d469b8d3619023dec51310b91ede2b3828a89df015c277479f859a096a13dc27d0cde09ea3cdc52b0d6d1e56023818e8f0f0dd4509451985fe1bba185c5190a1a28ba10dc21b06150e8e0008787074607d416883a70692128237cc13509c21be21d1c2d103ea0e8a3c3c1f5099a01fc0e7875b0abe4792126c24d12a60dcc4a8424d86fa0932397c38506f2284a25fc029005a1cbc25f83f48ca7194c3c38111022a23fa3c3c92b021e2aca3bec6130ff51c2e140870a86370d6c2b08131062e19ec26384c906351de63c882868d6b225c57a46518b061ad22e7c6510b9d1dde0c481a88edb0d6c44c476b8e8e0a5a3a8c4990c810fa61f4803e86870c040f283430ea20eda3b2c7650222044c4b947659356043c55a47638502100c7f44759868e38ba330c6110c8108761c882ff029a145c10e401d8cc2007230ec61d03951ce61bb8a808dd720f40c746cf88ae1b3a2c5c58b0dd60e3c1c8890c867f071419f472783da072a229c4530ef6006c254471d8962158c25a42c581d60b148f5471b8ac20a220b3c1f102cd1c4e18b819502891c36513837314251c0e357837706fa29da1cac39510ad0fae1f58b8507122c9237ecb1f178a0e245be438d871a2bec1c88b36871b0e3c1c68ae48de30fac1c7838d15cd1bb637689f313fe0e4451446ed937227f41c48a148dd7162c44789248daf019c13c458b8b16242a36ac8a511d91b4e1b98a028d930efc49846b58abe233a357c37b07020dd44ff40f381e624341bd88f48d3f38b470385e31b09014e02986810d061e1a0a1c057028519762c8853289e333dc6ff8cd109e200d2329c8dd1352044c4b8458b8f7a24221dfc3bf0b1625da324cb0d16ae0e245d0463d96c62c4c1c48bae8c631a7c400431b901a0c6a317c40f080e3ada316c019005a0fd22ffc2f304f1174609b85690dfd15fe2bf83830ba115fe2bf881a8bdb12ec28484d28017182c005457f870a20ba03ec07d00fe15fa2e8c3811031002e2b383e70015028e06f80a28b8321541be884a8b2f303436b459586ba22ba2c9c66f0cf217ba2a8cf8f02e23cfa0b6c16d1e2513ee2de869d0bea1bc42f2413d8cde04f2128c08300fe19b4128855905cd13be27083f489d3169484f44bf8c16154216dc60b05b510c625f842309d21edc2ff44198ca2268a0c0c4310b020b7a04bc0e3012d03d61ef89a280f7320403d8e1a819b48ac07a407b881e381a02ec44d130a173a01ac05d006a01ec089851d0cfe24e203dc51d09f5017601a867f0d06216c5f3403ba246172201ac03500de00ec341868107ea0f246e6816904de099c0c08e071c2636e46a58d851a0a01ec23c82ad09dd00ee6f984091c0d00d66408035082e37ca01ac035019a1a0c34083ef08be11041ea81690822017469e8ca50dda46c401d40cd8a061b0433f86830b62081202ec6810d06017420c8411019a37ec6f38ca50aaf117c1f74035806a32022a7c6810cfe1a145658115138513f628e8be889031a1433f86830e461a0444d822909022fca27dc67f0d0a147c48144f3935a044c4ba44f189e613c470144cf900a1e5a265c5b90c22165a12bc61104ae24fa257c6830e05128617883bc820b0ce419e81f1020a058223ec76f0e950cfe1d782af067d11ee34186b9147111d6346856f216d030625d8693240e15cc28284fc808f011c060446b80a21dea22ac9bb0a3a1942222d0b509764302200c6130c010f0e05187fa868f123c1a3439588020e541e144438c160ada21cc569051110a61a286f6880307141e143eb97962ce41c88afc87a3159c14941c38cba13fa0dec1bd1a16071464541bd838606f464743c5878a070c0de8ee0878b3b6c0e28f6a87873b7c0de8ed8872b070c7b4435387861bf21a3c2d10c6d0d06341879e86770b34139420b8b26082a104c59304110cde05880c509610cc64f5832d86ea284218cc3a70775028e108829901450c1e07383bc8203040449e4141809205020b2c16502c602c400b83b285eb017c030832a85db04c414142e587062772169c37514010ad61ae82390f2209f2142c8ad005e)) (q (ReplayFast.packedGroup 6 0x20323b4c769101a0a1a410c8e3117102d605980b1016a0e9c41047038e060df41b989f08e072b641bb89f28d5f1abc3818a1d13b5256e50c8377165d25561bb8b2c92a71aac3a6494d846a195a49fc2550cad24f62b48137138a156c18b84c90f5d204e1b08812926728f41c289b48633129c2d640e381c60c62498c2390ed924ae1f2830305bd0bb611c82ec902715a409588128ffb1ff44754925870227f22c6c1ef0b192436486837306fa2842486ca2506ee2cf2485c077074d241e13283bc90f708e443d490392060ddc1bc83751299240e48189d907062542481c3850702259a47eca6d070227c2100c35b0d0a1e9c094876d0cea08020a3ca1f06fa051a47dc37d13ed23b652a837716f1238e1ba83811415062e0c583b88ef71dec3f143e387c60b6a02ac05100aa074a46ec3e705b5236e40d86b28e9b279c1bb8a848d570e041ba8a0c865b0cb41fec9eb06ee2a22196c38106590556180813102a9047e32b811e86231aac3ec82d90e9a0ff418843bf813e0efa08fc11f01d923467518f1902ee3e5a2b7c56f186d116e22d86f4919f0dec2f048c994420ddc59c478386fe0df44ad454b86fe152a0a3c377166d03063c180c1021a051c0c748c782a2093242fcb7d06e62f122e6c91106f2236a202c4050b991fae1b9837d141915662ac86c48b47005c04c41ad8abe06b40274581890a003228bc39b07710936126837f070a0de44ff44eb8d86168c32642df82720b7a254c60909d510d628e885e86131fac284851712610b7e092801083cf0c240f341818b020b7c0c0899f086a12a2460c39b02c122e6541837713c91c8e1c08722916f0d843e1479386c21e4a100c30504010e36304838c8403159438b80f708d6011c10085ac916b174423348ad82520d6c0c948ab8c1210ea3e1c75b0f861ec230ac615179907ae2b281cd03d6064a10fc21f24590c6e296831a8ff70a043fd402f826200ba052c569026e156c45380a500b226fa44ec0a10e2d221e0f68337133e118c3f1487783da0732436c569103604ac29685ab01120732434c2f105510006000886c88cf0004233411f8002047a034c00100d11f0e00087c2857b000415e46f980021be218dc001063512fe00084be9043000485f41df8002077a3a3c0010e8d0aa600082a8850b0004142481d80022322406c00111592006000889c893f000424f479380021e4a395c0010e551cb6000872c899b000426641fb800207ea3f4c00121451ebe0009094819300040644657800242122fbc7b50f5d11f61b08538858b00044cf82c507790cde19b899e87bf0f7c23e86570cb217dc2e4415b8fbe056c1dd45a98b521d2a1fdc5210b520fea3d0d06120aa15047be477580022082119c00104651da600081331169003e00786a686bf16e41af476786ae0ee239ec60b0c5f158c3ab46158ada1ec228cc4bb0a31173e09b873d0cf610e22adc1370e7a19ec18b4475863a19ec052441f8ab61da21e2c7a5134506de09b88a682df1a2c30887e882d704dc21c809d8cf60a1a01dc5b509761a5c1ee803a805f1e843b381b7060a00bc000880c805f1e8433d878110d205bc297802f013a0d843d0867b0f0221a486c816b051f1a3434789f5070a25f20b5c7670f4219ec3c0886902de140c017822502d60ddc1bc895507b6256a0b5c37706f2173c4ad408d811a3b240b5906a836f04c41ab90d9017105be09883570ece0ef41358198813b0de4400402f82620d5c86c80b9005e1e4c29689c8805f1e84337816f060a19ec0988767005e0a2421c803f0ab606dc11c8237013a0a3c5bd8b4f132a284c1ed8087078a3b52147c1310ece0d5c3d0802f1156436405c82250cf604c401f828f0a060a242ad82390c2a0c1423a8877168a107c4064475892a11d230acb67168e125430a441f8d1a1a9c3ec878f0cf219ec840841f07a511d630a8b6708ea2d7230ac61515be2d1434788b68c2b1a3423a88b7168d0236046862f1d7d139e24a849b169900be098876700b20d5c86c80b90f420c1430a802f002204c43d0867b0f020f94434805d94160e144c7402f82621d9c02c83d511560d5c86c80b90f4219bc0b78225060a19ec30a805d1426221c017878110d22d3c4ca8495010e11343ba84e7103a2e2202ec1310ece0d5c86c80b90f420c1433d861500b921a6098835721b215a4409c1cd0f2b074c1ce879480bb01641ea82250a4621a40178781118e125445c805d0ad2204a434c8c110d1231e56d88c18d1e173a45cc5230b9e1a3c4f8838512f122ae1ab813121b202e43d0866f02de1d9c11283050cf618540008ae316e622ac34783d500b200bc1f28b710b9e28242818195070a263245bc3db0b9d22ae09887a10cf610e44c683851411185618187a0892718542498640852f19ac14b48a78ad20a4a452c1110bd9228e80f902d081e3a9a450cab107b22a9244dc683040a388a44ac3751405224e0438ed4911f001c006487b8c16179243cd05f20de101c83c47dd8d1a1f72436d08505110ed61ab83b48eb31d6400646018d521f643da87e905321802265c68b099521ae1bc837512e905b60b68e9890cf48bc88883388e2b07b438a485d8162031425a485ba0c63fcc2fe905490af226c185c51d0615212e3b288df022a2402423c379070a280a400c37712c51ff61c288d88dfb03ac25a430b8616) (ReplayFast.packedGroup 6 0xc579890915ea22944dd897b15f6005457a86fb0d4e1f7c21b86a515fa0a140028b00800705743528539000600560ca80ca8007057435286fb0d4e1f6429c87df0dc610dc3d2800317362ea44dd8ba7014e0c3411c8015175a05bc7e440158472224430380ff0cf2005406e40a78d4a032a001c15d0df61a9c3eb87890fbe10dc0be891b123e12ec2dc8003080617ac19180a682fb0574352853902cb05340c28f6502fa05947968ecd02ee3eca0c2c18502ca1daa00ac7c9002905be2dc8197099618440b786610422180406f82e10e8a08aa0c2c76b030a23420cbc5b90c46065a0aec1c30d4a0cac1b4815d0712130c57a438983860574352832b06d20dec2618a6e82bb070c195815d14e20dec57e432b849a15a40ae87110d4e1f643d286830d4a22d409b84d908720c5c1ea853b113a0cac1c489a311f62bea1c4c7df086e1f643d28b111636100c25f86c903ee03dc582432b9632268c59041c3849a0574388832b03861abc35387d90f4a22d409b84d908720f544d18bc1174e16e42bd862117890cae3578389065616e4126815d0e221a9c3ec87a5116a04dc26c843907aa268c3fb88390c42217a195c389049a057438886a706561f643d288b5026e136421c83d5134620fa1c4c24d02ba1c4435387d70e9e0e2c45a813708720f541c484cf09b308e41f144cf803e1fd20e1c7110d4e1f5c3c4874f1242210c5d58bc70806070c27f85010cb615ec3638bce871330644a3838916fd130e201901e897f2c845938b110b6a1b44594443f8c22179c330442986e62d821f4c67b07d1080629688b682a3054410043df8a360f7a14fc025053d0f8e28c823d8ba208f21afc5d112790cf62b4855a867300ac3c640658d7a0192199c5bf07c5040e199810285db136c37c420b81aa082a14fc019097d0a3e5208712850b1a5c1af4247903a22e20aec0450d5d054e35283690ccd033e809901f080e40b2022c19506aa011401781530d420c0412c8247085243640a88339044a043414f81ff00ba0e1c3a9832905721eac21f85ed019e1a24267415382a60654022802f0d4a0a140ae8204850b054c0ca8045005e202c10ec4c30571054e0228195005e0d5435281530f4e04a43b6815d0a6606640c9826b02060ed20aec1290e6a1d9c2b287ce82a701140ca887301720a142e1802f051e07fc14f86a70b821f6402e82d90fce13640a9402f86aa0bb40174045808a0c04350819506aa03f612c833d21b203e44608338808b0654022850306aa041c10e87c30e0101160ca8355008a1a943334045808a065435281370ba215a426083170a7604dc0a985d106aa1924411815c808b0654022805700ba0a7c2e081fe80af0d542de82390fce054c02b80fc853f211c4c3837712ad041e0c2810702c5087610e838506ee235c4bc876b1311087610e837911ce28143b589f0843b253c4ac876b11a901160ca821d0172011210ec3550d420c0412c90d906720cf409288c0808b07fc3ee86a70fb21e94022822504720ca402e4045832a13041aa868504fa0a0c33a82fb0cde19e418182df043e011402e83e50fcd01163ee81ff032a0d542ef80450db507fe346838506ee2642022c045053e3fba022c7dd0d4e1f643da87d70d1a10642db8605008a1bbc0ff89f106f2253a0ffc21d06f220c447381ff140908764a8895911aa08744b2468d941e0de44af4195862a1a34281824d0f4e19ec0ca851d06b51a3618a824d0f0224c40a8876d028e1c0c112868f0db5170622a86590c050d6e4ad837d0da50c56126878106b60c5428185c108cf01f409b8467102905662db815881bb0374598435b8d420c0412c834521b20ce419e81210e1d0c5612687030d1a1a9c3ec87d705b21d3c18a81470b7a08e43f383d50a3220041ad8377165e42d4598435b86b642d450d480186fa0dcc1ad90b5140914662e88800862b1a3435387d70e9e1f64381824d08321b6c2db83d5044a173c18a851906ee2cbc0ac8b308a330d6c50d851913fd0c56126868d08320f5436d82250b9e16dc35387d70e9e1f64381837d06e60d6c50281598976056418a47818f02288c1bb8b3a8f030df41b98a0e8b7714a42dd468d8d1a1a3c37d837315bd1cce81e8eb1081640ea1fbc05707ed1bae3de86678a7240c2324c4670f021da22f0c3dd07b62d0a2ddc513123913f64aa8a16871f1924442838f06e62b72261c4c303c2214a261c51309f907fe26181fe8993119438b43e986060b7c1f4880c86b728645018a2f071223a20abc6130f8e1fbc0ab8642838705340e1887e850b0d6c406828489830d5433d84c9098e1dd21cbc37707022a221c9c39313be0ddc53d439387022252195c8cf0cce178202ec05d06ee438a15cc2b913260ddc4b042b986f20e14508420f86c21baa0ffc74f029a21fc195820f057207fc39983930b7613041cb41ad816206b2142c28500521dd211ec1370b9e10e411e894c83e307d43e8415d8aca0d541de83b90ed20bc4015801b0c1a02643ab910f039d015602a87d2822f0d6c3b3811703e20572439c23710e505d679f81751d311bc655e837b174d1226244863687d71bc41f547eb8fd623221dbc2f304f209dc03382cd076d1c560fa83b8828b1c540f68145050d1f3648c87cc91fb23f41bb837513ad1da645c823704621da2185c37d061522e613e82830266)))) (q (q (q (ReplayFast.packedGroup 6 0x25e0838f47014e025c5f3814d1615029e053892e812f03b40a6809681db26040768b1c812f26dc0768c1680bb017404b4111918a3d243088613183625240a68b24814f1ff425d86030b9901761ac814b056a016c08b80a700ba40dc08886111825045e02d8799206d017625d860300b9029e05387fc822326ec3d1842501da26cc4ac870b131103b60888116814f12ec30180ed11de250c0538910825b2d441408a32814f17dc3854097869a025c05389b5126e044415a8c15022f0f7425b89ba814f0d3404b8359020e029c08b897f029a052c4e9805b117a271a08bc34d012e029c2ea8785084e0d6415a90d50cde09f411282e311d9029e25d82b50c06251204bcbe5180224b41ac8107161205340a5805b07823d2a045c18b03861d9c1ab83bd0586094c08b838705aa08f404580a702ae141c60f89b70c2605646e8812d0e7a025c5ec8ef3010e28fa0abcc0302ae184c6e8873c814f0d5c1de8767022e08f416182532066184c39789d481170e1c16a827b014e141c60b8c1f1376184c045423d822e08f2129c347091216ba0e1c18b0386140c08b8767070e0d5c1de82d504a6029c14989b713aa184c3498645092e21ec4d24293822e1cba0abcbe718062f5c3098693092e1912053c38705aa09ec05389b713aa270c25d86130d261b2c17d87ee814f0e1c0ac810d014e180c2698c1718761dfc3098596814f196425d8c17183e0f74053815684f72f9c60186130d261efa129c35708d2016c81b4247850228d20e1c117038508f653383771719045e1ab83bd021214c413d826b022d062e1ab818b047a070c2998205048e2fbc6078c390976184c3019033186a0efc814887b17b5091e0e18533040a126c81484ad077e40cc309887b1806307c61d84bb0fe108f61ab8533040a05720e1c9d106f22e320c5c3570d6e18c41ab818b06ae031c86a866f050e06241de86fd114506be43784071d35031e06391c68317062c3bc415d88d205720acc283028a1b841ca413186b21ada07ac3ed026a107a079c4210d5103b64a282851285032e03183c709ea2a32001c70300061e02053c7a505b2172432d84d6814b146c2cf40858d1e16a2001c00301e61abc0428503014a032c0768931014d032e00180f30d5e021405280f5014e000c07986af010a029406585630a0604a40e6839d115903d606585030d1e04c40e183d08197140c35280cb040a03b609883e707a1032e18585030d1e04c418a83d0814b03cc04280030d5e140c05280f50195029e1bf837d079e029a065c37f06fa144c4ac40a5810a03cc18580a5010a140c357835f0499029604285030d5e1a3c07986a90fb2000c07680a501ea029c3d2837f019503d62b281290e2e06bc0e640ed8616140c34786a90fb204c4076854b0b6e0b8484640ed8a061a3c18680ed0679032e28480cb134102960988475014a03b61128824819703d44d84085849a1abc001893101e61abc042868f0d521f5c3ec835b028e056406540858d5e03cc0018085026203b42b0852d05260f9c34781c387aa189c129878281db1a3c09885610a5a0a4c1ea862701da19cc0528561052611d42e98340814b1e0c29680a4835f011c4264085800603cc3578247049a04c434786a90fbe1b8c3ec84e50d4a17440e1823d06be0f8c2b4873107aa0f941f387af000a06bc0e98373010a0c74225837d0846281a123c24704990c6e28e831a8087220402143238d4a001218ecb49169a280427390828637144c556431587aa189c186c5130a46302a15ec6131175010e3038333008612a41c6848d057a48142c1873e85f716dc3d286ef06520a8e17d82a281e703cc12642e185c2089417d831c85c316dc3d286ef134612e445f42538eb60c6a079c00304a61a3c35487d90f1e1e94079800305c20c3442885c1028d0c3600180f30d1e1aa43ec87a50f1e0d6c170c565103604ac296890f0972074c0e688a703360f544d18bb30a8e15145cb856d08be16ba079c00301e6094e49886ae81e71a3c07987250d4e1f5c3ec86af028e0d6c0ac8b3106ee286a079cba501e508461f4828681e71a3c352821101e6094c0028b951776003c3098bbe84a70f9c11e843c81e703cc5dc42118ad21a0c00186a5048e001410883e70c1611b446d424781e6051a108c68f0d4e1f8423887df0dc61f6427281bb02d2091c4468b9311162e64249849b0dce1904323859f0aea0842123c56902561a3c352849503a60214226844907aa108c46d823d083e2a4c25c8bb50b9617ec00742118c2e209a079c68f0db6189c11283d50b9e1aba001c247042203cc001837f0455091e2dd80028457144c46c40f38d4a000c28180f308ce1ef2079c0f3042314a400141c382d617441f28246832f04d40918746832b184c40f83350de6094c320418597ea1b245ea417d96ee16a45a5416f90961d944964165892e11320aec05b2065054e27e837306fa280207fc6110ea1000e381800301fe10a45d540ff82ba000c352853902ca24841b9891280071c0c001815301fe0c5484387df086e0dcc1be80cb121a0a14506415382a6000c84387d905b21a9407f816f002a0f54002837f06fa42d44ac416f82a61a3c22a814682a705741ad40ff82ba054a06ec2c104b5032e1be83731409029e1bf837d12ad0056303909680071bec0ae86a50d4e1f643d282d90a72) (ReplayFast.packedGroup 6 0x4b6036815902da01141cf812d201506de5fe824716a906960ee83c107e505b602280030daa0ad40ac82dd07d61bb4486829b0f0105660368111008a000c1cf85950daa164c3d480ad0a7641120a9c66f0f5104b648687810c221faa045c38f03be162c285808a815302cc36b40978cf6025a041d03d02da4102036c045073e04440368083001a22ac054859500b502a6022839f01060034088806d0ad610ec00180770daa02a4232811100da020c2b581d10ed2073c01583cb02a643aa054c11101521ea4094867b0cf21bfc1e98768815304440b585370349020e03681110152020c2ce866921a9020e08880830ed2011400183c902d60e7c36a81b71262056409683dd207506de088804500da020c3b48003079205ac36a80a90c120e7c29e80411bba10ea054c11101061da4219802b091a18dc03b82cf015217d421d40a9a1d611643f1406d808a044403682b50d6e4354281866f04fa0a1c112810d026e02a20a9c55f10ea0b9c247858c81170b741c783eb03be12ec2da840509a901b6022811100da000c36a839f008a000c0948931011605ac0db903a81170fbc045879506d904c602381d280db044429d806d08ce00141f780090262070a036c53b095a01b404f81028153051c1ad87810152054a0efc63d0d6a0e4444b8b3083bb30041b38bfe838721e40e1905b081a41420e1c413081241aa0dbc1b703862fca096c00301d9037613c80dd04e9015e81c8ff100ae06dc09681c387b20f745ee41b787b60f745eb415982b228d20bac1752009069602090048163030c05886d682db101c81d415da07e3fc42fe904682b30ddc5aa41458d72156209cc6d508d2402a099c92306e6245a085c10b0b5a122c1e9413181d2040a092c69d0a75045e0ee81628163030c05882f882230114126410b890a0f4a083c4a107720ef42b288610fa207b40fa81cf1316118c2d641059d4e3e6c0b88f48820718941d98049050503b652b837716f5029e0b68f3e813b16c42d580eb0c96017624384b080b31504761400982b2002202ac855146a147c4784045808a0d5402a887d050501161aa8055008a04a409984a107650156053834d008a208c04e80a700aa01641ac805d0a6a0ee41de82c321aa19a41d3865f015f07d4443405d8ba203b40b54055808a029c1ac805d015e0ef42b2828300aa1c5a057c0a7069a011409980a700ba0d641dc83bd058615943e991fd039d017602280a700b20d6404e853500ba05aa053c09d008a0d540538565077a0ee402c8539026e098c3e740a78a6600bc29d409d8262027402280af06aa029c3e1819d042e01b422e843a815f011441183550f86057201ec03d054a09fc1a9822e814f04a425e409d808a06dc02c87bd0011022e2b4856b07dd01660948102808b0d54022802f00b2128408b405da1aa1adc33784e1050d0166022805d0ac201640f2827d050602e433a830302721d5c045809d07c224ac2ff860c813b016413a808d008a017402c827d0cf61e742b086750eae0c0c91681e501721a141de83b90c960b043cf877103be183403b8451015d0166411809d008a01742b080590ba608643ab4059808a027402e8059014e158410c87570c1a11742d840a78ac213841098287017219d440680ed0eae0f94306409d808a0174053879d013a02e4260409d8f3a19b426386770ce6042c2b0809d0626049409c802f0d0a04141a18215073642942c785aa814f0234022802f014e041c02e85610b4a0ef41dc825d216208e4088863504321d5c3068451034a3f42088c3bd07720b0c24485f2815f02bc0ff40a7808a01742b0809d014e049401783a907720e6c0a281610221029e37083bc80bb208c022802f038601740ce80a70d323b32108c45107a5070e022802f0a760176022805d03fd022e406808a813b0274144419d8e0202b2088c1111d4e2d645b641119d4e04442058fad1f02067477c404590460112081c35702060ee20d2c0af203e3d2481b91c32069015e5fe83d917bd01160ff80570d4a01143de853906aa40c20aec4ad00d904763f984b0808b015c1ab811d02ba09f437b8303008a06941da879f04e106961ab815d05061bdc18381890d4a0bac81882050ece070c1d3415d86ae21f208ec35700ae047413e86f70606011413c827505d6096a08ec23900ae0d5c08e821d2061047611b805704320d5c35285330ece040c858811d02ba0fbc0d2862f0ac611742d68347015d05763528533008a1a140ae41df8e12127c306415d8432016c04687090c1a0536228815d10b6102c0a641c3818e07d42d7871d0b5506be48b837711e106960ef83c9046a0fd20c5c2d11215040e1438103031d05767618e8f0bfa3b420acc1a516c9055e24385aa829b41cc83285fd1fe9045e31283b302720a0a088ceed16da3e440ce8f6c81fb18ac0d78b0f1d4103b627083e1042102b605685250a1a24e2056c9410a2a303a053c4ad014e02b405d84b4814f159c26087b7062e0f8409283e90ee901761ac86b700ba052c02d834d02960d64017810721aa19bc13e828709c221f4088405d9266205c0a58359069a4444017810700ba237c1bc8914812f19e41e9408b85be0a1a02ec08b029a3cf47a1840300b9022e5758b230ec627ea02ed17b14b9015e04580570a0604c43de405786aa017429c815d00ae025c18086a101f9)) (q (ReplayFast.packedGroup 6 0xbb20a8c75b058900960128232829319fc44d41398f4a05241c0813882932aac3648ad28273297c3648a2c826f268c4018c4081071d6c2b28181010504c61c0813082671b242918695092a0f6c42085710ae6111c217841a8263293c51683df146d021647989fd145a28dc2908084815b1a9405640f581ea013a096c66b03ce1d1a08bc047039503460ab85b0801f003c09440cb8a2614a449d405d8286064201ec677032e10e2007c03d0a06032c08c86a5000a017400780d1022e1c02068c6a517da03440f0873680bb206402e87b0822f0d2c09582ef008e066207ac93501d7168c10140bf900a0dd45c5403d801e13e401e4095822e201201ec6a502320014007801501d60d243528005012a00f2027c565009d00f61dc83870f9a1a9c05f90ef0fbe15b4371899f092205e401e8397109103ae3e687db01e902c6058880480bb03ac02e4119802a240a07fc561063103d607f832c81db062409840cba242003a05ec6810289003e00780b9802a23f201ec80506ea2e1a007c0ed001e000c34780150d521f7c3718223007a0cb41ba83811252032c5038a0103461f3201ec003044600541fe81330f99003e076800f000602e41d4868f037600542e386b90abe0ce437a812d01ea0cb435487d90fbe139437180ff0ee20f541f284ad0022083412a803d06ea0e0449484e71402148c08c844d1f8e15f47ef403d813e02f424d8165093200f47e3412d801e157c35c86f501da1a3c00a812d0ee20cb435487df0dc603fe09b8375070224a43558a0f01fe280209bc805013e02f407f874c8267201404f8755017904b600a80ed001e157c00186b90dea0ce435284ad040a14cc83c8fc920620d845158f2d065a0c3c24d809e825300543574097812e2142076c0ed0a06003c00188b700c6140c45b812587022162031c01500c60ddc42c41218702283a08bc381019504461bb8a7e8217005419640e3898a06b421c80e30e2d03b600183a90d1e1a9c3eb874f181a1f7c37180ed002a0cb408182fd05ea0dd41c081730f9a06545074103900a07843e640e3844202cc07140ed8646003a066c375140d032e1ba8a0e817b27741bb8a7881632ad40f08ab8813f1ce44f1407588fe032a031c51314f9003e1268223001d00ce121822c801f003c019806307060e0428e895680c7003c01980150a3a08b2019c24d0446003c1268015013e00cc2bf87930a5208aa019c57f070a1e4c42c400f802a059c12683a9002a02c42f2877107aa11843ee87d90fbe1f5c272842b0dc6303403a80bd001e125c22681490c8e1074153803300c60ac40e383830bb6065440240b1849a0ea400a88290fbe1b8c21b87d90f6a1c4405e80b1019a03b41c0895912ba0a144af40ed900a095c4b840cd870a0e0c402825713cd02f605e863912d102f61c282e481631a9c3ef86e308561f64272800f092e1074323844d00660ac415381c70706201433089e6815b1c8c42b40a98706269a04fc5230489025e1bd831a8117033436e40138a3a004a028c0510fa501b60be8b5280af2044293850f11d5005602b835d1012005202bc06d008a015a036c08b012e01b2045c09f01161a9437540a784ba193a04bc08b012d027e0368045118d025e1318110811701141a28002802b011400a835d0006015a041c651019101b6022800280af03b4386403b8a0e26b2015c62504d612ac32a401582220054342802b02a200ec07b86690cea435414381370a72203a01dc015022200ac02b823902a2045c9208237044a01141cf806d00761adc86a879b015219b4337866b07de0a1c086808b010609443b483d307de15940e7854d0b5a1ddc3994083808a005408885650d0a00ac02b823902a2089411b9241022e01b401d879b21aa19bc143810d01160484334886107de19ac3368231073e025c05e877b0105025e1f7810a80770e7c001803a80db015c11c8015022200ac0a88117248201141cf80030b2a00ee36a803b026e227405381ae80af01141cf8111002a1594342802b0006054413e86e90cf619d433780f70dea435410f86d500770fbc29c87bd00ad00ae08880150aca027c00a81110d0a040c15a802b028a00ec143860d0866132404b403b822201b408182b5008a0e7c0868129026e402404582a3007500ae0818015022200ac094853103d500ae0818779002a040c15a8045073e01b40888565021a04dc056812504fa089404581b50cbe183486a80b10cda19ac015845d042100ae01590eb0c1a023423287e2824b1e44081403b871e0b741f5803b03bd040e036805b008a000c1cf8138815b040c0d4831881170e3c16e83dd011502a63e98099008e02a2036c0450b2a044400186d500da0a1c09b87a9015903b61bb837d167d02b61cf87bd0a724112036c015022215940368129113207341ce818f04c204f204fc1d10ed101b62c98595013e0c140b18103008a000c36a839f0aa204ca00ac111008a00543b481d1000615ac2af807d02a6234c461889f119a10b44544015808a044409680ed00da000c36a802d073e48b400a83c9079a02b40ac9048815b00ac2f985930bde09f43d4812504c202b40b1817502ba252a076d0d502a619bc3ff4015805a48b40228003073e05ac00a81530daa03b41028533207205b47f841538d6e43540a9853482db0f740db41598fd61e0431088cb14d5) (ReplayFast.packedGroup 6 0xbcc17582f106c2030c013902d06c2407c20683612061009e1b080d507720bac17982f106c2030c037802700fa02ac05b81890072031487682f105d643ac0448083018e0d4429980eb095d02de0c482eb06c201bc01382f305e2030c03e80ab007202dc23280ce816f0bac1b0806f004e031417982f10186099403e80ab077215ac00e81e70fa102ae07685650a92161203ec26b015601f40c4861c80fb064c0e1811b02560a7c85283cd00fa262c19783ee80fb1f0c35b856b039e119410281490f15009e17582f305e20d84061806f019601fc01380b7017601f4444872b07e206240e140d586c20bcc17582f11146030e1dc81f503f61d6c06140cb8e2a21a2055c17b015605ec08b40c380fe02ec39584b2816b06fc778406980d227b2059c5650fc902c615682488103074c0e780fb028101e674f8ea50a82396a030c0b30db101261f384428033272c1cd80b106920c8403080a122420bc413583b31f363bc400c8017009202040b08f1b139e1c647a44061816a0e6c1a48321077a21a42378fd104ea3a9c7cd8061248203547f7807906de0acc8da918b03b2075c7a481011eed02d61a489070692057c2c883bd075209747cd8ea71e9204147dd80d5006e076410440b1869a067429d8349206102560b7810f0c32194a049c5610a5a047c32b83e5051501de4788927027e13cc04d889311c101b62b9859b0f660fe2034ca35022a258a02dc7c702f1015e1ee8aa2809f21ac54583831329010602089ed06ee2a2a020c3810f0d00fe20185730889007e06180c50c7500460018001802a0002003d133077100060368683023201042b585c7000e013c00083d507c2002440c850309de1f7438b81cd0d4e11940cd87d910c20f1416b400988ba117c0328860800301b400381190d060104436805700fa15ac00f805b00121c6c01f80010cda19dc03b81108013007c03680070fba046434180410d76041c004807d00d2048c43680570a061a9c3ec87a5012a0ca411280930022054c2288433011a03fc1d9409384aa04f42f982f70b89007e036800702321a0c020886d00ae016c00f87170142118c046405b90c2024c10c401f800e01b408c86830d76041c00f8009903220d4004401f8d4a001c03681190d06010435d810700b61a8c28184db043e025400f8387077609bc0a6808c803f046403680070fba1a9c3ec87a5003e21b406580e2812702d41d94057826a024a003c0070e3e02c400380950f9a0594198861302b5007e40189a3026e059452d40078d4a0464020806d023a007c3ee80570d4e1f643d28007012a18244d1909307aa1aca00fc56b039a21dc520853b0cc5001e35287dd023a015c35387d90f4a007c036811900fa025436d89a3044a0f5407a8069026a048c0c591110d06049c003893f025d001e003914d1b9d04be10d867c824f1acc2a98656803f031c036804111ee007c09782f303f1007e1c3811d0fba015c35380e3003e1f7402b80cb0d4d00fe2b5803f0399047608c80410ad601b409581cd10ee1f74520828f0512140c1ea84190129044612a85f881eb19b435940eb8ad611940e440cb8e221f7c3718437012a10fc3eb874f0fb20cc41c080cb14e6057456040e38fae1d3c35588ff14e22afc4178a84807f290401f40cb8f6a0e0440288f512021c2c47f40b187421ab4354868f02d501b60588095065a01b41c387290f9901b603680ad01620cb404a86ad02b602fe30987cc816b03a42f840b18232010403686090ad61a9440580ad0a7a389471186c48123049c049408582222782036c06d075202141c08375141e059c50a408580da081c4028455016101b608c8041009f1cfc25286090eb60bcc27683bb099a02441d140418f9a01041d087e108e21f7c21587d909ca1e9404f8133009e0e04169404f87421f8423887df08561f6427287a500da0ddc4ee40418082171c3068119009e12bc23d8085091600340fa90f501e902164cf80b50b01013e08c80410d4a038c2b6808505e20bac02780cb0112020c05f40858e6a0eec1d8808481c71ec405a847d0771032e0f78336817f013c07590ea810b02140ac40b5818e267c19b811c80831f341d087d70e9e1a2402080b511fa220c1c882ff0c1e0c9c12085f311060dd4402837709c502d61d087e108e21f7c21587d909ca1e940368381141e2104500406d950204cc53c4041817e010408c82f307761d6c40580b5009e07b407a83a702ae0b343ee80cb0d4e1f640d5806c817f046417983bb070e01043ad880b0b8e2f342b680b5018e013c0f680f5074e038c3a18157059a04d418f8273005a08fa036c7a5065202fa020c80b027204c435280410d120e8447e87d90fae1d3c036888305fe0e443078163064e09042f9406d8d12171c03685e10c4d058e3d2899712a618840c241398232202c179875b0776058c05a80c7009e07b406482d1059a17cc388813882c7046417983bb070e202c35285390c2904c60988162827304e4184874a82d7148c58b416787421f643d283290b6e1f7c37187b51422276430987d50802089c403864082cb0e843ec87a5070220142db832907fa1a243098600810f021c2118efa80af015c1c0870482c72b1c55c83df155505764178a8882b3241455c83fb155502161c0808482af0ecc0108049083d027e494809e804b006401241538246))) (q (q (ReplayFast.packedGroup 6 0x193c026803500d61a0433f86831c5a34146dc8e1b1c0e0ac423b805f0c7e037c2038df307de11046a581d90cba02f2026c0e909d100ee01d809b1c4500ee6e6803500d600dc0b4818d030e00ec7138db519fe38846a280ef0562120c06684f709e100ee01b818d019500d66e6803504da00da01ac0371b9a02ac0c3818d01161a0433f8683006a00ec52b8a3507ba013403d8e22809b1b0465e8cd9199e013404e85b0807700dc6e680ab030e1b0401a91df039a0d841a7808b00d600ec65e8cc71972014c14c83af19860b24665403b806e373405581870d8200d48ef81cd06c20d3c0c6808b0cfe1a0c3428d6b00a600ec03d87c4807701ac6da80bb05320b246cd4035806e37340558187031a022c360867f0d06074c0348055018601746968c931ace071401d803480bb00dc6e680ab030e1b040e9808b00ba0634034867f0d061a14114834f06c22adc4ba8a9f037a0b2403d80ba818701ac65e8cc7054a3b52034c67f0d061a1451a806919b2141c51f40ab8116373401b86c10cfe1a0c342808109e602ac35f86c1018502ee0358ddb1b6a0ebc6a2408b81ae0384045856d1b9a183c01b8325017600dc36086830d0a020408740e18a2600d206bcdcd006e1b0435f80d7030e030a06bc0370d821a0c35f8685010202ac06140cb830e3362055c0370d061a140c3813e811702ac3418089011502ee0c68e228157373401b86c10b5a16ac074818d0176046204ec6810d06155a045c683051a388a03dc50700690176340867f0d06153c5f940538d0219fc3428053178500de01b807a80ab01ac04e8c9d19260a6464c403780ba00dc6408d6b00aa388a01bc03700ba01ac13c808b00d6026c39a839e81170d3c04d405580d61a0433f8683082e10446f38dad07de117c2208ca5054a022c0b48054809b1a0c0448480806f01746408d6b1bc2381c01b804c80a708a454f4037990200dc0358db9055e1b0434086830d7e352c0ed80ab08f2384c02983c9089e32bc1fb833f018502ae640806b1b72035c07084110195017602e86810d061a1400d83aa80d703cc03580eb0d0219fc341804d07de1104703807b0822117c7118caf015614e2075c6810d061a14075801b04d60eac02e40eb81d603b40788caf0bba0172076c0f100f503ae0758e0701e6102c0768df281e73204078c26f1b9903b6341829f057d03ae6b582a11b41032e36086bf0d0a32046a58e2302ee05c406180cb1a0901ce06f8072817702842aa8716804f009c39a40b1800200ae00a88208047008c17981288047007c3038655004603a401588b10e4219a4335845b10e1008e30384fb00460d8c094402384ee008c13c40a7802a03ac55f40678c3216d41908093014e0ffc033855d21121f7c05884370dc646d40e086df08e6037c05d40eb86ea2d7a04bc097032901d604b807481c3025c90540cf812e078a066c097027502f604b82c68177025c0d840ad8936218a02bc3db00ad02160568084816b044c18840ad8702033204ec09d05420a946c5409d9aa60a746ab409b8d0619fc29c403988ca1f8c0e980fb0071025e04b8015105a0dd44194097870200540a74093805e1ab2043c0150f99018e22e84ac805f144c049808700c6025c100802f1079025e049808700c6000c0aa851310da20f2049c513002a025c0438063107a140c45b4089802a02b2043c0150a46027a031c12500c501de00a83fc80e30ca4402403d802a00f2014c5730a0a0eb2012c029004901be1b285310f85019e30c86e480bb3204026ce07081637ca025c3630a71010e309806e807b038c1c088e68057067c31282b6803f181c05e801e80470d44033401f803e1a04303821910c2046200fc01f0086181c340802b00460cbc3af86710cf219ac02680e10bb1008e303826b0caa12ac319803d0086011c015826d0f72193c1d28261000a1cd402e8023032606cc7e883950096000c7f78ffb1de221141908070809706cc04389cd137a26940d384231ee23fac80183711329008e025860704d60054015826d0f72007c02e85ab0ac2001439a8043008e193c307826101e2050c15d802310e216cc096800300ee27344db8975137a2694218898080ef3ddc05a8f9a80bb181c135865504da128c130802b00861a042d381830e1245e4044402b803e010c303802b065e1d7c2df804d033e1fe41f8401f81da181c03b801f000a1adc358824b04d203aa00fc0430916181c03b80ed00ba007a03bc0cf0176163a00fc60700861a040fa801f001a193c275809c80bb129c021809b0c0e18cc07980ed002a122c3b0849d049613e40018087019e07d40f9800d00ba0d040a181930c4a1ef4468807680bb08ec00a836904da024c02e40f381da00543d68005120503b62d285a10086181c326848f0d021f040fa808881d7007c32740cf894e1d743f440438e7e129430380430c52033c288848f04be18ea021c0050085021e427882b11a6227c04388c2819705fc065403d85220afc165400b91ba0f9c005803c8103028404040e391ca0ddc47a40a78d1603cc2f4406780ce0b3c05340d587020152069c53f2409033e3038629091e22bc06940cb81f200e2061ccdf19ba1b1205bc015156102ae0b4808a81132194362408397060dd400a8ad080fb1a0414a86bb0cf9006e016801b047d01be2b985d70b0d00e62708a2a804f) (ReplayFast.packedGroup 6 0x2ae2011c039002a00743e5809f0022052c00287ad0a0615cc036859b00522aca008c0390296005400e87cb013e001400087ad0a06004401180ad100a00dc1ec8ab3156a01b455c40378072005404f80010f5a140c5548043155500460008015000a015c4504001807200143d680010072005408c8037000a0d943e5809f009a0e4c0088820806f00e4002801d002a046440287ad0a06202c0268ab51582186c5644035829600e2018c03921ca19ac16d4003800600e2017c0390f5a140c00a8ac315aa2b4c24d8018803b00e4009c00500021eb2001c7cb0005004601c849b0f5a140c1ee876f00b500060008534800b00140228902800b00e41b18004801f00dc3d084150025001601c801d0ad2435433682890f5a004407e80390ad200141a6852b005e1b3400780610fda22ca017c039069a14ac42e80068043008475a8ec7080e3af2010c021082a103c8274021a0b2102c8344005807200742b487ad0a5e19cc14484a10009007601c8569003a00e41b180390a561eb41a688af0a5e128401083b700c6228a014d0cd2169006685a81b920fd002e0058079081e40747b78541202d005e05385790add004e7c1907b0a8241d2008c4a1107500360148008801700d481140058aaa0362000c0150002000e3dd852b06c6005400185650eb602041de83b901b2002400c80af0fa1000e2958363002a000c09f8f1a8007000c01d800506c6052c3e58015021e194c3488753077a0ee404a816f05aa0e1c3df40058016000e08687170aca004c2d68005039a000c0cd866905ae447c00681ed23fe0e641b5802f0912093a001c10d0e2e159400985ad01ca1d6c0dd83a90b2200442318047013200c400b83490a2e00641de815102d204240018f9d04163aa200bc10d0e2e159400985ad0022118c02381cd0076083c00b81ed2266012c3d840178aca043438b8047041e004c3d8803b00960ee2009c10d0076009c01e801707720eec1b18539002500f6013875b0031005e0868565039a47fc0868011002e00e600a8000802f009c00a871706c61eb425080390b4a0284110808c80271c5c40c8565039a07bc06880e50eb60aa2002c10d0aca07343ad8717002e07bc17983bd077600f40098047000a11ac19d872c800b043438b801705e60ef41dd875b000a023c26690c2800b043438b8565039a005c17983bd077600f40098005013100f60f7836a802f159408681cd0e2e16b447c8453002e00f4007910f001900f62b285ad021a1c5c39f804708d6128c25581cd0eb60eec0f6833b0191002e00a800a807700542958000806f3b3c02c8e60806b40ac2a08f7280570ba401b40298abe00da00fc6b9006d00060008040801700040274005869243d2001c01505e6000c1c0800114ce298c3098a6a8007000456b803b07f9000609480010056002c001811901261f7c37186a5000a13e400a80548007002c001801f0a5a00643ad8118803f002c1a487c30231002e00580038126000c1ba801f002a01241bd8381010e00a43eb8c0d0fbe1b8c01a8903013e20c4191851b012e0cb200fc0870d1200d400f8003002a0e843ef87d70dc630341c0837b00a61c1c26e88370079014e1ba8381003e28440f08a0e806b000c00088e28007046400a87cd002a000c1c94029802a0e4a001c003002a0ff4402851d21a61f5c6068689002a1f543cb82d5070e0eec35740038002000c00f802a800700a440587530692000a014c015013e000419180b7006a2a5c28d90d30fae1f84606847100521bc2024c121100900f637987970faa1d2415781e9019d000601e812905e64484000403d807a012400a8330809300f4024805f141d012601e80930fbe1b8c02e86410092184c029405d80920dd402e405f86ea012202ec129007a024c3ec87b50f4a0ea450a8a0f06521df405187d480a70dd450a4049825200041a48015007a27bc03389e704b23f444ec88050002024c3ef86e30fb21ed419083a90e921df403987d4807b0e0401e8049002a02fc4024049870201da01ec38100ee04a400a80930fbe1b8c321864101be1f641c087b50f4a0ea440280710ff60f0a01cc7ad0c121b0c35d852b0eb601bc01c83b9077a02bc040808d0586127a017c67510ce363a009c02f01ed00460178860801f00bc3254009805e1b12001c00b002a1a9400180d50869000e0058009044a00540018393001e1a243478924801f0dd405a803c8007014c00a800302060ff2005c1190006002c40980150006003c008880501c614a43e6881f066a0b540d04011801e005400580b90d1e0dd435483810fbe1b8c3e68a01057a283a007c0530215002e00580108013004400780490022046402980150012022435687df0dc6004c1ea877100ab1f3404f832d0e82254a009c0890d5a1f641c987e108e21f7c371842b05b2134432c87cd013e0cb424d86e7014a1904323841b0ee615dc30f80db00e90026017800f0c1621840a286730cd219c433a803700fa0f54032800900261b3c4cf800d0eb2062c0f881a5111e17e2009c51d03fa004a029c0110d4a001408c4011802202c40a34039805e00e4430401d803a4392026c73b0cd2439201dc613100900de00a8084806b0054566402f807600d401b867f1b9a1624133802f0d3e020a01dc03b006e19fc3418e23030614e201dce23007600d401b806b0d7e)) (q (ReplayFast.packedGroup 4 0x1c00087ad0a060064332400d87060002005c87d0015000e003800305560002004c6910d26029a003c029077a001c0048051001e12b4006400f8072005400287cb016500361de800904d6228a004c039000e0ee41de82c30f5a002402380e71076072c393807f01920d34063400b80720a5c86a4009807200140a58009069a037414f8024801300a40038003095a00141f780fc800f00e400980390ad60ee40148015000a1eb43e58091004e013400380c510ba07b443b81cf0312002c004823f003618b400640098072009c1dc800703da15ac0e7800b0f5a21dc0c487cb00522174062801102960014004879f005a0a7c006c0d3001d002e2b5801f001a1164015400980721eb42b583b9000e21dc0c481ed039e052c3e5802910ba009c005845708b2008400480170a8607542f181f6801700e43d6856b0772001c43b818903da00a43e5885d004e002a003c00700230d3401c40018072000400a801d0f96027c0a58029015a00440538ac115861a6c1c383d6802300e400a801d0f96027c0008029015a052c00287ad0a0600440118aa300322a9a014c7bb0071008e01c8015003a1f2c04f8011029600143d6850300462ad45678697080611142b98ad4804700e400e87cb002a027c24a8011004600e40a58015003a1f2c04f8005005e) (q (ReplayFast.packedGroup 2 0x6006800507ba0f641ea8003006a126c00780090002002c1de83b905aa0e1c32280c10c32029a000c00709be0002007c0010b32001c0008031015100160028015000e00ca006c005002a001c019803900061d4c01a80070f5a140c86a8687001a003c4e389b5007e274a007c007002a126c41e8039006a) (ReplayFast.packedGroup 0 0x150d5e00e41b1803900261d4c00080070571)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31052 : (runProg 6 (evenMask 217) (s31052,get4 s31052 0) p31052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h80 h84 h86 h93 h99 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s31052 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3955,(R (R Z7728 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z777,(R (R Z5224 u86 86) u93 93),Z777,Z777⟩,⟨(R u36 Z1771 36),(R Z5787 u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6640 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z5333 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R (R Z6022 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6812,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4796,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5440,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2214,Z6220,Z2214,Z2214⟩,⟨Z3384,(R (R Z7032 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z580,Z4964,Z580,Z580⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5578 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2429,Z6436,Z2429,Z2429⟩,⟨Z3708,(R (R (R Z7381 u52 52) u99 99) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4092,(R (R Z7753 u28 28) u99 99),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z5242 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z5819 u117 117),Z1876,Z1876⟩,⟨Z2836,Z6690,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R Z4554 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5351 u127 127),Z1082,Z1082⟩,⟨Z2059,(R Z6064 u28 28),Z2059,Z2059⟩,⟨(R u121 Z3059 121),(R Z6843 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z472,(R Z4834 u117 117),Z472,Z472⟩,⟨Z1341,(R Z5499 u117 117),Z1341,Z1341⟩,⟨Z2258,Z6272,Z2258,Z2258⟩,⟨Z3446,(R (R Z7150 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z618,(R Z5003 u107 107),Z618,Z618⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5616 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2481,(R (R Z6486 u52 52) u116 116),Z2481,Z2481⟩,⟨Z3763,(R (R Z7461 u80 80) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4227 u86 86),(R (R Z7789 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z917,(R (R (R Z5284 u86 86) u107 107) u127 127),Z917,Z917⟩,⟨Z1924,(R (R Z5865 u117 117) u127 127),Z1924,Z1924⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6738 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4636 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5387 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z6120,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),Z6869,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z490,Z4887,Z490,Z490⟩,⟨Z1393,(R (R Z5520 u93 93) u127 127),Z1393,Z1393⟩,⟨Z2310,(R Z6328 u80 80),Z2310,Z2310⟩,⟨Z3524,(R Z7249 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u30 Z655 30),Z5036,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1663 1),Z5638,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3824,(R Z7547 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4299 u117 117),(R (R Z7815 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5307 u86 86) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1965,Z5984,Z1965,Z1965⟩,⟨(R u121 Z2949 121),(R (R Z6777 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4749,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R Z5423 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2177,Z6168,Z2177,Z2177⟩,⟨Z3328,(R Z6938 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z541 u107 107),(R Z4934 u86 86),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1437 84),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2386 126),(R Z6376 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3651,(R (R Z7285 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),(R Z5200 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z5754 u107 107),Z1743,Z1743⟩,⟨Z2629,(R (R Z6594 u52 52) u116 116),Z2629,Z2629⟩,⟨Z3863,Z7627,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3998,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z783,(R (R Z5228 u86 86) u93 93),Z783,Z783⟩,⟨(R u36 Z1820 36),(R (R Z5795 u107 107) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2812 126),(R (R (R Z6648 u52 52) u99 99) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z268,(R (R Z4418 u93 93) u127 127),Z268,Z268⟩,⟨Z1044,(R Z5337 u93 93),Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z6036,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z6818,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4800,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5470,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z6232,Z2245,Z2245⟩,⟨Z3390,(R (R Z7051 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z587,(R (R Z4970 u93 93) u107 107),Z587,Z587⟩,⟨Z1554,(R (R Z5582 u93 93) u117 117),Z1554,Z1554⟩,⟨(R (R Z2450 u107 107) u127 127),Z6448,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3716,(R (R (R Z7421 u52 52) u80 80) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R Z7759 u28 28),(R u65 Z31 65)⟩,⟨Z882,(R (R Z5246 u86 86) u127 127),Z882,Z882⟩,⟨Z1893,(R Z5828 u117 117),Z1893,Z1893⟩,⟨Z2848,(R (R Z6704 u52 52) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),Z4584,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z5370,Z1129,Z1129⟩,⟨Z2072,Z6080,Z2072,Z2072⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6847 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z478,(R Z4859 u107 107),Z478,Z478⟩,⟨(R Z1364 u28 28),(R (R Z5505 u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2262 36),(R (R Z6288 u52 52) u116 116),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3471,Z7163,Z3471,Z3471⟩⟩,⟨⟨Z625,Z5016,Z625,Z625⟩,⟨Z1606,(R Z5620 u107 107),Z1606,Z1606⟩,⟨(R Z2501 u128 128),Z6500,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3780,(R (R Z7469 u80 80) u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4240 u86 86) u117 117),(R (R Z7796 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z5291 u86 86) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5871 u117 117) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2914,Z6744,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z333 71),Z4654,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z5405,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6128,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6876 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z496,(R Z4897 u127 127),Z496,Z496⟩,⟨(R u84 Z1425 84),(R Z5535 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2325,(R Z6340 u80 80),Z2325,Z2325⟩,⟨Z3548,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3548,Z3548⟩⟩,⟨⟨Z683,(R Z5050 u127 127),Z683,Z683⟩,⟨(R u65 Z1692 65),Z5644,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6556 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3828,(R (R Z7562 u52 52) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4314 u93 93),(R Z7824 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5311 u86 86) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1974,(R Z5992 u28 28),Z1974,Z1974⟩,⟨(R u121 Z2954 121),(R Z6784 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4774 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1208 u20 20),(R (R Z5427 u93 93) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2186,Z6184,Z2186,Z2186⟩,⟨Z3341,Z6978,Z3341,Z3341⟩⟩,⟨⟨Z546,Z4941,Z546,Z546⟩,⟨Z1443,(R Z5561 u93 93),Z1443,Z1443⟩,⟨(R u126 Z2393 126),Z6392,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3661,(R (R Z7297 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5204 u86 86) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R (R Z5760 u107 107) u127 127),Z1756,Z1756⟩,⟨(R Z2635 u52 52),(R Z6604 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3875,(R (R Z7645 u28 28) u99 99),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R Z7744 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z5232 u86 86) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1827 36),(R (R Z5801 u107 107) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,Z6664,Z2826,Z2826⟩⟩,⟨⟨Z288,(R Z4436 u107 107),Z288,Z288⟩,⟨(R (R Z1072 u86 86) u117 117),Z5342,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2030,(R Z6044 u80 80),Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z6831,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z453,(R Z4820 u93 93),Z453,Z453⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5477 u107 107) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2249,Z6244,Z2249,Z2249⟩,⟨Z3422,(R (R (R Z7080 u52 52) u80 80) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4975 u93 93) u117 117),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1566,(R (R Z5586 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2454,Z6460,Z2454,Z2454⟩,⟨Z3738,(R (R Z7445 u28 28) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4197 u86 86) u93 93),(R (R (R Z7764 u28 28) u52 52) u116 116),Z35⟩,⟨(R u84 Z892 84),(R Z5270 u86 86),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1899,(R (R Z5834 u117 117) u127 127),Z1899,Z1899⟩,⟨(R (R Z2872 u117 117) u127 127),Z6715,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4602 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5376,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u100 100),(R (R Z6096 u52 52) u116 116),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6854 u52 52) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z482,(R Z4867 u127 127),Z482,Z482⟩,⟨Z1374,(R (R Z5512 u93 93) u107 107),Z1374,Z1374⟩,⟨Z2287,(R Z6300 u80 80),Z2287,Z2287⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩,⟨⟨(R Z646 u93 93),(R Z5023 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 Z1620 30),Z5625,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6512,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3789,(R Z7483 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4251 u86 86) u127 127),(R (R (R Z7801 u52 52) u99 99) u116 116),(R u65 Z67 65)⟩,⟨Z943,(R Z5298 u86 86),Z943,Z943⟩,⟨Z1953,Z5960,Z1953,Z1953⟩,⟨(R Z2928 u128 128),(R Z6757 u99 99),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4706 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5410,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6142 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,(R (R Z6883 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z514,(R (R Z4923 u86 86) u93 93),Z514,Z514⟩,⟨(R u84 Z1429 84),(R Z5545 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,⟨Z3579,Z7267,Z3579,Z3579⟩⟩,⟨⟨(R Z703 u94 94),Z5054,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5651 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6568 u28 28),Z2596,Z2596⟩,⟨Z3835,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4350,(R (R (R Z7830 u52 52) u99 99) u116 116),(R Z189 u100 100)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5322,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z6004 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z6788 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4782 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),Z5432,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,Z6200,Z2196,Z2196⟩,⟨Z3355,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z551,Z4947,Z551,Z551⟩,⟨Z1461,(R Z5566 u93 93),Z1461,Z1461⟩,⟨Z2404,Z6404,Z2404,Z2404⟩,⟨Z3671,(R Z7356 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5208 u86 86) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),(R Z5773 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2661 u116 116),Z6620,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3883,Z7656,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4056 u86 86),(R (R Z7749 u28 28) u99 99),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z5237 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1836 36),(R (R Z5807 u107 107) u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2830,Z6680,Z2830,Z2830⟩⟩,⟨⟨(R Z296 u86 86),Z4514,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1077,Z5347,Z1077,Z1077⟩,⟨Z2044,Z6054,Z2044,Z2044⟩,⟨(R u57 Z3033 57),(R Z6839 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,(R (R Z4825 u93 93) u127 127),Z462,Z462⟩,⟨(R Z1337 u94 94),Z5494,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u36 Z2253 36),Z6260,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3428,(R Z7133 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z598 u80 80),(R Z4982 u107 107),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1584,Z5605,Z1584,Z1584⟩,⟨Z2472,Z6476,Z2472,Z2472⟩,⟨Z3758,(R (R Z7450 u28 28) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4203 u86 86),Z7772,(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R (R Z5277 u86 86) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u117 117),(R Z5852 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2876 u127 127),Z6723,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4622,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5381 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6110 u80 80),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6864 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z486,(R Z4874 u107 107),Z486,Z486⟩,⟨Z1389,(R Z5516 u93 93),Z1389,Z1389⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6316 u80 80),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3505,(R Z7199 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5028 u107 107) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5632,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R (R Z6526 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3806,Z7518,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4271,Z7809,(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R (R Z5302 u86 86) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1960,(R Z5972 u80 80),Z1960,Z1960⟩,⟨(R u57 Z2940 57),(R Z6764 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4742 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z5418 u93 93),Z1196,Z1196⟩,⟨(R (R Z2162 u46 46) u58 58),Z6154,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R Z6922 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z520,(R (R Z4928 u86 86) u107 107),Z520,Z520⟩,⟨Z1433,(R (R Z5551 u93 93) u107 107),Z1433,Z1433⟩,⟨(R u126 Z2377 126),Z6360,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3642,(R Z7273 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5194 u86 86) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1723 36),(R Z5723 u107 107),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2610 u116 116),Z6584,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3859,(R (R (R Z7616 u52 52) u99 99) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4379 u93 93),(R (R Z7844 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5329 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6014,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6802,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4789,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u86 86),Z5436,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2209,(R Z6208 u99 99),Z2209,Z2209⟩,⟨Z3375,(R (R (R Z7020 u52 52) u99 99) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z564,(R Z4952 u93 93),Z564,Z564⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5574 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2413,Z6420,Z2413,Z2413⟩,⟨Z3677,Z7367,Z3677,Z3677⟩⟩,⟨⟨Z762,(R (R Z5218 u86 86) u117 117),Z762,Z762⟩,⟨(R Z1764 u100 100),(R Z5782 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2665 u99 99),(R Z6632 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3923,(R Z7693 u28 28),Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R Z7735 u28 28),(R u1 Z5 1)⟩,⟨Z779,(R (R Z5225 u86 86) u93 93),Z779,Z779⟩,⟨(R u36 Z1773 36),(R Z5788 u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6642 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4405 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1034,(R Z5334 u93 93),Z1034,Z1034⟩,⟨(R u7 Z1997 7),(R (R Z6024 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6813,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4797,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5441,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨Z3385,(R (R Z7034 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z581,(R Z4966 u93 93),Z581,Z581⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5579 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2431,Z6440,Z2431,Z2431⟩,⟨Z3710,(R (R Z7390 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4094,(R Z7754 u28 28),(R u65 Z28 65)⟩,⟨Z859,(R (R Z5243 u86 86) u117 117),Z859,Z859⟩,⟨Z1879,Z5820,Z1879,Z1879⟩,⟨Z2838,(R (R Z6694 u52 52) u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z305 7),Z4562,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 Z1087 30),Z5363,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2064,Z6068,Z2064,Z2064⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6844 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z473,Z4836,Z473,Z473⟩,⟨Z1355,Z5500,Z1355,Z1355⟩,⟨(R u36 Z2259 36),Z6276,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3447,(R Z7153 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z620,Z5007,Z620,Z620⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5617 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2482,(R (R Z6488 u52 52) u116 116),Z2482,Z2482⟩,⟨Z3775,(R Z7463 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4231 u86 86),Z7791,(R u1 Z44 1)⟩,⟨Z928,(R Z5285 u86 86),Z928,Z928⟩,⟨Z1925,Z5866,Z1925,Z1925⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6740,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5389 u107 107) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z6122,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3207 126),(R (R Z6872 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z491,Z4889,Z491,Z491⟩,⟨Z1421,(R Z5532 u93 93),Z1421,Z1421⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6332 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,(R (R Z7250 u28 28) u99 99),Z3545,Z3545⟩⟩,⟨⟨Z657,Z5045,Z657,Z657⟩,⟨(R u1 Z1666 1),Z5641,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3825,(R Z7549 u99 99),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4303,(R (R Z7817 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5308 u86 86) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1966,Z5986,Z1966,Z1966⟩,⟨(R u121 Z2950 121),(R Z6780 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4750 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R Z5424 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,Z6172,Z2180,Z2180⟩,⟨Z3335,(R Z6943 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z543 u107 107),(R Z4935 u86 86),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1438 84),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2388 126),Z6380,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3653,Z7287,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z720 7),(R Z5201 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5757 u107 107) u117 117),Z1744,Z1744⟩,⟨Z2632,(R (R Z6596 u52 52) u116 116),Z2632,Z2632⟩,⟨Z3864,(R (R Z7628 u52 52) u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4006,(R Z7740 u28 28),(R u1 Z15 1)⟩,⟨Z784,(R (R Z5229 u86 86) u93 93),Z784,Z784⟩,⟨(R u36 Z1822 36),(R Z5796 u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2815 126),(R Z6652 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,Z4425,Z269,Z269⟩,⟨Z1046,(R Z5338 u93 93),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z6038,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6821,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,(R Z4812 u127 127),Z436,Z436⟩,⟨(R Z1282 u93 93),Z5471,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2246,(R Z6234 u80 80),Z2246,Z2246⟩,⟨Z3412,(R Z7058 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z588,(R Z4971 u93 93),Z588,Z588⟩,⟨Z1555,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1555,Z1555⟩,⟨(R Z2451 u127 127),Z6450,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3722,(R (R (R Z7432 u52 52) u80 80) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R Z7760 u28 28),(R u65 Z32 65)⟩,⟨(R Z886 u20 20),(R Z5261 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1894,Z5829,Z1894,Z1894⟩,⟨Z2850,Z6708,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z317 7),(R Z4590 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5372 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,Z6084,Z2076,Z2076⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6848,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z479,Z4863,Z479,Z479⟩,⟨(R Z1365 u28 28),(R Z5508 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,Z6292,Z2280,Z2280⟩,⟨Z3472,(R (R Z7165 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z626,Z5018,Z626,Z626⟩,⟨(R u30 Z1608 30),(R (R Z5621 u107 107) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6504,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3782,(R (R Z7470 u80 80) u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4243 u86 86),(R Z7798 u99 99),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z5293 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5872 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2920,Z6745,Z2920,Z2920⟩⟩,⟨⟨Z334,Z4666,Z334,Z334⟩,⟨(R u71 Z1171 71),Z5406,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6134,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6878,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z499,(R Z4899 u117 117),Z499,Z499⟩,⟨Z1426,(R (R Z5538 u93 93) u117 117),Z1426,Z1426⟩,⟨Z2334,(R (R (R Z6342 u52 52) u80 80) u116 116),Z2334,Z2334⟩,⟨Z3550,(R Z7256 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5051 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5646 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6560 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3829,(R Z7592 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,Z4330,(R (R (R Z7825 u52 52) u99 99) u116 116),Z141⟩,⟨(R u84 Z1008 84),(R (R Z5312 u86 86) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1975,Z5996,Z1975,Z1975⟩,⟨(R u121 Z2955 121),(R Z6785 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4775 u86 86) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),(R Z5428 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2187,Z6188,Z2187,Z2187⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩,⟨⟨Z547,Z4942,Z547,Z547⟩,⟨(R u30 Z1449 30),(R (R Z5562 u93 93) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2394 126),(R (R Z6394 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3663,(R Z7299 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R Z5205 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R Z5770 u117 117),Z1757,Z1757⟩,⟨(R Z2637 u52 52),Z6612,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3880,(R Z7646 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z5233 u86 86) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1829 36),(R Z5802 u107 107),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2827,(R (R Z6666 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨Z291,Z4437,Z291,Z291⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),Z5344,(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨(R u36 Z2036 36),Z6046,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3030 57),Z6833,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z456,(R (R Z4822 u93 93) u117 117),Z456,Z456⟩,⟨Z1322,(R (R Z5480 u107 107) u127 127),Z1322,Z1322⟩,⟨(R u36 Z2250 36),Z6248,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3424,(R Z7128 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z595 u80 80),(R Z4976 u93 93),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1568,(R Z5599 u107 107),Z1568,Z1568⟩,⟨Z2459,Z6464,Z2459,Z2459⟩,⟨Z3739,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4199 u86 86) u93 93),(R Z7765 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5271 u86 86),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1902,(R Z5836 u127 127),Z1902,Z1902⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6716 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4603 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z6100,Z2080,Z2080⟩,⟨(R (R Z3119 u116 116) u128 128),Z6857,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z483,(R Z4868 u107 107),Z483,Z483⟩,⟨Z1379,(R Z5513 u93 93),Z1379,Z1379⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6304 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3500,Z7185,Z3500,Z3500⟩⟩,⟨⟨Z647,(R Z5024 u107 107),Z647,Z647⟩,⟨Z1637,Z5626,Z1637,Z1637⟩,⟨Z2507,Z6516,Z2507,Z2507⟩,⟨Z3801,(R (R (R Z7484 u52 52) u80 80) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4252 u86 86) u127 127),Z7803,(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R (R Z5299 u86 86) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1954,Z5964,Z1954,Z1954⟩,⟨(R (R Z2929 u116 116) u128 128),Z6760,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4716 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,(R Z5411 u127 127),Z1177,Z1177⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6144 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z515,(R Z4924 u86 86),Z515,Z515⟩,⟨Z1430,(R (R Z5547 u93 93) u117 117),Z1430,Z1430⟩,⟨Z2345,Z6354,Z2345,Z2345⟩,⟨Z3609,Z7268,Z3609,Z3609⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5055 u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1706 u99 99),(R Z5652 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2605,Z6572,Z2605,Z2605⟩,⟨Z3837,Z7602,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z194,(R Z4369 u93 93),(R (R (R Z7832 u52 52) u99 99) u116 116),Z194⟩,⟨(R (R u84 Z1019 84) u116 116),Z5324,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6006,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),(R Z6789 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4783 u86 86) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),Z5433,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨Z3357,(R Z7000 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z553,Z4949,Z553,Z553⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5570 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2407,Z6408,Z2407,Z2407⟩,⟨Z3672,(R Z7357 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z749 71),(R Z5209 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1761 u100 100),Z5777,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6622 u52 52) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3884,(R (R Z7665 u52 52) u116 116),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R (R Z7750 u28 28) u99 99),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R Z5238 u86 86) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z5810 u107 107) u127 127),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2831,(R (R Z6682 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R Z297 u86 86),Z4530,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u30 Z1078 30),(R Z5348 u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2047 36),Z6056,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3034 57),(R Z6840 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z467,Z4828,Z467,Z467⟩,⟨Z1338,(R Z5495 u117 117),Z1338,Z1338⟩,⟨Z2254,Z6264,Z2254,Z2254⟩,⟨Z3441,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z599,Z4983,Z599,Z599⟩,⟨Z1585,(R Z5608 u107 107),Z1585,Z1585⟩,⟨(R (R Z2475 u46 46) u64 64),Z6478,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3759,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4215 u86 86),(R (R Z7774 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R (R Z5279 u86 86) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u117 117),(R Z5862 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6725,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4624,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5383 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z6112 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z6865 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z487,(R (R Z4875 u107 107) u127 127),Z487,Z487⟩,⟨Z1390,(R (R Z5517 u93 93) u117 117),Z1390,Z1390⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6320 u80 80),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3506,Z7224,Z3506,Z3506⟩⟩,⟨⟨Z652,Z5031,Z652,Z652⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5635,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2524 57),(R (R Z6528 u52 52) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3808,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z88,(R Z4278 u107 107),(R (R Z7810 u52 52) u116 116),Z88⟩,⟨Z969,(R (R Z5303 u86 86) u117 117),Z969,Z969⟩,⟨Z1961,Z5976,Z1961,Z1961⟩,⟨(R u57 Z2945 57),(R Z6769 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4745,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z5420 u93 93),Z1197,Z1197⟩,⟨Z2166,Z6160,Z2166,Z2166⟩,⟨Z3324,Z6924,Z3324,Z3324⟩⟩,⟨⟨Z522,(R Z4931 u86 86),Z522,Z522⟩,⟨(R u84 Z1434 84),(R (R Z5552 u93 93) u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2380 126),(R Z6364 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3644,(R Z7274 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z713 7),(R Z5195 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1724 36),Z5736,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2611,Z6586,Z2611,Z2611⟩,⟨Z3860,Z7618,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4390 u93 93),(R (R Z7846 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5330 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6016,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4790 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5437,Z1235,Z1235⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨Z3376,(R (R Z7025 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z574,Z4953,Z574,Z574⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5575 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2423,(R Z6424 u99 99),Z2423,Z2423⟩,⟨Z3689,Z7372,Z3689,Z3689⟩⟩,⟨⟨Z771,(R Z5219 u86 86),Z771,Z771⟩,⟨(R u36 Z1767 36),(R Z5783 u117 117),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2731,(R Z6634 u99 99),Z2731,Z2731⟩,⟨Z3931,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R Z7737 u28 28),(R u1 Z6 1)⟩,⟨Z780,(R (R (R Z5226 u86 86) u93 93) u107 107),Z780,Z780⟩,⟨Z1791,(R (R Z5792 u107 107) u117 117),Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6644 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R (R Z4407 u93 93) u117 117),Z247,Z247⟩,⟨Z1038,(R Z5335 u93 93),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z6028,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6815,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4798 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5460 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,(R (R Z6226 u52 52) u116 116),Z2243,Z2243⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z582,(R Z4968 u93 93),Z582,Z582⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5580 u93 93) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6442 u52 52) u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3712,Z7392,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4104,(R Z7755 u28 28),(R u65 Z29 65)⟩,⟨Z864,(R Z5244 u86 86),Z864,Z864⟩,⟨Z1885,Z5821,Z1885,Z1885⟩,⟨Z2839,(R (R Z6696 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z306 7),Z4566,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5367,Z1088,Z1088⟩,⟨Z2070,(R Z6074 u99 99),Z2070,Z2070⟩,⟨Z3071,(R Z6845 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z476,(R Z4837 u127 127),Z476,Z476⟩,⟨Z1358,(R Z5502 u127 127),Z1358,Z1358⟩,⟨(R u36 Z2260 36),Z6280,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3469,(R Z7154 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z621,Z5010,Z621,Z621⟩,⟨(R Z1604 u127 127),(R Z5618 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2485,Z6492,Z2485,Z2485⟩,⟨Z3776,(R Z7465 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4236 u86 86),(R (R Z7792 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z932,(R Z5287 u86 86),Z932,Z932⟩,⟨Z1928,(R Z5868 u127 127),Z1928,Z1928⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6741 u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4646 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z5401,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z6124,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6874,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z492,Z4891,Z492,Z492⟩,⟨(R u84 Z1422 84),(R (R Z5533 u93 93) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6334 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,(R Z7252 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z663,(R Z5047 u117 117),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5642 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6548 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3826,(R (R (R Z7550 u52 52) u99 99) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4306,(R (R (R Z7821 u52 52) u99 99) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R (R (R Z5309 u86 86) u117 117) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,Z5988,Z1969,Z1969⟩,⟨(R u121 Z2951 121),(R Z6782 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4768 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,(R Z5425 u93 93),Z1206,Z1206⟩,⟨Z2183,(R Z6176 u80 80),Z2183,Z2183⟩,⟨Z3337,(R (R (R Z6944 u52 52) u80 80) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4936 u86 86) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1439,(R Z5559 u93 93),Z1439,Z1439⟩,⟨(R u126 Z2390 126),Z6384,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3656,(R (R Z7288 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z722 7),(R Z5202 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5758 u107 107),Z1746,Z1746⟩,⟨Z2633,Z6600,Z2633,Z2633⟩,⟨Z3866,(R (R Z7630 u52 52) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4014 u107 107),(R (R Z7741 u28 28) u99 99),(R u1 Z16 1)⟩,⟨Z811,(R (R Z5230 u86 86) u93 93),Z811,Z811⟩,⟨(R u36 Z1823 36),(R Z5799 u107 107),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2821 u86 86) u117 117),Z6656,(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩⟩,⟨⟨Z270,Z4427,Z270,Z270⟩,⟨Z1047,(R (R Z5339 u93 93) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z6040,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6823,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R Z4813 u93 93),Z440,Z440⟩,⟨Z1288,(R Z5472 u127 127),Z1288,Z1288⟩,⟨(R u36 Z2247 36),(R Z6236 u80 80),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3413,(R (R Z7072 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z592,(R Z4972 u93 93),Z592,Z592⟩,⟨Z1557,(R Z5584 u93 93),Z1557,Z1557⟩,⟨(R (R Z2452 u107 107) u127 127),Z6452,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3733,(R (R (R Z7442 u52 52) u80 80) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4191 u86 86),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R Z888 u20 20),(R (R Z5267 u86 86) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1895,(R Z5831 u127 127),Z1895,Z1895⟩,⟨Z2857,(R (R Z6710 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z318 71),(R Z4594 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5373 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u100 100),Z6092,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6851,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z480,Z4865,Z480,Z480⟩,⟨Z1372,(R Z5510 u93 93),Z1372,Z1372⟩,⟨Z2281,(R Z6294 u80 80),Z2281,Z2281⟩,⟨Z3489,(R (R Z7168 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z629,Z5019,Z629,Z629⟩,⟨(R u30 Z1609 30),(R Z5622 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6506 u99 99),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3784,(R (R (R (R Z7472 u52 52) u80 80) u99 99) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4247 u86 86),(R Z7799 u99 99),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R Z5296 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5956,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z6746 u52 52) u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4668,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5407 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),Z6136,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6879 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R Z4921 u86 86),Z503,Z503⟩,⟨Z1427,(R Z5539 u93 93),Z1427,Z1427⟩,⟨Z2336,(R (R (R Z6344 u52 52) u80 80) u116 116),Z2336,Z2336⟩,⟨Z3564,Z7262,Z3564,Z3564⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5052 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),(R Z5647 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z6562 u28 28) u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3830,(R Z7593 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4334 u107 107),(R Z7827 u99 99),(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5313 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1976,Z5998,Z1976,Z1976⟩,⟨(R u121 Z2956 121),(R (R Z6786 u80 80) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4777 u86 86),Z387,Z387⟩,⟨(R u84 Z1215 84),(R Z5429 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2188,Z6192,Z2188,Z2188⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z548,(R Z4943 u107 107),Z548,Z548⟩,⟨(R u30 Z1450 30),(R Z5563 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2401,(R (R Z6396 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3666,(R Z7354 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z745 71),(R Z5206 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z5771,Z1758,Z1758⟩,⟨Z2657,Z6614,Z2657,Z2657⟩,⟨Z3881,(R Z7648 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R Z7747 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5234 u86 86) u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1831 36),(R Z5804 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2828,(R (R Z6668 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R Z294 u86 86),Z4450,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z5345,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨(R u36 Z2041 36),Z6048,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3031 57),Z6834,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,(R Z4823 u93 93),Z459,Z459⟩,⟨Z1328,(R Z5487 u127 127),Z1328,Z1328⟩,⟨(R u36 Z2251 36),Z6252,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3425,(R (R Z7130 u28 28) u99 99),Z3425,Z3425⟩⟩,⟨⟨Z596,(R Z4977 u93 93),Z596,Z596⟩,⟨Z1574,Z5601,Z1574,Z1574⟩,⟨Z2461,(R Z6468 u99 99),Z2461,Z2461⟩,⟨Z3754,(R (R Z7448 u28 28) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4200 u86 86) u93 93),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z899,(R Z5275 u86 86),Z899,Z899⟩,⟨Z1908,Z5841,Z1908,Z1908⟩,⟨(R Z2874 u117 117),Z6718,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4614 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z5379,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u100 100),Z6104,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3120 u128 128),Z6860,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z484,(R Z4869 u107 107),Z484,Z484⟩,⟨Z1384,(R Z5514 u93 93),Z1384,Z1384⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6308 u80 80),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3501,(R (R Z7192 u28 28) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z649 u93 93),(R Z5026 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5629,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2509 57),Z6518,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3803,(R (R (R Z7486 u52 52) u80 80) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4259 u93 93),(R (R Z7806 u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R Z5300 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1955,Z5968,Z1955,Z1955⟩,⟨(R (R Z2930 u116 116) u128 128),Z6761,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4734 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5416 u127 127),Z1182,Z1182⟩,⟨(R Z2160 u58 58),Z6148,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3320,(R (R Z6899 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z518,(R Z4926 u86 86),Z518,Z518⟩,⟨(R u84 Z1431 84),(R Z5549 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2346,Z6356,Z2346,Z2346⟩,⟨Z3610,Z7269,Z3610,Z3610⟩⟩,⟨⟨Z705,(R Z5056 u127 127),Z705,Z705⟩,⟨Z1712,(R Z5713 u117 117),Z1712,Z1712⟩,⟨(R Z2607 u116 116),(R Z6576 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3854,Z7607,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4371 u93 93),(R (R Z7835 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5326 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6008,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),(R Z6790 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4785 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1227 84),(R Z5434 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2200,Z6204,Z2200,Z2200⟩,⟨Z3372,(R (R Z7014 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z555,Z4950,Z555,Z555⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5571 u93 93) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2408,(R Z6412 u28 28),Z2408,Z2408⟩,⟨Z3674,(R Z7358 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5213 u86 86) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),(R Z5779 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z6624 u52 52) u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3885,(R (R (R Z7671 u52 52) u99 99) u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4068 u93 93),(R (R Z7751 u28 28) u99 99),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z5240 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5815 u107 107) u127 127),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2833,(R (R Z6684 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R Z298 u86 86),Z4542,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1079,Z5349,Z1079,Z1079⟩,⟨Z2054,Z6058,Z2054,Z2054⟩,⟨(R u121 Z3046 121),(R (R Z6841 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z469,(R Z4829 u107 107),Z469,Z469⟩,⟨(R Z1339 u94 94),Z5497,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2256 36),(R Z6266 u99 99),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3443,(R Z7145 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z609,(R Z4987 u117 117),Z609,Z609⟩,⟨(R Z1600 u93 93),Z5610,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6480,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3760,(R (R Z7452 u28 28) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4219 u86 86) u107 107),(R (R (R Z7780 u52 52) u99 99) u116 116),(R u1 Z41 1)⟩,⟨Z910,(R (R Z5282 u86 86) u107 107),Z910,Z910⟩,⟨(R Z1922 u117 117),(R Z5863 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2878,Z6728,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),Z4630,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5384 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6866 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z488,Z4876,Z488,Z488⟩,⟨Z1391,(R Z5518 u93 93),Z1391,Z1391⟩,⟨(R Z2294 u100 100),(R (R Z6322 u80 80) u99 99),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3519,(R Z7228 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z653,Z5034,Z653,Z653⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5636,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6532,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3821,(R Z7539 u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4286,Z7812,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z5304 u86 86),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1962,Z5978,Z1962,Z1962⟩,⟨(R u57 Z2947 57),Z6771,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4746,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R Z5421 u93 93),Z1198,Z1198⟩,⟨Z2173,(R (R Z6162 u52 52) u116 116),Z2173,Z2173⟩,⟨Z3325,(R Z6935 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z531,(R Z4932 u86 86),Z531,Z531⟩,⟨(R u84 Z1435 84),(R (R Z5553 u93 93) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2382 126),Z6368,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,(R Z7275 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z714 7),(R Z5197 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1726 36),Z5741,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2612 u116 116),Z6588,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3861,Z7624,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4392 u93 93),(R (R Z7849 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,(R (R Z5331 u93 93) u107 107),Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z6018,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z6807,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4792,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5438,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6216,Z2212,Z2212⟩,⟨Z3378,(R (R Z7029 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z575,(R Z4957 u107 107),Z575,Z575⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5576 u93 93) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2425,Z6428,Z2425,Z2425⟩,⟨Z3696,(R (R Z7375 u52 52) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z774,(R (R Z5221 u86 86) u127 127),Z774,Z774⟩,⟨(R u36 Z1768 36),(R Z5784 u117 117),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2735,(R Z6636 u99 99),Z2735,Z2735⟩,⟨Z3935,(R (R Z7725 u52 52) u116 116),Z3935,Z3935⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3994 u93 93),(R Z7738 u28 28),(R u1 Z11 1)⟩,⟨Z782,(R (R Z5227 u86 86) u93 93),Z782,Z782⟩,⟨(R u36 Z1819 36),(R Z5794 u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2809 126),(R (R (R Z6646 u52 52) u99 99) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z267,(R Z4414 u93 93),Z267,Z267⟩,⟨Z1041,(R (R Z5336 u93 93) u117 117),Z1041,Z1041⟩,⟨(R u71 Z2012 71),Z6032,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R (R Z6816 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4799 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5463 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2244 36),(R (R Z6228 u52 52) u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3388,Z7049,Z3388,Z3388⟩⟩,⟨⟨Z586,(R Z4969 u93 93),Z586,Z586⟩,⟨Z1553,(R (R Z5581 u93 93) u117 117),Z1553,Z1553⟩,⟨(R Z2449 u107 107),(R (R Z6444 u52 52) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3713,(R (R (R Z7409 u52 52) u80 80) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u117 117),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z873,(R Z5245 u86 86),Z873,Z873⟩,⟨Z1888,(R Z5822 u127 127),Z1888,Z1888⟩,⟨Z2840,Z6698,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z314 7),Z4582,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1090 30),Z5368,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2071,(R Z6076 u99 99),Z2071,Z2071⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z477,Z4857,Z477,Z477⟩,⟨(R Z1363 u28 28),(R Z5503 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,Z6284,Z2261,Z2261⟩,⟨Z3470,(R (R (R Z7156 u52 52) u99 99) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z623,(R Z5011 u127 127),Z623,Z623⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5619 u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2491,(R Z6496 u28 28),Z2491,Z2491⟩,⟨Z3778,(R (R (R Z7466 u52 52) u80 80) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4239 u86 86) u117 117),Z7793,(R u65 Z62 65)⟩,⟨Z935,(R (R Z5288 u86 86) u117 117),Z935,Z935⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5869 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6743,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4648 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5402 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z6875,Z3231,Z3231⟩⟩,⟨⟨Z493,(R Z4894 u117 117),Z493,Z493⟩,⟨Z1423,(R Z5534 u93 93),Z1423,Z1423⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6336 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,(R Z7253 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u30 Z664 30),Z5048,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1674 1),(R Z5643 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,(R Z6552 u28 28),Z2560,Z2560⟩,⟨Z3827,(R (R Z7559 u52 52) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4311 u127 127),(R Z7823 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5310 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1971,(R Z5990 u28 28),Z1971,Z1971⟩,⟨(R u121 Z2952 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4770 u86 86) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),(R Z5426 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2185,Z6180,Z2185,Z2185⟩,⟨Z3339,Z6955,Z3339,Z3339⟩⟩,⟨⟨(R Z545 u107 107),(R Z4938 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1440 84),(R Z5560 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2391 126),Z6386,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3658,(R (R Z7290 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z723 7),(R Z5203 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z5759 u107 107),Z1755,Z1755⟩,⟨(R Z2634 u52 52),(R Z6602 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3868,Z7639,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4022,(R Z7743 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5231 u86 86) u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1825 36),(R Z5800 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2825,Z6660,Z2825,Z2825⟩⟩,⟨⟨Z284,(R Z4434 u107 107),Z284,Z284⟩,⟨Z1049,Z5341,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z6042 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R (R Z6827 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z452,(R (R Z4817 u93 93) u107 107),Z452,Z452⟩,⟨(R u30 Z1305 30),(R Z5473 u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2248,Z6240,Z2248,Z2248⟩,⟨Z3415,(R Z7078 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R Z593 u80 80),(R Z4973 u93 93),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1560,(R (R Z5585 u93 93) u127 127),Z1560,Z1560⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6456 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3735,(R (R Z7444 u28 28) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4192 u86 86),(R Z7763 u28 28),(R u65 Z34 65)⟩,⟨Z889,(R (R Z5268 u86 86) u107 107),Z889,Z889⟩,⟨Z1897,(R Z5832 u117 117),Z1897,Z1897⟩,⟨Z2858,(R (R Z6712 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z319 71),(R Z4595 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5375,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),(R (R Z6094 u52 52) u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3107,Z6853,Z3107,Z3107⟩⟩,⟨⟨Z481,Z4866,Z481,Z481⟩,⟨Z1373,(R Z5511 u93 93),Z1373,Z1373⟩,⟨Z2284,(R Z6296 u80 80),Z2284,Z2284⟩,⟨Z3495,(R (R Z7170 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z632,(R Z5020 u127 127),Z632,Z632⟩,⟨Z1614,(R (R Z5624 u107 107) u127 127),Z1614,Z1614⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6508 u99 99),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3786,(R (R (R Z7481 u52 52) u80 80) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4248 u86 86),(R Z7800 u99 99),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R (R Z5297 u86 86) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,Z5958,Z1951,Z1951⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6754 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4695 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5409,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨Z3317,(R (R Z6881 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z509,(R Z4922 u86 86),Z509,Z509⟩,⟨(R u84 Z1428 84),(R Z5540 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2342,(R Z6348 u80 80),Z2342,Z2342⟩,⟨Z3572,(R Z7265 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5053 u117 117) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5649 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z6564 u28 28) u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3833,(R Z7594 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4342,(R (R (R Z7828 u52 52) u99 99) u116 116),(R u84 Z181 84)⟩,⟨(R u84 Z1013 84),(R Z5318 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1977,(R Z6002 u99 99),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6787 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4778 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R (R Z5430 u93 93) u127 127),Z1217,Z1217⟩,⟨Z2194,(R Z6196 u28 28),Z2194,Z2194⟩,⟨Z3353,(R Z6997 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z550,Z4945,Z550,Z550⟩,⟨(R u30 Z1455 30),(R (R Z5565 u93 93) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2402,Z6400,Z2402,Z2402⟩,⟨Z3670,(R (R Z7355 u28 28) u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5207 u86 86) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u100 100),Z5772,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6616,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3882,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u127 127),(R (R Z7748 u28 28) u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5236 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1833 36),(R Z5805 u107 107),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2829,Z6672,Z2829,Z2829⟩⟩,⟨⟨Z295,(R Z4467 u127 127),Z295,Z295⟩,⟨(R (R Z1075 u93 93) u117 117),Z5346,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u36 Z2042 36),Z6052,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3032 57),(R (R Z6837 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z461,(R Z4824 u93 93),Z461,Z461⟩,⟨(R Z1336 u94 94),(R Z5493 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2252,(R Z6256 u28 28),Z2252,Z2252⟩,⟨Z3427,(R Z7132 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4978 u93 93) u127 127),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1577,Z5602,Z1577,Z1577⟩,⟨Z2463,Z6472,Z2463,Z2463⟩,⟨Z3756,(R (R Z7449 u28 28) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4201 u86 86),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R (R Z5276 u86 86) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,(R Z5846 u127 127),Z1919,Z1919⟩,⟨(R (R Z2875 u117 117) u127 127),Z6720,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4618 u107 107) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z5380,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u100 100),Z6108,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6861 u52 52) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z485,(R Z4873 u107 107),Z485,Z485⟩,⟨Z1388,(R Z5515 u93 93),Z1388,Z1388⟩,⟨(R Z2291 u107 107),(R (R Z6312 u28 28) u80 80),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3503,(R Z7198 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z650 u93 93),(R Z5027 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5631 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6524,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3805,Z7508,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4260 u93 93),Z7808,(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R Z5301 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,(R Z5970 u80 80),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R (R Z6762 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4737 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,(R Z5417 u127 127),Z1184,Z1184⟩,⟨(R (R Z2161 u46 46) u58 58),Z6152,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,(R Z6907 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z519,(R Z4927 u86 86),Z519,Z519⟩,⟨Z1432,(R (R Z5550 u93 93) u127 127),Z1432,Z1432⟩,⟨Z2347,Z6358,Z2347,Z2347⟩,⟨Z3613,(R (R Z7270 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),(R Z5193 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1715 36),Z5715,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2608 u116 116),Z6580,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3858,(R Z7613 u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4378 u93 93),(R (R Z7838 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5327 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6012,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R (R (R Z6791 u52 52) u80 80) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4786,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1228,Z5435,Z1228,Z1228⟩,⟨Z2207,(R Z6206 u99 99),Z2207,Z2207⟩,⟨Z3373,(R Z7018 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z557,(R Z4951 u127 127),Z557,Z557⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5573 u93 93) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2411,Z6416,Z2411,Z2411⟩,⟨Z3675,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z754 u80 80),(R Z5216 u86 86),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1763,Z5780,Z1763,Z1763⟩,⟨(R (R Z2664 u99 99) u116 116),Z6628,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3895,Z7682,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4086 u107 107),(R (R (R (R Z7752 u28 28) u52 52) u99 99) u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z5241 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z5816 u107 107) u127 127),Z1871,Z1871⟩,⟨Z2834,Z6688,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z303 7),Z4548,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u30 Z1081 30),Z5350,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2058,Z6060,Z2058,Z2058⟩,⟨(R u121 Z3048 121),(R Z6842 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z470,Z4833,Z470,Z470⟩,⟨(R Z1340 u94 94),(R Z5498 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u36 Z2257 36),(R Z6268 u99 99),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3445,Z7148,Z3445,Z3445⟩⟩,⟨⟨Z615,(R Z4990 u127 127),Z615,Z615⟩,⟨(R (R Z1601 u93 93) u127 127),Z5615,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6484,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3762,(R (R (R Z7459 u52 52) u80 80) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4224 u86 86),Z7783,(R u1 Z42 1)⟩,⟨(R Z915 u86 86),(R (R Z5283 u86 86) u107 107),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1923 u117 117),(R Z5864 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2888,(R (R Z6729 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),Z4632,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5385 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6116,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R (R (R Z6867 u52 52) u99 99) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z489,(R Z4882 u127 127),Z489,Z489⟩,⟨Z1392,(R Z5519 u93 93),Z1392,Z1392⟩,⟨Z2295,(R (R Z6324 u80 80) u99 99),Z2295,Z2295⟩,⟨Z3521,(R Z7248 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z654,(R Z5035 u127 127),Z654,Z654⟩,⟨Z1659,(R Z5637 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z6536 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3823,Z7541,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4291,(R (R Z7813 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5306 u86 86) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1963,Z5980,Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6774,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4748,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,(R (R Z5422 u93 93) u107 107),Z1202,Z1202⟩,⟨Z2175,(R (R Z6164 u52 52) u116 116),Z2175,Z2175⟩,⟨Z3326,(R (R Z6936 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z540,(R (R Z4933 u86 86) u117 117),Z540,Z540⟩,⟨Z1436,(R (R Z5554 u93 93) u107 107),Z1436,Z1436⟩,⟨(R u126 Z2384 126),Z6372,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,(R (R (R Z7276 u52 52) u99 99) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z716 7),(R Z5198 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5748 u117 117),Z1729,Z1729⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,⟨Z3862,(R (R Z7625 u52 52) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1027,(R Z5332 u93 93),Z1027,Z1027⟩,⟨(R u7 Z1995 7),Z6020,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6810,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4794,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5439 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z6218,Z2213,Z2213⟩,⟨Z3382,Z7031,Z3382,Z3382⟩⟩,⟨⟨Z576,Z4963,Z576,Z576⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5577 u93 93) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2427,Z6432,Z2427,Z2427⟩,⟨Z3707,(R Z7379 u99 99),Z3707,Z3707⟩⟩,⟨⟨Z775,(R (R Z5222 u86 86) u93 93),Z775,Z775⟩,⟨(R u36 Z1770 36),(R (R Z5785 u117 117) u127 127),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6638 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3939 u107 107),Z7727,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31052 ok31052)
