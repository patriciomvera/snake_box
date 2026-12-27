import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s16274 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 9150485886046581620800) (lf 548871) (lf 548871)) (lf 48933703852103) (lf 3391803) (lf 100062672109608)) (node (node (lf 14564139157) (lf 125358957035620) (lf 14564139157) (lf 14564139157)) (lf 122610245001371) (lf 15033663499) (lf 819749695953223724)) (node (node (lf 1400875) (lf 1130514567479771162) (lf 1400875) (lf 1400875)) (lf 13355938164155175485482) (lf 10469408808) (lf 116561654906932)) (node (lf 9224227824150620029098) (lf 2089211) (lf 1117002669220626504) (lf 123159530881078))) (node (node (node (lf 10000375941) (lf 1026940574693621824) (lf 10000375941) (lf 10000375941)) (lf 118760746303684) (lf 3318163) (lf 1144019866924613672)) (node (node (lf 720662262378037388) (lf 1144040763417411686) (lf 720662262378037388) (lf 720662262378037388)) (lf 15101264032) (lf 123156845395979) (lf 9150485875051465343020)) (node (node (lf 1400999) (lf 828755800259641370) (lf 1400999) (lf 1400999)) (lf 1933488) (lf 123156846313516) (lf 14630436916)) (node (lf 106115691405495) (lf 1148555359906676926) (lf 125358956576868) (lf 1144037462869262390))) (node (node (node (lf 1155085) (lf 1026937276695609416) (lf 1155085) (lf 1155085)) (lf 7449862223) (lf 3285391) (lf 14630436904)) (node (node (lf 11208532131) (lf 125359359737956) (lf 11208532131) (lf 11208532131)) (lf 1603336999258325028) (lf 1116994970222805003) (lf 1117012565899018284)) (node (node (lf 3959873587) (lf 891817186803892286) (lf 3959873587) (lf 3959873587)) (lf 1859763) (lf 139648446742580) (lf 139653010145332)) (node (lf 5570601027) (lf 3326223) (lf 139648446742634) (lf 8412616119798322495546))) (node (node (node (lf 1220629) (lf 1035951073020133448) (lf 1220629) (lf 1220629)) (lf 1098995421161226388) (lf 3416479) (lf 1144039658134208552)) (node (node (lf 94569074278532) (lf 1144039664711090276) (lf 94569074278532) (lf 94569074278532)) (lf 1108016365720617126) (lf 14630600715) (lf 119858981683252)) (node (lf 11437512780695877238806) (lf 7986667575) (lf 1116994972639232058) (lf 7379562420672666271798)) (node (lf 954873085387358340) (lf 3522861) (lf 105557411659816) (lf 1026943872825851962)))) (node (node (node (node (lf 1597573) (lf 123159530963008) (lf 1597573) (lf 1597573)) (lf 48933166964745) (lf 3375425) (lf 116560715268136)) (node (node (lf 14564139145) (lf 139652608196734) (lf 14564139145) (lf 14564139145)) (lf 1126020317460381850) (lf 10469851147) (lf 954865387127128108)) (node (node (lf 102266125508770) (lf 7305793433487435923464) (lf 102266125508770) (lf 102266125508770)) (lf 1957999) (lf 10469687336) (lf 1035937872303685684)) (node (lf 12953559227) (lf 2007277) (lf 125358553923684) (lf 1144030865799495734))) (node (node (node (lf 13221666949) (lf 123158188081216) (lf 13221666949) (lf 13221666949)) (lf 1663051) (lf 3457381) (lf 1026930672914726952)) (node (node (lf 846764701413179532) (lf 125358956118102) (lf 846764701413179532) (lf 846764701413179532)) (lf 7181492323) (lf 94565113888779) (lf 1026937274816561196)) (node (node (lf 1958055) (lf 855785095276511268) (lf 1958055) (lf 1958055)) (lf 679987) (lf 1144008873822109740) (lf 7114244148)) (node (lf 17114325179) (lf 3260675) (lf 125359359230052) (lf 9371972910223507357750))) (node (node (node (lf 11543879812) (lf 1144030867007455304) (lf 11543879812) (lf 11543879812)) (lf 5839151123) (lf 3359091) (lf 125358956118056)) (node (node (lf 15235080355) (lf 139653010899070) (lf 15235080355) (lf 15235080355)) (lf 9003074083391570215076) (lf 105560230330379) (lf 1117015864433901612)) (node (node (lf 12550824099) (lf 972885277557784644) (lf 12550824099) (lf 12550824099)) (lf 2007269) (lf 119858982518838) (lf 1144039658134208564)) (node (lf 13624729795) (lf 3227927) (lf 837764092583575592) (lf 9371846811632964010042))) (node (node (node (lf 14295474325) (lf 8486529204579442917448) (lf 14295474325) (lf 14295474325)) (lf 1777753) (lf 3441023) (lf 139646433312808)) (node (node (lf 125355869642884) (lf 139653010145386) (lf 125355869642884) (lf 125355869642884)) (lf 57731273498665) (lf 15033253899) (lf 900822184887795764)) (node (lf 9076653868811560468630) (lf 17114783975) (lf 123158188490816) (lf 1008911881861595190)) (node (lf 56630687899719) (lf 3326257) (lf 15032811560) (lf 1144037463137697850)))) (node (node (node (node (lf 106663500726404) (lf 1117009268706312256) (lf 106663500726404) (lf 106663500726404)) (lf 44535120437257) (lf 3547567) (lf 1144016568389681192)) (node (node (lf 120407060603027) (lf 136354475966584) (lf 120407060603027) (lf 120407060603027)) (lf 140202833862875) (lf 105557411561483) (lf 954868685662060588)) (node (node (lf 1351106279510458404) (lf 891787498379329544) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1648378493627318350) (lf 126454307012648) (lf 14227783732)) (node (lf 12953559197) (lf 2089087) (lf 139652205084798) (lf 1144014369366655030))) (node (node (node (lf 319495) (lf 9150611986836148224064) (lf 319495) (lf 319495)) (lf 14631395522) (lf 3424615) (lf 1144024264971190312)) (node (node (lf 1318945) (lf 126458870415446) (lf 1318945) (lf 1318945)) (lf 15504007363) (lf 125351036878859) (lf 119858310856748)) (node (node (lf 35737416605713) (lf 90166933454884) (lf 35737416605713) (lf 35737416605713)) (lf 2007251) (lf 14228357172) (lf 126458467762228)) (node (lf 175926223028272) (lf 3383707) (lf 139653010391166) (lf 864793388808405050))) (node (node (node (lf 3288604689) (lf 109958277021768) (lf 3288604689) (lf 3288604689)) (lf 14295916691) (lf 3375481) (lf 125359358771240)) (node (node (lf 29140078370853) (lf 1144039664308437092) (lf 29140078370853) (lf 29140078370853)) (lf 61029942616103) (lf 126458065109003) (lf 9150611975841031946284)) (node (node (lf 169328347856916) (lf 108858631127110) (lf 169328347856916) (lf 169328347856916)) (lf 8121147495) (lf 100066027978806) (lf 139646433312820)) (node (lf 15235375299) (lf 3309863) (lf 119858310512680) (lf 116560715661370))) (node (node (node (lf 10256777031044682629126) (lf 1117002666804592712) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 15101272277) (lf 94568469331979) (lf 900814488306352172)) (node (node (lf 56628540137507) (lf 9372063007504822370404) (lf 56628540137507) (lf 56628540137507)) (lf 66527500738633) (lf 125351439925259) (lf 1026922976333217844)) (node (lf 16711688377) (lf 1693419988264484952) (lf 1144019868938387520) (lf 954873084379725878)) (node (lf 126457260597442) (lf 3473717) (lf 136347495333928) (lf 9150620990736868098106)))) (node (node (node (node (lf 4630814725) (lf 105560230510656) (lf 4630814725) (lf 4630814725)) (lf 57730333810761) (lf 3391821) (lf 119859652853800)) (node (node (lf 119859250954395) (lf 1117018066141511780) (lf 119859250954395) (lf 119859250954395)) (lf 123710025179297) (lf 125351036780551) (lf 954873083708637228)) (node (node (lf 8707709976289488486564) (lf 74773770665992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1949932) (lf 94568469397548) (lf 126458065109044)) (node (lf 69823350956091) (lf 140204310257855) (lf 10469851222) (lf 1117012566570106934))) (node (node (node (lf 106507) (lf 9371981922920320254016) (lf 106507) (lf 106507)) (lf 614413) (lf 3391851) (lf 125358553464872)) (node (node (lf 123708011454621) (lf 126450951569494) (lf 123708011454621) (lf 123708011454621)) (lf 57731139018789) (lf 1035927976698888203) (lf 123159933452332)) (node (node (lf 12953460909) (lf 891803992664358950) (lf 12953460909) (lf 12953460909)) (lf 2023635) (lf 125354795368500) (lf 125359358771252)) (node (lf 869299194305118384) (lf 3211535) (lf 1144039660147687524) (lf 954873084648161338))) (node (node (node (lf 10403094675) (lf 1026940575230492744) (lf 10403094675) (lf 10403094675)) (lf 119311307415701) (lf 3473785) (lf 139653010145320)) (node (node (lf 55528894341157) (lf 136354072559722) (lf 55528894341157) (lf 55528894341157)) (lf 108203214782563847118798886) (lf 15034171399) (lf 1116987273641803820)) (node (lf 34638307581975) (lf 8523800663) (lf 116560716070970) (lf 8412553067204515938358)) (node (lf 125908377182403) (lf 3375405) (lf 94565113888808) (lf 1144016568389910586))) (node (node (node (lf 14564139159) (lf 125358553464918) (lf 14564139159) (lf 14564139159)) (lf 136904298930377) (lf 105563585773579) (lf 1026915279751774252)) (node (node (lf 26940786663461) (lf 1144050653250650218) (lf 26940786663461) (lf 26940786663461)) (lf 1630363545429098570) (lf 1117019159478976523) (lf 119859652853812)) (node (lf 1414164371814629402) (lf 136905708437720) (lf 123158725361736) (lf 8486403093894271664182)) (node (lf 44535120453701) (lf 3424567) (lf 900819985864507432) (lf 900825484362317888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371846814931498893376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 57729796874311) (lf 3440955) (lf 1144014369366392872)) (node (node (lf 12416458889) (lf 126458468663398) (lf 12416458889) (lf 12416458889)) (lf 1126021967331868874) (lf 125354795368459) (lf 1008906383632285740)) (node (node (lf 58827831877675) (lf 1130534358689366042) (lf 58827831877675) (lf 58827831877675)) (lf 1941733) (lf 100066027552808) (lf 109956934729780)) (node (lf 9224227824150620029082) (lf 2056411) (lf 1144024266984898632) (lf 1026937275487649846))) (node (node (node (lf 11074117765) (lf 1035947773948379200) (lf 11074117765) (lf 11074117765)) (lf 110514207752328) (lf 3375461) (lf 116561654906920)) (node (node (lf 846764701413228692) (lf 136353669906538) (lf 846764701413228692) (lf 846764701413228692)) (lf 1859683) (lf 1026915279751708679) (lf 9371846803936382615596)) (node (node (lf 1564843) (lf 7453250302382673575962) (lf 1564843) (lf 1564843)) (lf 974947) (lf 1026915283510263852) (lf 15033090100)) (node (lf 140200686117051) (lf 3187075) (lf 126458468204646) (lf 8486529194683838267446))) (node (node (node (lf 9887652990688889487364) (lf 1035944475950366792) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1513254010252492816) (lf 3309935) (lf 125351037157416)) (node (node (lf 11476967587) (lf 126458871365734) (lf 11476967587) (lf 11476967587)) (lf 1603338648727093284) (lf 123158187737099) (lf 1144034163663290412)) (node (node (lf 12550856883) (lf 891820483728162884) (lf 12550856883) (lf 12550856883)) (lf 1728691) (lf 900819991501799478) (lf 1035953265466703924)) (node (lf 5033746499) (lf 3195157) (lf 1144050655263965304) (lf 8486403096093294919738))) (node (node (node (lf 151734014066692) (lf 123158724952136) (lf 151734014066692) (lf 151734014066692)) (lf 1098997070629994644) (lf 3359103) (lf 1117019159478976552)) (node (node (lf 125355869642914) (lf 126458870448230) (lf 125355869642914) (lf 125355869642914)) (lf 9076870067985174806694) (lf 136354072559627) (lf 123157516566580)) (node (lf 11437512784544503480342) (lf 17114800375) (lf 900825489059938368) (lf 954868686333149238)) (node (lf 1026930679425286276) (lf 3178801) (lf 109955995041832) (lf 1035951072080609338)))) (node (node (node (node (lf 1335443) (lf 1026937276158738496) (lf 1335443) (lf 1335443)) (lf 57729259986953) (lf 3408193) (lf 123157785034792)) (node (node (lf 828750302433935496) (lf 125359359688804) (lf 828750302433935496) (lf 828750302433935496)) (lf 1826911) (lf 136349911810059) (lf 1008908582655574060)) (node (node (lf 1417261) (lf 882780299124572168) (lf 1417261) (lf 1417261)) (lf 69826438324327) (lf 14631010344) (lf 109958276907060)) (node (lf 12685107373) (lf 2007229) (lf 126458065551462) (lf 123157516828726))) (node (node (node (lf 13221798021) (lf 1144037463540351040) (lf 13221798021) (lf 13221798021)) (lf 12175328513094792527882) (lf 3539301) (lf 1035937872303685672)) (node (node (lf 2214846487) (lf 126458467762262) (lf 2214846487) (lf 2214846487)) (lf 15504023779) (lf 1116987273641295883) (lf 116559776137260)) (node (node (lf 1958079) (lf 101166076461092) (lf 1958079) (lf 1958079)) (lf 1666396739890462770) (lf 102265050841140) (lf 139646433148980)) (node (lf 17114325175) (lf 3318163) (lf 126458870857830) (lf 9150620988537844842550))) (node (node (node (lf 9961593097067841011718) (lf 123158724788296) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 1522263958621798418) (lf 3391859) (lf 126458467762216)) (node (node (lf 15235113123) (lf 1035953273251348580) (lf 15235113123) (lf 15235113123)) (lf 1099008066820014244) (lf 1116998268757737483) (lf 1144037462198173740)) (node (node (lf 12550824083) (lf 107759119499332) (lf 12550824083) (lf 12550824083)) (lf 2007253) (lf 123157517402166) (lf 1117019159478976564)) (node (lf 14161600707) (lf 3277079) (lf 864785690750451752) (lf 119860996030522))) (node (node (node (lf 14295408773) (lf 9371972920119112007752) (lf 14295408773) (lf 14295408773)) (lf 66526426882121) (lf 3473791) (lf 819749693805723692)) (node (node (lf 1368103) (lf 9150621013826612281444) (lf 1368103) (lf 1368103)) (lf 66527500755017) (lf 136354475212811) (lf 116560715268148)) (node (lf 12953526455) (lf 17114783927) (lf 1026926278626541632) (lf 8412580088802280210486)) (node (lf 98530627489893313900199942) (lf 3375413) (lf 125351036878888) (lf 1026922976736215098)))) (node (node (node (node (lf 872488965) (lf 123158187917376) (lf 872488965) (lf 872488965)) (lf 57730333745221) (lf 3211591) (lf 900825483422728232)) (node (node (lf 120409073885339) (lf 139653010849918) (lf 120409073885339) (lf 120409073885339)) (lf 15034212570) (lf 5771689991) (lf 981890283426283564)) (node (node (lf 1351106279510458380) (lf 7969885227341442498568) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 17114718439) (lf 10469851176) (lf 14631469108)) (node (lf 12684992669) (lf 1720444884563640414) (lf 14631010390) (lf 123159933534262))) (node (node (node (lf 581639) (lf 9371972915721065496640) (lf 581639) (lf 581639)) (lf 14631395522) (lf 3457383) (lf 14227783720)) (node (node (lf 158331889238032) (lf 15033253974) (lf 158331889238032) (lf 158331889238032)) (lf 15504007331) (lf 126450682724363) (lf 123156845740076)) (node (node (lf 35737416572945) (lf 972867686445547556) (lf 35737416572945) (lf 35737416572945)) (lf 2007219) (lf 10469687348) (lf 14630600756)) (node (lf 175926223028256) (lf 3326217) (lf 1035953269090599012) (lf 1008911882130030650))) (node (node (node (lf 1543675923) (lf 1117002666804428872) (lf 1543675923) (lf 1543675923)) (lf 14698569923) (lf 3408249) (lf 126458870415400)) (node (node (lf 55528357437477) (lf 126458467795046) (lf 55528357437477) (lf 55528357437477)) (lf 61029808365607) (lf 14227947531) (lf 9371972904725949218860)) (node (node (lf 1387137825643986964) (lf 972886378143219782) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8121147479) (lf 1116992773615976502) (lf 7379535399074901999670)) (node (lf 1613893) (lf 3457321) (lf 123156845396008) (lf 1117009268303659066))) (node (node (node (lf 12215050386) (lf 1144024264971468872) (lf 12215050386) (lf 12215050386)) (lf 136903762026697) (lf 10469408779) (lf 116559775694892)) (node (node (lf 10847144904496058220550) (lf 1117019159479009382) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 66527500738601) (lf 1117018059967332363) (lf 900825483422728244)) (node (lf 136352328261814) (lf 206716307161192) (lf 116561655595080) (lf 900819986804178998)) (node (lf 15436677319) (lf 3522869) (lf 139646432870440) (lf 9371981919621785370682)))) (node (node (node (node (lf 9463472261) (lf 1116998268757917760) (lf 9463472261) (lf 9463472261)) (lf 48933703852041) (lf 3342673) (lf 1026926274868150312)) (node (node (lf 119859250946194) (lf 1144039663905783908) (lf 119859250946194) (lf 119859250946194)) (lf 15101313240) (lf 125351036780555) (lf 1008916279237083180)) (node (node (lf 1450151) (lf 972852293282758664) (lf 1450151) (lf 1450151)) (lf 15973843120) (lf 900814493943660588) (lf 14227947572)) (node (lf 35738356211743) (lf 1148555360443678942) (lf 136349911810134) (lf 1144034164334379062))) (node (node (node (lf 221195) (lf 1116998268758081600) (lf 221195) (lf 221195)) (lf 565261) (lf 3441003) (lf 126458065109032)) (node (node (lf 15101075617) (lf 1117019159478976598) (lf 15101075617) (lf 15101075617)) (lf 1603338648727339076) (lf 1026922976333217803) (lf 1026940573351444524)) (node (node (lf 1466419) (lf 891806191687614506) (lf 1466419) (lf 1466419)) (lf 2023603) (lf 126454307012660) (lf 126458870415412)) (node (lf 869299194305118368) (lf 3244303) (lf 126454307045478) (lf 900822185827434554))) (node (node (node (lf 10403111059) (lf 1117012567778066504) (lf 10403111059) (lf 10403111059)) (lf 1098997070630109380) (lf 3539321) (lf 1035953265466703912)) (node (node (lf 55528894275589) (lf 1144050659424714872) (lf 55528894275589) (lf 55528894275589)) (lf 108203214755541699262988326) (lf 15034171403) (lf 900819985864507444)) (node (lf 11437260579116744491030) (lf 8523800631) (lf 119859250954298) (lf 8486340043499488362550)) (node (lf 125908377215173) (lf 3391789) (lf 1116987273641295912) (lf 123159933567034))) (node (node (node (lf 10805747849) (lf 126458065109078) (lf 10805747849) (lf 10805747849)) (lf 15101272265) (lf 14228357127) (lf 94565113954348)) (node (node (lf 57727649128487) (lf 1130494776270176282) (lf 57727649128487) (lf 57727649128487)) (lf 1630363545429098538) (lf 1144040757645852683) (lf 123158187737140)) (node (lf 1414164371814563866) (lf 136905708437688) (lf 1026930676673052744) (lf 900819988146356278)) (node (lf 48933166964805) (lf 3473719) (lf 116560446799912) (lf 1008916280579260480))))) (node (node (node (node (node (lf 1204357) (lf 116561118150720) (lf 1204357) (lf 1204357)) (lf 44535120453641) (lf 3473723) (lf 864793387331960872)) (node (node (lf 14563942537) (lf 14631469162) (lf 14563942537) (lf 14563942537)) (lf 1126021967331868826) (lf 126454307012619) (lf 8412535047308448284716)) (node (node (lf 10994520700901422022666) (lf 1103489671851704356) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 1941677) (lf 109961632350248) (lf 119860189790260)) (node (lf 9224227824150619963546) (lf 2056379) (lf 14631469212) (lf 1035944474742407222))) (node (node (node (lf 13221601413) (lf 119859653197888) (lf 13221601413) (lf 13221601413)) (lf 118760746303624) (lf 3391845) (lf 109956934729768)) (node (node (lf 846764701413228684) (lf 1144050659022061688) (lf 846764701413228684) (lf 846764701413228684)) (lf 6913040483) (lf 1026915279751708683) (lf 119860995915820)) (node (node (lf 1958059) (lf 747687705076613156) (lf 1958059) (lf 1958059)) (lf 974899) (lf 94568469839916) (lf 125351037157428)) (node (lf 140200686117047) (lf 3195139) (lf 14631010410) (lf 1026920777712959542))) (node (node (node (lf 95118293049477) (lf 116561655185480) (lf 95118293049477) (lf 95118293049477)) (lf 1728595) (lf 3342703) (lf 126450683002920)) (node (node (lf 12013838499) (lf 15034171498) (lf 12013838499) (lf 12013838499)) (lf 1099008066820260036) (lf 1026926274868150283) (lf 1026943871886327852)) (node (node (lf 12282388643) (lf 7969885260326791331908) (lf 12282388643) (lf 12282388643)) (lf 9224480056518695862450) (lf 116560447635510) (lf 125351439925300)) (node (lf 13356277955) (lf 3277077) (lf 94561490010152) (lf 900822187169611834))) (node (node (node (lf 14295408787) (lf 1117015866312949832) (lf 14295408787) (lf 14295408787)) (lf 48934106587159) (lf 3383707) (lf 1144040757645852712)) (node (node (lf 1026915284114751620) (lf 1117019166458445926) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 66527500755045) (lf 139652607492107) (lf 1026920777309929524)) (node (lf 105015777091763) (lf 16712130791) (lf 116561118724160) (lf 864791189785149494)) (node (lf 1026937276495052932) (lf 3211569) (lf 14227505192) (lf 123157785428026)))) (node (node (node (node (lf 1597587) (lf 1035944475413495872) (lf 1597587) (lf 1597587)) (lf 48933703852101) (lf 3440961) (lf 1026922976333217832)) (node (node (lf 972878684649324680) (lf 126458871316582) (lf 972878684649324680) (lf 972878684649324680)) (lf 69825364418639) (lf 139648446742539) (lf 8412553061706957799468)) (node (node (lf 26941055131685) (lf 7969876220142187741192) (lf 26941055131685) (lf 26941055131685)) (lf 69826438324303) (lf 15033663528) (lf 1117002666804314164)) (node (lf 12685107357) (lf 1941693) (lf 14228357226) (lf 1026920777310191670))) (node (node (node (lf 73735) (lf 8486529200181396406336) (lf 73735) (lf 73735)) (lf 1663170) (lf 3359079) (lf 109958276907048)) (node (node (lf 6375612447) (lf 139652607492182) (lf 6375612447) (lf 6375612447)) (lf 15369789635) (lf 105557411659787) (lf 1117009267364134956)) (node (node (lf 1450033) (lf 855774096133701668) (lf 1450033) (lf 1450033)) (lf 2023669) (lf 105563585773620) (lf 15034171444)) (node (lf 1144019871287689398) (lf 3449251) (lf 15033663594) (lf 9371981917422762115126))) (node (node (node (lf 1140957193) (lf 1026930672914841672) (lf 1140957193) (lf 1140957193)) (lf 14698586323) (lf 3424627) (lf 14630600744)) (node (node (lf 1351717) (lf 125358956167268) (lf 1351717) (lf 1351717)) (lf 1892455) (lf 1035937872303685643) (lf 8486529189186280128556)) (node (node (lf 837769598262853778) (lf 972885278631592004) (lf 837769598262853778) (lf 837769598262853778)) (lf 2023543) (lf 1026920781068402742) (lf 1144040757645852724)) (node (lf 15235342531) (lf 3178785) (lf 900814488306286632) (lf 123159530913850))) (node (node (node (lf 117108525670533) (lf 1035937872572366920) (lf 117108525670533) (lf 117108525670533)) (lf 123709622493385) (lf 3539327) (lf 837764092583641132)) (node (node (lf 56627600613411) (lf 9371981942711529554020) (lf 56627600613411) (lf 56627600613411)) (lf 66527500754985) (lf 139653010145291) (lf 119859250151476)) (node (lf 136902151184567) (lf 16577781943) (lf 105563586117696) (lf 8486367065097252634678)) (node (lf 13423403202) (lf 3391797) (lf 126450682724392) (lf 9150611983537613340730)))) (node (node (node (node (lf 2483200005) (lf 1026926274868330560) (lf 2483200005) (lf 2483200005)) (lf 48933166948361) (lf 3342663) (lf 116561117970472)) (node (node (lf 120409073868947) (lf 1035953272848695396) (lf 120409073868947) (lf 120409073868947)) (lf 17047486687) (lf 14630060043) (lf 8412580083304722071596)) (node (node (lf 1351104630041640972) (lf 891787499989942280) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1958119) (lf 136349911810088) (lf 15034122292)) (node (lf 1564735) (lf 1720444884563640382) (lf 125354795368534) (lf 1026940574022533174))) (node (node (node (lf 9740205138888510980100) (lf 1035933474525855808) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 614469) (lf 3539303) (lf 14631469096)) (node (node (lf 12953329821) (lf 1035953265466703958) (lf 12953329821) (lf 12953329821)) (lf 1876069) (lf 136347495333899) (lf 1026915279752052780)) (node (node (lf 1369121227708629008) (lf 7305766428382346068006) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 2056439) (lf 14631010356) (lf 136354072559668)) (node (lf 175926222913568) (lf 3195149) (lf 125354795417700) (lf 8412580091001303466042))) (node (node (node (lf 5570207763) (lf 1144024264971305032) (lf 5570207763) (lf 5570207763)) (lf 14698569875) (lf 3424633) (lf 15033253928)) (node (node (lf 55528894308389) (lf 1117019166055792742) (lf 55528894308389) (lf 55528894308389)) (lf 61029808136231) (lf 136353669906443) (lf 1035922479409578028)) (node (node (lf 169328347742228) (lf 118754235842640) (lf 169328347742228) (lf 169328347742228)) (lf 8121147447) (lf 864793393506025530) (lf 837769592020877366)) (node (lf 6778593349) (lf 3522857) (lf 1026915279751708712) (lf 1144030866067931194))) (node (node (node (lf 12416376981) (lf 9372062992111659581512) (lf 12416376981) (lf 12416376981)) (lf 14564368585) (lf 100066027552779) (lf 119858310578220)) (node (node (lf 15503646887) (lf 1144040757645885542) (lf 15503646887) (lf 15503646887)) (lf 57731139051561) (lf 1144039658134208523) (lf 116561117970484)) (node (lf 1531963) (lf 206716307161176) (lf 109961632464968) (lf 1008916279908171830)) (node (lf 15436669122) (lf 3359031) (lf 837769590141796392) (lf 1116994970223198266)))) (node (node (node (node (lf 11074084997) (lf 1144019866924793920) (lf 11074084997) (lf 11074084997)) (lf 57729796874249) (lf 3277139) (lf 1035933474257109032)) (node (node (lf 88521223397525) (lf 126458065141862) (lf 88521223397525) (lf 88521223397525)) (lf 123709958062240) (lf 126450682626059) (lf 8412616112101741101100)) (node (node (lf 1564849) (lf 909804097522712588) (lf 1564849) (lf 1564849)) (lf 15973843120) (lf 116559776546860) (lf 136353669906484)) (node (lf 69823350956087) (lf 1148555360443678910) (lf 139648446742614) (lf 1026943872557416502))) (node (node (node (lf 352267) (lf 119860996145224) (lf 352267) (lf 352267)) (lf 1495239061718728716) (lf 3457387) (lf 136353669906472)) (node (node (lf 2617548835) (lf 1144040757645852758) (lf 2617548835) (lf 2617548835)) (lf 1603338648727339044) (lf 1035930175722176523) (lf 1035947772606201900)) (node (node (lf 3691421747) (lf 972881985465417790) (lf 3691421747) (lf 3691421747)) (lf 2056419) (lf 10469851188) (lf 15033253940)) (node (lf 869299194305052832) (lf 3260687) (lf 1117019161895043174) (lf 981894682412384314))) (node (node (node (lf 12013756563) (lf 1144034165542338632) (lf 12013756563) (lf 12013756563)) (lf 1098997070630109332) (lf 3187075) (lf 125351439925288)) (node (node (lf 125905692565667) (lf 1035953273654001764) (lf 125905692565667) (lf 125905692565667)) (lf 1108016365720846502) (lf 125358956118027) (lf 116560446799924)) (node (lf 11437512784544503578662) (lf 7986798679) (lf 123157785837626) (lf 837769593363054646)) (node (lf 125908377182341) (lf 3440941) (lf 1144008871808172072) (lf 1026940574290968634))) (node (node (node (lf 12416458901) (lf 139652204838998) (lf 12416458901) (lf 12416458901)) (lf 16711950553) (lf 14228357131) (lf 1116987273641361452)) (node (node (lf 10920940892388331929636) (lf 1130496975293464602) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1630363545428901930) (lf 136347495776267) (lf 1026926274868150324)) (node (lf 1414162721943142426) (lf 1121531563521802424) (lf 1035937875927810120) (lf 9371846809433940754486)) (node (lf 57729259987013) (lf 3522871) (lf 119858981683240) (lf 8412616123096857378880))))) (node (node (node (node (node (lf 1335429) (lf 119860996079680) (lf 1335429) (lf 1335429)) (lf 57730333745223) (lf 3350935) (lf 900822184887795752)) (node (node (lf 14564139169) (lf 136354073313400) (lf 14564139169) (lf 14564139169)) (lf 1126021967331803290) (lf 10469851143) (lf 7379535393577343860780)) (node (node (lf 10994736873683535806474) (lf 738665112659066888) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 15906676909) (lf 14228357160) (lf 123158724673588)) (node (lf 9224218816401005428890) (lf 2056429) (lf 15034122396) (lf 116560447225910))) (node (node (node (lf 11074183301) (lf 1026943873228505152) (lf 11074183301) (lf 11074183301)) (lf 118760746287240) (lf 3424613) (lf 123158724673576)) (node (node (lf 846763051944411276) (lf 15034171478) (lf 846763051944411276) (lf 846763051944411276)) (lf 7181475939) (lf 1035922479140667403) (lf 123159530799148)) (node (node (lf 1564839) (lf 792723701350400036) (lf 1564839) (lf 1564839)) (lf 811059) (lf 1116987276057837612) (lf 126450683002932)) (node (lf 140200551866551) (lf 3227907) (lf 136354072854648) (lf 9150611981338590085174))) (node (node (node (lf 10470137988) (lf 1117009269243183176) (lf 10470137988) (lf 10470137988)) (lf 5839151171) (lf 3482023) (lf 15034171432)) (node (node (lf 15235063971) (lf 136354476015736) (lf 15235063971) (lf 15235063971)) (lf 1099008066820260004) (lf 1035933474257109003) (lf 123156845903916)) (node (node (lf 12282388627) (lf 891820485338775620) (lf 12282388627) (lf 12282388627)) (lf 2040053) (lf 100066027814966) (lf 1117018059967332404)) (node (lf 13624713411) (lf 3211543) (lf 819749693805658152) (lf 9150485882748046737466))) (node (node (node (lf 117108525670547) (lf 1144037464077221960) (lf 117108525670547) (lf 117108525670547)) (lf 52232641470487) (lf 3408255) (lf 136347495776296)) (node (node (lf 125355399856260) (lf 136354475212906) (lf 125355399856260) (lf 125355399856260)) (lf 57731273498697) (lf 126458870415371) (lf 1144014369366392884)) (node (lf 9076653869361651925158) (lf 16712130743) (lf 105563585953856) (lf 981890284097372214)) (node (lf 1026937276696404100) (lf 3244337) (lf 14630158376) (lf 1117015865373425722)))) (node (node (node (node (lf 1597603) (lf 116561118314560) (lf 1597603) (lf 1597603)) (lf 57729796874309) (lf 3522881) (lf 102261695397928)) (node (node (lf 1269787) (lf 15034122346) (lf 1269787) (lf 1269787)) (lf 1576312102153994270) (lf 3489988619) (lf 837764095804915756)) (node (node (lf 11068262641749675245580) (lf 882780300735184904) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 69826438291535) (lf 125354795368488) (lf 1144024264971190324)) (node (lf 12953559213) (lf 137455329968316) (lf 136353670201464) (lf 1035927976699150390))) (node (node (node (lf 188423) (lf 1026926275271098432) (lf 188423) (lf 188423)) (lf 1786059) (lf 3408231) (lf 1117002666804314152)) (node (node (lf 6375596055) (lf 125359358771286) (lf 6375596055) (lf 6375596055)) (lf 15369789603) (lf 14630158343) (lf 1144030865128407084)) (node (node (lf 35737416605737) (lf 891802893152731172) (lf 35737416605737) (lf 35737416605737)) (lf 2007267) (lf 109961632350260) (lf 125358956118068)) (node (lf 1581121) (lf 3547567) (lf 136354475507832) (lf 7379562422871689527354))) (node (node (node (lf 3288473613) (lf 1035937872303800392) (lf 3288473613) (lf 3288473613)) (lf 14295916739) (lf 3252619) (lf 139652607492136)) (node (node (lf 55528894275619) (lf 1117018066544164964) (lf 55528894275619) (lf 55528894275619)) (lf 61029942616135) (lf 125358553464843) (lf 1026915280154820652)) (node (node (lf 169328347856932) (lf 972886377069412422) (lf 169328347856932) (lf 169328347856932)) (lf 8523817079) (lf 1035927980323160118) (lf 136347495776308)) (node (lf 14161633475) (lf 3244321) (lf 116559775629352) (lf 1026937275756085306))) (node (node (node (lf 47832447049751) (lf 9371981927318366765128) (lf 47832447049751) (lf 47832447049751)) (lf 136904298930389) (lf 10469310475) (lf 864785690750517292)) (node (node (lf 56628540153895) (lf 1144039658134257764) (lf 56628540153895) (lf 56628540153895)) (lf 57731273269289) (lf 1035953265466703883) (lf 123157785034804)) (node (lf 16711622839) (lf 2039929) (lf 1116998271174115392) (lf 864791191127326774)) (node (lf 126457260597442) (lf 3424565) (lf 7113965608) (lf 9371972912422530613306)))) (node (node (node (node (lf 4630683653) (lf 1035933474257289280) (lf 4630683653) (lf 4630683653)) (lf 57729259970569) (lf 3195211) (lf 105558888153128)) (node (node (lf 102265051635858) (lf 125358553514084) (lf 102265051635858) (lf 102265051635858)) (lf 17047478490) (lf 15032713227) (lf 864785693569187884)) (node (node (lf 1351106279510409228) (lf 972852292208951304) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 2089199) (lf 139648446742568) (lf 125358553464884)) (node (lf 35738356244535) (lf 1720444884563509310) (lf 126454307012694) (lf 119858982109238))) (node (node (node (lf 13422895236) (lf 9150620994035402981440) (lf 13422895236) (lf 13422895236)) (lf 5033730061) (lf 3359083) (lf 15034122280)) (node (node (lf 15100813469) (lf 1144039658134208598) (lf 15100813469) (lf 15100813469)) (lf 55531981545509) (lf 1026920777309929483) (lf 1035922479141011500)) (node (node (lf 1581233) (lf 855775195645329446) (lf 1581233) (lf 1581233)) (lf 2023651) (lf 15033663540) (lf 139652607492148)) (node (lf 106115691389105) (lf 3162383) (lf 1117018062383415396) (lf 8486367067296275890234))) (node (node (node (lf 5570224147) (lf 123159933681736) (lf 5570224147) (lf 5570224147)) (lf 119311307530437) (lf 3449251) (lf 136354475212840)) (node (node (lf 29140078338053) (lf 1144040763820064870) (lf 29140078338053) (lf 29140078338053)) (lf 108203214782563847118798918) (lf 126450683002891) (lf 9150620983040286703660)) (node (lf 1499191) (lf 8523800679) (lf 900822190525055034) (lf 1008908583326662710)) (node (lf 117111478853827) (lf 3195179) (lf 1035922479140667432) (lf 123157785264186))) (node (node (node (lf 12416458903) (lf 15034122326) (lf 12416458903) (lf 12416458903)) (lf 16711885013) (lf 102265050841099) (lf 123156845461548)) (node (node (lf 126456052375714) (lf 9372063008604333998182) (lf 126456052375714) (lf 126456052375714)) (lf 66527500509225) (lf 126450951569419) (lf 105558888153140)) (node (lf 1414164371814629418) (lf 206716307046488) (lf 119860190478408) (lf 8412616117599299239990)) (node (lf 1646665) (lf 3408183) (lf 864791188308672552) (lf 954873085050814528)))) (node (node (node (node (lf 13221568645) (lf 123159933616192) (lf 13221568645) (lf 13221568645)) (lf 57730333745161) (lf 3277151) (lf 105560230330408)) (node (node (lf 88521223348365) (lf 1117019165653139558) (lf 88521223348365) (lf 88521223348365)) (lf 15101313184) (lf 136347495235595) (lf 8486403088396713525292)) (node (node (lf 1958065) (lf 891795196571336726) (lf 1958065) (lf 1958065)) (lf 1949872) (lf 119858311430188) (lf 139652204838964)) (node (lf 69823216705591) (lf 1148555360443547838) (lf 15034171548) (lf 123157516992566))) (node (node (node (lf 614411) (lf 123159531028552) (lf 614411) (lf 614411)) (lf 5302214727) (lf 3539307) (lf 139652204838952)) (node (node (lf 2886000675) (lf 136347495776342) (lf 2886000675) (lf 2886000675)) (lf 13134550210374361710628) (lf 102261695397899) (lf 119858311020588)) (node (node (lf 3959857203) (lf 118759604682840) (lf 3959857203) (lf 3959857203)) (lf 1859795) (lf 136349911810100) (lf 136354475212852)) (node (lf 869298094524989600) (lf 3293455) (lf 136349911810154) (lf 1008916280176607290))) (node (node (node (lf 14161240211) (lf 1026943873765376072) (lf 14161240211) (lf 14161240211)) (lf 9002984002601856041108) (lf 3219847) (lf 1117018059967332392)) (node (node (lf 125905692565637) (lf 1117018066946818148) (lf 125905692565637) (lf 125905692565637)) (lf 1071983720075411622) (lf 126458467762187) (lf 100061329932340)) (node (lf 11437512784544503578646) (lf 7986798647) (lf 1026922980091658298) (lf 9150422830154240180278)) (node (lf 1026937276696404162) (lf 3457325) (lf 100059182432296) (lf 119859250544698))) (node (node (node (lf 12416360585) (lf 15034171604) (lf 12416360585) (lf 12416360585)) (lf 16711885001) (lf 14631010315) (lf 1144008871808237612)) (node (node (lf 10920940892388331913224) (lf 1130512368456482842) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1630361895557480490) (lf 94568469332008) (lf 1035933474257109044)) (node (lf 105015911276699) (lf 136905573990584) (lf 109961632628808) (lf 119860995997750)) (node (lf 40136939708425) (lf 3359035) (lf 1026920777309929512) (lf 8486403099391829803072))))))
set_option maxRecDepth 524288 in
private def p16274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58e4b4837282b70a9c160406382b60c940b14017802e018a1e0c02f078127e6158836d0689016e02d807293ef0bec0ca8101030127d614c828493e725ec20644f98342050c0c044f7833e257c4b1839689df09f41bf44df854a0af225ec41f084512ce13e829c890b016404b41e783ce1212253c33f0589079e0f384de893b093412d41e7893a0e0c0f3449d807600fc01c803d071a064c0c684a7096612f409f817d080a0f7c2198115019a036427782c709ee0a8c17f445784de12e20f3c49d09f20d1c1c783050606115c25384ef087e0f840f349eb883210ea4e8c303071d25c61a384fb83260c141c741e7807200f44b841df83be00240f344cd81620a7225cc24d04b912764e88453097213ec4db84cd093a13ba4e8c4cd09de0eac4e684f692e7093413044d1833205ea266c4cd08a60c0c200834909be12141c189d0899b27ac266897309a227c60ed826293df02dc1504973897213ec1a7897289af04f40ce815e899b12e427d834f099a0dd413584d693d727ac268449d85e612724f6c28b132d27ae034848493af100c4bd89ae93a3275c01d803d13a127a60e9825a93cf024c142497783b625da4f2c34f06e9278e229837493c30abc156801093b7093414144e783160e3a25cc4e713b612e419c84c6897312e426849df937206ca25cc4e713b612e4263c317073512e61b184f906d612e41c084c709092756138829a92e709a41ba44c7869600e401e89df098e0e3c181830508ae13bc4b984a6898f06440c689d5098e065c25e49df880611544af826913bb01a412e49db8522137a4ecc3e10229020604080a293af0e3c0c684bc93ab00ec01e818d02f612f24e9c1390639274625989cf827e05f24e6c03f007a02624b9c43f07c225c608a80d30939119622a843a87330e640c1446188aa0dd222bc03f007a0c0c27784f701330a9c17f405f812e026402f8282839b009402441cb839a072c1a2444f80420122226c2a505810f0e1e18062889304fc0bb4447935a261c0bb4445829e264c20581b0879701c41e5800288870d1c1c7444180c60f161e2800283eb07140fa40478046011a21ec32b07d50ed61fa83ea80870ed4021409f8042027c02340e9806203a221bc34712e100d610d8972805b00b401a40438072010a0f5c03303d501c60178070845700fc115443188ae1132213c45708610fe622b83f88833115c213441188c210621edc46107b50e9e22783a6881f104420743f388220fca1f0c41107c10f5620883d48867111c21e442d888e10ca214c44708510cae232832a8843119421b441f88ca10b2203c4070889106e203841a883b1084221424b8882092a1d4c441083d0cae224832a8497107412540038752000a1d3c3a70005272e1b2837887fb0e041fe42c786920b1a1d0c38107410e761c0839c83070e140c1439b87020e6a1cfc381073d09761a5825c850b0e0c142428787060a1a144c38305110a0e1c18282858b0d2416242cb86920b2a164c3490591098e1a5826284bf0d2c12f425b8696096a130c34b04c10dee1a3837a86fb0d1c1be4185870a06120c0c385030127261b28980938f04544e2c3f107bf111c1ef49c3831e04621dec0d512d5007600e8036848707dc121404b877a012a4e0c27b05410f1622083c4934f104420781b4934709ec14d445f869e10e21e6c3cd134d105e22f8416879b047c4d143c180960f3403840f38782012a074c0e901e5112e230844b065517d60cc85f4877304e40de43a58006012c1dc83a4882b101c20a4105807a04121f6c46107d926fe09781b4937b06640d8440188c210024ddc0bb054126e622a840c87a70fc422383d2936f0d3c1b949b5825a26ce184831a88ab115c22a43bf877e012a4d8c16b037526be09f8150935b04fc0a749ab854a26a6172896a88c711942318996934f0e1c19043d7827e269a083c10700960ee41eb49a7829e261c0bc43ff88ca0ffa4d2c14f087326541b943b5876a10e409a43ed87da053a1f1c3e302690ec61d88463072d0f4619583d10845117622f83d687770eec025443988be0f921e4c44f07910f361e4844f07750ee622f83b8876f0e141c180988747012c1db83a3079a02ca1e1c45f07850f4623284488757118421c40e987a2012c1d583be81c7038c00380e887c7012c1f1845d076d268e1c38318934307140f8499f801e03824b3c34f12cd0ff6189839c875f0ebc1fe4987930e0ffa4cec36313370d1c0b8837a86f30d1c139837893330d2c1c74997869e0e5a4c1c98307fd2656229899388c20fb21d6c455075a10340d8499186ce263e1a3816f06f503160628010931b0d6c1cb440988120fd623283f4931709fc4c043ef87de06cc1d6840c9313118c4c3c46507d51136226832a930b0e041b1839c836f06dc18f498388ca11424c0c34706f125fe05c82a092fb0eb41fc815e92f7115c1f7497983220e3a4bbc34904b525d61ad819d02b908ce0e48232922725d448b8203122525d64b98919040e24420c3c385030d25ce10c820112290f2e22083ca818b0314063834492e30de41b281f492df0c6408f832086ff0d1c1bf496d83260e3a4b5c373057a25a6229842588c210924b3c37312cb0e544b1c45112c31194231495f86aa0dd24aec24f04a200424adc141032e05da4acc81304d61fea3bac78b04d61dd24abc0ef01f9) (ReplayFast.packedGroup 6 0x2a460b58a8093a70c144e943ad875a0dca4f1c19d0889058e0b18a2e835306a411745cb81b203542e549ab860a0c6244ec4190819225e18583570725162e09e844b13c51476069896a835306a41c4830506062a7c51a8ac715c22a4444b851d0a6216242c585450b1e03641538ad4912f1aac38d8897113a1e1c45180d906be26aa54fc1a9060a2a442c68ae303520c145488591153e163c11483030b120c1428e80d9054e161c51d857303aa0b04211842b08420fcc21f82f914ea162c1848ade953f0c0c2c482a7060a147406c834f153d2b7e56f854495cb034431c4ae383520c14548853087430c5c1d04ae1870a0d8c47e822d147a073c142817f068905b60a184f903420d9c0b6812102cd2a5e06a85dc93370d944cd4a91952e2a4256fc1c901ea0b7a232c46505f126a6152835113512b7609e835f065517be06985ee953b0aa41858a9c95b703542e74ad9941a055256bc0d914af295c4af4a3782422a0211dc347146d06a60d48229047628d45638a3f03a214742c6858b0a8a162429880d9055229d41f8842908660af417c82e50612163c1b1839a95ab0d7c4d44a3f952e28fa564c2791301269e1a88ac8847706a40e8823b147e06a42c885310a3a16341c28589054e03644d384f90312110c2a2858f06b62a7e56a896a934f08ec51f85890b0e16341148565054e0c8418c829f025a0c2405889a705f12a56096831e951f036453ac13d029d28fe0c68a8e936b073c51f443f85520c2c17c423b835208a408081d1136a2a5c2c6851d0b12036404c843b087e10641f0815b047604524dac1a9152e14c2198c189028606840c1429b801a08b20e8ca95045a003c0e881c714e906a60c58385053606a454f429b86620e140c5844304520a6c568858d0b1e15940c5859109ce0ccc1a481810b12065415389b5136e2b561798506936b114c22d83ab081e0be44da81b085370cc41148101070a062c221858d0b1e16441a7858709ce0d242c48099087611541ba82690535054e506815295a704b408c4ad182720c822cec34f06a61672567c3f502b9269e4d3843e959b071c1164acb81aa137a564c2e506e52b1e0d3836b073d2b161c2814313f107260e4822c8663024c1984a57827a295a561c2f705d6196a560c91306e9019e4ae825b04ba071c0338010957f0d2c273c38509cd2aee0e38aba88c3100c1a78460957b063c22149e984d227a255dc27704b522ce13588b29207065c4814ab9833a240a55bc06102a12ad609e8152956704b40da4ab186b606741ca4aaf86aa0dca4c3c98708912ab60cc89b71557260c224445f88be26ba554c1d1038e0b12065c0cb01860b1a553c98907292a9652b83769547114c1b94aa187d6053a489c2e108a500d64898034877b0bcc1de40e78012039a54fc39f065a0e3a4e7c9cf130e26b254ec1e905ad2a6e154830b0601297e0cc87ec8e570d4c3954a3b84f20a6a198c28506620e0c27349df87e60542481c9df12bd037e06f82c892030d3c4b548ff88a60dc247ec363073d1b9e1a783550dcd13de1ad84f691f70b9451d44b38416297a19ac0b709650b8e0ce898c846700ec1c1803f120208cc47f803d11fa048447d812512060cf419a82e28037006c01b4a99845e08b412681c704c12a5e117822d001e073c4f38108952b00241164a9381260a1a548c38d151f024c1428343030d2a3601d803d139d0b8e16a82e303cd2a2e03482609513036408a4a8784da0a6a542c0b9053d2a0e0498a7893b3273406c89d9087d2a060a1816694ff09b424e448f81a6123a53ec1a5148129a617480d309bd002e005800501cd0d761ae835306b223da530c20514e5244e5308912806b298448c8035123529865348a6094f7075443740e58186039253cc24d050929de159801094cf299c53b851901aa148a53bc0d101a614e2533c4ff0a1e03642804a3b86a20a9451d8372817b02f45334a7581c20b22539ca730422085c4a84a73928608744a340b3815602ca538c33904b9297e1018a5e94df0c0c5154a6d88b20dda4cac10312b503a61b9899502a102fe05f80e894d728341614a698412082c102895488c7118c4db4a6781f203a2532c4391415298e04981430305284e50989ae94c3298410d821d12a529864a7821f12a1297e0fe890a94bb0aac1634a5b854a0aea170c99302a90b7e170833705bd29661a489d0932f06644cb4a5787da114a50bca1706ed29160c68a4494ab0c0c1624a5386ce29460b6837a888b04f42224a4f887a053a526ca0d029d292e0ce898d149306c4523c40f08d9291604980a2948706544c24a4186d60e721dfc02f015e0efa51fc1d10689096612c8224947b074411644f9831213e251dc453084a0aea51cc363130128de1c28189071d28d61898369073528ce1a883709463093c0f14a2f854e0aea516c1d505e20aea227c38d014a113c0514a2b85560b12514c0d3025e045a513c19d0365289613884b8944710ac1ea80fc944309dc1be4a1f832a0ff61b483fc943b034c1614a1b86c60dea50cc27d06f9285e2298993135d28560a88a1387e6116c1ba4a1184da096a507c2bd141b10a41f84a0b827a0542504c453132626b2503c2a7057928161268288940710cc202497d92fa11a20ddc0b50375280605b80a493ff10c423449fd8c72075431149fb86ae0e52231c46308a1)) (q (ReplayFast.packedGroup 6 0xe3c22788868d6709f44c04635808209f419d8980889f010404980b7089d0ec613e89c88583036456d41a18522279a0a5c1a1136105260a5814915f6221a0a4c041029209e605c827d054106d613c82a082932c0404988851602024c44480410d4a201c38980d902920d9c0da863515920654097883d03620754592840a82931a9406c877f02922c8c1458a3a84f709ec11341179632045a0a5c06d110e01b4020836315922c2c0a48712810307540404149910a1a943bf883d01b204f40ea8b1a81030bd450e407980f20a82036c041052228fc549404193a20104040826902962304033c24d01262bec25c8289029201b4033408180822744460814b05820d0c4e880410102237c0a1879d06aa04ec39c8a1500c209840c6809316050b064e8804115f623020e7c28b0761052e5408041810201041a1813b0292052c0a181cf0e7a239c363879f01b2053c1f9845b05820d5452b837304d20bc412e825b0d66218a160c88f039f2a5452781cf146e0a9c020814306861ae41608792952b1cb4527c041012628dc1a18a98839f020439f86c9039e28de5278a950082050c33b86e306aa28da0a9c0d902a6056a548c34f138f0ef42e748a7826e06fa359c06d03ae00420e7c041068604ec06c814f07e210a40ad81d3151501060208afb118906160e782bc80832a444e3804115f62b52020ca91138e0a9c02086b306a60ef42e9404195220a9c57d8185138e2324453804106a627a43c94a77856229da548c08115f6231a0c2c9c715221b1c06c8a95030a23a41a783ed05e61952527ca95030a224c1538a4e952306141538a95138e224c527c34f077a18da51bc51d0bd1272e0e98aee938f2bec396444581a6111228ec2a70a390f764e582bc808303640c681a715ea2bf41b58069146e040442b80a900f201041318a89138e074c1ee8327152127a606c8a4f048a0b0606c8355027a053c1f883f30852116c16089e906e92c6e526815a883310644bd8155029e01841938b2704c110f606c813d08792bee0498b0095231064160451d85e61472090c12115212b9e1ed840a952b02044484185830a2a064e8888a94db0c4c18c49cb885229b20b6c16d06ed21de17282f30ca511161798968830b06342228185012621fa2c5c3550b151116040888f11222024353871510ee0a9c06c835312d60b9444683fd062606540d38781152a11124b4c37102db25a4503408182da274404088c082db05b4462816d1636223a42bc14315ce2a020b6c081139605b457d88571191293e09e8a4e90af0a9c39686b9114e1e4c06c8359027a21fc0a783f107d610a4195815b048a074c42b827304b5272e04089cb06ce06d40ca887f0e5a207c35c80d906f2191c42b812f02b622740d849cb81021ae40408b291192063439680d90f2629d443f8b2b07e20fac1bc89cb0866258419d89f711852ca65878b2896571cb43c980d914ea0fc4214815b10af075442b443d86c210f453a4b29810221fa58dc24d164102060408b1a952f036454b4ae381aa2b8a55dc08f01452a5e54b867e931f0d944c742579576095c5904b2783a60b02592c42502b52c8e1718989931229d2590c06904ee09724e3c0d9138d2c7e15382fa962b035458a4b1b8126063458d8b1d868608ba58dc29513cd2c661f0842a962f0c244c24b1594ea28345034b13949a281a588c0ef05b102060c6808095330a240348a98940b024c5024b0f84ee28e2040c0931472020450d4b0d84fe28e24b2c96506e9290e1848a42933f09fc27341e18056267c0f0408786ae213a040c08701012c2e0d381b4809704c4025418583460612584c30314b9029e18182ca809301240534b07960e0bac1768622938f271c0a74b0790860bdc31d4b05827a0d540ae474d86a21d32045c12f0361006e00d808a960701a40e680a695f70d8c1498afa8dbf0d541a986de960306341174a37834e0dac57e818100ee28da57fc149029600420c2c1830676068c0c2812507392bf60a181a706d62b9c0b44afb83460e7a4fbc2a9061627dc4fd49d1831a0d241c289d0956f01a413a8262865309141948ab695f30c0c22142578672095c4c04a4994920e52548c1a115212bde068814e95df091412d4ab7956e09820dac367028606345774113831a0f7420681b1036a06540588181015204040208112957709dc55d4af58286069c0c04af181a229d2577c18102422bba36ac8fb0da90fb64db81d192d6114c19383ec839f0c9452641a9835227540e781d111892aee034826283a306a44ea81d089cf05c41bf4231860a139a0e8c1a9039e2a0c2d641cf95e206a40e88231039e2aea579c0d90d792bc60d4824d03a22aec1164aef82de2a02576c0d901aa174a08dc11b06352bae1b682b306892ba606c80d50bb52b9e0908180845f061c091818283a30744117461385e2184a56fc34f15bd2b8e06c85d095ab0a9c56a4adf86a622b256ac34f077a191a103c2190426081c4a14abf92d20dc2552c24d04b612e40e3802903c507460d48aa5060607441818abe954b06a45418aa513aa16ba552cad503522a0c5528ade915f09ac4574ae181a21942552c9d50b520934552825b0972074c0308a6715b2056a552c5a9054e09a413a85210af20364178896b064a2a9256fc1a91506275429b4ad5860a2afc0d440bd80a202f254fc3030631) (ReplayFast.packedGroup 6 0x6ee0c881ba8e17109415182ba8cf709c44ee453d80c22aea14ec2a50251027604e82710e35027604e829d016e14f22f7c2a505ce0b5a04ec09d12dd0a6617780ef127102765a0809d05321d3c150826f0e350a66182867b06061d1415082990e1609b438d429984d21d44394835903aa17bc3f9409d85321ccc38d853d093a093425c809d159a0a225a0c2910e6506e60c781b8820f00f40834b3f851629e259ec26f06fd1026204815c967705042254b37884e04a2599c0d9084a264c585cb0b057910661268418934b04dc0de43dd827e0f720f6c2e506a2269208fc11f0739072e0e581ec81970c0c06541bb82d606ea052c197033e200a010c0a50042028a3dbc18f0f6d07c60e581f090d718c4179886a95bf1d543b247f38fe60bc455f415581aa2cdc0aa4117822e0af2568c0d5027e26921bec27f06ce0df2454c30515a11c8656f835306a222ac3908aa711511c861a98b3316221c8259cc19301452cde50682be966b03543274321860a0c82599c3530c8106e609c81b894bf09341a784b904c209a40e98b18821f043c4e2814e93e701441f149e9820605da4ebc1930f6f0c143db47f385e20b0a0b3c341066e059a1ddc051077506f60c881bc817f00f405f47b593ae2bd23d9c08b13e62bda242c25d13ba12123d6ca5f10611db63b687f3032e1eb23b5c7a91066065c3f747598eb21dac0cf87b48eb306740cc87588eb71db40ce81990eb507963b4819f0f65032600780c913d20792598c30502352cbe182896e965b21041798622805700ac0f2481d833206743ab405d80ba025a2fbc19d0bed1f663ec8791032e20722f0c5e10b96186a043c359010d00de10281f9121d007e00f8036929f083c4a74b2b816e27024c1c95f1306256a594c26d0541129e0ed84a7142127c613689f0964f09b412e46858d0a0b8a539c20b14e52c960c985ae829b003c006814c93bf0c142214325945e058c215832513bd2c6655f8a2e96230bcc52340df860e077406f443986aa10e453a4aed8bd21ce4069867695c32bb457086c496170c9c0a7433181260cc24e9c9d300810f461e882ba96070e244b7474d827e040c0be43d381aa1d32094c35f1621046e094811a81fb0f4c07e4ad3832e256c0d8810115a525b61a5896c95df034c5034ac181b20612523c0d50309289e0778aee83470d3c0d14839862e29023dbc34b071f0e0c1c7466d84e2098a2e4c68d0cda03542e44177833e05040bb43e787ce04d23b6c8390f6e067c3b649c386be03bc56046e583aa0aea342ca47144d17c613789808bb7197c2f880d90bb519ae06880d30e8d00b601686e501a21a12016c0d501a619aa009c013005908a6114828282f305040bc43c9805e00c40b043a7860a270a191c3c9074e091c02941d185220a120c2c1d1064606120e8c1d106e527fe1a8830b072525f64ff839688d70e0c22143b9885a11aa08cc2a7085210cc08c82bc876b063c1dc423f86b60ed20f5c35b12fa26320e1c23f038607aa509c35314250e6619d83390126279c0c683988307024c0c6818295fb08c40204af5827e05e2577c14102b92b6e0ff894a94ab076c52a4ad7880205da56acab1117625d2564c993027e0ca41954ac18282065c0ae4119963e0334080811894570c0c0ed8a2a95030c1c5404a1986ce05bc50c48fd86c60e6c09588fc954f0c0c5364a9984e2097254ac291053d2a4e18a831e855b0ab40ec82c495230664374414b869e052a04dc24d04a2026a540c2af01ba0b1a537c199154e26b2527c103022128fe14584cd036528ee03484b893a304fc4e8435d870a0d7251bc069144928b6181896e942b0184512425581a20952086c10d0361093e0ec824f04c128260cc808a93d30c0c16349d1833205e24e3c10302ed07861818a6f03c22972061c86105da189a038c0c30211014e029807087df0fbc0a7435d831a0e3a0a5c35d0295135e1ad84d690af06640d94255811627cc4d6409184aa02440a443b594ea0ed426b46058206215a0a3c36d028e0d122fbc1990ea517d630285f50bed03f606880fc936303444d6498984e20a820a3c145028e0042302c19d033e18124b2c34f12c91dbe3b7830b0ed91f563ea89ad0e3d1d560cc819d0ea9261e0cc817691770fe4234488382de059a42bc9ad0332261a402c13f027a1d5a3a6ca09136d1ae64c48ab08d5703bc4ba46a586e626dc3a6463584d227ba227c253045911161aa89e887db1fdc135880487bb29ac0a742f9854e28b20d1c0d907d901b6020806d016e0a84020415b8672096a0a5c35711750526116828882271b5c06c874a80db0104138806c80f30a9c17c406d80da052c03c83dd029101e6036814900f2052c08986af069e0a9c4e38672822701e4089414b808202e40c6814a8227044c1a784450bf62b5c2f241138e3e2b5c3c44079808202e40c681a3026e06f2036c06d02860ccc0a4818d070a0e3c22780790d4901b60368afb110901b6153806d02922bec31a81130d5e2a44339411382920a9c389888901b20d3c1ba8ac108a6115403084250756044c0ad812d063e0c2411a82f88c6b2bec40340798e262b5c3bf406d80f2052403683dd8e361aac56b878680f301040c68afd06d6069c42b80b700f101b60a4806d054e1c4c35280d907ba295c172877f1106069c1fe4149829218d41c28333031a))) (q (q (ReplayFast.packedGroup 6 0xbc417b850e865f0bc411441e1865e01dc5538b09019a078441c86330fee21243b887010c461ddc09e888d13c518ce17b8632907301dc435883913ca0bdc22989930eed223607d83eb07ea25d243bc60314ae17ca435c71f14ae1e2241cc5e514ae17ea3c8c5f512c9078645481e08eef1dc453a87008c6709ac31941e183c20cba2fcc26b10f110fe0d683a712790f4e0818982817b2794228896105c6258c120819d08b6103c1fa8453132617ac24d8a7509ae2c1455c81b1015602f2114c0770bfe0bdc3bb41d9837a0bdc178885903b217ac32e85d5033e040c55589e483b301dc2fc82f10bfd009e19f829107a5008e0118027015106ae0d5883882d307640b441dd887e0a2c1144169855607740b4433d92ba0b1e0328a98800b00140ee82c7055a0d24162833f067a0cdc3c847fd83b62ada12fc1db04ea097a165c88d05da18da07ac2ab06da0c5407a82dc84bf0ab4162833f055e097a163c2cb058e07744f0401d803a0232332c2f705d6194a03bca2d00ed131e1c284c683c70c24520407780ee1ff433281e3165621ac17685b290d7199403b81e30ffa2cac28747fd80ee078c332836f16561ff2434c82d05da186a332c0770c5118ae315866490cf02ec4e0462990ee18a432846658cc20bb4476462b85ca0bcc332462985da23720f1c1e30c56078c434862890b321643034059849a0df402c828890bf04dc549462195c6179a158c26b0c85072e1a58383049a0d1203bc1cb00ee0c5413a836d01ea0ac416e43418a1a0bcc2d44169869625740a3407781ea0c5403b8167823a0c7a03bc1cb10be0c541b682dd0682059c310816900ee270242fc1cb134618dc179888a86370c1418d462187fa0a52159c62105e620ca158c2b3067e0ac4032825c83970c541b680f503951f0617b82f10ca10cbe3e08b2c83970b7c1a082dd067a0cbc0e5485985e218323e2c86b05ee0bc433047c185ee0bc431c4791809e09823b0c70705e21ce22fbc2f1115d13de228896101260634171828b163a279a1dec061141602720dec1bd077a15ec2ab852f052614121dec1bd0779133613884cc877b0cb42c141bd837a17dc27b85f70f821f14153834f077917de196886689ef13dc42f41bd907e06f43dc88410e020a4c31144f78e0e0a4c31341bd865a21220bbc0b9037902fe0cf8141069e258c4af890308a6114422d84f7015a10041fa840f048205dc0ae89bd00a202fa052c5f70ec217dc05287ae8bef1e440cb85f70ef90cb642c8b0f065908de544823705fd2aee06989a893ab0c144cc43bd877a1ba242cc859065a21944ea885a954b1ccc0204859954a216455d832d158e01045614ac7869608c255dc85f10b30cb442c883f13aa2aec3824859865a275442c4aa5954a2b1c566c7071622189a563c32d107e09c42428576958714bc55dcb110a092a962bd832d154320fc42f486985da21a2222c2a708892a162118421163d121612684848133040c04c49d393a6178a502caa5140929e60e98a718652162a4f7c24d0341274e06c85cc82db05b404e483f84e227ba1ccc31713a50cb641f832d0ae60e6441e408581a629a4097842b07aa0212536c30514d9131e27d806c87330a441cc84c6946b0a44563444f852207442278286865b20f4196883f06c6269e14884c6865b1ee441e88410ae60cb453c883e865b15cc42387f7108a20fc1c08291065a28d453884fb10861dc434c8141032e269c0818ad708a529e61488a8494e30dac263432d85220cb4263405f80be0a1a531c0d5054a04f456e8aa0941b283453441bb84fa27ba0d2c1a5037529860ca8af487c30f845034a3d94d2034c09783e187c210aa315c2f305ca18aa49cc28b1271275614889d487370a441cd43bd877a181a242c48503a1289e03080e8931302ec4c44a218be209bc5384a15831a298a4adc195030504360cb810d12b505561528154806f00dc48c8adb12a100de5308037122902161748956803f021400f826292ef0ce4139897680f327ac03c49dd95c22bb21f0c3e1149d253e0fe894e93b725344a981f912a906060c5818080d70d4c03549b984da098a12fc06504bd25b605b8b3882ff05bc1b38a2080bb05fc02e496392be258c55849398352276a3fec7fd0a2a0b9428847fd85d20bcc2de467f952e17cc06980d50cfd045e09780d3022d0d0619d834105b915be0c9856f0b1d1fce138825a8adf064c0c78b25031615842d3856f0a7e166c49c83eb0ffa1fca49cc53f142a26ba3fec1970ffa154a372c2e70dc91ff60ca81990b860dac148839e8fe70ffc4b0824d15ea023c0e88a790b860a2c1ac8396881310240d947918bee1f221a8c35105da0dca3b5c1990ea1041e02881068eb315f417685048ea306cc4dc89b68c27184c17982f70ff9184e309861a82f3065c0bc474f92c227ea3a2c13f0e7b0354589446188c227421e9ca3d05050e9e3ac876a86fb025c144406b86aa0d3c3c8406580ca01ac0084037840600da149c2f307a507c619781f0809b05bc1be4013809a004a140c139074d052e1c8814a828b051457541e385e22b0a062c2810525013e01380c4804b00940e381e28087013c02141f1866e0d0419e81f0813b027439e4733860a25b2394c3f902b91c6e17a836103d20a9407782da844f0d7c5134225862629f20fac22703ea0892372c2a50dc9) (ReplayFast.packedGroup 6 0x1ec002871500070d544b48b1900320dcc22983ab139a0a9c22883f5132604f450580cf0b160f24001824704921102022c06916560112037c19b00de057a03dc355000a0dcc2298993017a0504114883f00f6078441f832a84530d54002837308a6264c11486c50ca22bc439c422986aa0a9c4ee896a82830dbc0b9800504a202f40468005028208a44ee84390e7108a61aa8a6712d105060028041056e047e08f867907a61bc208fc35506e611441fa8453132610e408f83d3032e0b742ea411f8b922bc430640bd86aa0234002837308b6103c05e82690282047a0f0c0610595050615080b115660c8208fc005011a02f4178826906aa0dcc22883f508a6264c034883f0562098c0e981630ca21ce416e819d11c102f61b781730696001405e8271107e08c408f843f090a168208fc35506e6114c2128451064607840a0852a817b023400280bd0b52001404680bd06aa0dcc229899316320a5429b40bd86aa0dcc22883f508a6264c15882290e7223840ce811f05ba02f2114c069045101ee1388355000a0dcc229842502c600540e98263093a01ec382826b05550cae51285a085e316a400a8536856f0d541b98453054e2c640f081d31516091459d86ee84530d540f08b190e5a074c4b9407387060da402ec05d0689007e1388073003e0a82046c229000a0adc046836f02e6159418184a70ac60944135856684a309c449f408d85e208a42b2407384e20974046825100e50bc615b822905e10c8e15382bb13960caa03dc271054201ec13d42f1800a0d5413882f100c2098c0e981630ad50bc61aa837308a6264c505852c856f15a4114ca2d0451006e0b9801a845300141148b2b056e20fc1f642b786aa0c8c59582f106e2114c2128993056d0bc602283ed157e0bc2022c0b7032602a4022867b04e228c413142f185e2202a191c35500c201a453286f4845308a440442f185f21fda114c355000a0bc44ac822915450bc651682f0829309340a442f1800a0d541b88453084a0bc43fd82f9104d0bc647f8229956e074c2128a2f0ffa209a00bc7830dba2c442fd401586aa0dcc2298993141610e422883f5027a0f2400a837308a60eac15389cd02c6033c225805503820f1400b410d94ea001408682dd15e208a2086c5d9021a183a175c65d15e21b3a16fc0d514e90b761aa8a75075a03e458242cb941614e215bc2b70c361a5457886fc856f281c2e585e101a619ba125c10306162c7a117ca8f045d000e00c89cd054e0d5409e8a0b019e162c1e481c100aa092c00142b38f1a2b0434042b187021cca155c2f90e490a5652b81d3056e29c2143c27112fd03061c28aa4800f0304003405d86760172048c00d0121097e02b832281930bcc5684007800e0322117c10d0fd508a60cb868e83c30ddc2298993084a0a9c53c8a2e80b308b402c405d868601740e841cd83a628ba0dec84904d621f2093c26d12fd047e1858962817f09b424e806b03ae08b2053c06112e50016597800480cb06a4143401d8eb61db2002c01d017e0014053811f0186019208fc26d165207d403d8317164e0c7c19c80e1823a047a061c30304bd029e516801d037a2cac0614005945a001400e8b2b00cb02fc3144005945a02fc31580e1017e001400e81bd150e2ca414580b1014e1a1403240e1803a219c00240a790d20b94179861c800b0d0400e858703b6029c52a82af0606001407040c3859602fe0b3801d017e2cac00e8127017e28ac0e6804100ee030a0e6c01d024e02fc0c88ab700d202d40e680a8824f049c0b3c31302ce0ff2093ca2d024d0726181834912f1049e00e80bf165602fc0208077024e030e0d680c300ee0dbc071817313ba24a2093c0bf10fe078414a831503920a0c19c833f024e0b720f0c31505be049e09380b5134906f628382f30b11030e03b83a7037a0bcc15980c3032e180a0dec0770bea0bcc1d340c38c220bcc3f740bf803a02fc1818a2b154e2c2406680770a8a0c6418485910a621ae442f8564817f02fc27f82f30a4502fe00e80bf05e6030c0de85390b522bc415089930162102c4df88670ad506f6134895f08a6264c5788538818701dc2a640bf817e143c2898501088a141a05fc0770a05019603b850305e6153200ec065037a20fc05f801d018506f605f801d0eb102fe03280bf107e007433240bf85d60bdc00e851080cb2c1c00ec065003a07841a580bf037a07661c284fa837b28b40de40bf80ca00740f080bf05560c1c54080df055a25741638578817f019400e81e1158e06f2035c0590971019651681e100ca20fc00e857b003a0bcc2824065803a06f4020857880bb0a4402e839e803b07840ec8305003a019454082ad000a0cf2032c1e103b229b416688a905e20d2c11882f704521f1442c8613056202fa00ec1d9060a0bdc0f087c105562c2454082ad01be17dc3118aff00ee29b4035818b06de05cc00880cd00ca08bc02d8095003a09a41ba845313261cb453a85fc8c4707643e085f714da2a040f082ab01be257458489ab00ee0c240668305055a2a0417b806504ba09a43c888768bef22a40ec44b394e612cc484820f122111261e6899883b328b40ec432f826e0c7a0ecc1e103b2188c41f85f683b3188c0ec883f03c107663b0862300820cbc1aa837508a6100417882f70baa197442c81d902061f1450f84488c47)) (q (ReplayFast.packedGroup 6 0x5ac05c8077136e114c2128173165205942f14173824e028e03b80a282d7066c00b8121024e01dc4db8453084a140450e808103a6087c29741278cee01dc4db8453084a05ac09381650ce105ae0fd85c482cb0be404e4121833601dc00b8a2d0242068c2e7807703460862090c67300ee08a4051c9b708a61094577809c812308542834021834607ea00bc017145a066c36987490cc2034403b816b1255005e0cd8077145a26dc229899302e6028c090820d002e00840c48650804328b4143820c802f028c090820d00ee1ce41a589b708a61004397824d06621bc41c180b903222694453809d012206540b28103002e05ec0478020841b01dc4db84531326084c31c412181460db403b89b708a6264c2878539136204842af40a38cf2148c362836d00ee26dc2298401132602e40c881210d1a26bc03080a3011e29844d24121824213e20b9c19b145a08340b98a2d043601dc4db845313260a1c3288739031326c406087e082e728b40cd820d00ee26dc228896108a60eac4c9850f0a722bdc4d8813b0abe06240b9421b80ee26dc2298993145a18e42c4821391020cc43e789b10e2d0836354820d0d8a049c291420d80ee1b3434e86cf136e1164216834f153a1ad20cdc005043628b40cd822f041a084c2e9422f945a086c0cd822f0d962b0437382498a3a0272117ca2d043608bc124819b136e114c2128a1d03a6068c0408707156e14da124ca2d0436066c4ee81850ced066e328819b136e114c4c989dd0e7229d43ce422f843628b4117820d136e18e422985cf166617a2117ca2d03ca086e10d8a2d131218fc114c6390b9e068c2f2421b84360924117827112fe093c1148b330a8108a62298228849f09c44bf85288493086c516819b8e921ea40cd86d2845f086c516889b0d5e2b0438f422986e62b04373421b9312086a10fc26d093a14d210dca2d136e114c212821b043e068c43380810e01087e4db845313261e0c578871684371aa410ccb110ce5085658885308427068c2f4420d8bba198456085f2840f2c443964201962214da0fdcb110a31011624e804483cb222c588871483c32a5c387414d829a26d20e3c191071d05a61a48383049a12740a28168828f0e0c1268146817b22cc431409584e2016200dc095003501ae0358586814b0a2c058829e80d700342c2405980d612e424e81c700b1007605e80a503d200720cdc0d1087100de01b8223065904460888ae70115065e5428a0680e70934013807282f307a414c407b80f6211a04bc29b012d04960928123073905ce2d989f70b69057e15282d8829309044f9410d821a20740f24141854a0b5c25e82bc823f0b441678934821b1fa441581970f4102f605e87d881d30d6c1ca872908d102f656f819f0eaa1ec2054c4bd0bdd02360548207011a252c10089468153276c4a7894904062512046c20d03f6254203dc1d5113101e603d8079043e084c10c890a80f701e403d8215041a246203dc90f0436252a03cc07900f6083c108891a80f7245c10b895480f325344a4821d1219017e03c8a06806f12cc01b4045852e2a1a006ca350522017c116844f001a025a00dc24d0292071c144401793f229dc0a34015865a1c3a001c003002a154400b801500061e5c51b8786802f000c3cf8015945a00540018783002a000c00d854d146e1e5200ac01b00060014022801508a6109451781d3002e09c424e826300d21522022c01704e2011403d83530a8d01ee0b181d3093a152200dc003000a006c3c0854b0f261ff4034824f0292023c04987750f160d4c1b884530802152c3c087690dc61d5c230874d0f420ac4341401b800600143c0854b00d21e2c1a98793097225cc13481d316321e7200ac37306a60acc36f400380060234054809d06aa00141b984531326116c207845107ea100409e80e900c201ec00d836f017a00542c640bd86060d241ae810c815320942b68a37101d02360468003003602741aa800506e6114c4c9845b081e11441fa8401021a1a5c578861e811b000c00d80a880f701ec00d8003013a023405e85b5000a2b0429240bd817a04f4002835501d201841b98453132602dc52282eb000a2b0435f40bd86aa00141b984531326100422883f508b6103c086408d8006006c04e807b011a02a602085ac811b001421c835506e6116c20784530802264c11786c680f7000c417800300361a5c0028ac10139006e001801b0b1a01ec1aa800506e6114c4c98003013a282c030801b144a169203dc01b000616b200dc01b000601ec1aa800506e6114c4c983bd12da20fc1aa800506e6114c200808f02f2000c3e880931109006e001888f000601ec1aa800506e60ac4182845b081e114c2008193013a006c03d800306aa00141b988c511d213dc3f2407b800601ec41f880e80f7000c414405b938617a200dc01b0871007e154830b0251006e0668ad2802b27c40b9801e800728b4002807b00060054298871104d61c045958714802b005444580191656162200cc5f91081000e03d80190a6200140018588803301ec00d87170036006403d8b2b06aa00141b98453084a0be4380401b86de00641aa808d000a0dcc22989931416018421c80cd000601ec22d840f080202f408f8b2b016e063405180a900b6006a05eca0b00c2064c4b6830515a6220404987ce8033006403d888a8033) (ReplayFast.packedGroup 6 0x8ba04bc29107360ce414181d1035202dc04b422f85220e82091c123097a296a114c30b003e0ee45584175820605d210fc357149100b601685df0b8e03642ff418787160ccc0c3421b800a058a10cc59b03d216020a5c1990295070e40b82e91029067e44e8a6882e705cc0cf88090c6e042c2c38041111e1f340648714822306340a18093142a061c0ca81010221067e0e1819f0e2908565118a68833f161c43f83830392222c2c3819110fe0e0c0cf84431121067e2c383891122294c3c0813d15fa1f3410a8195033e224c18b8984842b223c0b980d90206111a106c0771581070e0938a2d111505ce0e18891145a05ca103cb110c1507761b3888283871a9c2c38971070621fa0d0c1dd13fd037e2de80df11c9044e13484c681bf1d2c06f88d5032a08343f881c3106e060c50a83430f5606840ce88f681bf2354103820d0fe206341c28a5911d6044c10a88f701be227c20c846881bf08343f888d5113e037c5414215841a1fc446a89ef113d083610386d70e96070c41b8663019223ca103c89f0696081c1c188d4840f13ec2de41c38b7a2394143889e82eb066408841498bb605043358ae90cf9050632f866b0da104161ad815d1176263207fc12f01a2278a07ecaf1025e03f2009c0130e0503b60cf8226819304bc1034013802628b4426408783320324172876b15820522009c01301aa1892009c0130f76083442782a5135a0fc4214862505d20af2009c175041a0ad41968855010e213c15288510616189406a82e9057a065c02f8141084610ac08081c3083e0f542098415003e0b6422e83b30ee603b427c81050ff204bc08b801301fd06060a18180834701dc0d1420d862a18941068703153e213442882a701aa0cb442a8213131e214a109c0051201083654f884d01ca214c1b286b31095081e0688a4f138a26c2100c277139107ee54886f2839b0c0c554822c82f71aa4572871681770014072836d00d220fc0bd89d7107e02ea0bdc17b04d212e405d417b82da0ad40bd89dd0312297c4d3867e82f70274588817a82db06140b640e5824e000a038c1cd13a5008e0fd8071070a063452c80e5016e008a0fdc04100e107c606c844c837b06f44524111825e04420a5c07712cd037e145814a81bb037406f8a1081bb0c1c15780dd0591037e19f80df12b907960f889a10589073606a80d30ce1066e19688028313188457180d30ce905ee04e80d90bb1052e0a5839682e7079431b40e781aa0272007c00f01cd05964d7853d15e9049e15a810791520252060c2b50129029e5608688812b038c00b409183a60afa039c94105aa24da035c2a515b90116136804480bb137c3a78422804f0014013800d019a0612013c0270a8214c429b834b001a03344d4853b00e614d2013c34f001a033400289b712d6114c1538425132602742a882c3156a074c030858d12e61692006c027145a16a40138a2d00d605cc03b85890b4200342da85b9136e01742288961127216242d0824d07060d2c44b85b3028a2b14163406b802e28b4013856a80bb11444b08453080214e42af89d1132e023c59f85a0804f024402e817300d6069c1c2812706d601dc013872114821694060837306120a9c11a8464812301740b9806b0b0e28d42c2406b82e601740a18077012201ac04a80a7018316943908162814f23ec03b81cd00ee17042dd89b706da114c38581ca812b05cc03b8ac103a60754563851f0a4229fc28d406b80ee150429b8535136e0934229842500d623ec15d853b05460db40e5406b83a60754508852e80bb05cc03b817b012a0e041b5806b00ba029c2cf85ad00b209a41bb8a1708a601842128164814f01dc00687210b4a0dcc0b182a7018101ae04a806b02e502560bd817300ee005c0c4819b158206140678095014e041c0e6c59d02c5041e03b85c1090e0d3c55681990ed6166423183ad015a0a3408340958ab602542ae419b802e05cc0bd818900ee15c42b68555069e029c0b1418980ee15945888ac10b22156423d847d069e06643b5814988c6259c1d680ad029105ee2988537012a14d2013c34b004d01761a5855b0aba009e126802700b9029e0e981d502f616c42cf80a708bd05ee09f817b0aee1c8451389b882f7093424e8973142209a40308a130ae905ce00b800282d7050c0e54165839a25ca091c2e9053904864bb8378823300bc12f40bb840e191a00bc017062e0cba051c0d50871005e00280a3145a02ec00b88e116221962060c45308a2074c56440178182005c05c828102460ed2060c0170182164405dc017017604e418280b5023102ee00b80bb0146059409087b7040e14320b2c0bb145a16a205dc0bb002d04865888506817704e418280bb02330ed40ca89b312cd028e05187410232028c41f871e8233028c2a040c1831e0c1422440a3800a005c05189b708b2063c1828139013a26cc08c40a3945a1ce45168021107e14e2010ca2d0e2d005e0cd80170042028c03b8ac116221772051c0210e8200840cd801701460a1c010854081471c7c03b8ac10d5d008600b819b0242028c01080770346174c0b2802100ee068c4db8453084a0a4c06a8a0701821a3a0b2c021024f0804286402180ee008405c8077034626dc229842516222ca42e682f90bb100860d1802109fd028e090819b002e049c0b280a30bd1059600b819b0242)))) (q (q (q (ReplayFast.packedGroup 6 0x16e03c847300b611e4062847108de04f401c803d025e034408740c5818a01e423f40c5818a01e42468097090103160628079007600fc01e84770912031c18284050866273454d848303ce297406689cf08e5031e03c805b007600f423b84d108f103160c5809b00f2031c4ef409b891601e604d80c507b210845168078818b026c06284ab00b6132c01c8a2d09e628a424f40c58136135404d84e3070615bc4ea409b80b606ec0618041018a00f401d809b018600e426184ed01461284268840507be2a7c4ee8114818b026c184803b007e00f426184ed014613a42688a0305f9026e062809b06c60d1c01d803d024a051c0b78920828f0e040a6822c824b0d8c09240c58136031447e409b828e05cc04d8b20828f0d8c01d803f007a049449140c3879a25c204fc09f0541016e02d80c3027309f427340c7876e08ca061c48b018e030c182813902560c72063c4ab09fa12d40638a2d09e5031e01c803d13b1030e25a805b01720ed406184c100b605dc0968039007a12ac24f80d1021e04ec0c184e281872a34201897b018612ac4d8849e8187016c05c83b480b7016c26d40bd845e139a03cc4f3139a13f202dc4eb0902016c03c84a1007600f402080a3139e034424b4079870625c202cc0051581013e0938003041a042201ac14f021100a6189831e803700d44d080788033063c4ef4011817a18d400c8011000a006c1a9837308a6109410385a4803700642998b110a1100660088593002209ac2bb85a101861612008c011003215fc13585988033004400c82a70036097c109401b817a025c134800506de06f425c849d00c2074c192872b0435006600880bd012e0064516812104d622da00cc2690022006425c8061049a001400d80030252114c22883ab12c206840148169050100a6516812104d622d200dc269137602f200cca2d0031004605e8097070609a4002801106a6031c1a584b9049a127402c80610052074c0eb81db001a006c0278337028e09c410d82818a72003406684390a9a244c0944271801a0334002809d030a16d20a3c5b9004e086c0a388fb11e9031e0638263945a1622063c0bd012e031a008c0bd012e09a40088a2d10f2031e006858d0b220334153821280230e0c1a584b9049a127402c802903a6075c0ed800d0036004402780c7069a1654013821b028e23ec45c40bd84c6167c131817304d2001425c849d00c2074c13880bd02120c94140427182e612740e9824d09720e0c1a581d703b601642d6800d003616a4027834d0435098e0b98269147605cc1348271017a01a413181d30e42086c140ca2d115e0482138c1730ffa2adc462872103a6086c4604025849a25cc012828884a304f4591819d149603e40824249935a028a11bc09d000a281a113c00506e5085615282df01aa0ba4507420784be281a0f7c2e9025e034c10a419f833e022a0d4c2b501aa038c497419795b207c206ec1db01b9051e1a5814680df0d84037417f8a0a058c0dd862682c71414316862f000a05fc0018a2d065a048431882a7069e04a44b5816308a611440e989fd0696178c0388ac9060a0d74303417f82fe0606516812082ff049c317412980ee26da090c841154215ea084c0b711520132065c195044d01360b9804d145a1ce2026c05b0e7e013439d80bb0a6d016e29b80b7060a064c235872c809b032c02d80770e7e17a4177804d0e0d016e065805b02121cfa02dc05b01960d8c2f4898b05de1c1a02dc0cb00b6042439f80b703160e144ef410985da17a202dc7410dc61bec0518109156211a41fc805a82131d04080c30b0139032e084873f000602dc166810901961cfc352845307561d0437d809d05520c2c17d814b12ce04040518195030104264c881090e0e1c8c0f486e3016e0c1416681f304a217a2084c0cb0e821bec02685e90dc608a404e40cb82e602dc1588536816f02dc39d8129049e1cfa05bc2cd013a19dc2f481210e0e0bbc05b830302fe028c0818173055a07bc39181e91276032c08440b7816e0272090c09d024202de39c80b702fe028a090c1290e7e04840b940b78cee040c15a82a902521cfc2f489dd05d229a451e819708461bec184830b07ea107c3a080b714fa1b8a00fc2e914d212f400f412983521cec51681290e7106a6516873901ca01dc51687390cee17a44ee81a9044a0ff437d81a7025e028c1f0809c835328b42f486770e721d041a7824882ff010429b412993ba26a2086c0d9054e04fc08189ad16360fc41ef8433046d02de0948a43044d028e0bf860b016e04343f380a30fc228ac0b940a383521d5c37782f30145043612780b7835202dc0868172835305cc0bf81a901861f820d4c17f03521f9c10386ee84bf033400641a986ce0de20bfca2d03521f9c12f817f02e5097e3df87e10dde1d5c30581b983aa0bd406a8a6b05bd06a637782070fc102de05b80030fcd04363f1825f0fc2182c174810d133e06a2086c25f0fc209dc08641a983721bba086c7570fc6182c0778a39021a06b449b8b310351097e3f18757060604843df81e50fae07a4305825182360a62127c9c9045f09dc0b941b98f7e0bbc3ab835f01de201406a81ed0fce07441fb842f02ba057c0ca8b17037107464c982de83731d5c0ca810d035205c40dc41a98dde1a2c50682de816f1f9c0938a2d0fc1025e54a80970256) (ReplayFast.packedGroup 6 0xd1c43982a71636265442481d30f92004c21e824504b609a413784c70af104964c88022803f05fc0c380710032008c00f816504de27240bf82b5065a008c0098a210be201a41b3812482cb006434c857302a620f4422812f0c0a278c3dc81110ee1007e34d88630ff615e40ba80410f7d00660bf838d070e008c089801f00320594011877b042a266c436401f813a00660b28387004605c45168019065a0484038817f1336007c09f874516360ba453d87790d3e26c41f583ff13d1007e00f86da82e305c41c68387004605fc0c5818f0f86277c01184e7071a0e1c57c8269024201b403d418f871a0e1c01182e90225062e4cd802282e3008c5168121070e006403880e302e224aa0c3c38d00460e1c4ef416594a6008a089caf9024101ee011857304de15e2011c02302260014516812101ca031c229842500f608dc04e80cd145e031441f800c80f7008c516807b0241058e008806c82270604566802280771dac058803a80f72c440b1403b83320592011c85b0e1a062c3508581145a048406c803b0082024c089807b03be063c0118186831f18d426341138696044c502403b90ca062c3508a2d024203643e389ad1326102c1f583ff027e0cb443a8581031e00ec0b1418f83161a8405c8871134a06544e3418b860a0e0c2c081931332211a0c1c1ab02fb000c0b7ca2d020d051e4ee82490211047e08f887b0b2e275c455411f945a22d435b872701b2051c322816f002622c450c811e82df05bc40b8645025e1c9c0b7881704fe264451c878f13c622f20a3c727145a22d40a380de82df05bc0bcc4e704fa02f20b7c0df145a049c45a411f83721e3a039c11f00e5054e0b98b2f145a202c34886f502d220440a9880d0c2a29a421583f315e228643b1416990161a440a9880d157618520a9c169102228b440586f5101e000c00280c708a610940a98a0682d7114c06380e482d30ec40b9415381aa18520a6c13d0f65051e5888644818f01dc063412981c60032053c0a70dd504962b185830afa150c128823f04ce298a01cc0390795021e01c8086823b00e41d1411980720eea08ac0390231043e01c83a4809700e402540f580720efa079c0390781038601c80f2819700e41f1401f8ce21c3c00f8708818b075438040b595e61cc2014c2b5165e00a407180c5031202d2062c11d07f902d6065864b165e032c2e8839100b602d406282a501ba06ac2fe40cb87222cbc02d80b5018a038450d83631302032c0d440e18722016c0fb81f2818b00a4096839100b61cc417384df08560f542f3895703561b82014c99d165e0e4402d82b501c20b9c01486f90cea038c0c480f50bcd00a61c8805b01c20b9c014899d165e0624062842b07e6043c30c869315e226443b3410f965e06241c8805b01c20b9c01482b501c6249c0fb81f3125e07a4320812f0d610386014873101c2267459782b510461af406c80e30c9603d6097892681c30e4402d80290169037606c8a0f14e9032e4988089040a241a062ca0711a61afc534864c816b0bd4173864a80b7016402d8a2d065a25bc586830511b2233c360888704ea02d40708317063d02d639a833906d6096c12e879903a6018409e815280b7016c05a83810392016c062859e816b03142cf8005034a02d409386490f2a2abc397813d08a611444c983f515ee1aec5368399076a232c06587dc818b28b41968b2b024e026e51685a080f328b43974067945a0cb202dc1ab00050166464805911b6016c42e888914422cf403e81b480b31cdc02c8a2d11a1016603380590d85019e002888900ce234402d885d01ba2322033cb350309016e327805b11b60bdc51688d1148e1cda02dc05b04ee222202dc9c900ce016c3cd40678c9e019c46888d70e6e0744217871b1159019e46b864f03ee0c0c4c8811b0f3622b40f2817880b72864464404791e2025c46f40238046241201fc2e9159500f6134806680771f1c50488008073011c087845309a600fc023805b007206bc0018005007600f4212840100f2074c47d82bb03ce0a8c193836d02fa13840b584be80f3026c3f980788137011c12684e080f313a4023c03f00b6001402389cc807f00fc51684f0807f016c002803f008f10ec22a80c6807f016c01c81af0006011c03c81e706da00ec01f803d013613d4094845305fe100415184d1097613740a181cb099d026e02d8039035e03d40014079807e00f415482fe808f28b402381e7021e114c1d5840100b600e40d78003007e00f427880c50552069c0f18300808f043c229840100b600e40d7800307fa069c55380c48073016c03c8039000a026c0238aaf096d026e02d81270135011e02d8079025201dc01c809b008e13d201cc07900b6051c08a803900f20494272414780721252092c05b069e089c02d4047844a004451981e68073026c02d8127002e011c0028038808f016c04d801701c61edc2674039807e00e41a48303038e011c0e6891c822b2a9c1a881e680f3026c2298a2d024a0f6c01c803d028e1edc0a684b1094a01e408a414d87560f6c01c803d139a12a4544848f0229051e267812700b5049602d812709b903162588a8d0975026e0628a2d098a026c25640c580b6132400280c5145a1312087c05b01a30014063c01106ed031650389eb1399026e06a849080f3034424d405b813601e402d899108e9)) (q (ReplayFast.packedGroup 6 0x109405380cd140e049c02783050802264c0c18153016a064c03c87d5046e00ec3e840b5814e033403b81850a61029e014804f001a02860c980a0814b0c1405a8028809f0304070804f014e03d434480a701a2013c0b980e502a6029435740a78176039403b816b13261094027810b03a600a44b98061014e041c4d780b6814f05ac21280e500ee02ec02780f90215013e06880e500ee05ac0278b33014d042e51786d481a30ad41b780d10051041e07a80a2814b01dc05240a7907e1c7c0a980e501ea01dc05380a58332029202dc05b018d03e60e981d5002629fc01440f582c6038615a8128814b1d44052846281a3025c06881830082028c05b88e70d92043402340d18306025c2d74047805216dc02380e101a220c2070c0e111bd03b6136824d13ea0092075c7b5135e023c1f581cf05090386143889881a3197c3a380d100c61b440a0812f13c61e9c08885b681a31d1c3f681af0f5a09543688383012216da065c56f01430c1405a4025804a0282061c4b90051009e40986f7145a030c1d8802680bf03640cb40279036009c02f8453084a004c516881505f2206202fc0d11035009e40d802708a6017a013c81b004e054c55b81d3019620540028425145e2062013c81b0196205401380c708a6264c21286f7000a00340668b0a8197159c3fe81528187185c40a80d5023e030c40d81ed027a1d940638453084a00fa061c1c3023e205401480c302a609bc24e81d302a9030e030845702a502f604b8028816b2c0c1c7409996062bf2048cb0309f501e6581835c80e32c0c56240679606051202dc4531326051a02cc1070005013602880ca805328b402c8029104200a402c861902a6013401480590ece016c033827716421be44e4824514c6208a02cc059017a016a02cc05b04f2019a026c05b14a600a402d8a19103d00a6014807100f100a6014805b00e21b8450c804c8053024402d802900b202d404c8071013902d605a80710e6102d602d83b1009b01c40d7804c81330ba411440918bce01c604c809100b601c40148059031201ec35c89e3164608fc02880ad048200bc08e409980b6030c033409180b626440338793107e1dfa043c06f151d01ee09e819d07dd01c6516806701c2230202dc05b00b2060c038405b80f601c4001807100ce031c03b845308a210941d58961010e016c0858091140e068c04c86ed031a050c4fb8713017602d204cc07100b6024404380c708a6109403b8a2f075608d404c4091945a016c0438091020601c403b807b10422ab4397409180b6042c0338091145a038641f8880812301043ed405b80ce024402d87cb107e1f6a02dc06700f6016c403883f103d016e038806700b6064c04380c708b6103c228896108a610044c980770ed626f40a58997007602b4028830d095e0472048c05b16060764033405b80e228b402d86ba810f22140708087160601c40338011098d021e070809100f601c4043869303461be2043c07100ce021c070ca2d1199024651688cd1606019c182835d012222140388067010f02ec0638453084a01dc04387df0ed6234c05886e501372ca4009408781222214038806701760d3c03d80a311861364043804c812301ec4124085845608f202dc0c708a6109403b82b50312281c02d823680f705bc038c067110e20fc463406f833a0fac4c98961081628fc1714067945a168429a850b00ce169c2cf827d1392168c2cf8a19042a1522033c5850b3e026c01380c700ee114c00680cd0a6a264c21282e1029e018419380910cd9018e581823080bf031c001405b8d7e068c4664023880e107407080f50062018a00fc051002b02b406540138046005409c801f00261ffc421805f00b6008c00a801304de019c19c834d06ce09743bc8061033a282c1f5899312c2102c1cb81b305161332033c0230be2005202fc013003e019c437405b80261c2400fc0230762005600a824f004500660ce83f70816119c03781b105c60144146811c802b2184009c0150032016c033801300460e0c22181930b050066033801f002a1a8c38781570031007e00a801f00ce1df200fc17f002a019c38782150301005602f80150026008c338801f157a0e0c382401f80be00540bf86f3145a007c09081fb02020ba41ab89fb00ba292423480f9084e057a02fc01500be01c403d8557004625c41c187bc80f728b4090813f02fe00fc06a8a4c80e328b40908687027e05fc0388a4d007d017e00a801f870a004c01183470462110c0c6851a802b005400980230032007c1c28443031a14ba00fc015003228b4090817f14d2108c2108a2d02421ba4125809c8033008c516812102fe29a421583f31362007c3a98367003229443d7401994d210ac1f98af702760064011401f804628b40908a6908560fcc57b813b00260e1411d8443031a150c2b18019833e07bc0ca80eb03b900560bf81810026008c5348215010a108c1fa80ed0de608ec3744013802628b400a809d003e1c2418582a900321bcc1828671024205fc038818f00be08e408b401f804627241a38a2d0242007c13484c700f5007e1c68023070e277c00c80130de6007c0098670803f004c04e817f003e0484069832d00261ba40ba870e803f0e34011838715f1004e1c683870046044c0c382b5065a007c35181250efa2a3c1f583ff027a078400c819b0046) (ReplayFast.packedGroup 6 0x67409e835b002a00c40008033079203a41fb83fb06161044216813500860b6c1f283e90572003420b841b0486021200ac051002a00e2024c0ad027a0d6c1208ab108ce11a44c9844b07f2282c26b8115079e02ca01cc2a5033a04f41ad8b2305c607ac4be8685019e036406d8467015601444c98a0b022a0f9a009c01300710046046817280070044046800302e500e602780390091013e485894b00d2250a020c04f00810076027801c800713bc00140c1809e1dba05fcb21000502f64c5800281770de400140b9866a000a05bc981000502c61b38002815309cc00140a7809e20ba052c04f1069028e027861a8143013c0a9409f809e06b204ec04f0dfd026e02788288133013c4164097809e187204ac04f1065024e21b8002812309fc0014027809e009a040c0250101023e001803504b6075c21b40799266241c03c892e811b09dc001408b84ae000a040c0030a2e095c31f407784fa000a038c201000501b61d8800280bf2644001405b945a18e202cca2d0c85013e0bc80028073013c02d89108027004c038805f011e2422009c039121e004c48a404992a2023448c403980ee022c4a340179392000a008c37f000728b4001400984ea096a001c009007200d40248011002e2a2c0e98002809300e441f80168013002400b403982e6024c0a98025002e00e4040809b019604fc0cc804701761ecc02c4039831a0e1452c8008805303bc074400b827a0d6c2044003816e000c08480a301b204fc00540098132000c048818d00da09a401c8095068600a411680090092027c500409580722c02048c3850121024e09c8017032202e409b81bf02ee04ac0db401383f2004a047c203002502360ff80128117081400940798412004a03bc211002501c610e801280d3082c009406785de004a032c2f50025017e107801280b707f4009404f842e004a022c1e9002500a614480288073024c014402f805e00e200cc19d081600640d9401781ea0e0c07680e1002e03345168003049a011406880d300be019407c806900b6013c03382c680d328b4001813d00172c6c005405f81ea0e0c07680e1002e0334516800301a601e405f801303aa0bd41ee8064808b28b407080f5012e03b41268071008a2c9c0e98061000601a406f80cd00be0192038c0df000601c403b830b001501de00980df00e20d5c3728107015101c607080f5012e01da034c0f50706005c076404f84a601c2020c7a30d9a20b40a68742806f153428780ef0b65009601b81ab004900f6110808d002500de03180368037006c0094037806e02f41b1803c806f059c05e8041145a03844c0837b161a00dc5878b0d03bd00f602080e080770ba40914025804a0d8c4c5802506c626040128277004a0d8c1bd8981145a077c0b3803783e6022401b4025945a00ec01281028077000c0b380df017a00ec1f8842909be0ba4060403b817a0424001803d05be00ea01ec0bd018100ee4d6808a804b02f41c081730e66038200bc0e513a9002e005801181ca0292005c03b0052013c5168003014e002c04a803d00d9002e0278a2d00060044064800b00d2005c0638359013a0664126813f01b203ac1f783d700c202c40478b270049011e05080288007000c02341078006086206fc00301bd040e001814881eb000c2d340ed8006163a072c0030add038600185ae81a3000c28a40cd8006149a065c0030e390326001883a818f000c45f40c18006195a05dc0030d5902de00186c8814f000c36c409b8006229204ac0030fe9022e001875e8103000c3e940798006158203bc0030b8501a600188f880cb000c29f405b8006154a02cc0030c79004601480030196004401d404f8006228a01dc0030b7d0046001809d0db228b402380d900221fd44d683f10852199c00b80b90006020404d88a2802f000c4734011945a000c2df8003008e239c036826912fd003617380128017000c05e88e6800728b400580030251002e0318003001a005c005800f002208b4126837c802f005c2c44011802e1682002c95b0051000e0148017009e060c001805b07060244002819100760164008883f0f9d0046063845b081e11444b084531326005c00889bd0296215c4cb8a090266090405684a3023900ee47786d30fde01a4419400580b620fc0024011802e1a544d886fc800b0e0c0488059018e114c20089930006060c00b800500221f3c44d801702d200ec38b40118706024404a40038052001400889b708a225840318093012a000c0328a148023018c0c18005009e005c3698029002222dc1a9837108b6103c03b8017142a0cc40ca808b106501960ca89ed00c9016e02d80a702e5016e02d8077812a000a02dc04100b501a60648748809f28b402780170a1d013e0be8017009e28b42f5816f0c36005c063845308021974034818d032618342ea813f0206261c05e866080d3005c06384530802264c03b8029012e198401d860d02862bea027c017145a194200bc079002e00d61268028802f039403c80b7001a01a401a8079009e02dc0068193002e031c22984011326109403b82b504c209740e98a2f013a035430f8655005203b404b80930cd200ec30740b7819a00d603b801102d9005e03c801700ee031c2298425019a0b0c0e981d50026284415e8327132600d205ac9730051029e1e6873280f3039403b80c708a6))) (q (q (ReplayFast.packedGroup 5 0xce412e804904b2002a003ca2d059a001c007800901ce1e92007c091145a003c015803c800f024407b80070079000e5168001059a0e440f98013013e000c071802d125e007449640038722027c16681f3000600041858305023601cc0cc875c80270b340f98a2d0002004c04680b700c60ce4071802d04ba012403c4013859a07cc51681df002600e401e400b8152056c05d4009924a0b54497400380be000416680c08003040400c800105a20b54004800b0142091416680270006074c52d842b07e6282c030808d04b9000e122832904c2096c1f58003015225840f9891f02b2099c4c6400b854a04f41ab806b07a20fac0e98a0b00c202d40504009800203bc018800900320a9409e830f06ae067400f84d7009e0134205844b04ce00ba000c009003204f41878015033a25d4019800b07ee0fe41748993081a29d400081b0802b028400c8015001a0a9409e8357059a009c02282db085e10d422583af02c209940f9808d12a5005618580a101520054150809a8013006409e8a8f01b20fc41f5842907ea01ac0f884df048a074c168800d12ea00240504019861601645168019027a0c3c1ab806900620b4c078804b09ae01544bd843114ea282c06b80751496099c057805700a60f0c1e3407580320d5c187806900aa25ec53a80d700620b4c078804b09ae04f42188057141604c403a8685015e099c07940758156045408c4055861e0064018819d081a11a40d981b105c604c4056811c8097067409e83f7075e0fe44c9844b08da103453a8a0b00aa0b8c0d981b101ae02b4098804b021e0ea4123828e80d3067409e87b312ea002c08283f9015a10340d881310932047200cc13d06160c2400c8059033a1aac1fc840d036204b4516831b0d9d016651680a68033006451680a28033006402c404d836601340d84019833a04f41878357145a126400f897509ae0b4c027826708960062027c685009a292a017c13d004e06741878357009e00bc17482d102ba124c00f402f804e0d5c0ce804f054a04f41878033006203bc078801f09ae01a44f18a4b0362036c057840b084a264c225815100aa00ba034c30f004e0d5c0ce804f006600c4077801f09ae013434280af027a06cc205899302a20a94225805500f6109406d80f1005f00bc0e082ba809b02ac026401f875e0fe4236840d072e06cc00f81b080670a9409e819d06ae002c0ae8105015a0fdc1fd83f9132610b420682df05b606c4019804c809f0a9409e8a8f01ba0fac1688ace802b0054061400380ea000a024c07f0005010e041800280730224001401580fa000a009c223002500061528039019e036c028804901b2) (ReplayFast.packedGroup 4 0x41ab8a6f145a1aa43c187cf025e050c002821e801700440508017001a0ba40058019002e00040018357001a00fc00a842312c20e4c14580b8801b004400b80030a0e003402382c0801b004428380a100020d5c35c8a6f0bf618240588143003602f4006401b8002001402e401980be151200bc01100060204012821500be1e22001c01100061792005c00101de067400540038022000c010400b956203a42348327166d000e00880250e3e017c15a800b0022000c00480c50e3200ec36e40038012000c0844015802205ca009c0a1002301c401a8011011a012412e40118022023400d4011815207d2007c0d500221ae2005c0090002002c0078309063100460ce8001027a0b7c06a825107d601ec4f1824107ea02b40288975004603ec39e8310801f0c14007801100ee004c00a85ed012e021c2eb401580ca005404e8b150149005603b806f05be1c6441f853a80271d0c32d809901fe1b32008c653002202640ce80408023019439d813d0e7a238a007c00302e6022c2d5400b8002001c004c01700da0042003c785006a02fc2a7400381220a8402181f48003017c000830b000628b430082e90f49000e000830b0c0200041858003000e00240058043138205ca005c091001609ec3cf400b838a024a004c091011d001e0038091017a)) (q (ReplayFast.packedGroup 2 0x440508a2d00be000c00582cd000a00dc2a6813d000200942dc400180022b52002c047002200140058262800b017c00280810016000c51680250da602543d480ef01fa019c59588e0800b0044000800301420034002813d033a00a2006c0110016016a002c00b00060014008800b145a05ea002c0110142) (ReplayFast.packedGroup 1 0xa2d0012000c0098001001a0094002805f0016003c003400d80222252005c0110c75001600888a08003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16274 : (runProg 6 (evenMask 217) (s16274,get4 s16274 0) p16274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h84 h87 h90 h102 h104 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have good : Claims4 f s16274 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z5596,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1823,Z3591,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u76 Z588 76),(R (R Z5762 u42 42) u45 45),(R u76 Z588 76),(R u76 Z588 76)⟩,Z2336,(R (R Z4095 u14 14) u48 48),(R Z5213 u107 107)⟩,⟨⟨Z1023,Z6272,Z1023,Z1023⟩,(R Z2745 u61 61),(R (R (R Z4905 u14 14) u84 84) u90 90),(R (R Z5353 u42 42) u90 90)⟩,⟨Z1495,(R u126 (R u121 Z3151 121) 126),(R Z5000 u14 14),(R (R Z5466 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5626 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1865 u104 104) u116 116),Z3756,(R Z5126 u84 84)⟩,⟨⟨(R Z700 u110 110),(R Z5782 u42 42),(R Z700 u110 110),(R Z700 u110 110)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z4227 u48 48),Z5256⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z7333 u28 28),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z4930 u14 14) u48 48),(R (R (R Z5382 u45 45) u90 90) u107 107)⟩,⟨Z1580,(R Z3261 u128 128),(R (R Z5030 u14 14) u45 45),(R Z5493 u48 48)⟩⟩,⟨⟨⟨Z247,(R Z5666 u42 42),Z247,Z247⟩,(R u7 Z1997 7),Z3823,(R (R (R Z5157 u45 45) u84 84) u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5817 u45 45) u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2585 u54 54) u58 58),Z4415,(R Z5290 u45 45)⟩,⟨⟨(R u57 Z1248 57),(R Z7780 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2962 121),(R (R Z4951 u14 14) u90 90),(R (R Z5402 u48 48) u90 90)⟩,⟨(R u1 Z1668 1),Z3390,(R (R Z5053 u14 14) u117 117),Z5526⟩⟩,⟨⟨⟨Z440,(R Z5688 u48 48),Z440,Z440⟩,(R Z2187 u110 110),Z3875,(R Z5182 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5842 u48 48),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2664 u116 116),(R (R Z4635 u45 45) u117 117),(R (R Z5319 u45 45) u90 90)⟩,⟨(R Z1365 u28 28),(R u57 Z3034 57),(R Z4977 u14 14),Z5431⟩,⟨(R Z1760 u102 102),Z3534,(R (R Z5075 u84 84) u90 90),(R Z5566 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5610 u42 42) u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1827,Z3614,(R (R Z5105 u42 42) u84 84)⟩,⟨⟨(R u76 Z592 76),(R (R Z5767 u42 42) u45 45),(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z2346 u110 110),(R (R Z4107 u14 14) u117 117),(R Z5225 u42 42)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6856,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2825,(R (R (R Z4912 u14 14) u84 84) u107 107),(R Z5358 u90 90)⟩,⟨(R u126 Z1530 126),(R u126 Z3204 126),(R (R Z5015 u14 14) u42 42),(R Z5472 u42 42)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5634 u48 48) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1871,Z3780,(R Z5132 u84 84)⟩,⟨⟨(R Z704 u110 110),(R (R Z5790 u45 45) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u57 Z2518 57),(R Z4239 u117 117),(R Z5271 u42 42)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z7522 u28 28),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R u57 Z2947 57),(R Z4936 u14 14),(R (R (R Z5386 u90 90) u107 107) u117 117)⟩,⟨(R u87 Z1594 87),Z3323,(R (R Z5036 u14 14) u48 48),Z5498⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5671 u42 42),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u57 Z2099 57),Z3833,(R (R Z5166 u45 45) u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5822 u45 45) u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2611,(R Z4455 u117 117),(R Z5296 u48 48)⟩,⟨⟨(R u121 Z1279 121),(R Z7808 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4958 u14 14) u45 45),(R Z5407 u90 90)⟩,⟨(R u65 Z1698 65),Z3425,(R Z5059 u84 84),Z5531⟩⟩,⟨⟨⟨(R u76 Z479 76),Z5693,(R u76 Z479 76),(R u76 Z479 76)⟩,Z2242,Z3883,(R (R Z5189 u84 84) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5849 u48 48) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2670,(R (R Z4659 u48 48) u117 117),(R Z5328 u90 90)⟩,⟨Z1393,(R u121 Z3055 121),(R (R Z4984 u14 14) u48 48),(R Z5436 u48 48)⟩,⟨Z1773,Z3551,(R (R (R Z5081 u48 48) u84 84) u90 90),(R Z5571 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5615 u42 42),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1831,Z3620,(R Z5114 u84 84)⟩,⟨⟨Z632,(R (R Z5772 u42 42) u48 48),Z632,Z632⟩,Z2430,(R Z4139 u84 84),(R Z5237 u42 42)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6864 u104 104),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2848 u23 23) u56 56),(R (R Z4916 u14 14) u84 84),(R (R (R Z5373 u42 42) u90 90) u107 107)⟩,⟨(R u126 Z1542 126),Z3211,(R (R Z5020 u14 14) u42 42),(R Z5480 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3787,(R Z5137 u84 84)⟩,⟨⟨Z758,(R (R Z5797 u48 48) u107 107),Z758,Z758⟩,(R u121 Z2547 121),(R Z4291 u90 90),(R (R Z5277 u45 45) u107 107)⟩,⟨⟨Z1196,(R (R Z7559 u104 104) u116 116),Z1196,Z1196⟩,(R u121 Z2952 121),(R (R (R Z4942 u14 14) u42 42) u90 90),(R (R Z5392 u45 45) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3341,(R (R Z5041 u14 14) u48 48),(R Z5512 u107 107)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5676 u107 107) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z2119 121),Z3858,(R (R Z5172 u48 48) u84 84)⟩,⟨⟨Z875,(R Z5827 u45 45),Z875,Z875⟩,Z2620,(R Z4571 u42 42),Z5301⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z7825 u104 104) u116 116),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u57 Z3020 57),(R (R Z4962 u14 14) u117 117),(R (R Z5414 u90 90) u117 117)⟩,⟨(R u65 Z1704 65),Z3505,(R (R Z5065 u45 45) u84 84),(R (R Z5547 u42 42) u117 117)⟩⟩,⟨⟨⟨(R Z515 u12 12),(R Z5703 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u76 Z2281 76),(R Z4055 u14 14),(R Z5196 u90 90)⟩,⟨⟨Z932,Z5862,Z932,Z932⟩,Z2680,(R Z4679 u117 117),(R Z5334 u90 90)⟩,⟨(R u76 Z1439 76),(R (R Z3092 u58 58) u64 64),(R Z4990 u14 14),(R Z5444 u42 42)⟩,⟨(R (R Z1815 u67 67) u107 107),Z3568,(R (R Z5086 u84 84) u90 90),Z5579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5621 u107 107) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1835,Z3672,(R (R Z5119 u45 45) u84 84)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5777 u42 42),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z2487,(R Z4165 u84 84),(R Z5248 u42 42)⟩,⟨⟨Z1124,(R (R Z6876 u104 104) u116 116),Z1124,Z1124⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z4921 u14 14) u90 90),(R (R Z5377 u42 42) u90 90)⟩,⟨Z1557,Z3256,(R (R (R Z5025 u14 14) u107 107) u117 117),(R Z5486 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5646,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u46 (R u38 Z1933 38) 46),Z3803,(R (R Z5151 u42 42) u84 84)⟩,⟨⟨Z800,(R (R Z5807 u107 107) u117 117),Z800,Z800⟩,Z2576,Z4351,(R (R Z5285 u45 45) u48 48)⟩,⟨⟨(R u120 Z1223 120),(R Z7616 u116 116),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u121 Z2956 121),(R (R Z4946 u14 14) u90 90),(R (R Z5397 u48 48) u90 90)⟩,⟨(R Z1654 u128 128),Z3384,(R Z5046 u14 14),(R Z5522 u42 42)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5681 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,Z2177,Z3862,(R (R Z5177 u48 48) u84 84)⟩,⟨⟨Z882,(R (R Z5833 u45 45) u117 117),Z882,Z882⟩,Z2635,(R (R Z4621 u45 45) u48 48),(R Z5308 u117 117)⟩,⟨Z1358,(R u57 Z3030 57),(R (R Z4969 u14 14) u42 42),Z5425⟩,⟨Z1746,Z3527,(R (R Z5069 u84 84) u117 117),(R Z5558 u107 107)⟩⟩,⟨⟨⟨(R u76 Z582 76),(R (R Z5755 u42 42) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,Z2285,(R Z4071 u14 14),(R Z5202 u90 90)⟩,⟨⟨Z971,(R Z5871 u117 117),Z971,Z971⟩,(R (R Z2740 u54 54) u61 61),Z4703,(R (R Z5344 u45 45) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z3118 u116 116) u128 128),(R (R Z4995 u14 14) u48 48),Z5449⟩,⟨Z1819,Z3575,(R Z5090 u84 84),(R Z5589 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5597,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1824,Z3593,(R Z5101 u84 84)⟩,⟨⟨(R u76 Z589 76),(R (R Z5763 u42 42) u45 45),(R u76 Z589 76),(R u76 Z589 76)⟩,(R Z2342 u110 110),(R Z4099 u14 14),(R Z5215 u48 48)⟩,⟨⟨Z1032,Z6292,Z1032,Z1032⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4906 u14 14) u84 84),(R (R Z5354 u90 90) u107 107)⟩,⟨Z1496,(R u126 (R u121 Z3156 121) 126),(R Z5001 u14 14),(R Z5467 u42 42)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5627 u45 45),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1867 u104 104) u116 116),Z3775,(R (R Z5128 u42 42) u84 84)⟩,⟨⟨(R Z701 u110 110),(R (R Z5784 u42 42) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,Z2507,Z4229,Z5257⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z7337,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R u57 Z2939 57),(R Z4931 u14 14),(R (R (R Z5383 u48 48) u90 90) u107 107)⟩,⟨Z1583,Z3318,(R (R Z5031 u14 14) u45 45),Z5494⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5667 u42 42),(R Z268 u14 14),(R Z268 u14 14)⟩,(R (R Z2055 u48 48) u56 56),Z3824,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R u65 Z843 65),(R (R Z5818 u45 45) u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2586 u54 54) u58 58),(R Z4443 u48 48),(R Z5291 u45 45)⟩,⟨⟨(R u121 Z1274 121),(R Z7798 u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2963 121),(R Z4954 u14 14),(R Z5403 u90 90)⟩,⟨(R u1 Z1672 1),Z3413,(R Z5056 u14 14),Z5527⟩⟩,⟨⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R (R Z5689 u48 48) u117 117),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,(R Z2188 u110 110),Z3880,(R Z5185 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5843 u48 48) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2665,(R Z4643 u45 45),(R (R Z5320 u48 48) u90 90)⟩,⟨(R Z1366 u28 28),(R u121 Z3045 121),(R Z4979 u14 14),(R Z5433 u42 42)⟩,⟨(R Z1761 u102 102),Z3545,(R (R Z5076 u84 84) u90 90),(R Z5567 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5611 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1828,Z3615,(R (R Z5108 u48 48) u84 84)⟩,⟨⟨(R u76 Z593 76),(R (R Z5768 u42 42) u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,Z2401,(R Z4115 u14 14),(R Z5228 u48 48)⟩,⟨⟨Z1076,(R Z6858 u104 104),Z1076,Z1076⟩,Z2836,(R (R (R Z4913 u14 14) u45 45) u84 84),(R (R Z5359 u90 90) u117 117)⟩,⟨(R u126 Z1535 126),(R u126 Z3206 126),(R (R Z5016 u14 14) u42 42),(R (R Z5474 u48 48) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5637 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1897 u45 45),Z3783,(R Z5133 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5791 u45 45) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2535 121),Z4247,(R (R Z5273 u42 42) u117 117)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R Z7529 u28 28) u116 116),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4938 u14 14) u90 90),(R (R Z5389 u90 90) u107 107)⟩,⟨(R u87 Z1597 87),Z3326,(R (R Z5037 u14 14) u48 48),Z5501⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5673 u48 48) u107 107),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,(R (R Z2105 u42 42) u45 45),Z3835,(R (R Z5167 u45 45) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5823 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2612 u116 116),Z4463,(R Z5297 u48 48)⟩,⟨⟨(R u121 Z1280 121),(R (R Z7810 u104 104) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4959 u14 14) u48 48),(R Z5410 u90 90)⟩,⟨(R u65 Z1700 65),Z3427,(R Z5060 u84 84),(R (R Z5543 u42 42) u45 45)⟩⟩,⟨⟨⟨(R u76 Z481 76),Z5697,(R u76 Z481 76),(R u76 Z481 76)⟩,Z2250,Z3884,(R Z5193 u90 90)⟩,⟨⟨Z917,Z5855,Z917,Z917⟩,Z2674,(R Z4667 u48 48),(R (R Z5330 u42 42) u90 90)⟩,⟨(R u76 Z1426 76),(R u121 Z3057 121),(R Z4985 u14 14),Z5437⟩,⟨Z1787,Z3563,(R (R Z5082 u84 84) u90 90),(R Z5573 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5618 u48 48) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1832,Z3644,(R Z5115 u84 84)⟩,⟨⟨Z635,(R (R Z5773 u42 42) u48 48),Z635,Z635⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R Z4153 u84 84) u107 107),(R Z5239 u45 45)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6865,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u120 Z2856 120),(R (R (R Z4917 u14 14) u84 84) u117 117),(R (R (R Z5374 u42 42) u45 45) u90 90)⟩,⟨(R u126 Z1546 126),(R (R Z3232 u61 61) u64 64),(R (R (R Z5021 u14 14) u45 45) u107 107),(R (R Z5481 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3789,(R (R (R Z5148 u42 42) u84 84) u107 107)⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z5798 u48 48) u107 107) u117 117),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,(R u121 Z2548 121),(R Z4295 u90 90),(R (R Z5278 u48 48) u107 107)⟩,⟨⟨Z1199,(R Z7562 u116 116),Z1199,Z1199⟩,(R u121 Z2953 121),(R (R (R Z4943 u14 14) u90 90) u107 107),(R (R (R Z5393 u45 45) u90 90) u117 117)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3359,(R Z5042 u14 14),(R Z5514 u48 48)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5678 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z2126 121),Z3859,(R (R Z5173 u48 48) u84 84)⟩,⟨⟨Z877,(R (R Z5828 u45 45) u117 117),Z877,Z877⟩,Z2626,(R (R Z4575 u42 42) u117 117),Z5302⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z7828 u116 116),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u57 Z3021 57),(R Z4964 u14 14),Z5419⟩,⟨Z1712,Z3512,(R (R Z5066 u48 48) u84 84),(R Z5549 u42 42)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5704 u117 117),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,Z2282,(R (R Z4059 u14 14) u90 90),(R (R Z5198 u42 42) u90 90)⟩,⟨⟨(R Z940 u23 23),(R Z5864 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,Z2681,Z4687,(R Z5340 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4992 u14 14) u42 42),(R Z5445 u107 107)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z3570,(R (R Z5087 u84 84) u90 90),Z5580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5623 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1836,Z3696,(R Z5121 u84 84)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5778 u42 42),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z4167 u84 84),(R Z5251 u48 48)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z6879 u116 116),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4925 u14 14),(R (R (R Z5378 u42 42) u90 90) u117 117)⟩,⟨Z1559,(R Z3258 u128 128),(R (R Z5027 u14 14) u107 107),(R Z5487 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5648 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u46 (R u38 Z1942 38) 46),Z3805,(R (R Z5152 u42 42) u84 84)⟩,⟨⟨(R u76 Z803 76),(R Z5809 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R Z2581 u54 54) u58 58),Z4399,(R Z5286 u45 45)⟩,⟨⟨Z1235,(R Z7671 u116 116),Z1235,Z1235⟩,(R u121 Z2957 121),(R (R Z4947 u14 14) u90 90),(R (R Z5398 u48 48) u90 90)⟩,⟨(R Z1655 u128 128),Z3385,(R (R Z5047 u14 14) u117 117),(R Z5523 u107 107)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5685 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z2183 u110 110),Z3864,(R Z5178 u84 84)⟩,⟨⟨Z884,(R Z5837 u45 45),Z884,Z884⟩,Z2637,(R (R Z4623 u45 45) u48 48),(R Z5315 u90 90)⟩,⟨(R Z1362 u28 28),(R u57 Z3031 57),(R (R Z4971 u14 14) u45 45),Z5426⟩,⟨Z1752,Z3528,(R Z5071 u84 84),(R (R Z5559 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u76 Z583 76),(R (R Z5756 u42 42) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,(R u76 Z2286 76),(R (R Z4081 u14 14) u42 42),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨Z977,Z6244,Z977,Z977⟩,(R (R Z2741 u54 54) u61 61),Z4707,(R (R Z5345 u48 48) u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z3119 u116 116) u128 128),(R Z4996 u14 14),(R Z5450 u117 117)⟩,⟨Z1820,Z3577,(R (R Z5092 u42 42) u84 84),(R Z5591 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5608 u42 42) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1825,Z3594,(R Z5102 u84 84)⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5764 u42 42) u45 45) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,(R Z2344 u110 110),(R Z4103 u14 14),Z5216⟩,⟨⟨(R Z1044 u23 23),Z6370,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4909 u14 14) u84 84),(R (R Z5355 u45 45) u90 90)⟩,⟨Z1497,(R u126 (R u121 Z3157 121) 126),(R (R (R Z5013 u14 14) u42 42) u45 45),(R Z5468 u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5628 u45 45) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1869 u104 104) u116 116),Z3776,(R (R Z5129 u84 84) u107 107)⟩,⟨⟨(R Z702 u110 110),(R Z5788 u42 42),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u57 Z2509 57),Z4231,(R (R Z5269 u42 42) u45 45)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z7499 u116 116),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R u57 Z2941 57),(R (R Z4933 u14 14) u117 117),(R (R Z5384 u90 90) u107 107)⟩,⟨Z1586,Z3319,(R (R (R Z5032 u14 14) u45 45) u117 117),(R Z5495 u117 117)⟩⟩,⟨⟨⟨Z290,(R (R Z5668 u42 42) u117 117),Z290,Z290⟩,Z2083,Z3825,(R (R Z5160 u84 84) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5819 u45 45) u48 48) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2607 u116 116),Z4447,(R Z5292 u48 48)⟩,⟨⟨(R u121 Z1276 121),Z7799,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2964 121),(R (R Z4956 u14 14) u42 42),(R (R Z5404 u90 90) u117 117)⟩,⟨(R u65 Z1689 65),Z3417,(R (R Z5057 u84 84) u90 90),(R Z5528 u117 117)⟩⟩,⟨⟨⟨(R u76 Z470 76),(R Z5691 u48 48),(R u76 Z470 76),(R u76 Z470 76)⟩,Z2193,Z3881,(R Z5186 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5845 u48 48),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2668,(R Z4647 u45 45),(R Z5321 u90 90)⟩,⟨Z1368,(R u121 Z3046 121),(R (R Z4981 u14 14) u42 42),(R Z5434 u107 107)⟩,⟨(R Z1763 u102 102),Z3546,(R (R (R Z5078 u42 42) u84 84) u90 90),(R (R Z5568 u48 48) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5612 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1829,Z3616,(R Z5109 u84 84)⟩,⟨⟨(R u76 Z596 76),(R (R Z5769 u42 42) u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,Z2418,(R Z4119 u14 14),Z5229⟩,⟨⟨Z1077,Z6859,Z1077,Z1077⟩,Z2839,(R (R (R Z4914 u14 14) u48 48) u84 84),(R Z5361 u90 90)⟩,⟨(R u126 Z1536 126),(R u126 Z3208 126),(R (R (R Z5017 u14 14) u42 42) u117 117),(R Z5475 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5638,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z3784,(R (R Z5134 u84 84) u117 117)⟩,⟨⟨(R u7 Z714 7),(R (R Z5795 u45 45) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2541 121),(R Z4263 u90 90),(R Z5275 u42 42)⟩,⟨⟨Z1182,(R Z7537 u116 116),Z1182,Z1182⟩,(R u121 Z2949 121),(R (R Z4939 u14 14) u90 90),(R (R (R Z5390 u45 45) u48 48) u90 90)⟩,⟨(R Z1602 u79 79),Z3333,(R (R (R Z5038 u14 14) u48 48) u117 117),Z5502⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5674 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z2115 121),Z3837,(R (R (R Z5168 u45 45) u84 84) u117 117)⟩,⟨⟨Z864,(R (R Z5824 u45 45) u117 117),Z864,Z864⟩,Z2613,Z4495,Z5298⟩,⟨⟨(R Z1282 u90 90),(R Z7813 u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z3018,(R Z4960 u14 14),(R Z5411 u90 90)⟩,⟨(R u65 Z1701 65),Z3469,(R Z5061 u84 84),(R (R Z5544 u42 42) u48 48)⟩⟩,⟨⟨⟨Z484,(R Z5698 u117 117),Z484,Z484⟩,Z2279,Z3886,(R Z5194 u90 90)⟩,⟨⟨Z921,Z5856,Z921,Z921⟩,Z2675,(R Z4671 u48 48),(R (R Z5332 u45 45) u90 90)⟩,⟨Z1427,(R u121 Z3059 121),(R (R Z4987 u14 14) u117 117),Z5438⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z3564,(R (R Z5083 u84 84) u90 90),Z5575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5619 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1833,Z3651,(R (R Z5117 u42 42) u84 84)⟩,⟨⟨Z644,(R Z5774 u42 42),Z644,Z644⟩,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R Z4159 u45 45) u84 84),Z5241⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z6867 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u120 (R u87 Z2858 87) 120),(R (R Z4919 u14 14) u84 84),(R (R (R Z5375 u42 42) u48 48) u90 90)⟩,⟨Z1553,(R (R Z3233 u61 61) u64 64),(R (R Z5023 u14 14) u107 107),(R Z5482 u45 45)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5643 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u46 (R u38 Z1929 38) 46),Z3792,(R (R (R Z5149 u42 42) u45 45) u84 84)⟩,⟨⟨(R u76 Z796 76),(R Z5802 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,Z2560,(R Z4307 u90 90),(R Z5279 u107 107)⟩,⟨⟨(R (R Z1205 u23 23) u56 56),Z7598,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,(R u121 Z2954 121),(R (R (R Z4944 u14 14) u45 45) u90 90),(R (R Z5395 u45 45) u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3373,(R (R Z5043 u14 14) u117 117),Z5515⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5679 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z2128 121),Z3860,(R (R (R Z5174 u48 48) u84 84) u117 117)⟩,⟨⟨Z879,(R Z5830 u45 45),Z879,Z879⟩,Z2632,(R Z4583 u42 42),(R Z5303 u117 117)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z7844 u104 104) u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u57 Z3022 57),(R Z4966 u14 14),(R Z5422 u107 107)⟩,⟨(R u38 Z1724 38),Z3515,(R Z5067 u84 84),(R Z5550 u42 42)⟩⟩,⟨⟨⟨(R u76 Z575 76),Z5707,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u76 Z2283 76),(R Z4063 u14 14),(R (R Z5200 u45 45) u90 90)⟩,⟨⟨(R u87 Z961 87),(R Z5865 u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,Z2682,Z4691,(R (R Z5342 u42 42) u90 90)⟩,⟨Z1447,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4993 u14 14) u107 107),(R Z5447 u48 48)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z3572,(R Z5088 u84 84),(R Z5582 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5624 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1837,Z3703,(R Z5122 u84 84)⟩,⟨⟨Z679,(R (R Z5779 u42 42) u117 117),Z679,Z679⟩,(R (R Z2503 u110 110) u128 128),(R Z4171 u84 84),Z5252⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z7025 u116 116),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z4927 u14 14) u42 42),(R (R Z5380 u42 42) u90 90)⟩,⟨Z1560,(R Z3259 u128 128),(R (R Z5028 u14 14) u107 107),(R Z5488 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5664 u42 42) u45 45),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R u38 Z1947 38) u54 54),Z3806,(R (R Z5155 u42 42) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5810 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2582 u54 54) u58 58),Z4403,(R Z5287 u45 45)⟩,⟨⟨(R u57 Z1239 57),(R Z7737 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2958 121),(R (R (R Z4948 u14 14) u90 90) u117 117),(R (R (R Z5399 u48 48) u90 90) u117 117)⟩,⟨(R Z1656 u128 128),Z3386,(R Z5049 u14 14),(R Z5524 u45 45)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5686 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z2185 u110 110),Z3866,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨Z897,(R Z5838 u48 48),Z897,Z897⟩,(R Z2661 u116 116),(R Z4627 u45 45),(R (R Z5317 u42 42) u90 90)⟩,⟨(R Z1363 u28 28),(R u57 Z3032 57),(R (R Z4972 u14 14) u48 48),(R Z5427 u117 117)⟩,⟨Z1758,Z3530,(R Z5072 u84 84),(R Z5560 u45 45)⟩⟩,⟨⟨⟨(R u76 Z584 76),(R (R Z5760 u42 42) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,(R u76 Z2287 76),(R (R Z4083 u14 14) u42 42),(R Z5206 u90 90)⟩,⟨⟨(R Z992 u28 28),Z6248,(R Z992 u28 28),(R Z992 u28 28)⟩,(R (R Z2743 u54 54) u61 61),(R Z4715 u117 117),(R Z5346 u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z3120 u128 128),(R Z4997 u14 14),Z5453⟩,⟨Z1821,Z3579,(R (R Z5094 u45 45) u84 84),Z5592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5609 u42 42) u45 45),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1826,Z3613,(R Z5103 u84 84)⟩,⟨⟨(R u76 Z591 76),(R (R Z5766 u42 42) u45 45),(R u76 Z591 76),(R u76 Z591 76)⟩,(R Z2345 u110 110),(R (R Z4105 u14 14) u117 117),Z5223⟩,⟨⟨(R Z1046 u23 23),(R Z6804 u116 116),(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u126 Z2816 126),(R (R (R Z4911 u14 14) u42 42) u84 84),(R (R Z5356 u48 48) u90 90)⟩,⟨Z1498,(R u126 Z3197 126),(R (R (R Z5014 u14 14) u42 42) u48 48),(R (R Z5469 u42 42) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5632 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1870 u104 104) u116 116),Z3778,(R (R Z5131 u48 48) u84 84)⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5789 u45 45) u48 48) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u57 Z2512 57),Z4235,(R (R Z5270 u42 42) u48 48)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z7520 u116 116),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R u57 Z2946 57),(R Z4935 u14 14),(R (R Z5385 u90 90) u107 107)⟩,⟨Z1592,Z3321,(R (R Z5034 u14 14) u45 45),Z5497⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5670 u42 42),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u57 Z2097 57),Z3830,(R (R (R Z5165 u45 45) u48 48) u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5821 u45 45) u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2608 u116 116),Z4451,(R (R Z5294 u48 48) u117 117)⟩,⟨⟨(R u121 Z1277 121),(R Z7801 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4957 u14 14) u107 107),(R Z5406 u90 90)⟩,⟨(R u65 Z1692 65),Z3424,(R Z5058 u84 84),Z5530⟩⟩,⟨⟨⟨Z473,(R Z5692 u48 48),Z473,Z473⟩,Z2202,Z3882,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5848 u48 48) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2669,(R Z4655 u48 48),(R Z5326 u90 90)⟩,⟨Z1389,(R u121 Z3048 121),(R (R Z4982 u14 14) u107 107),(R Z5435 u45 45)⟩,⟨(R Z1764 u102 102),Z3547,(R (R (R Z5080 u45 45) u84 84) u90 90),(R Z5570 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5613 u42 42) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1830,Z3619,(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z599,(R (R (R Z5770 u42 42) u48 48) u117 117),Z599,Z599⟩,(R (R Z2423 u45 45) u48 48),(R (R Z4127 u84 84) u90 90),(R Z5231 u117 117)⟩,⟨⟨(R Z1097 u30 30),(R Z6861 u116 116),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2842,(R (R Z4915 u14 14) u84 84),(R Z5362 u90 90)⟩,⟨(R u126 Z1541 126),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R Z5019 u14 14) u42 42),(R Z5476 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5639 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z3786,(R Z5136 u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z5796 u48 48) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2542 121),(R (R Z4281 u45 45) u90 90),(R Z5276 u42 42)⟩,⟨⟨Z1193,(R Z7550 u116 116),Z1193,Z1193⟩,(R u121 Z2951 121),(R (R Z4940 u14 14) u90 90),(R (R Z5391 u45 45) u90 90)⟩,⟨Z1606,Z3339,(R (R Z5040 u14 14) u48 48),Z5509⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5675 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z2117 121),Z3854,(R (R Z5171 u45 45) u84 84)⟩,⟨⟨Z873,(R Z5826 u45 45),Z873,Z873⟩,Z2619,(R Z4567 u42 42),(R Z5299 u117 117)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7823 u104 104),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u57 Z3019 57),(R Z4961 u14 14),(R (R Z5413 u90 90) u117 117)⟩,⟨(R u65 Z1703 65),Z3471,(R (R Z5063 u42 42) u84 84),(R Z5545 u42 42)⟩⟩,⟨⟨⟨Z512,Z5701,Z512,Z512⟩,Z2280,(R (R Z4051 u14 14) u84 84),(R Z5195 u90 90)⟩,⟨⟨Z926,(R Z5859 u117 117),Z926,Z926⟩,Z2676,Z4675,(R (R Z5333 u48 48) u90 90)⟩,⟨(R u76 Z1430 76),Z3071,(R Z4989 u14 14),(R Z5439 u117 117)⟩,⟨(R (R Z1814 u67 67) u103 103),Z3566,(R (R (R Z5084 u84 84) u90 90) u117 117),Z5576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5620 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1834,Z3663,(R (R Z5118 u84 84) u107 107)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5775 u42 42) u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R Z4163 u48 48) u84 84),(R Z5243 u117 117)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6874 u104 104),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u120 (R u87 Z2860 87) 120),(R (R Z4920 u14 14) u84 84),(R (R Z5376 u42 42) u90 90)⟩,⟨Z1554,(R (R Z3234 u61 61) u64 64),(R (R Z5024 u14 14) u107 107),(R (R Z5484 u45 45) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5645,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,(R u38 Z1931 38),Z3801,(R (R (R Z5150 u42 42) u48 48) u84 84)⟩,⟨⟨(R u76 Z797 76),(R Z5806 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2570,Z4347,(R Z5280 u107 107)⟩,⟨⟨(R u120 (R u87 Z1217 87) 120),(R Z7603 u116 116),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,(R u121 Z2955 121),(R (R (R Z4945 u14 14) u48 48) u90 90),(R (R Z5396 u45 45) u90 90)⟩,⟨Z1637,Z3382,(R Z5045 u14 14),Z5516⟩⟩,⟨⟨⟨(R u1 Z402 1),(R (R Z5680 u45 45) u48 48),(R u1 Z402 1),(R u1 Z402 1)⟩,Z2164,Z3861,(R (R Z5176 u48 48) u84 84)⟩,⟨⟨Z881,(R Z5831 u45 45),Z881,Z881⟩,Z2634,(R Z4603 u107 107),Z5305⟩,⟨Z1341,(R u57 Z3029 57),(R Z4967 u14 14),(R Z5424 u48 48)⟩,⟨Z1740,Z3519,(R Z5068 u84 84),(R (R Z5552 u48 48) u107 107)⟩⟩,⟨⟨⟨(R u76 Z578 76),(R (R (R Z5754 u42 42) u48 48) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,(R u76 Z2284 76),(R Z4067 u14 14),(R (R Z5201 u48 48) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5868,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2686,(R Z4695 u117 117),(R (R Z5343 u90 90) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4994 u14 14) u45 45),Z5448⟩,⟨Z1818,Z3574,(R Z5089 u84 84),(R Z5588 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z5625 u45 45) u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1838,Z3754,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨Z689,(R Z5781 u42 42),Z689,Z689⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z4183 u84 84),Z5253⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z7276 u116 116),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R Z4929 u14 14) u45 45),(R (R Z5381 u42 42) u90 90)⟩,⟨Z1566,(R Z3260 u128 128),(R (R (R Z5029 u14 14) u45 45) u48 48),(R (R Z5490 u48 48) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5665 u42 42) u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1990 7),Z3809,(R (R Z5156 u42 42) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5812 u107 107) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2584 u58 58),(R Z4407 u117 117),(R (R Z5288 u45 45) u117 117)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7764 u28 28) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2961 121),(R (R Z4950 u14 14) u90 90),(R (R Z5401 u48 48) u90 90)⟩,⟨(R Z1658 u128 128),Z3388,(R (R Z5052 u14 14) u117 117),(R Z5525 u48 48)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5687 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,Z2186,Z3868,(R Z5181 u84 84)⟩,⟨⟨Z909,(R Z5841 u48 48),Z909,Z909⟩,(R Z2662 u116 116),(R Z4631 u45 45),(R (R Z5318 u90 90) u107 107)⟩,⟨(R Z1364 u28 28),(R u57 Z3033 57),(R Z4973 u14 14),Z5429⟩,⟨(R Z1759 u102 102),Z3531,(R (R Z5073 u84 84) u90 90),(R (R Z5562 u45 45) u117 117)⟩⟩,⟨⟨⟨(R u76 Z586 76),(R (R (R Z5761 u42 42) u45 45) u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,(R u76 Z2288 76),(R (R Z4091 u14 14) u45 45),(R Z5207 u90 90)⟩,⟨⟨(R Z996 u28 28),Z6268,(R Z996 u28 28),(R Z996 u28 28)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4904 u14 14) u84 84),(R Z5347 u90 90)⟩,⟨Z1485,(R (R Z3123 u116 116) u128 128),(R (R Z4998 u14 14) u117 117),(R (R Z5465 u42 42) u45 45)⟩,⟨Z1822,Z3589,(R Z5096 u84 84),Z5593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16274 ok16274)
