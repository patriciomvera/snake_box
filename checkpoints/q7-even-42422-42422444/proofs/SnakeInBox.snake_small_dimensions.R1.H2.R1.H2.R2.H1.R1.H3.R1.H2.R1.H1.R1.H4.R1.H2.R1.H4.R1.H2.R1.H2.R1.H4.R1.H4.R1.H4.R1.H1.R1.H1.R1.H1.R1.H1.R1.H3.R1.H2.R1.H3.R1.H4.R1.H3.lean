import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s37176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274916986924) (lf 6272631652368769122316) (lf 57349)) (node (lf 55528894275589) (lf 139646432870440) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 8412580091001303466042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 134702523645972) (lf 1859795) (lf 1859795))) (node (node (lf 1138699) (lf 1026930675263766600) (lf 7969885235038023893014) (lf 1138699)) (node (lf 97318390243469) (lf 819749693805723692) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1026940574693621824) (lf 6376005711) (lf 6376005711)) (node (lf 3482023) (lf 1103496268921569316) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 109961632350248) (lf 8191210143922015158310) (lf 10134659219)) (node (lf 65424633159703) (lf 123156845903916) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 136354475966584) (lf 16711950553) (lf 16711950553)) (node (lf 3522871) (lf 138002266783818) (lf 3522871) (lf 3522871))) (node (node (lf 10537361549) (lf 1026930676673052744) (lf 7969885257028256448574) (lf 10537361549)) (node (lf 140200686117047) (lf 1144039658134208564) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007335) (lf 1103464381204840456) (lf 15504007335) (lf 15504007335)) (node (lf 3408255) (lf 6051207670890045292552) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1204359) (lf 125351036878859) (lf 7305793435686459179020) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1035930175722176552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1117009268303659066) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798647) (lf 1130496975025029142) (lf 7986798647) (lf 7986798647))) (node (node (lf 774704907479523466) (lf 14630838358) (lf 828753601907441700) (lf 774704907479523466)) (node (lf 3154468903) (lf 1008906383632285740) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 9372062987713613070400) (lf 16040714439) (lf 16040714439)) (node (lf 3260687) (lf 1103490771497566246) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670533) (lf 94568469839916) (lf 972878685991010346) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 864793387331960884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 139652607492182) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 1130534361105285182) (lf 3260743) (lf 3260743))) (node (node (lf 6375858207) (lf 126454307012694) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 954868686333149238) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 1103490769484300296) (lf 61030076604459) (lf 61030076604459)) (node (lf 105563585773579) (lf 7305649318299359805448) (lf 105563585773579) (lf 105563585773579)))) (node (node (node (lf 2483134469) (lf 1144014369970962486) (lf 972878684514615316) (lf 2483134469)) (node (lf 1333088032240467976) (lf 109958276907048) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13490512009) (lf 1144037463137697850) (lf 13490512009) (lf 13490512009)) (node (lf 2089211) (lf 1103512760656707606) (lf 2089211) (lf 2089211))) (node (node (lf 1695883) (lf 136354072682616) (lf 891813892295540772) (lf 1695883)) (node (lf 8781505959783715651750) (lf 8412580083304722071596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1035947774485250120) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 1130507971483648042) (lf 3277083) (lf 3277083))) (node (node (lf 1237129) (lf 864791194482769974) (lf 7674737344151785357360) (lf 1237129)) (node (lf 103916399583387) (lf 109956934729780) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709958062288) (lf 139653010899070) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375461) (lf 1103496271471706186) (lf 3375461) (lf 3375461))) (node (node (lf 15101075615) (lf 125354795417700) (lf 15101075615) (lf 15101075615)) (node (lf 4765294659) (lf 1026937275487649846) (lf 4765294659) (lf 4765294659)) (node (lf 13503584176538181550126) (lf 1103472078054785036) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 139648446742539) (lf 7674638242969750470664) (lf 139648446742539) (lf 139648446742539)))) (node (node (node (lf 188423) (lf 116561118552128) (lf 7674593214670058078230) (lf 188423)) (node (lf 1417261) (lf 14630600744) (lf 1417261) (lf 1417261)) (node (lf 119860593516682) (lf 9371846814931498893376) (lf 119860593516682) (lf 119860593516682)) (node (lf 140203773386943) (lf 1130534358689366042) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187981) (lf 1117018060974129252) (lf 8191327236412815376420) (lf 1187981)) (node (lf 3959857203) (lf 116559776137260) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 14631469142) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375405) (lf 1130512369932877872) (lf 3375405) (lf 3375405))) (node (node (lf 1269787) (lf 1026922980091658298) (lf 1071964475802632260) (lf 1269787)) (node (lf 1564735) (lf 125351037157428) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 1144040764222718054) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309935) (lf 6272523563778688778248) (lf 3309935) (lf 3309935))) (node (node (lf 11476967587) (lf 123156845396008) (lf 11476967587) (lf 11476967587)) (node (lf 6778560579) (lf 1026943872557416502) (lf 6778560579) (lf 6778560579)) (node (lf 974899) (lf 1103496267310956556) (lf 974899) (lf 974899)) (node (lf 15032713227) (lf 7674728314962298044424) (lf 15032713227) (lf 15032713227))))) (node (node (node (node (lf 548869) (lf 105557411659787) (lf 7010510422517748121612) (lf 548869)) (node (lf 94569074278532) (lf 100061329932328) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007486189767) (lf 900822185827434554) (lf 127007486189767) (lf 127007486189767)) (node (lf 2040053) (lf 1103490770289606676) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 109960491778120) (lf 8191327228716233981974) (lf 614411)) (node (lf 130303739076749) (lf 116559775694892) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1144034165005467712) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 1130525563267301412) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 15033663528) (lf 7674737338654227218470) (lf 14161207443)) (node (lf 105015777091763) (lf 9371972904725949218860) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 1117018066141511780) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473723) (lf 134705074077790) (lf 3473723) (lf 3473723))) (node (node (lf 103914386186381) (lf 1144024266984898632) (lf 7674737355146901635140) (lf 103914386186381)) (node (lf 105015911309471) (lf 139646433312820) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143297191) (lf 1103472077786349576) (lf 131407143297191) (lf 131407143297191)) (node (lf 9060024331) (lf 7231799291609604079624) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1335435) (lf 136348502523956) (lf 7969669061156398088212) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 116561117970472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 1035930175722405946) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712130743) (lf 138001058545686) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 126450683002891) (lf 828755800930730020) (lf 253963)) (node (lf 7449468967) (lf 954865387127128108) (lf 7449468967) (lf 7449468967)) (node (lf 5436416017) (lf 1026937276695609416) (lf 5436416017) (lf 5436416017)) (node (lf 3195157) (lf 1103496269055787046) (lf 3195157) (lf 3195157))) (node (node (lf 47832447049751) (lf 105563585773620) (lf 882806693846089776) (lf 47832447049751)) (node (lf 16711688377) (lf 119859250151476) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612367) (lf 136354475212886) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162443) (lf 1103496271069052996) (lf 3162443) (lf 3162443))) (node (node (lf 1826975) (lf 15034171548) (lf 1826975) (lf 1826975)) (node (lf 21475369008) (lf 8486367065097252634678) (lf 21475369008) (lf 21475369008)) (node (lf 1630361895557480490) (lf 1103496267042521096) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 10470088790) (lf 7010510420318724866056) (lf 10470088790) (lf 10470088790)))) (node (node (node (lf 9463472261) (lf 116560715268107) (lf 7674737328758622568468) (lf 9463472261)) (node (lf 58827831894059) (lf 15034122280) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564270277) (lf 1035930175990972474) (lf 14564270277) (lf 14564270277)) (node (lf 2056381) (lf 1130494776270176282) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 139652607598718) (lf 999900283352629284) (lf 1433759)) (node (lf 11215841098488869093392) (lf 954873083708637228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 1026943873765376072) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162407) (lf 1130514568553513002) (lf 3162407) (lf 3162407))) (node (node (lf 14563860617) (lf 119858982518838) (lf 8191291214212866113584) (lf 14563860617)) (node (lf 9224227824150620029098) (lf 1117002666804314164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181492323) (lf 1144039664308437092) (lf 7181492323) (lf 7181492323)) (node (lf 3539301) (lf 1103512764146368586) (lf 3539301) (lf 3539301))) (node (node (lf 12953297041) (lf 1117019161895043174) (lf 12953297041) (lf 12953297041)) (node (lf 13356277955) (lf 1144030865799495734) (lf 13356277955) (lf 13356277955)) (node (lf 140203773452463) (lf 1103475376589717516) (lf 140203773452463) (lf 140203773452463)) (node (lf 3489988619) (lf 891813890416492552) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 1237127) (lf 1026926277217255488) (lf 855785094336987158) (lf 1237127)) (node (lf 26941055082509) (lf 126458870415400) (lf 26941055082509) (lf 26941055082509)) (node (lf 663627) (lf 1026937276158738496) (lf 663627) (lf 663627)) (node (lf 1148555359906676926) (lf 1130496975964553252) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11879456905) (lf 1117019160485757030) (lf 7305703377987562766374) (lf 11879456905)) (node (lf 12282388643) (lf 1026915279752052780) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 14227947606) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178801) (lf 1130517867491098672) (lf 3178801) (lf 3178801))) (node (node (lf 10404224882845061103626) (lf 116561118724160) (lf 1071965575314260038) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 15034171444) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 9150621013826612281444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3252619) (lf 7231754255613330292744) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 1116987273641295912) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 1144037462869262390) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023669) (lf 1103512759985618956) (lf 2023669) (lf 2023669)) (node (lf 126450682626059) (lf 8191246156226359771144) (lf 126450682626059) (lf 126450682626059))))) (node (node (node (node (lf 548883) (lf 14227505163) (lf 828759097855049740) (lf 548883)) (node (lf 1026915284114751620) (lf 100062672109608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 8486403096093294919738) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523817079) (lf 1130517865612050452) (lf 8523817079) (lf 8523817079))) (node (node (lf 1663115) (lf 14228185174) (lf 7453250302382673575962) (lf 1663115)) (node (lf 8707709976289488486540) (lf 1026915279751774252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 1117015865776078912) (lf 14027448523) (lf 14027448523)) (node (lf 3326217) (lf 1130496976098770982) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 139648446742568) (lf 8191291208715307974694) (lf 1220629)) (node (lf 101717107859607) (lf 1116987273641803820) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868826) (lf 1144040763417411686) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375425) (lf 1130512370872401982) (lf 3375425) (lf 3375425))) (node (node (lf 103914386137229) (lf 125358553923684) (lf 8191327254005001420868) (lf 103914386137229)) (node (lf 140200551833775) (lf 837769592020877366) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023753) (lf 1130496974085505032) (lf 15504023753) (lf 15504023753)) (node (lf 10470088744) (lf 8191029983444245594120) (lf 10470088744) (lf 10470088744)))) (node (node (node (lf 1597603) (lf 900819990360948790) (lf 7305658332095684329492) (lf 1597603)) (node (lf 1035927981061849222) (lf 1026926274868150312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 1035947773545726010) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144050661371723958) (lf 1130512368188047382) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 81605370723245044590002182) (lf 15034171403) (lf 828759099465662500) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 8486340038001930223660) (lf 12819243183) (lf 12819243183)) (node (lf 15101206729) (lf 1144030867007455304) (lf 15101206729) (lf 15101206729)) (node (lf 3211543) (lf 1103503965637296166) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 14631010356) (lf 972878686393663536) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 116561117970484) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144037465621479582) (lf 1144039658134208598) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3342673) (lf 1130534361507938372) (lf 3342673) (lf 3342673))) (node (node (lf 12819095703) (lf 136354072854648) (lf 12819095703) (lf 12819095703)) (node (lf 12953575609) (lf 900819986804178998) (lf 12953575609) (lf 12953575609)) (node (lf 15906676909) (lf 1103503963624030216) (lf 15906676909) (lf 15906676909)) (node (lf 125354795655268) (lf 7969741112153366380552) (lf 125354795655268) (lf 125354795655268)))) (node (node (node (lf 10000375941) (lf 123157785698362) (lf 8191327227616722354196) (lf 10000375941)) (node (lf 96218878664867) (lf 139652204838952) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027399305) (lf 1144016568390074426) (lf 14027399305) (lf 14027399305)) (node (lf 137455329968316) (lf 138001058578458) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 1187857) (lf 15033253899) (lf 8191210142822503530532) (lf 1187857)) (node (lf 11879702701) (lf 8486403088396713525292) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1026930673317609544) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3408169) (lf 1130525563669954602) (lf 3408169) (lf 3408169))) (node (node (lf 1777813) (lf 100066027978806) (lf 972881985465417790) (lf 1777813)) (node (lf 9224227823600260169882) (lf 15034122292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504007363) (lf 136354072559722) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 1130525566220091472) (lf 3457383) (lf 3457383))) (node (node (lf 1843345) (lf 1144050655263965304) (lf 1843345) (lf 1843345)) (node (lf 13624729795) (lf 1035927976699150390) (lf 13624729795) (lf 13624729795)) (node (lf 1958065) (lf 134702523580428) (lf 1958065) (lf 1958065)) (node (lf 109960223064104) (lf 999900281473581064) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 40134926016521) (lf 105560230330379) (lf 999900282413105174) (lf 40134926016521)) (node (lf 97318390292645) (lf 1035953265466703912) (lf 97318390292645) (lf 97318390292645)) (node (lf 614413) (lf 1144030866470584384) (lf 614413) (lf 614413)) (node (lf 3219847) (lf 138001058660388) (lf 3219847) (lf 3219847))) (node (node (lf 14027202705) (lf 136347495776267) (lf 891813892429758502) (lf 14027202705)) (node (lf 837769598262853778) (lf 123159933452332) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709622493385) (lf 125358957035620) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375413) (lf 1130525564072607792) (lf 3375413) (lf 3375413))) (node (node (lf 120409073901723) (lf 1035933477881299008) (lf 999917876880851032) (lf 120409073901723)) (node (lf 69823216672799) (lf 136354072559668) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074083391570215076) (lf 1117019159479009382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3449251) (lf 6124985639985762959368) (lf 3449251) (lf 3449251))) (node (node (lf 8338730055520019054755) (lf 109955995041832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 9371972910223507357750) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007219) (lf 1103466581033435156) (lf 2007219) (lf 2007219)) (node (lf 139646432772107) (lf 8781623031379431981064) (lf 139646432772107) (lf 139646432772107))))) (node (node (node (node (lf 1138821) (lf 15033491508) (lf 891813890684928012) (lf 1138821)) (node (lf 56628003282983) (lf 116560715268136) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964805) (lf 119860996030522) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800679) (lf 1103472078725873686) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293049477) (lf 126458065109003) (lf 1071957876719599642) (lf 95118293049477)) (node (lf 3288719403) (lf 1144008871808237612) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 9371972915721065496640) (lf 13893198023) (lf 13893198023)) (node (lf 3293453) (lf 138001058676774) (lf 3293453) (lf 3293453))) (node (node (lf 14295408787) (lf 119858311430188) (lf 7305703380186586021930) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 119858981683252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 125358956118102) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1103500668712976446) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 139652205084798) (lf 8191327257303536304202) (lf 4228112411)) (node (lf 9371810785588751548574) (lf 8486340043499488362550) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2040037) (lf 138001058430984) (lf 2040037) (lf 2040037)) (node (lf 10470088756) (lf 6272631650169745866760) (lf 10470088756) (lf 10470088756)))) (node (node (node (lf 1409359877) (lf 1026920779659116598) (lf 7969786154746709934100) (lf 1409359877)) (node (lf 22542605918217) (lf 109956934729768) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013063) (lf 1026943872825851962) (lf 119311039013063) (lf 119311039013063)) (node (lf 206716307161176) (lf 1130517865746268182) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433745) (lf 126458468032614) (lf 7969786163542802956324) (lf 1433745)) (node (lf 16040452267) (lf 954868685662060588) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1117002666804428872) (lf 1728595) (lf 1728595)) (node (lf 3326231) (lf 1103478677137915946) (lf 3326231) (lf 3326231))) (node (node (lf 1237141) (lf 10469851188) (lf 8191210149419573297200) (lf 1237141)) (node (lf 1414162721943142426) (lf 1026926274868150324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179345) (lf 136347495776342) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244383) (lf 1103500669249847366) (lf 3244383) (lf 3244383))) (node (node (lf 12953313437) (lf 15033663594) (lf 12953313437) (lf 12953313437)) (node (lf 12953559217) (lf 9371846809433940754486) (lf 12953559217) (lf 12953559217)) (node (lf 61030076833839) (lf 1103464381473275916) (lf 61030076833839) (lf 61030076833839)) (node (lf 10469851147) (lf 7969759126551875895304) (lf 10469851147) (lf 10469851147)))) (node (node (node (lf 13221666949) (lf 102261695397899) (lf 7010501420816051503126) (lf 13221666949)) (node (lf 783720904639398026) (lf 136347495612456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175328513094792527882) (lf 1008916280579260480) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1720444884563640382) (lf 1130514567479771162) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288473609) (lf 139653010145291) (lf 7674737337554715590692) (lf 3288473609)) (node (lf 12953460881) (lf 119860995915820) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 9371981927318366765128) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162411) (lf 138001058758704) (lf 3162411) (lf 3162411))) (node (node (lf 1777801) (lf 900822190525055034) (lf 909834889216999492) (lf 1777801)) (node (lf 12953559213) (lf 136353669906484) (lf 12953559213) (lf 12953559213)) (node (lf 55531981545509) (lf 125359358820452) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457387) (lf 1130534362850115672) (lf 3457387) (lf 3457387))) (node (node (lf 2617548835) (lf 900814488306286632) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1035947773277290550) (lf 15235375299) (lf 15235375299)) (node (lf 15906513073) (lf 1103490769752735756) (lf 15906513073) (lf 15906513073)) (node (lf 9060401192) (lf 7674701293364533772296) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 9740205152082650513412) (lf 116561655423048) (lf 7305793441184017317910) (lf 9740205152082650513412)) (node (lf 95119232770189) (lf 1144040757645852712) (lf 95119232770189) (lf 95119232770189)) (node (lf 565261) (lf 105560230510656) (lf 565261) (lf 565261)) (node (lf 3285391) (lf 1103490771363348516) (lf 3285391) (lf 3285391))) (node (node (lf 5570207763) (lf 94568469332008) (lf 999900283486847014) (lf 5570207763)) (node (lf 169328347742228) (lf 1117012565899018284) (lf 169328347742228) (lf 169328347742228)) (node (lf 14564368585) (lf 139652608196734) (lf 14564368585) (lf 14564368585)) (node (lf 3522869) (lf 134703329247300) (lf 3522869) (lf 3522869))) (node (node (lf 8043618172539944263818) (lf 116561655595080) (lf 7674728344649111994430) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 15033253940) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400242012121219142) (lf 1103458883646619656) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3219847) (lf 7674512142180183867400) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 15032811560) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 7379562422871689527354) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 1130494775867523092) (lf 2023603) (lf 2023603)) (node (lf 1035922479140667403) (lf 6125012663782550487052) (lf 1035922479140667403) (lf 1035922479140667403)))))) (node (node (node (node (node (lf 90117) (lf 1144008872412823596) (lf 828752500785184780) (lf 90117)) (node (lf 88255274378863047984037892) (lf 837769590141796392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 864793390150582330) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 1103486372243030036) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 1026930675532202056) (lf 8191246163922941165590) (lf 106507)) (node (lf 103915728511117) (lf 837764092583641132) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1035947773948379200) (lf 7449747535) (lf 7449747535)) (node (lf 3547567) (lf 1130517866685792292) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 14228357160) (lf 7305793449980110340134) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 1117015864433901612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 139653010849918) (lf 16711885001) (lf 16711885001)) (node (lf 3359035) (lf 134704134553680) (lf 3359035) (lf 3359035))) (node (node (lf 12684861595) (lf 1035937875927810120) (lf 8781541996272953114686) (lf 12684861595)) (node (lf 140200686117039) (lf 126450951569460) (lf 140200686117039) (lf 140200686117039)) (node (lf 16040911047) (lf 1130485978969063432) (lf 16040911047) (lf 16040911047)) (node (lf 3441023) (lf 6124994647185017716744) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335431) (lf 126452897726516) (lf 7969885229540465754124) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 102261695397928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 1144030866067931194) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986667575) (lf 1103478675795738646) (lf 7986667575) (lf 7986667575))) (node (node (lf 774704907278172292) (lf 15033491542) (lf 7231871364596804927524) (lf 774704907278172292)) (node (lf 4228243499) (lf 8412535047308448284716) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 116561655021640) (lf 16040845519) (lf 16040845519)) (node (lf 3293455) (lf 1130512369261789222) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 1116987276057837612) (lf 999900283755282474) (lf 954848892909928580)) (node (lf 12953526455) (lf 900822184887795764) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862875) (lf 125359358771286) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293511) (lf 1103490773510832196) (lf 3293511) (lf 3293511))) (node (node (lf 1302683) (lf 10469851222) (lf 1302683) (lf 1302683)) (node (lf 175926223028272) (lf 981890284097372214) (lf 175926223028272) (lf 175926223028272)) (node (lf 58830516477995) (lf 1130512367248523272) (lf 58830516477995) (lf 58830516477995)) (node (lf 109961632866376) (lf 7674584199774221926408) (lf 109961632866376) (lf 109961632866376)))) (node (node (node (lf 2483200005) (lf 864793392096739386) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 1333091880732491784) (lf 1117002666804314152) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311039013061) (lf 1026922976736215098) (lf 119311039013061) (lf 119311039013061)) (node (lf 2056411) (lf 1130534358420930582) (lf 2056411) (lf 2056411))) (node (node (lf 1302663) (lf 136354072559627) (lf 909828290805055524) (lf 1302663)) (node (lf 1450033) (lf 8486367059599694495788) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 119860190068808) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 1103489672254357546) (lf 3293467) (lf 3293467))) (node (node (lf 1515671) (lf 900819991501799478) (lf 7969885249331675054128) (lf 1515671)) (node (lf 105015911276715) (lf 119860189790260) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 1035953273251348580) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 1130517869235929162) (lf 3391845) (lf 3391845))) (node (node (lf 1286289) (lf 1117018062383415396) (lf 1286289) (lf 1286289)) (node (lf 5033730115) (lf 1035944474742407222) (lf 5033730115) (lf 5033730115)) (node (lf 17114718439) (lf 1130493675819008012) (lf 17114718439) (lf 17114718439)) (node (lf 139648446849150) (lf 7969786148149640167432) (lf 139648446849150) (lf 139648446849150)))) (node (node (node (lf 319495) (lf 105562176667712) (lf 7969741119849947774998) (lf 319495)) (node (lf 26941055131685) (lf 136354072559656) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860392116362) (lf 116561118150720) (lf 119860392116362) (lf 119860392116362)) (node (lf 1148555360443678942) (lf 1103473179177041956) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11879456909) (lf 1117018059967332363) (lf 8781623046772594769956) (lf 11879456909)) (node (lf 3557187603) (lf 1117009267364134956) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 15034122326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391789) (lf 1103492971191943216) (lf 3391789) (lf 3391789))) (node (node (lf 10404224882845061103626) (lf 1116994972639232058) (lf 936857586492899398) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 126450683002932) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848296484) (lf 136354475212906) (lf 195719848296484) (lf 195719848296484)) (node (lf 3482023) (lf 6493884492663606050824) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 1026915279751708712) (lf 12013838499) (lf 12013838499)) (node (lf 6778593349) (lf 1035951071812173878) (lf 6778593349) (lf 6778593349)) (node (lf 811059) (lf 1130517865075179532) (lf 811059) (lf 811059)) (node (lf 125353386082344) (lf 7969876220142187741192) (lf 125353386082344) (lf 125353386082344))))) (node (node (node (node (lf 286727) (lf 109960223064116) (lf 828755799320117260) (lf 286727)) (node (lf 125355869642914) (lf 119858981683240) (lf 125355869642914) (lf 125355869642914)) (node (lf 927851487757353094) (lf 981894682412384314) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007269) (lf 1130512368053829652) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 1117002667811340360) (lf 6272631660065350516762) (lf 1155211)) (node (lf 6936768500368374268044) (lf 94563771777068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 1026943873228505152) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 1103512761596231716) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 125354795368488) (lf 7969885243834116915238) (lf 12013756563)) (node (lf 105015777091751) (lf 1035922479409578028) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1144039663905783908) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 134706147819630) (lf 3277119) (lf 3277119))) (node (node (lf 10537312397) (lf 14228357206) (lf 7969885260326791331908) (lf 10537312397)) (node (lf 140200551866551) (lf 1144050653250650164) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870067985174806694) (lf 1130493675550572552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 100064618266635) (lf 7305586267904576503816) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1597579) (lf 139646432870411) (lf 7305649324896429572116) (lf 1597579)) (node (lf 100617059360931) (lf 105558888153128) (lf 100617059360931) (lf 100617059360931)) (node (lf 12101460473106039095364) (lf 1144016568389910586) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114783975) (lf 1130507970141470742) (lf 17114783975) (lf 17114783975))) (node (node (lf 385055) (lf 136348502523990) (lf 7231889378995314442276) (lf 385055)) (node (lf 7449600047) (lf 981886984891351084) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010252492816) (lf 1035944475950366792) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3227925) (lf 1130517866820010022) (lf 3227925) (lf 3227925))) (node (node (lf 10256632915856606773254) (lf 109961632350260) (lf 891813893100847152) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 123157785034804) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202699612319) (lf 139653010145366) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195211) (lf 1103500669115629636) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 125358956576868) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421873) (lf 864791191127326774) (lf 106115691421873) (lf 106115691421873)) (node (lf 13355938164155175485482) (lf 1130517864806744072) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 14631010315) (lf 7231871349203642138632) (lf 14631010315) (lf 14631010315)))) (node (node (node (lf 10000343173) (lf 119859250782266) (lf 7969885233938512265236) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 125358553464872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502109321) (lf 9150620990736868098106) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007277) (lf 1130496975293464602) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 125359359058020) (lf 1071957877390688292) (lf 1695903)) (node (lf 11215908654132681342992) (lf 900814489246040108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109380) (lf 1035951073020133448) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227943) (lf 1130517867088445482) (lf 3227943) (lf 3227943))) (node (node (lf 14564139159) (lf 123157517402166) (lf 8191327243009885143088) (lf 14564139159)) (node (lf 9224227824150620029082) (lf 1144024264971190324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 126458467795046) (lf 15504023779) (lf 15504023779)) (node (lf 3359079) (lf 1130534361910591562) (lf 3359079) (lf 3359079))) (node (node (lf 15100780689) (lf 1144040759659315302) (lf 15100780689) (lf 15100780689)) (node (lf 13624713411) (lf 119858981945398) (lf 13624713411) (lf 13624713411)) (node (lf 1144045712428351662) (lf 1130496974353940492) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 100064618266664) (lf 909828288926007304) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1368199) (lf 1026926274868150283) (lf 891813891356016662) (lf 1368199)) (node (lf 1351106279510458404) (lf 15033253928) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436432397) (lf 1035944475413495872) (lf 5436432397) (lf 5436432397)) (node (lf 3162371) (lf 1103478676735262756) (lf 3162371) (lf 3162371))) (node (node (lf 14026940553) (lf 1117019159478976523) (lf 7969786164642314584102) (lf 14026940553)) (node (lf 12282388627) (lf 1035922479141011500) (lf 12282388627) (lf 12282388627)) (node (lf 189121973370952) (lf 136353669906518) (lf 189121973370952) (lf 189121973370952)) (node (lf 3211569) (lf 1103500667773452336) (lf 3211569) (lf 3211569))) (node (node (lf 120407060603027) (lf 105563585953856) (lf 936859785516154954) (lf 120407060603027)) (node (lf 34638576148527) (lf 125358956118068) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676933) (lf 9371981942711529554020) (lf 15906676933) (lf 15906676933)) (node (lf 3375481) (lf 7305541231908302716936) (lf 3375481) (lf 3375481))) (node (node (lf 15235080355) (lf 1144008871808172072) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 8486529194683838267446) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056437) (lf 1130534357749841932) (lf 2056437) (lf 2056437)) (node (lf 136348502523944) (lf 7969930263337716285448) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 548899) (lf 9060401204) (lf 7305703363693911605260) (lf 548899)) (node (lf 125355869642884) (lf 1144014369366392872) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177349128326) (lf 9150485882748046737466) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147495) (lf 1103500665894404116) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 15034122379) (lf 891813891624452122) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1035922479140732972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 1144037463540351040) (lf 14027448519) (lf 14027448519)) (node (lf 3178765) (lf 1103478676869480486) (lf 3178765) (lf 3178765))) (node (node (lf 1243022085866012676) (lf 94568469397548) (lf 8191327237512327004198) (lf 1243022085866012676)) (node (lf 105015642742935) (lf 1144008871808679980) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331803290) (lf 136353669906538) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408193) (lf 1103492972131467326) (lf 3408193) (lf 3408193))) (node (node (lf 846763051944411276) (lf 126458065551462) (lf 7969930297422576746566) (lf 846763051944411276)) (node (lf 140200551833759) (lf 981886985562439734) (lf 140200551833759) (lf 140200551833759)) (node (lf 2040039) (lf 1103478674856214536) (lf 2040039) (lf 2040039)) (node (lf 10469310475) (lf 6493947543058389352456) (lf 10469310475) (lf 10469310475)))) (node (node (node (lf 7158066364012550996100) (lf 100064618528822) (lf 7674593213570546450452) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 105560230330408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 119859250544698) (lf 119310502125765) (lf 119310502125765)) (node (lf 2039929) (lf 1103492969447112726) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 15034171531) (lf 7231916400593078714404) (lf 1187979)) (node (lf 16040468655) (lf 837764095804915756) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 1026930672914841672) (lf 14027399313) (lf 14027399313)) (node (lf 3227927) (lf 1130525563401519142) (lf 3227927) (lf 3227927))) (node (node (lf 10671546515) (lf 15033663540) (lf 1071957878195994672) (lf 10671546515)) (node (lf 1414164371814629418) (lf 105558888153140) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9371954918371161129118) (lf 126450951569494) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359063) (lf 1130514570432561222) (lf 3359063) (lf 3359063))) (node (node (lf 14966579351) (lf 139652607737982) (lf 14966579351) (lf 14966579351)) (node (lf 12953575601) (lf 1008916279908171830) (lf 12953575601) (lf 12953575601)) (node (lf 1957999) (lf 1130525561388253192) (lf 1957999) (lf 1957999)) (node (lf 125354795368459) (lf 6494019600652427411464) (lf 125354795368459) (lf 125354795368459)))) (node (node (node (lf 11074117765) (lf 1026922976333217803) (lf 6125057705276382412822) (lf 11074117765)) (node (lf 102816082665643) (lf 14630436904) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270217) (lf 9372062984415078187066) (lf 14564270217) (lf 14564270217)) (node (lf 2089087) (lf 1130507970409906202) (lf 2089087) (lf 2089087))) (node (node (lf 1140957193) (lf 136354475335800) (lf 7305793448880598712356) (lf 1140957193)) (node (lf 12953460911) (lf 9150485875051465343020) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070629994644) (lf 9150611991234194735176) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3424553) (lf 1103512761998884906) (lf 3424553) (lf 3424553))) (node (node (lf 12416360585) (lf 1116992773615976502) (lf 999903583229689918) (lf 12416360585)) (node (lf 12953559227) (lf 125358553464884) (lf 12953559227) (lf 12953559227)) (node (lf 15504007331) (lf 139652607492202) (lf 15504007331) (lf 15504007331)) (node (lf 3359083) (lf 1103512764549021776) (lf 3359083) (lf 3359083))) (node (node (lf 1843393) (lf 819749693805658152) (lf 1843393) (lf 1843393)) (node (lf 14161600707) (lf 1144014369366655030) (lf 14161600707) (lf 14161600707)) (node (lf 16040730801) (lf 138001058463756) (lf 16040730801) (lf 16040730801)) (node (lf 109960491499560) (lf 1071957875511640072) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 9740061023700435124228) (lf 1116998269764829248) (lf 1071957876451164182) (lf 9740061023700435124228)) (node (lf 103915728511147) (lf 1117018059967332392) (lf 103915728511147) (lf 103915728511147)) (node (lf 663621) (lf 119859653034048) (lf 663621) (lf 663621)) (node (lf 3227907) (lf 1103486373316771876) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 136348770959466) (lf 909828290939273254) (lf 1204243)) (node (lf 169328347856932) (lf 1026940573351444524) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930389) (lf 126458468663398) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391797) (lf 1130534360165761072) (lf 3391797) (lf 3391797))) (node (node (lf 120409073868947) (lf 105563586117696) (lf 1071975470918910040) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 139652607492148) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 1144040757645885542) (lf 1892455) (lf 1892455)) (node (lf 3473785) (lf 828743704423596040) (lf 3473785) (lf 3473785))) (node (node (lf 1351717) (lf 14227505192) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 9150620988537844842550) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056439) (lf 1130488178797658132) (lf 2056439) (lf 2056439)) (node (lf 900814492534374444) (lf 7231799293808627335180) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 1204357) (lf 15032811531) (lf 909828289194442764) (lf 1204357)) (node (lf 56628540153895) (lf 119859250151464) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 123159530913850) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800663) (lf 1130493676490096662) (lf 8523800663) (lf 8523800663))) (node (node (lf 6346382602072256233604) (lf 14227947531) (lf 7305793443383040573466) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 954863188103839788) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 9150620994035402981440) (lf 14966972619) (lf 14966972619)) (node (lf 3162383) (lf 1103486373450989606) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670547) (lf 123156846313516) (lf 7969786166841337839658) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 123157516566580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1576312102153994270) (lf 126458467762262) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162439) (lf 1130522266477199422) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 14631010390) (lf 8191327260602071187536) (lf 6375596059)) (node (lf 9371810785588751483038) (lf 837769593363054646) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1876169) (lf 1130507969201946632) (lf 1876169) (lf 1876169)) (node (lf 10469408779) (lf 6493992579054663139336) (lf 10469408779) (lf 10469408779)))) (node (node (node (lf 2483101701) (lf 1026920777309929483) (lf 882806691967041556) (lf 2483101701)) (node (lf 26940786663433) (lf 119860189790248) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399367) (lf 1035951072080609338) (lf 14027399367) (lf 14027399367)) (node (lf 25233924184) (lf 1103500666028621846) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695889) (lf 126458467762187) (lf 8781442902787499622436) (lf 1695889)) (node (lf 12819226791) (lf 864785692227010604) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1144024264971305032) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 1130500274902138922) (lf 3162395) (lf 3162395))) (node (node (lf 10134659209) (lf 136349911810100) (lf 7305793455477668479024) (lf 10134659209)) (node (lf 105016045559979) (lf 105560230330420) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321433) (lf 125359359737956) (lf 15101321433) (lf 15101321433)) (node (lf 3277151) (lf 1130525565549002822) (lf 3277151) (lf 3277151))) (node (node (lf 15100797085) (lf 136354475507832) (lf 15100797085) (lf 15100797085)) (node (lf 12953526449) (lf 116560447062070) (lf 12953526449) (lf 12953526449)) (node (lf 69826438324303) (lf 1130485979237498892) (lf 69826438324303) (lf 69826438324303)) (node (lf 136349911933048) (lf 828759097586614280) (lf 136349911933048) (lf 136349911933048)))) (node (node (node (lf 13221798021) (lf 1116994971229945914) (lf 7969732112650693017622) (lf 13221798021)) (node (lf 837765199746654346) (lf 139646433148968) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410416439491) (lf 8412616123096857378880) (lf 120410416439491) (lf 120410416439491)) (node (lf 1720444884563509310) (lf 1130517866014703642) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5435957257) (lf 1035953267681312868) (lf 7969885242734605287460) (lf 5435957257)) (node (lf 864788446912544912) (lf 123159530799148) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470487) (lf 1117002666804592712) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195179) (lf 1130507971886301232) (lf 3195179) (lf 3195179))) (node (node (lf 1777849) (lf 116560716070970) (lf 936856486981271620) (lf 1777849)) (node (lf 12953559197) (lf 139652204838964) (lf 12953559197) (lf 12953559197)) (node (lf 195719848542276) (lf 1117018066946818148) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539307) (lf 1103512765488545886) (lf 3539307) (lf 3539307))) (node (node (lf 2885984291) (lf 116559775629352) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 119858982109238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1712305) (lf 1130512367516958732) (lf 1712305) (lf 1712305)) (node (lf 14630838312) (lf 7969849198544423469064) (lf 14630838312) (lf 14630838312)))) (node (node (node (lf 9740205152083120300038) (lf 116561655455816) (lf 7453367393773962166294) (lf 9740205152083120300038)) (node (lf 103915460059277) (lf 136347495776296) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1116998268757917760) (lf 1695823) (lf 1695823)) (node (lf 3318163) (lf 1130512369127571492) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 10469408808) (lf 1071957877524906022) (lf 1812127763)) (node (lf 1499191) (lf 1144034163663290412) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 125359359688804) (lf 16711885013) (lf 16711885013)) (node (lf 3359031) (lf 134703463465030) (lf 3359031) (lf 3359031))) (node (node (lf 8043618171440365453450) (lf 109961632464968) (lf 7969876249829001691198) (lf 8043618171440365453450)) (node (lf 140200686117051) (lf 136354475212852) (lf 140200686117051) (lf 140200686117051)) (node (lf 13208400242012121219110) (lf 1130480481410842632) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3416479) (lf 7969660047360073564168) (lf 3416479) (lf 3416479))) (node (node (lf 55528357437477) (lf 126450682724392) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 954868686601584698) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056419) (lf 1103475377126588436) (lf 2056419) (lf 2056419)) (node (lf 94565113888779) (lf 6272586616372495335436) (lf 94565113888779) (lf 94565113888779)))))) (node (node (node (node (node (lf 155653) (lf 100064618266676) (lf 7969732107153134878732) (lf 155653)) (node (lf 125905692565667) (lf 864791188308672552) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 9371810782835944980538) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1728691) (lf 1130507970007253012) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 1035937874518523976) (lf 7674755344256643710998) (lf 221195)) (node (lf 130304007577741) (lf 864785690750517292) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 119859653197888) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 1103500666968145956) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 10469687336) (lf 7674728331454972461094) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1144037462198173740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 1035953272848695396) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3391803) (lf 138002669437008) (lf 3391803) (lf 3391803))) (node (node (lf 86322065875085) (lf 109961632628808) (lf 7969930293024530235454) (lf 86322065875085)) (node (lf 140200686117023) (lf 1117019159478976564) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911015) (lf 1103466580228128776) (lf 16040911015) (lf 16040911015)) (node (lf 3473791) (lf 6493929528659879837704) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597575) (lf 126450682724363) (lf 8191327223218675843084) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1116994970222805032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 119859250380858) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114800375) (lf 1130500273559961622) (lf 17114800375) (lf 17114800375))) (node (node (lf 253969) (lf 15033524310) (lf 7305658340891777351716) (lf 253969)) (node (lf 7449468971) (lf 9371765739143089799212) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 119860996145224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326223) (lf 1103492970520854566) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 1144008873822109740) (lf 1071957877793341482) (lf 1237015)) (node (lf 136902151184567) (lf 116560715268148) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862863) (lf 126458870415446) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342663) (lf 1130512371275055172) (lf 3342663) (lf 3342663))) (node (node (lf 1302679) (lf 136349911810134) (lf 1302679) (lf 1302679)) (node (lf 21475369022) (lf 1008911881861595190) (lf 21475369022) (lf 21475369022)) (node (lf 1630363545429098570) (lf 1103492968507588616) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 109961632899144) (lf 7969732104954111623176) (lf 109961632899144) (lf 109961632899144)))) (node (node (node (lf 4630683653) (lf 864793387331960843) (lf 7674728321559367811092) (lf 4630683653)) (node (lf 1400875) (lf 1144024264971190312) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 9150611983537613340730) (lf 14027399365) (lf 14027399365)) (node (lf 2056379) (lf 1103472078994309146) (lf 2056379) (lf 2056379))) (node (node (lf 1433735) (lf 136354072715384) (lf 936849888569327652) (lf 1433735)) (node (lf 35737416605737) (lf 864785693569187884) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 1117012567778066504) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195173) (lf 1130511270018580522) (lf 3195173) (lf 3195173))) (node (node (lf 1777815) (lf 116560447635510) (lf 8191246178216592326704) (lf 1777815)) (node (lf 105015911276699) (lf 123158724673588) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 125358956167268) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 1130522267282505802) (lf 3424613) (lf 3424613))) (node (node (lf 1581213) (lf 1144039660147687524) (lf 1581213) (lf 1581213)) (node (lf 5570601027) (lf 116560447225910) (lf 5570601027) (lf 5570601027)) (node (lf 17114718415) (lf 1103473177566429196) (lf 17114718415) (lf 17114718415)) (node (lf 94560953106443) (lf 855785093397463048) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 581639) (lf 123158188318784) (lf 8191102048734865047574) (lf 581639)) (node (lf 26941055131661) (lf 139652607492136) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 119860996079680) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1148555360443678910) (lf 1130494776941264932) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14026940557) (lf 1144039658134208523) (lf 828755801064947750) (lf 14026940557)) (node (lf 3959873587) (lf 1144030865128407084) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 125358553464918) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3457325) (lf 1130514568956166192) (lf 3457325) (lf 3457325))) (node (node (lf 1270031589404983306) (lf 1144016570403504186) (lf 972886383511928902) (lf 1270031589404983306)) (node (lf 69823350956091) (lf 136347495612468) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789637) (lf 139653010145386) (lf 15369789637) (lf 15369789637)) (node (lf 3359091) (lf 828739306377019400) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 1035922479140667432) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853827) (lf 123157516992566) (lf 117111478853827) (lf 117111478853827)) (node (lf 679987) (lf 1103500665357533196) (lf 679987) (lf 679987)) (node (lf 125351036780555) (lf 7674737322161552801800) (lf 125351036780555) (lf 125351036780555))))) (node (node (node (node (lf 286731) (lf 109955995041803) (lf 7453250294686092181516) (lf 286731)) (node (lf 1026915284114751620) (lf 1026920777309929512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 1008916280176607290) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007253) (lf 1130514567077117972) (lf 2007253) (lf 2007253))) (node (node (lf 1269899) (lf 1117002668079775816) (lf 828753601236353050) (lf 1269899)) (node (lf 8707709976289488486564) (lf 119858310578220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 1035951072483262528) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 1130534359360454692) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 126454307012648) (lf 8191246172719034187814) (lf 14161240211)) (node (lf 105015777091735) (lf 9150620983040286703660) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 126458065141862) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309887) (lf 138004682702958) (lf 3309887) (lf 3309887))) (node (node (lf 12684861589) (lf 14631469212) (lf 8191246189211708604484) (lf 12684861589)) (node (lf 140200551866543) (lf 7379535399074901999670) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892581) (lf 1103473177297993736) (lf 1892581) (lf 1892581)) (node (lf 109960223064075) (lf 7674521149379438624776) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1335443) (lf 864791193073483830) (lf 7674584206371291693076) (lf 1335443)) (node (lf 819750800901554310) (lf 119859652853800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101460469257547055112) (lf 123159933567034) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 17114783927) (lf 1103489670912180246) (lf 17114783927) (lf 17114783927))) (node (node (lf 647199) (lf 136348770959446) (lf 7674611236765148987428) (lf 647199)) (node (lf 11879702699) (lf 1008908582655574060) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 116561655185480) (lf 14027448521) (lf 14027448521)) (node (lf 3277077) (lf 1103500667102363686) (lf 3277077) (lf 3277077))) (node (node (lf 10256777031044682629126) (lf 14228357172) (lf 909828291610361904) (lf 10256777031044682629126)) (node (lf 1531963) (lf 1026922976333217844) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479630) (lf 1035953265466703958) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178833) (lf 1130525565414785092) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 126458468204646) (lf 12819095707) (lf 12819095707)) (node (lf 12953575613) (lf 9371810780636921724982) (lf 12953575613) (lf 12953575613)) (node (lf 1941733) (lf 1103500665089097736) (lf 1941733) (lf 1941733)) (node (lf 14631010443) (lf 7305658325498614562824) (lf 14631010443) (lf 14631010443)))) (node (node (node (lf 11074084997) (lf 119859250815034) (lf 8191246162823429537812) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 126458065109032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 9371981919621785370682) (lf 13490495625) (lf 13490495625)) (node (lf 2007229) (lf 1130500273828397082) (lf 2007229) (lf 2007229))) (node (node (lf 1695919) (lf 126458870685798) (lf 7231979450987862016036) (lf 1695919)) (node (lf 11215908654132681310224) (lf 1008916279237083180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098997070630109332) (lf 123158724952136) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260711) (lf 1103500667370799146) (lf 3260711) (lf 3260711))) (node (node (lf 1220745) (lf 1026920781068402742) (lf 882809992917844030) (lf 1220745)) (node (lf 9224227824150619963546) (lf 14227783732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369789635) (lf 1117019166055792742) (lf 15369789635) (lf 15369789635)) (node (lf 3408231) (lf 1103500669920936016) (lf 3408231) (lf 3408231))) (node (node (lf 15101075613) (lf 136349911810154) (lf 15101075613) (lf 15101075613)) (node (lf 14161584323) (lf 123157516828726) (lf 14161584323) (lf 14161584323)) (node (lf 1958125) (lf 1103478675124649996) (lf 1958125) (lf 1958125)) (node (lf 105562176487464) (lf 936849886690279432) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 1630343) (lf 1035933476472012864) (lf 936849887629803542) (lf 1630343)) (node (lf 1351104630041640972) (lf 136354475212840) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 614469) (lf 116561118314560) (lf 614469) (lf 614469)) (node (lf 3187075) (lf 1130500274499485732) (lf 3187075) (lf 3187075))) (node (node (lf 1450129) (lf 1144040758250029158) (lf 855785095410728998) (lf 1450129)) (node (lf 12550824099) (lf 1116987273641639980) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248486510664) (lf 139652204838998) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244337) (lf 1130522265537675312) (lf 3244337) (lf 3244337))) (node (node (lf 120409073885339) (lf 123158188490816) (lf 972891881070067792) (lf 120409073885339)) (node (lf 69823216705591) (lf 126458467762228) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676901) (lf 1144039658134257764) (lf 15906676901) (lf 15906676901)) (node (lf 3408249) (lf 7969624018563054534664) (lf 3408249) (lf 3408249))) (node (node (lf 12013887651) (lf 100059182432296) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276696404162) (lf 1026920777712959542) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2007267) (lf 1103464382010146836) (lf 2007267) (lf 2007267)) (node (lf 136347495235595) (lf 8191291192222633558024) (lf 136347495235595) (lf 136347495235595))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630158347) (lf 7969786150348663422988) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 864793387331960872) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9371846811632964010042) (lf 1646665) (lf 1646665)) (node (lf 8121147479) (lf 1130534358286712852) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 125358553464843) (lf 972878684917268506) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 94565113954348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 1026926275271098432) (lf 14966989007) (lf 14966989007)) (node (lf 3195149) (lf 1130500274633703462) (lf 3195149) (lf 3195149))) (node (node (lf 151734014066692) (lf 900814493943660588) (lf 8781623047872106397734) (lf 151734014066692)) (node (lf 135802505322663) (lf 9372062976718496792620) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126020317460381850) (lf 1144050659022061688) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440961) (lf 1130514569895690302) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 14228357226) (lf 8191291226307494019142) (lf 1302559)) (node (lf 7084410014100092207262) (lf 1008908583326662710) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892553) (lf 1130500272620437512) (lf 1892553) (lf 1892553)) (node (lf 94568469331975) (lf 7305604282303086018568) (lf 94568469331975) (lf 94568469331975)))) (node (node (node (lf 1089541) (lf 119858982379574) (lf 7969741118750436147220) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1144019866924613672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 1117012566838542394) (lf 13490512069) (lf 13490512069)) (node (lf 206716307161176) (lf 1130514567211335702) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 125358956118027) (lf 7305703376888051138596) (lf 1187975)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 1035937872303800392) (lf 15101206673) (lf 15101206673)) (node (lf 3277079) (lf 1103512761730449446) (lf 3277079) (lf 3277079))) (node (node (lf 12282159251) (lf 125354795368500) (lf 7231979457584931782704) (lf 12282159251)) (node (lf 1414164371814629402) (lf 119859652853812) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144037465621381278) (lf 1117019159478976598) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178841) (lf 1103496271203270726) (lf 3178841) (lf 3178841))) (node (node (lf 14966841503) (lf 125359359230052) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 8412616117599299239990) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826438324327) (lf 1103512759717183496) (lf 69826438324327) (lf 69826438324327)) (node (lf 125354795688036) (lf 828755799051681800) (lf 125354795688036) (lf 125354795688036)))) (node (node (node (lf 13221601413) (lf 1035930177937129530) (lf 6493992586751244533782) (lf 13221601413)) (node (lf 102815948431523) (lf 125351037157416) (lf 102815948431523) (lf 102815948431523)) (node (lf 7969930299079227113608) (lf 954873085050814528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438225983) (lf 1130511268944838682) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473613) (lf 136354475212811) (lf 7674728330355460833316) (lf 3288473613)) (node (lf 12953460909) (lf 9371846803936382615596) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 1035937872572366920) (lf 52232775721031) (lf 52232775721031)) (node (lf 3457321) (lf 1130534359763107882) (lf 3457321) (lf 3457321))) (node (node (lf 14564139157) (lf 1144014371380248630) (lf 1071961177267748926) (lf 14564139157)) (node (lf 12685107373) (lf 126458065109044) (lf 12685107373) (lf 12685107373)) (node (lf 1035953273856082082) (lf 1144050659424714872) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391851) (lf 1130534362313244752) (lf 3391851) (lf 3391851))) (node (node (lf 1008911880251736208) (lf 837764092583575592) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15235342531) (lf 123159933534262) (lf 15235342531) (lf 15235342531)) (node (lf 1941713) (lf 1130507969470382092) (lf 1941713) (lf 1941713)) (node (lf 14228185128) (lf 7231979435594699227144) (lf 14228185128) (lf 14228185128)))) (node (node (node (lf 9740205138888510980100) (lf 1116998268757737483) (lf 7305766419586253045782) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 1144039658134208552) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436383245) (lf 123158187917376) (lf 5436383245) (lf 5436383245)) (node (lf 3252619) (lf 1130507971080994852) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 139646433312779) (lf 936849888703545382) (lf 1543675923)) (node (lf 169328347856916) (lf 1035947772606201900) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101272277) (lf 14631469162) (lf 15101272277) (lf 15101272277)) (node (lf 3424565) (lf 134702926594110) (lf 3424565) (lf 3424565))) (node (node (lf 6862900449933387776138) (lf 1116998271174115392) (lf 1071978769453793374) (lf 6862900449933387776138)) (node (lf 96114251527134608588390430) (lf 125359358771252) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808365607) (lf 9372063008604333998182) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539321) (lf 7231790284410349322248) (lf 3539321) (lf 3539321))) (node (node (lf 29139809902627) (lf 5771788328) (lf 29139809902627) (lf 29139809902627)) (node (lf 1026937276495052932) (lf 9371981917422762115126) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023651) (lf 1103472078591655956) (lf 2023651) (lf 2023651)) (node (lf 123156845395979) (lf 7453160222693544607756) (lf 123156845395979) (lf 123156845395979))))) (node (node (node (node (lf 1335429) (lf 15033524276) (lf 936849886958714892) (lf 1335429)) (node (lf 56628540137507) (lf 123157785034792) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852103) (lf 1026937275756085306) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523800631) (lf 1103473178237517846) (lf 8523800631) (lf 8523800631))) (node (node (lf 702640716170477700) (lf 136353670029432) (lf 7969885237237047148570) (lf 702640716170477700)) (node (lf 4228259887) (lf 819749695953223724) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1116998268758081600) (lf 16040714443) (lf 16040714443)) (node (lf 3211535) (lf 1130507971215212582) (lf 3211535) (lf 3211535))) (node (node (lf 14295474325) (lf 1026915283510263852) (lf 882806693443436586) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 1026920777309929524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576329145188204574) (lf 14630600790) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3211591) (lf 1130525565012131902) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 15033663574) (lf 8781623070961850581072) (lf 4228112407)) (node (lf 9371810785588483047582) (lf 9150422830154240180278) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2040009) (lf 1103489669972656136) (lf 2040009) (lf 2040009)) (node (lf 100066028216374) (lf 828752500516749320) (lf 100066028216374) (lf 100066028216374)))) (node (node (node (lf 4630585349) (lf 1035927978913873974) (lf 891813891221798932) (lf 4630585349)) (node (lf 26940786647049) (lf 123158724673576) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 123157785428026) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711884985) (lf 1103503964563554326) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302667) (lf 14630600715) (lf 855785095276511268) (lf 1302667)) (node (lf 16040452263) (lf 981890283426283564) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 123159933681736) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 134702523826218) (lf 3195163) (lf 3195163))) (node (node (lf 12416376981) (lf 139648446742580) (lf 7674728336952530599984) (lf 12416376981)) (node (lf 105016045559963) (lf 1144019866924613684) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321425) (lf 15034171498) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 1103512763877933126) (lf 3318163) (lf 3318163))) (node (node (lf 1581215) (lf 139653010391166) (lf 1581215) (lf 1581215)) (node (lf 869299194305118384) (lf 119860995997750) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69826438291535) (lf 1103466580496564236) (lf 69826438291535) (lf 69826438291535)) (node (lf 136349911810059) (lf 7231916385199915925512) (lf 136349911810059) (lf 136349911810059)))) (node (node (node (lf 1105927) (lf 900825487650652224) (lf 6494001593950499291158) (lf 1105927)) (node (lf 837764100167843978) (lf 15034171432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982089117834) (lf 8486403099391829803072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140204310388959) (lf 1130522264061280282) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5436219409) (lf 1035953265466703883) (lf 7969903257133114802212) (lf 5436219409)) (node (lf 1466419) (lf 1026937274816561196) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1144024264971468872) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244331) (lf 1103489672657010736) (lf 3244331) (lf 3244331))) (node (node (lf 14564139145) (lf 119859250954298) (lf 972885284000301124) (lf 14564139145)) (node (lf 12684992669) (lf 14630436916) (lf 12684992669) (lf 12684992669)) (node (lf 195719848542244) (lf 1144039664711090276) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162479) (lf 1130534363252768862) (lf 3162479) (lf 3162479))) (node (node (lf 2886000675) (lf 94563771711528) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1117012566570106934) (lf 1613893) (lf 1613893)) (node (lf 130857723101360) (lf 1103492968776024076) (lf 130857723101360) (lf 130857723101360)) (node (lf 14630871080) (lf 8191210127429340741640) (lf 14630871080) (lf 14630871080)))) (node (node (node (lf 9731907717) (lf 109960223178824) (lf 7674728322658879438870) (lf 9731907717)) (node (lf 130303739125901) (lf 139646433312808) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 1144019866924793920) (lf 5436465227) (lf 5436465227)) (node (lf 3350935) (lf 1103492970386636836) (lf 3350935) (lf 3350935))) (node (node (lf 3422773267) (lf 100066027552808) (lf 7231979452087373643814) (lf 3422773267)) (node (lf 30239992635415) (lf 1026943871886327852) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 126458871316582) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408183) (lf 138001998348358) (lf 3408183) (lf 3408183))) (node (node (lf 8043618172539877081226) (lf 119860190478408) (lf 8781532989073698357310) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 139653010145332) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400238163494748198) (lf 1103463281693196296) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359103) (lf 8191020976244990836744) (lf 3359103) (lf 3359103))) (node (node (lf 55528894308389) (lf 7113965608) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687883331) (lf 981890284365807674) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056403) (lf 1130496974890811412) (lf 2056403) (lf 2056403)) (node (lf 94567328989228) (lf 7305604284502109274124) (lf 94567328989228) (lf 94567328989228)))))) (node (node (node (node (node (lf 286725) (lf 105562176487476) (lf 828753600296828940) (lf 286725)) (node (lf 125905692565637) (lf 116560446799912) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 954873084648161338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224480056518695862450) (lf 1103489670777962516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 352267) (lf 109960223342664) (lf 7969930271034297679894) (lf 352267)) (node (lf 103915460010125) (lf 900814488306352172) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1117012567241195584) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 1103503965503078436) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 14631010344) (lf 7969876236634862157862) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 9150611975841031946284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 125358553514084) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440955) (lf 134704671424600) (lf 3440955) (lf 3440955))) (node (node (lf 103914386186389) (lf 1117002669220626504) (lf 8191327250706466537534) (lf 103914386186389)) (node (lf 105015911309487) (lf 1144040757645852724) (lf 105015911309487) (lf 105015911309487)) (node (lf 15503777959) (lf 1130488177992351752) (lf 15503777959) (lf 15503777959)) (node (lf 3539327) (lf 828744803935240200) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1204363) (lf 7113965579) (lf 7305586274501646270484) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 1144016568389681192) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166948361) (lf 123157785264186) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130791) (lf 134702523662358) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 126452897726550) (lf 7969741127546529169444) (lf 647185)) (node (lf 4228243495) (lf 7379535393577343860780) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 123159531028552) (lf 1712209) (lf 1712209)) (node (lf 3178773) (lf 1130514568285077542) (lf 3178773) (lf 3178773))) (node (node (lf 47832446984211) (lf 102265050841140) (lf 855785096081817648) (lf 47832446984211)) (node (lf 16711622839) (lf 102260353220660) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862815) (lf 15033253974) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457353) (lf 1103492972534120516) (lf 3457353) (lf 3457353))) (node (node (lf 1564831) (lf 139648446742614) (lf 1564831) (lf 1564831)) (node (lf 175926223028272) (lf 8412580088802280210486) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098538) (lf 1130514566271811592) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 14228357259) (lf 828753600028393480) (lf 14228357259) (lf 14228357259)))) (node (node (node (lf 4630814725) (lf 900822189115768890) (lf 8191237155624174780436) (lf 4630814725)) (node (lf 58827831877675) (lf 14227783720) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455598217) (lf 9371972912422530613306) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056429) (lf 1130493676758532122) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 139652607565950) (lf 972878685588357156) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 9150449846254446313516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 1144034165542338632) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260709) (lf 1130512369530224682) (lf 3260709) (lf 3260709))) (node (node (lf 12416376969) (lf 100066027814966) (lf 7969930285327948841008) (lf 12416376969)) (node (lf 105015911211163) (lf 1035937872303685684) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 1117018066544164964) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 1130525565817438282) (lf 3457381) (lf 3457381))) (node (node (lf 1843357) (lf 126454307045478) (lf 1843357) (lf 1843357)) (node (lf 5033746499) (lf 1117009268035223606) (lf 5033746499) (lf 5033746499)) (node (lf 17114718383) (lf 1130494775330652172) (lf 17114718383) (lf 17114718383)) (node (lf 9060122664) (lf 882806691161735176) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 1122439) (lf 123158187737099) (lf 7969786155846221561878) (lf 1122439)) (node (lf 24741897609229) (lf 125359358771240) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436432453) (lf 123159530963008) (lf 5436432453) (lf 5436432453)) (node (lf 1148555360443547838) (lf 1103475378200330276) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1187977) (lf 126450951569419) (lf 828759099599880230) (lf 1187977)) (node (lf 12550856883) (lf 123156845740076) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 126458065109078) (lf 1777753) (lf 1777753)) (node (lf 3522861) (lf 1103496269726875696) (lf 3522861) (lf 3522861))) (node (node (lf 1270046982769172490) (lf 900825489059938368) (lf 999907981276201030) (lf 1270046982769172490)) (node (lf 35738356211743) (lf 139646433148980) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789605) (lf 1144050659827368056) (lf 15369789605) (lf 15369789605)) (node (lf 3391859) (lf 7010393326728413020168) (lf 3391859) (lf 3391859))) (node (node (lf 11476983971) (lf 94565113888808) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 1117015865104990262) (lf 125908377182403) (lf 125908377182403)) (node (lf 1666396739890462770) (lf 1130525561656688652) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126452897726504) (lf 7969885227341442498568) (lf 126452897726504) (lf 126452897726504))))) (node (node (node (node (lf 286739) (lf 109960491499572) (lf 7969759128750899150860) (lf 286739)) (node (lf 125355399856260) (lf 1035927976698888232) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035937878814244998) (lf 8412616119798322495546) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023543) (lf 1103496267847827476) (lf 2023543) (lf 2023543))) (node (node (lf 1400971) (lf 1144024265575612488) (lf 828755800259641370) (lf 1400971)) (node (lf 8707655931444491223180) (lf 123156845461548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 123158188081216) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 1103475378334548006) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 136349911810088) (lf 7969930279830390702118) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 9371981911925203976236) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126021967331868874) (lf 1117019165653139558) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 1130511271360757822) (lf 3350935) (lf 3350935))) (node (node (lf 12684861581) (lf 15034122396) (lf 7969930296323065118788) (lf 12684861581)) (node (lf 140200551866527) (lf 954865387798216758) (lf 140200551866527) (lf 140200551866527)) (node (lf 16711999717) (lf 1130494775062216712) (lf 16711999717) (lf 16711999717)) (node (lf 126452897726475) (lf 7969669054559328321544) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1597587) (lf 900819990092513334) (lf 828753600833699860) (lf 1597587)) (node (lf 1035923583015338118) (lf 123158187737128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101460473106039078920) (lf 1026940574290968634) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577781943) (lf 1103490770423824406) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 139647037456470) (lf 7969759141945038684196) (lf 647215)) (node (lf 11879702695) (lf 8412553061706957799468) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 1117009269243183176) (lf 15101206735) (lf 15101206735)) (node (lf 3162391) (lf 1130522264866586662) (lf 3162391) (lf 3162391))) (node (node (lf 10256777044238822162438) (lf 10469687348) (lf 936849889374634032) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 900825483422728244) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 1117018059967332438) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244369) (lf 1103512763743715396) (lf 3244369) (lf 3244369))) (node (node (lf 14966579355) (lf 14631010410) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 954873084379725878) (lf 106115691389105) (lf 106115691389105)) (node (lf 1941677) (lf 1130522262853320712) (lf 1941677) (lf 1941677)) (node (lf 15033663499) (lf 7674593206973476683784) (lf 15033663499) (lf 15033663499)))) (node (node (node (lf 13221568645) (lf 123157785034763) (lf 7969930269934786052116) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 136353669906472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564335817) (lf 1116994970223198266) (lf 14564335817) (lf 14564335817)) (node (lf 1941693) (lf 134702523695130) (lf 1941693) (lf 1941693))) (node (node (lf 7600842271574581133446) (lf 126458870415371) (lf 7305766427282834440228) (lf 7600842271574581133446)) (node (lf 11215908654132547092496) (lf 8412616112101741101100) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9002984002601856041108) (lf 1117015866312949832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309863) (lf 1130522265135022122) (lf 3309863) (lf 3309863))) (node (node (lf 1515669) (lf 1035927980323160118) (lf 891817192172601406) (lf 1515669)) (node (lf 9224218816401005428890) (lf 14631469108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789603) (lf 1144040763820064870) (lf 15369789603) (lf 15369789603)) (node (lf 3424615) (lf 1103503968455868496) (lf 3424615) (lf 3424615))) (node (node (lf 1581201) (lf 139648446742634) (lf 1581201) (lf 1581201)) (node (lf 15235326147) (lf 1026920777310191670) (lf 15235326147) (lf 15235326147)) (node (lf 1958097) (lf 1130500272888872972) (lf 1958097) (lf 1958097)) (node (lf 105557411561483) (lf 972878683709308936) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 1122313) (lf 1035933474257109003) (lf 972878684648833046) (lf 1122313)) (node (lf 1351106279510409228) (lf 139653010145320) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5033730061) (lf 1117009268706312256) (lf 5033730061) (lf 5033730061)) (node (lf 3195139) (lf 134702523777060) (lf 3195139) (lf 3195139))) (node (node (lf 1712273) (lf 1144040757645852683) (lf 882806693175001126) (lf 1712273)) (node (lf 12550824083) (lf 1144008871808516140) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486510664) (lf 15034171604) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3309873) (lf 1103503966308384816) (lf 3309873) (lf 3309873))) (node (node (lf 102815008776339) (lf 1026926278626541632) (lf 999913478834339920) (lf 102815008776339)) (node (lf 69823216705583) (lf 14630600756) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369543845) (lf 9372063007504822370404) (lf 15369543845) (lf 15369543845)) (node (lf 3424633) (lf 5534689829625983565832) (lf 3424633) (lf 3424633))) (node (node (lf 15235113123) (lf 105557411659816) (lf 15235113123) (lf 15235113123)) (node (lf 954873085387358340) (lf 9150611981338590085174) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2007251) (lf 1130485979774369812) (lf 2007251) (lf 2007251)) (node (lf 136348770959400) (lf 8191327221019652587528) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 1106053) (lf 14630871092) (lf 882806691430170636) (lf 1106053)) (node (lf 56627600613411) (lf 900822184887795752) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535120453701) (lf 116560715497530) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147447) (lf 1130488178931875862) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293082253) (lf 126458065379430) (lf 999900282681540634) (lf 95118293082253)) (node (lf 1433647) (lf 1116987273641361452) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 9150611986836148224064) (lf 16040730831) (lf 16040730831)) (node (lf 3244301) (lf 134702523793446) (lf 3244301) (lf 3244301))) (node (node (lf 10537312403) (lf 116559776546860) (lf 828759099868315690) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 116560446799924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 15034171478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522881) (lf 1130517868430622782) (lf 3522881) (lf 3522881))) (node (node (lf 2080595991) (lf 136353670201464) (lf 8191327255104513048646) (lf 2080595991)) (node (lf 9371810785588751548590) (lf 8412553067204515938358) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16711999689) (lf 134702523547656) (lf 16711999689) (lf 16711999689)) (node (lf 94568469331979) (lf 7969687068957837836296) (lf 94568469331979) (lf 94568469331979)))) (node (node (node (lf 872488965) (lf 123157517230134) (lf 7305703368091958116372) (lf 872488965)) (node (lf 26940786663461) (lf 116561654906920) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 1144034164602814522) (lf 110514274869385) (lf 110514274869385)) (node (lf 25233924214) (lf 1103496267982045206) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302673) (lf 125358956437604) (lf 7674638258362913259556) (lf 1302673)) (node (lf 12819226795) (lf 9371783753541599313964) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 109958277021768) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293463) (lf 1130534359494672422) (lf 3293463) (lf 3293463))) (node (node (lf 819742003734659206) (lf 126454307012660) (lf 7305766433879904206896) (lf 819742003734659206)) (node (lf 1414164371814563866) (lf 123158187737140) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1144036915530023070) (lf 1144040757645852758) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277145) (lf 1130517868967493702) (lf 3277145) (lf 3277145))) (node (node (lf 1302685) (lf 126458870857830) (lf 1302685) (lf 1302685)) (node (lf 12953559225) (lf 9150485880549023481910) (lf 12953559225) (lf 12953559225)) (node (lf 61030076833871) (lf 1130534357481406472) (lf 61030076833871) (lf 61030076833871)) (node (lf 126454307012619) (lf 7305676339897124077576) (lf 126454307012619) (lf 126454307012619)))) (node (node (node (lf 11074183301) (lf 1035930175722176523) (lf 828752501456273430) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 126450683002920) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 900825484362317888) (lf 1663051) (lf 1663051)) (node (lf 1720444884563640414) (lf 1130512368456482842) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5435957261) (lf 139653010219134) (lf 7969876235535350530084) (lf 5435957261)) (node (lf 11879686289) (lf 116559775973420) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 9150620998433449492552) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522857) (lf 134702523875376) (lf 3522857) (lf 3522857))) (node (node (lf 1515657) (lf 864793393506025530) (lf 891820490707484740) (lf 1515657)) (node (lf 12685107357) (lf 14227947572) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 1035953273654001764) (lf 1876069) (lf 1876069)) (node (lf 3441003) (lf 1103503968992739416) (lf 3441003) (lf 3441003))) (node (node (lf 1335331) (lf 864785690750451752) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1026940574022533174) (lf 14161633475) (lf 14161633475)) (node (lf 1941681) (lf 1103489670241091596) (lf 1941681) (lf 1941681)) (node (lf 14227406859) (lf 7305766411889671651336) (lf 14227406859) (lf 14227406859)))) (node (node (node (lf 79791760605864921497911300) (lf 1144019867529101376) (lf 8191210135125922136086) (lf 79791760605864921497911300)) (node (lf 103915460059301) (lf 1117019159478976552) (lf 103915460059301) (lf 103915460059301)) (node (lf 663565) (lf 1026926274868330560) (lf 663565) (lf 663565)) (node (lf 3260675) (lf 1103489671851704356) (lf 3260675) (lf 3260675))) (node (node (lf 1812111379) (lf 1144050653854679160) (lf 972878685722574886) (lf 1812111379)) (node (lf 1387137825643986964) (lf 119858311020588) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762026697) (lf 136354073313400) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473717) (lf 138001461477438) (lf 3473717) (lf 3473717))) (node (node (lf 8043492070650799079562) (lf 1144019868938387520) (lf 7305793463174249873470) (lf 8043492070650799079562)) (node (lf 96114251522628260181950494) (lf 126458870415412) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808136231) (lf 1144050653250650218) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 7305577260705321746440) (lf 3187075) (lf 3187075))) (node (node (lf 55528894275619) (lf 14630158376) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276696404100) (lf 1144014369366818870) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2023635) (lf 1103473178103300116) (lf 2023635) (lf 2023635)) (node (lf 1026915279751708683) (lf 7674521151578461880332) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1597573) (lf 125353386082356) (lf 7231979437793722482700) (lf 1597573)) (node (lf 56628540203047) (lf 1026922976333217832) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 116560715661370) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798679) (lf 1130494776001740822) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 136353669906443) (lf 6494001601647080685604) (lf 774698310208405636)) (node (lf 7449485359) (lf 981884785868062764) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1144019866924957760) (lf 14966972615) (lf 14966972615)) (node (lf 3244303) (lf 1103489671985922086) (lf 3244303) (lf 3244303))) (node (node (lf 14295408773) (lf 1035922482765021228) (lf 891813892698193962) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 1144014369366392884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357382309134366) (lf 136354072559702) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227975) (lf 1103512763341062206) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 125354795368534) (lf 6375596055) (lf 6375596055)) (node (lf 9371806279240076607646) (lf 9371783759039157452854) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136354878750920) (lf 1130511267736879112) (lf 136354878750920) (lf 136354878750920)) (node (lf 102265050841099) (lf 7231862342004387381256) (lf 102265050841099) (lf 102265050841099)))) (node (node (node (lf 1409392645) (lf 1035927976698888203) (lf 936849887495585812) (lf 1409392645)) (node (lf 1333091880732508196) (lf 1026930672914726952) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14564270279) (lf 1117015865373425722) (lf 14564270279) (lf 14564270279)) (node (lf 1121531563521802424) (lf 1130525562327777302) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433739) (lf 14630871146) (lf 882806693040783396) (lf 1433739)) (node (lf 16040583343) (lf 1008911881190506540) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1026940575230492744) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 138001058709546) (lf 3244315) (lf 3244315))) (node (node (lf 14563860629) (lf 837769596718497846) (lf 7969876242132420296752) (lf 14563860629)) (node (lf 103916399648923) (lf 116561654906932) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272273) (lf 136354476015736) (lf 15101272273) (lf 15101272273)) (node (lf 3342687) (lf 1130534361642156102) (lf 3342687) (lf 3342687))) (node (node (lf 1843359) (lf 1035953269090599012) (lf 1843359) (lf 1843359)) (node (lf 1597507) (lf 123159530881078) (lf 1597507) (lf 1597507)) (node (lf 13503516619794991923246) (lf 1130488178260787212) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 136349911965816) (lf 7305703361494888349704) (lf 136349911965816) (lf 136349911965816)))) (node (node (node (lf 73735) (lf 116561117970439) (lf 828753600967917590) (lf 73735)) (node (lf 837765199679471754) (lf 126458467762216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113263322349706) (lf 9150485886046581620800) (lf 113263322349706) (lf 113263322349706)) (node (lf 140204310257855) (lf 1130525562596212762) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 9731940489) (lf 125351439925259) (lf 7969930278730879074340) (lf 9731940489)) (node (lf 3691421747) (lf 1035944474071318572) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 9372062992111659581512) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260715) (lf 1103490772168654896) (lf 3260715) (lf 3260715))) (node (node (lf 972878684649324680) (lf 123157785837626) (lf 999906881764573252) (lf 972878684649324680)) (node (lf 864795044787617948) (lf 15033090100) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1603336999258325028) (lf 1117019166458445926) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 6051162634893771505672) (lf 3285391) (lf 3285391))) (node (node (lf 11208532131) (lf 119858310512680) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 1144034164334379062) (lf 55530236715075) (lf 55530236715075)) (node (lf 974947) (lf 1130514566540247052) (lf 974947) (lf 974947)) (node (lf 15033491496) (lf 7305793433487435923464) (lf 15033491496) (lf 15033491496)))) (node (node (node (lf 900799099506311300) (lf 123158725189704) (lf 7969876227838769135638) (lf 900799099506311300)) (node (lf 103915728511141) (lf 1144050653250650152) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 123159933616192) (lf 5436465223) (lf 5436465223)) (node (lf 3449251) (lf 1130514568150859812) (lf 3449251) (lf 3449251))) (node (node (lf 5570256915) (lf 105563585773608) (lf 7674701309857208188966) (lf 5570256915)) (node (lf 34638307581975) (lf 1035951071141085228) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 15034122346) (lf 15101272265) (lf 15101272265)) (node (lf 3424567) (lf 134703731900490) (lf 3424567) (lf 3424567))) (node (node (lf 10537361557) (lf 123158725361736) (lf 7674737351848366751806) (lf 10537361557)) (node (lf 106115691372703) (lf 1117018059967332404) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214782563297027211302) (lf 1130484879457419272) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3383707) (lf 8781316786604770230280) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 136347495333928) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1008911882130030650) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056371) (lf 1130500273425743892) (lf 2056371) (lf 2056371)) (node (lf 1116987273641295883) (lf 8781343810401557757964) (lf 1116987273641295883) (lf 1116987273641295883)))))))
set_option maxRecDepth 524288 in
private def p37176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192432382bb01164a1414686450c820e6c07081c501354a4e738928d9db208f46cc4a218c8a19041238a270b6a2882945c64113ce27ac2da89e4a50b19140f3825ea45f0bec1d0928887330e649378ef28cf319e435a812a873348bc1cc86490c8e0b0c14682b724ca3c3292ec29b00c6191432080b1248e1a7c1d08675072e1b2c17d8220a45f069c917525b81160272918d25d0d9148be942839905023bcc9458db724b648c411d922f1d6d48c6942928f1cc2496c17d928b1b6e017c1cc82811de609e476a8299251a19b435786c924963adc1898e4324624a460cb812aa51b496c942839905023bcc9458db701b2017c13c8ed50532098432286410bfe17cc34386e900e64a341638039074238541cd814f05760c72947c18124d5496e322864124b60e5a946c05f027201cc01c8e14a517055c78645918b22083a944c2c723ce0882943c7770d914a161cc9283a4de49f2940c0fb24e949fe3bc86bca4fb1924323864505220a5404782b724f7078412f5279893614da93bc7770e3549d60b280b124e71af4938c7790d3949be0d386450c820ac4936c3b307350e661cc8f0ca4d719143219269811a05e22f5c5ff0be601a4035831d0bd50e661cc9264a4cf02dc16d52658c8a19040d383b1073549860d6923687331914320924d24b23b541cc82b11de6098c74682651bd60aec75b81dd052e032417d830d1c86014c104802d246e39840cb80fb24c249940a98db6a4cb018c11d812b0442498e35a875f0d99498673080fb032e018c70a81571b6e00e411d80d924bf04ac03986af24bb1ddc34346a98ef21aa21ccd25f1e1a0ebc77981a7245a0e64322864104163a3411b8eb724ba0c2c1cf525f834e1914320839b24bb48b41cc82bb05623adc779823704163a3292dc3b11e1949663228213811e084a918c0f301f648c292bc67b0d9d49560ab8db6a4a71e043aac77b0ea9494636780b10cf61a8a924c6450c864922109c2b704b5082e105801d0425493e3228641061a49361d88396a4970774110442f8a6e3d721ccc42f0bd60e62924c10702f9491e163924581621ba4921c7770d354906321848b090e200e79f91eb1e9517ae3228641018603141cf4399873210bc401864106c2490415d82b11d6e3bcc2f589e9236627aa2f5c23b1b6e17ac2cd807ea48310bc3228641034e0e7a916c64313bd200e32286410d0b02dc05c839e8d03077c1164399873210be217922d0c7a3c3233fc06b0576077c117442f8b3610bc3208b15162248b41b08ad302b236dc4f4858d161a152430c86810e9e19fc3c186588d0315e4920857a885f48b4273864106c248e4217861515dd17ae32385fb0bd601340278570885f0d8491684e7247219042cd8ad51626200c32386350ed61dcc34286810e961c9c2c689eb161e15242bc857b248236dc21784a7082e177479880e9009e01fa217cdb70c8e17ec2f58f55085e03ac1ee807f009a15c2920c41f04763d542ed8ef2a473184432c91b1a36218d2916d22d0b3248e4588523f80da0f24207523d803e00c41045239a45a166c7ac864115a62c542c68b0d0c32152491c87830cfe1d3c2bc8421083a10646db8f551e6248ee02791c2a473190458a83610cb148c691b8e60a45b48b491852378c8a190c91ac08d02f948c61b09230a467127c29b52319c863d6432091b3162648c456a8591161e152430986370ed61a143a5857909b22bba918c6411eb213a457751b38c2246ca917c30b1e1948b61868f0c87331914320839706523c321cbc39901920e5a915c6450c820afc2e580cb07351c062e186648d071a0c3805205866a1c0c342876b0c6d07ae902870283d307a40f58606a4531894913c4fb244b1824194863ea447184432d51ffa3fe1c0a910c76d243f1dec379521d8cfe1dbc31a521b8ede19fc38a83a2a43303bc0ea44e38c3e0fec2715217894e177290ac6290c120c9c31f52138c521824192863ea423475c01947118d0a1c42907c1e1041b014c106520d8c3a196a905c6850e220e92904c7110df71dfc37d46f58dea0e9433f8714a40f1df4902c77f0de1480e16f821b0605480632086250cc947fe3bf876aa3fb03b416d47338efe1cca8fdc64506960d3417682588aab155430351f98ee21bd28fbc2d905a6033a2e6c5cd0ca11556016802f0aa947d61ad8650a3e70ad412c51f18c3a0da418141e383c607848f251ef83c209dc12b51ed86f60d2a8f5c09109320f4423251e98592479e36487770dd10d3e3228355069d4796322834ea3c702dc05d852ea3c319048efc3590ca14776036840a80030024002800108fe107426c8401025a1c848edc75f0d69476606080c70065475e0f181e50c0d475603684990815474e24a91d1835214ba8e7c06708a201fa8e6c6090c4a18fa8e5c6410c8a31428e4c06701d201fa8e3c067089a01fa8e2c7770e59117604883cb08b914c6249806d08620f24206452d8a62032c29651c380ce03ac223807ea38306a48dfc53d092a14ca8dec067092610f4206445d892211728ddc493087a102a8dcc2b904b546de31b855d236b1db43a1c77b0e8546ce31b865923631dac8d7c77f0ef946b608681768c73185c31c51ab897a12fc01951a98c72178417951a785ca0d8c19951a583ce0ad411a51a398ea13a462c51a1979a13a45d9519f843608fa215c3fb0855) (ReplayFast.packedGroup 6 0x5ea916c2e506da0cd23bec77f0efa488a054c6430152277a782ce4b0b423962054c2c31e0a16440548e99046e08ec7388d9901ce0b0c32392b90bb93c1605485ff0be6190432282bf034e0e7c782831d245a3a6411d81411b313c1632282bf0c82069c1cf80a90bd6496418985850b9608bc23d8497094600b493092a7255a1904322839f06260e6c1d08e2900c23afc782829901ba0b2a95ac29905363a4294cc0611da23b1c95a819f25314af6245848726450c36320864503620c341cf524f847a3992054c2c30152493c966528b8b0a172a054c0a9249f0afc932524d8c8219141948327072d39a632092bd0b9502a60ab80a88dd71194366c4910bb9093617093168153190c57b824d015202941cc9259249e499405f80cd0d9a4a946c8823b0dd51b3614d821500c6190c2fd85f30b421b3411d928b0ae61b7e2c591eb25c91b360ca86431b06369c0cb84651b0e00bc91b424d87320a6c0319259249e39a492693370476055c0a78d831b2235fc04381dd01ea04ac35a875f0dbe1b341269313260919e633c86cca67304ac07d80f51be51b3603186a10d9a02c42de8228a66f39a41cc829b042a018c32185fb0be64a2c4f387c50b1616ec8f5924502ae4c12926c6410c8a0bec9265335849a4cce05892710db539a6320864513d62adc11b8e69154a0e5c1728329162a2a64993c617261139a63208645156e0c9c58a8a9905c20bcc37c87190e921dd431b85df0c262c3c2ae858d1611370e7348dc31b95485e32392168ceb190c76491eb1d8d19b6031829f01621a7c33a86cb0d3619b43749326a4bb023c15b864504b6097c13081d724b94c9e3228641264e492a998c0632496089c2bb8ec6a65f4a74925532d8ed21b2a995c12b1c414c8606c80d51af54c1606c93050b42369a98fc2370476362a734c26904ca39a2988c7690d154bfe031823b25fd4b369278591259a4c7c32386430c82387c988819f26414b363228081010a021c7248e91035a4b32988c5911c3e4c440308399264a0a7c322864101621a7c33a86b307620e5c17d812aa6531684753532785f60e5c1d082cca58319d496053258c86122424693239d4e47ac7515321a55e3aca098c06101624ac4098531f81b24c760ab8d8ea62303cc07d9310a637190c32084df0a6e3aca98cc0dd01614c5e17981eb06694c563bf8702a627036406a92a30db235ea988d2611c914c3e065839ea61b190c985c09108c14c261799307a44218da982d25901a2036406a8d911b960124981c08b013d1bae92c81ad246e040c6fe829f251e372c01f80950d2a1bac164530189ae34726e1c2631b854bfe01c80728de71bcc17952fd8c8a19042ff85f3034e499418e839ea5f73a9c2bb8f32a5f31de434a5245a48a0b2297bc2fb24954bd63218e491cb215dc8f58e56a5e73cdc9738f50a5e3014c04d52ef83624b9c768819b0112018c33880b101b24bb60a08d908ce30224031869d0d3e19c433a86bd0d96088c0078164a5d71de436d529da53a1b2a974c06325a94b9e24f92cea5cb3a9c6d392d501b247a248fc91f126e07fc4df52e38c924b4e024804b03251c8e01b867b00ee088c34380130cda1c6c20146d989224b4a352c489091a3cca33ec725016219f4352467b8d921b3c336867b0d0e1c8c36c52e18d3e02c296fc0b10d361a7c33686750d0e1c7c36cc6d900ed4b763b4871ea5b71b3c39e8722a5b3018c0328ea2a5af075c12f52d583ba088a969c08b25a3190c2304407878e137c20352cf8c86190429b52cda46e0adc965c02d04bd4b2603186450442492c0eb8ebb258f0adc12f52c58c86122424692c39dca47ac77052938b420f1c22c5249811a4922005c08704ca035400547fda3d63cea2c8c59124fa496494987fd1d7d4b06359812aa57f190c3208483091e3b2c8e08ed0a56b03cc07d92611c95374e72b91eb1cb11ff695a83990b224a4c93e82bb0c8a19040d3839b073e0c4c3fe8dd2a57701cc002812aa57301348e747fd9c5201ac95c819700c2035413283a1054a021c3fe92bb019e4af623d82caa577191c07785dc8ffb02443fe85a11e014ae672892b7838a49aa375c7790dd54ad69498ed8a52f024424880cea5270aec9324591857601ac94981df252e069c2c85285a50a02c2959c7690d654ac6359929d8ed21a7a942c6790d41164615d80e12526077c029808b250a01ac1cc86450c820e6c1cf80cf07420c4c947929d04c24a9c11792b11db20a7c23d81df00d6161c2c88e2900c24acc06c82caa567018423d86431b4636449598491092a369c6d985a109be3472959c29f25460b2e05886a305961bbe33d86eea56338a40cb8e50a55f47042ee52ada556397c0cf8e16a557065c0cd8e3e8db3002420145918b2201fa005c29f0c860b1c92386e900160184032866d1c4238c436c91eb049a4aa62d08e34a54f02140438e4aa547037406c8daaa53b077c0298208a5270aec045928500d60e6432486470c8a190414681a707360e7c1d0830b06260384067928f25264a8c75f8e291db239441528197010a11ec0458061248e036494e8d98a54b392c0cb8e20a5473b6473882631d7d4a563bb86aea527190415d8645073e0c2c94a804925254a86024929f8b2a01fa94ec049013d4a6e03980b12487490c343529989be04c294bc30b04591b063af86c0a52b)) (q (ReplayFast.packedGroup 6 0x49406485ff0be64bf41908e9d257a4e7632186410c8a4e0c1b1939b86d230da95ec1a91d664af4064812525fa3a742ff85f30642068c7248085032a02f402f864527363a4412d826119120b5474a80d9053a0b2a644c6430c8219145d18c8906da2ff29cdc0c9024a4bf474e81a31c92190c322832f17fa032409292fd1d3a0a8c0d48eb3257a06e49cd8e9507763a629cdc1a31c9202140ca80b7017a017c06c82cb04c209941318dc725e239929ccc05f047200ec0395397a6221bb28e5c0c9017a19140eb81dd23954e562b985ca9d1b3b546b68e8ca5a3032c05e92d0a7270a8c14c8edaa723032c0648641090a122479d8f5d271f16242e553058b423d1a6fcc0370072371c9828df8a57b190c95e538d85563b529c5c41b08054e262b9822ea70f032c06486412515497e02f92bb0e7a1b3c110800f000e497a95dc05f0d1e1adc95d5385891e490294ed29d044d4e0e32186410c8a2f7c1b28b92a70335b476080cb017a190c2e88f210b42118478a537f81621a6c3bb86e905994df61d0826105b54dee9a78dbaa6f3190c243848b1c6a47ac71852b39db60bfc7124c038c821914158933c82c703ec0cb8087065e0bfc0b1876f25661afa5d5cbab180549c600a80b124e219ba736c6451cda3aec93dc08f24f54dde9bb8e609adb07846b65377865e3b529bac1e105214dce1568e908e4b1c3c392534f8116191413a825a8e1b1c3439e86c2a69b014c13c81e104114cde34e80b0a51b0cbc939c0b124e6058a8e2c0b10956471434d52839d760cbc76d5261811e4d9a738d369075137ce07182da9adb1914047827104b9314619781629677017c069809500ea4c4434b476f81f604aa381c32f04951bce3208645035a1b4e158839a849b021c12541798d5e1bcc3818c51269e1dbc12681792492023432485ff0be6191c32281a3246e4a3c010928306360c8410a936705220b0c1dd82af045e164c11f86d70da61c643b887750e2a481464e8a95189d1bce0bc86af011a068c91b928f005a4dc236ac77b0de505e635792490ede1b5499d808d269e1c0c32185ff0be619140d18179251e39c40e281c31ada0c8473a934d1b862cec7364d6da4de0c2c736823b1cc91b5635787030daa0824628d2490bfe17cc01681df24c20c825c4c2c507511b5604686430c8a006c0d1817c849b19045c486af03464a3c320864518a21dbc924808d269e1c0c6b68b1305c219242ff85f30c8e093417983610dee0c843b1821526ce1b5414882c3047d35b60d19237003600b494792490bfe17cc130933b0412370c736926f01da0c6c190832316770abc16d476f8d5e02349a7864103e61dbc0d19237251e00b49b88b8903f22c4a54ac36507451dbe9a78d6d240a1dbc3b88715047a07cc3579249011a1c0c03781a3251a48dc947802d26e24cec54a81f907522cec99b83bb1d752a56357808d03e6068c9479237005a4dc4322806f269e1c0c924928d152a2acc6f98323158935b69a781f30d5e4924046870300de190432281a3246e4a3c016928d1ada07e49b88b1315662c446f9832515894dc632486470c8a0a54149936f855a097a946c5ff0be60c6c937928c9be70d946f953678c8a4d9a9b6c7170c761c643ba4df385c2093419a823d0e211c163bd87048d5f1abc6f9814f1ca14d9603684930792102a34cc73d0d314d2e24184aaa673038c14082da9cbb10ec20846af8e060bec9a781111ca20c8c0a1815702b6385c6c38e5d00c200e49b28e532696067499c86af0eee1a1c9b68e4d26e201d406d936ea6e310a49b7c5db1cb54db606c8075085210842138e5b1cae39542c38530a6cb0c2c9379364a6d749bc7265369a6ae1c529b3c1e7056a097a9b2ce49047639329b1c41b1ca94d8671f86551c854d7e157822ca6bb1bdc9acc7630da9490e058924300e91c0e381922d0c8619049ac836d1aa54d6e17092cd05e94d1e98382f4a59b1be438c877524091a0615786808e071c0c916c6430c8a30ca381c70326b148163088636993f069c9379261251e00b400d927d04112e0e9668e948e072e0c30e82e5269e327c6b683350e061c1c3bf87710de21bfc179830303fa086c9ae92050b1e190c6a552058c8635126b6c64316dd327e30e86370eda1dec382922c97070b943208b831aee185c9024b8385ca2e0c3208c9f269e191419a87030efe1bc41948ef71ca206b41cf82bb05622e2474c8ed9046e0bca5c1d34f0c824d6417283350e061dfc378876b26b64d745c18b8905e607f42cc8d6c97070b9419a87070ee21bfc381877f0de24d3c9a391f1046e086c179859317054d763218d50a6b7185c31b53598c862f6a905d20b0e054d5e3b8876ea6ab1a8c05853539ca649247154e299c524d469248e50a69f190c530534585c20bd28e5c25f1d812eae1d0864517564d148e5534d8c8219145598b1306ca2b129a5ce491ca617fc2f986451c2e0c8417f8bab17354d261d78e50975719045d5836306da327a5d5c64117ee0d945d55347a45a1c461d187110e054d161b48b9aa687492c1b482cca6830b84179533f9e2a1224790533b811a191499d533d835a0e7a99dc25d04b600b40649236a66f09141dd928f1b86373c1338e6ca647068c94753178a8a46da924c1ab24914c1604686430c8a4c12989c08d0c86191401b80391baa3814982c103030a) (q (ReplayFast.packedGroup 6 0x39760d481a5034e06c406d80d9001649843218645270639749da85d325064e4477853b58c86191478b8f51065e4e4626f8c249cbb3aec2e98eca8363002c0d180cb0192190c0d88e5d1cae47ac9bc93be9cbb06c472e81a30016498495381950196032402f81a5034e06a49e8939101621a743bc86bd02ca4f549da4c519c86314479053d582ca059c07d832f1c554f4e0048074a60b195498253d1a7a20a8c1528f1126f23c829e8d2611d823b1c9bc938c98a303ec62853cf882a102a9e4c67509123b529c3d38d270d4e4606580c90c864f249c28f3b27224e929e4d3790ba63cec2408f369007190c40153c78b423c529dac0fb1c4106c60d893c7276a002c9308643034e4afc7608f21279238ac26f93cd9e2a168468e53879d820a9479041b1a78e4e1c9da81a300164984953819500be06c47608f21054a02c434e87790e564f249e5d2931e294f260d1800b24c24a9c9c3819500be4f1c9da8f211d820a9405880cb0192030c05e8643271311949c483cb1e1d4f1e9c393b50346002c93092a7032a017c9c680b10d3a1a843bc875f0d7a1cec9e381a503524d8695386430c8219149e48c3702d203ec9b053c9a6ee0cbc7108ed10caa137c28f53c7a70e4ed400581a30196032406180bd0c864efc2329389079639529e2c6550a394f0e20f8074a7831634107437384660b6c17d83a106e54df602f80b10d421d7c385869f0ed21c7c34e87790db6106c1e084030ae608bc11981d705f6092c9be8372a77f002c93081a3277b05e49ddcf051cc14e7e2d08458a71b0a8c9c653898d3e1da438f83bf0062017c20d938908054e3e17d822ca70f4ed4246848b03523d7295fc1a9034e3c72397d3110e5d39760058e5d257e3b6c9c38590a57f002c9308e5d1d76068c726832f019603243218645257e3b848f58ee526f21b0c77953798c824e3a9b1c32f002205a295fc1a31cba393400592611d760cbc9c392bf1de54b7e32186410c8a195461b52bf8c8219140d281a91c4a3bc4940c4df0caa30aa72ec00b270e3972939d30d1e65490602f92dea45b00ec11e80729cbb002c93085912766068c953819500be4a0472e8e6126ee06940d48e431eba03ec92092729cbb017c0d1800b0b2249849d99281254e065406580bd0c8648b472e85a1277602c434f87690e3e4de495f939f1cb206948f584651c2e395c1df83cb09be4d8c2005379a77619542da81a9019602f402f86431e8e47ac2328f3b077e0f2c9bc53bb8c86123c9dd52bf8c820cbc3228643186d397695381951c964afc0d280b11cba3882916c6430c821abc91681a91da219546a9522d865e48b29ddc48d03521ff29d2d1eb1e8d4a0693092a7032a06a47298f1d034a4e949408e2a9cbb03ec72e53b989be04c2352c6a51e7e12147a553b78d3602c29dad38700154ece9c9829d1d81002e0d2800aa7634a9c72581dd24a1374e32184870916374a9d6c5831dc14ea62e88e4ca74f107c25553a58c86121c2458f1523d63c429c5d38b05520aac74e538b9d6e0a9c790538181621a743bc86bd26f70cbc0b347fd8ffa3d1a9bcd38b1e594cd62ed8ecaa57b3c542d092bca5a3190c32086450caa0cbc61b4e1b865e1b0e2d08c32801706a400581a3032a032405e805f0c8a385c70f8e3f010a1b0c9bc92d11c42097c01881e11c3608e499a8e4305524e0492880d901a64dec71253818196030c2b98577082638c299ac00b0346385c0d48e3f017a032c32280c925a2388412f8e1f03c2386c11c93790d8602140ca805f0c82172c2b9938324a20a9c99a5251a4a2088a968c00b035238fc9bc8e1f0d86068c70b8085032a032c064805f0c820a849688e430b9615cc9c082230d9e1cf435180b12707036406d8e250ba638e29c0c23b0ba23892968c00b035238fc06486430c824b4471a85a11aa6195499ad2fd1c554af622c801102c91b0e06480bd0c8a075c0ee825f1c41002e2ff85f3024a4af4361800b06c20c8493ac2ff0c8632240e08bd4844f479c11341b98c8619145c9400ba57a04940d180c903524e949d48e53010a002c11d82391dee3b6c1dd92748017068c9d48e53257a049406481a9274a1b0c9d38ef7001606e2978c5a11d8106e63218a2c8017068c72980852396065405b80c9017a017c32281b907764acc06c829b266a3c84247924704c2096c760800b04c637549788e74a66b0a6c06580c90c82172c2b9822323cf479c16646c3824a068c064938303521b0c97e8e528d8702149c183a1257a049406493a50d8608ec11c92fd24eb065405b80c900be472c76d8e7505b635b499c85d1270209847608dd51e420a84069848f26691b0e064812527064e9495e80cb017a190c32293a9274e1b0c14d82a105524eb495946c381f602140ca805f0d863c5c06d848124e9397634e87790d7a0592361d1cb01f6017c72e82230d9e1cf43614e5d8196032406186410ae6172c79085771cba3c42361c085032a1b0c0b253af8ef61d9e3b385e6a74f472c0ca805f275e4e9c11053af8196032405e86430c8a0a6c15082a91db64eb67608f2104be4d3c0188dd50ba6119478b93ab88d63c529d4c12501924bf29d3c6cf0e7a1adc3b753a5a5fa3c729c1d2bd024a17fc2f9836106424e0a34cc0950d321b3a9d1c36514054e860ee832f04c2092a9cfc1a91cbd4e0e17f9382a57b) (ReplayFast.packedGroup 6 0x11ec0428199271602c4a208e7b0d3a1de435e86a10ebe1cec9e98409082a1a8c39e87610d3e1da436580c7077e00440098169081e15cc114836d0b814f4e0cc847b1d664f1475b44098c8647ac34e87790e5619049e9943d288250ec32a8d53198e10246a7861f0a92166c2ce8a651a92355411c91b6a877066423d80cd01820214a1d54418d3a1de435e8199010a50fe9bd8e8ca87b190c8f586a10ebe1cec34e87790e561914a1e8e8d065e3092a1ec19908f6033406080850a3e50ee72e8f47273e3b4228fc6550a3d4f4e34d87770d0e4f4a73dc6430c82191479d8ea31e7e195461b832f1d8e35b473d823914c94e860cc847b010a12742508f331d460a9c058869d0ef21b6c792c2a701760304042846708d63c946ed8e8900aa3b1c9d0809ea873021402f847f083e17449c594391e3a066c8e254398ba24e2c23f808500be0664a1ad435016150a69cf9428a86f3a447448dc6a86b1a6c3bb872d083e50ce23f84aaa8630fe42008405077e0f1ca0c92fb1e9550be6ea8e891d8150b60178462a857017c34e869f0ef21da435e871f1e361002a14ce911d12509e2358dc6a84b031c2ff85f3284a04dc0a58318a84b066404280f302c93c6e0cc808500220f1c0b4832f1e35508e32086432381508605892b10259089e005805f0c82191415f839b073e172c1d082fb0ae6160c9d68ea30476089aa0fc6430c82470478b541d86260e7aa0dc6430c8247049378f16a833190ca0bc09108c917ae2f580cea82b0a7c1548e94973716845cd5413892a127c79b541180d60abc067540f8c8619048e08ee8a81b378c7448ecaa8173b547448deaa6f30af49bc54058c825012a04c05f0ae6494411d93aca80f127c2518f3e9e8b108420f8f450a723d0a9e9c05f27a5501615e928aa80712542518f54a8030244321849b08c14e9e93093a7259f002c96753a7892a4e9c76553ff8016190c32092331d4548b6047869b0eee1a1c02f864504be07849168e64a7fb023c02f80b10d3e1da438f800b0c861904322857727ba14dc066849504be3ba40eb93d8a7f7017c2bb823924a146fe15580850332017c058869f0ed21c7c00586430c823b2474891bf24663b1a8dfc00b0c8619042bb93dd237e3b2a9fcc4950a7214ca746c69b0eee1a1c76a808f26ce3adc9cc8e8ca4bf0bfc92f53f7a7ea3ccc23e85cf1e6d4fd6242847f0b9e3d0a9f6c29d054e3a529c8c6410572160c2e5534f80be19147518ec71dc2023c15c825f0476075c11152178c8619040058f2c9e37173c78d4f2d894614da127cf2d010a0664197824e9e5b034c06d9390849f190c048824f242e4fc47a8424f8c8647ac7968f5d1e761234152805f01621a6c3bb86870d3e1da438f934f00d61a843af870b0d3a1de436d800b055e4f447a893ed27be15cc117823303ae0bec12785b506ed4fb6048864327d94d3e7ae8f3b091a017c759857727a6100a796c64323d63cec20d841f1e5a11747a84c498aee3122744c2ad269d1b26005805f0c8219140479367056e4964759825f073e0e6c13082a903ae078417d83a11d1208e411086c90eee1ba4163926f1de14fce048864327da4f7a9f8c49108c12e0e5c18e98a7a3024432193d0a7df0f2c23153d1892203c49e88464a7db0efc2314f2187323c82186c6b300161904322839f05f64a64710830d1d7d4fae32385dca7d349849c280850336017c9c680b10d461cf43b08ed50caa17042b9806b0122190c117803108c54f9e190814306314f9605886a30e7a1d842e053d781b24f5a336c23b0cd94f8e24e930ca7c308ec8f353dd88fa017c1e393dca6c719042e5857308fa036c042805f054602c434e869f0ef21da435e871f26c64f7c2c18f3aa7bf017c9eec41f0805479e8f3924a9cbb017c322936704be3acc0f082a71cba3a226e7c0d901a6373a0d8c1b101614f6e0ee93d9847649429ebd26f1dc94efe322808f04be008c32486470c8a023c12d825f019e07849df53d5800a01d29e8c025019d4f1e13180a89bcf11ac6f353bf81ca0a52980c645011e0ae412f80310c8612742324f1b80be19147648f43011e4d9c15c80db1e354b7e048849d08c13c6e12f841f1d4e07841538e7f1cbb02c411c803b03631a7c98880768017068c0d880d901a6036c0058e4d1b7e396c36c85d3277d002e0d880db01b2002c06580c90c8619140d381a91cba4c349c193d11e363c747a38e1b1eb93c6e9e880cb261a069c32186410c8a3c6c6198c3725be19549e352df8c8a190c78d80c90196002c0d880d901b639749c181a51c863d5461284d71eb214fc6164f1ba7a20324065800b0362036406d8e5d27064c340d381a50c860cbc7158f211e2a168496f93011e354b7e0d380cb0362036c72e93d1065e3c5c96f8f10a7a30324065800b0362036406d8e5d270606a40d381a524c2030c32186411d823b1c7108ed11daa3b2c32a8d2109ae3b3c21c93b58b0e10429c1d3791dc2174c79b52df816e10e4940c53f096d39760d481a7034a06c406d80d30016498432186410c8a39749c193b5065e30cc6128c37279a168432a92df250238fa9e6cf5d09be390a9dac6431e3a38ac7908f171baa137c36c93cca707190c3208ec11c423b4476a84df0caa3482940d38325024e466f386d91ea14a06320864525014e0e6f586d91ea94b7e7a592df1e8d)))) (q (q (ReplayFast.packedGroup 6 0x213432a8f31819e03c47aa436f84960024930808500be0dbc792938701623cc478b84951e393cc634e87790e56092c792800924c20214798824f092a126ca0192931e853c9625184971ea10dbe1258009055e4984042800b00be0dbc9c380b10d3a1de43958f25253b3b0478b8f2127a24f2a792c08500be02c434e87790d7a4dec746c6a10ebe1cec9e28e8c86df021424b8f171e4a3b2a125c00b0c861904125836f24de118629b8f1a86df49bc125800900160dbc230940524823c749738f108027004c78a5241a4c2002c32186410a6e3bf632186451e763b447ae91eb065e1b0c7a3446186de190c2e88efd28750dbe125800924c2021402f836f08c24e1c058869d0ef21cac7ac8ec11e424a4c9868f149eb31a743bc872b0012498400586430c8214dc127c0851eba3b4412792931e8d118600482af24c24b3c78e86430c8a3b449b1832f08c23d1a1b7c24b00120abc930806b010a017c321836f270e02c434e87790e563bf47608f2125263c5404893889dfb092c00482af24c201ac0b0800b0c86190432280ed019e2134464865526ed0dbe1258009055e01ac005836f01da033c0458091275637521b7c009055e092c32085cb0ae601ac042800b00be190c32280ed019e024442688c91d5e0dbc0584461909a1182125d26f04951b6e2508efc880b190c3228c2c86e7137c096424b84960dcc0cc8f1b093e3c421b9c24b0c8650ec00492610ba24e1c042805f01621a843af873b0496190c320864528824f141b9832f186630dc2d085b51862161c79d849b1e650dce768849f1d8d092e004800b049606640cb8f591c55092e00492610ba24e1c042805f0162101434e87790e56092c78e8f2109363c541e393a08497002493085d1270e021402f80b10d421d7c385869f0ed21c7c34e87790db61af420280bb055e01ac798832f02d2004400793df049615cc13083729e634984768869b0eee1cb49d34405883e174400480850016017c058869f0ed21c7c7988f21080a3d667ac8ef6880b190c3208e2b09be347420285b51a413cc604284a707f2146425280bb01820024157806b0c8619043229241065e30dc9be865527de3cc2920c009055e4fa27acc06b06224d7c01681369e4b0cbc15180b10d3a1de435e81669e3706640cd8f1c9d5f1a7c3b4871f0d3a1de435e93dd27be3c6c78a46c98d923b42004d26f00113a0e94e80b09cff0a8492548c7883e017c8e240138c86023c97888be8013002400985db1e2d004e00586430c82004c23d8537118d39ee321847b26161a92463c47b0c8617449c28f5d091a12249d294468027004c00492cf0c8617ec2f986410c8a03040668495093e128c24d940328263aac7a1858b0aee352c6188d4f0b420d948df8c8311730b5412d40138012002c32186410c8a39ec2e880131d663aac75b865501e230dc46388c9019e0cbc9b940138332021402f80091cf617449c580b10c86190432288b923d6004c73f832f18664c1461b4e7f80da002c73f8f511da203c46f34e7f80da002c32186410caa232407680cf055a4cd245cc00b0c8617ec2f986410c8a162ca2394410aee22e46188d4f065e1954a218ed09cf70664004808500be190c32086450ba24e2c058869b0eee1a1c73f8e7b09263d447558f550caa30dc1978ecb1ada4e647414e7f8332021402f80b10d421d7c39d86430bf617cc32083f90b1639fc7598eab1d6e147e32a851f1a9e13541fd8eaf089e331a73fc199010a017c058869f0ed21b2c06680c10c86190432280130aee30c46a7832f06da195476892d70451004e0cc808500be02c434e87790d7a50fa004c009002611ec967401380263a74004800b0c86190429b8085093e128c24d8f111e423c542bb83c727ba4e8438e87790e55004e009847f090611f42e888028027002400586430c82004c29b4de7811e0ab4067440980be107ca18401383320024042805f093e128c24d938b01621a743bc872b00263a8c7538eb7078e50a2009c0850332017c058869d0ef21b6c24d849f0026107c2044013810a066402f80b10d3a1de436d84a3093e126c00984099e4a3cca009c0850332017c058869d0ef21af434d87770d0e512c042819900be02c434f87690e3e3a348df85771ada49049ee82391cfd0026042805f0c8650e40098c5108123c7474e8f11033601b48f58f150ba24e2c79080b10d361a743bb87790d0e1cac9d083bf279e0022628c643090211f43fe4409802650e400585d12716511c32191eb010a066402f80b10d3a1de439586410c8a5124214944d08120cbc61b8de70332021434e87790d7a31440a28f58a89b105403683bf0815512634e87790d7a1a6c3bb86870332021402f944928970cbc9ead3d502d1379e9cf8de6a893190c8f584098d421d7c39d819908123a32a23c6430c82191479d8f3f0caa30dc463832f1d8e510e1569442a88b017c058869b0eee1a1c03b800724a1510e322808f04b650f616b80ce802750e4321801328773c448f584691e294f4e2358dd4a7434e7c760846b1d123752004c64323d63c5402f83bf00120f0c03b8f0f047239d421a856f00b60fc2009c47b2872021402f86430c8219140cc93a1271602c434e86a10ef21d7c395873b1cf647aca20801308120cbc9cf8c371bcf19547a34409a78a3d1c7688e891bcd004ea1c805f2742) (q (ReplayFast.packedGroup 6 0x92c00386451d563b2c78b82a7011e0ae412f825b0332003e0eb8261001d092e00380090016190c32086451dd2092c2308ef30b223a542348ee101fa124c2d18ebb0b4230cc6a98a61066208e476c924d16de354496682f28b470adc9df44698b223a5477986490c8617ec2f986470c8a0fe42bb858b1a9630c452f823908d209142d082471dca2bd436c829088d33aec15b8e6c8497001c0048ee9010a017c76d819908c23bcc15580b10d461cf43b0824b1dc2124c0368edb1de60aac9678ef1049f19542e0843b0ae61042125c0091db60664042805f08c23bcc15580b10d3a1de439580071dd2002c321864108d2498475d824b0e36108412793f91dd911a67748249092a4b3a230c009000e173c7744007800e11fc241847d18a2485c40142cf865e089e17f8b9281ff08ec42640fd8c864b0a003c4a70012191c00385dc813f08ec5c14013810a017c058869d0ef21af40028164801f021402f80b10d3e1da4365823b248e088417d939c800f004c00586410c8a001c15f839f001e501418586da801f0024007809f044e4ad414d93911d45027e00586410c8a0afc1cf82fb010a017c25184a11d463cec11d829b03364974058932f1d8d003e77084a127224de4113868b1d75001e0098007280a127425084691e65001e00982cf0016190c32085a308c2004c16785a30012021402f8641000e3c4474e939104760a6c76081dd2812172c05f80b9248a098413282631baa39d4029809e800f004c16785b30012021402f86430c82191414e80b10d3a1de435e8007065e30cc61b8169001e03fc07e87671862152430c8579275e1d323b3c58328123a8a003c009010a017c00982cf053a02c434f87690d96168c3b38ec7000e01b42c18415084a10341e48ec48ecf190415c93910b9615cc9a745a3810a017c32280c1019a128c2508f1b1d463c44153823b01621a6c34f87770ed21ba43659245059a09849ce825b05f6492c76342cf8b660024042805f0c8619043228edb1dc206648f584a127223b949bc8ebb25063a549f681dd186630dca0480b10b4630c434e86190ef215e435e874d02d21dec07f80fd0ecd004e25380090c8e004c2ee424987f217cc2fd858b0c86190476d8e951de63bc403dc6550aee353a009c013083e190c32085b300f60d8415f85cb0b2a164c66391b3198901ee00994050016190c3208461083e0024042805f04924e4c058869b0d3a1ddc3bc86870d7a092c167832f1d3a08ec03d42cf810a017c9ea424b810a017c004939301621a743bc86bd0d361ddc343824525064f52124c0090492092c9f6829b1d39092e1248013083e021402f86410162001c98082b9272a3aba003c08500be02c434f87690d961a743bc86bd0d361ddc37486871d223b0411d8077000a001c0b4822106c60b32124c0091d9e3b6a009c4a70012191c2ee8013019a002c32086450946092478d941d2555092624e84a300264984066841f0012002c02f86430c821914125839f05f60c4c46382cf0532397468e82491849397677884df1c49231e1fc8ed11d9238841e3929909be1ae439284008497107c004808500be092c0099261083e0024042805f1d823aec14e91c48027129c00486470026177238dcedb25a23bca376d38b282a0e62009c0cd0012002c02f86410c8a128c00980ab03363c6c7598ef107360e7c11d83a105f604fc8f38ed0827f0334060864504be096c0eb82612511004e25180cd00120214005805f0c821914009839f05f604fc7598ef104760a6c058932f248104fe004813f048a0b3c95a868b85423a52167c085118d04fe32280cd00161904009839b07421274060841f0012021402f8e5d04be096c0eb81e104c2490409f829b1cca00ec11e80770d161da437682ce827f0334004808500be3a547728e6d078e00ec11c80770d0e1ddc38d866b0802005426f84d501ee3894776813f1bfd490606680c10c8a002c320839b0742397412d8261093a017c058869f0ed21c7c36592411cd2491c2b9823b27ba3a9a920c00b0c820334322839f05f6030474a8e6d04724b2272ec05f1d763a4414d823b26fd004e25180cd0182107c00480850c8619140098eb31de23c7411d8e5d1da221361978a1a80270334060841f0012021402f8645109a004c12f81e11d9e3a7476d8e75053608ec01d81b09d9f107c004808500be4fb48e2484d883e0024042805f04974e4c8e24013893a0024042800b00be3aec760829d01621a74a15877909be135435e8e21284a3b3a004c00b0c861904161800900d64984157801308f6092c426938324823c84244836f01e2033c46485bb117d49069c2800b1dfa3cc69738e7a909b092c23d82af07f212141b793d10ba61a921b7d30d1e85092e23d847f090611f4401937924e5004e1258013033249bca0d8f1a802749bc1b7824b00120abc930806b0586002c978938300264904426930480273c5c79080f127a2004c067484d8c86191419792d1109a3cc2982c6430c823b547608ecb0caa03c446480cea5e3504c7468f59253a4b5c9688efca5af3c5c2498f10a53b3a347aa84931e7d3d6676584931d8d3a3624b84a11e6d0dbe937824b00120abc93080850016017c1b785d1270e02c434e87790e564a747ac808500be002493082af04960dbc2e89387016201ac00586430c821914746832f186e) (ReplayFast.packedGroup 6 0x23bc058869f0ed21c7c9f9436f811a05f401080ed019d0cc6002800b01a6036c6f1928f1cb50c3693b8686801f001400586430c8a394c760808d001d092e002800b0c86191472b800f1d8d0926002800b0c86191472c8ec9001f4b2c0be4009833a068471f92491cbd001e02f80890cfa4f72002c00b0c86001406880d901b6001c0048dcf1dd2022c36c93d7001e0e642348ee10926168c75d85a104922982007c2bf092e49942f54009a4de001e00280db01b2001c004800f281e1c6c778424980e210ec66140ff9d3a3c8432185fb0be6162c78885771a9502be0a183208013001406c80d301b6001c00486430c82003c6e7940f1db63bcc75d808b1de24d9c32a82491dc2299400286430c8201c421d8cc6801f001406c80d301b6001c2ed80098c8619147748f171eaa503419792d118663d442d08f4309360dba003c00501b6036400586430c8a001c24b85d3001e3b6c19780091dc2286c00286430c8a01c421d8c0a8013001c24b85d3000a036400580db001e3b6c197800501b2036ca0786430c8a3b640a18e5d1849001e00280db01a60364068800b0c8619147748f171bc65034159832f0116212c06784a314360014321864500e2302c20284ff0a8100160058009000a11ec05780ff000e0e642c8824b0662123499285a3279208ec186451f9dca121c77840ff800a190c320864501fe001c9c283310d920cbc6198c370b76147a364c005000e190c99f91eb1cf5001e2e780068d7b14dc78e4007800a001c00586430d7a3cdc8f58f43090e4bca35ec005000e12142458f4328023d42351d39d191103fe002800b01fe4e141988671091a1224798868b8c861ff2338c6430c82147e8e08f5c8663001400386431eaa122473d91eb1e85092e9628ef281ff001404f80ff0cea121c90b8ed081ff122c9fa94011da1027e23d930127224fda007cee91d760ae49df40058012092c00280ff07321644376800f013e0c3602f806f0c8617ec2f986410c8a286c5328a610b6a091c2d086df14bd003e004800501fe164437683990496001c04281610016017c32185fb0be61904007830d0b463a4411d8a6514c216d452f858b07f219d497792a50ce202c2186c00704960014007800901fe16443768399010a017c24a830d0162066c364430d801619040028645019a0e7c17d839b0742001c125800f0926125400480ff0b221bb434f8769061a1b6c09fc05f047604fa007cecb056e003a07fc0050496001c00586410c8a0afc1cf80ff05320cc42e782fb010a3aac18994051c723a3479280fb032e4ee2198c24b01fe0a640058641000a0b1e3228167857e0e7c17d839b0742017c9f040ff800a0afc12580070b9e003e00586410c8a0e7c17d839b0742017c765808f26ce496412f8eab04c2075c11d829b2511001612580070012021402f86430662001493093b301621a743bc86bd0e56003c07f82c702ce3c8478891eb2579059e1988166858f03fc00780070662021402f824b0012001493093b301621a743bc872b0c860b1c78b8f2125263c541e1c09127e10b1e07f80070662021402f824b0012001493093b3270103fe003800524c23b2c75f80ff25e23b1c127c06b08764ed207fc00524c2001c7658ec1001e0cc4042805f049600249d980b10d421d7c39d869d0ef21af40b086430c8247040a19360801f001c198808500be092c004800524c24ecc058869d0ef21af432082bd01fe059c0078f1682cf02149bd40ff857a49843208ecb001f125c9454005800e0cc4125808500be190c07f938b01621a6c34e869f0eee1de43b486870d7a1cac3658167001e001478b8f111d3a3c848f5823b1e2a4b549cf8573078614c47874005800e091497886430c8a0cbc619930d000a004e9948eb6800b001c1988085065e05a4002805f047601ca007c167000e0cc4042805f01fe4e2c058869b0eee1a1c125800f1e2e3c4496b8e9d1d8201b411d80130a623c3c01e87668027023c32285730d15003e0b380070662021402f80ff271602c4351873d0ec2003c75b8ea327fe3aac0368493049e3aca007c167000e0cc4042805f01fe4e2c058869b0eee1ba412580090c86190411d93eb0a3e003c16380c5019a15cc0098a650c8619142da8c3306ca0b32009c24b0476021402f80b10d361ddc3438f3f00261d9e03b84150821147e0b380ff000e002400586430c820b0476a86751d8e4bc422b806d237e3bf432a88c901de033a163c08f01621a6c3bb86e90c8a3a0c92882fb03ae4e7412e8261058d003e047824b0c8a003a0b3c0070662021402f80ff271602c434f87690d961a743bc86bd0496147c0b3832f1d3a3c8411d857725a9059e04281668a3f03fc9c580070662092c042805f0c8a147c74e8ec11e4208ec04785770d1749440eb825d04c2491228fc009000e03fc9f585f30bf60fe42c58331010a017c9c580b10d421d7c39d824b0c8619043458eb71d221b6c967851f1d651b6e066922c8d17001c07f85f30bf60fe42c58331010a017c9c580b10d3e1da4365869b0eee1ba4125864504761a2c0479245059a09849ce825d05f6075c110468b87f2190c32086451daa4cc42bb8c3106da353a007c25f001e096a230c05f01621a7c3b486cb0d361ddc374823b26850cc60cc941f1e3503fe19885cf0496001c32186451d5603fc78b43318b9e))) (q (ReplayFast.packedGroup 6 0x396c20f8a3a8497003c002800b00be190c32280c1018e033423d8497094612841988009049649240be802d01e6040c12f867d06de3b847998e311c160224058869b0d3e1ddc3b486870d664bfc095938f1d450dbe0078645019a0304321800b049605f401680c706de1a2e2c2822e8cfb4e4c9d98eba88130cc402f8dfd1d9600e49e1436f8c8a033406086430016003c125817d005a097c08180f3249200142518009092e0cc423d805f27da1c8c04380b10d361ddc343840906de3b9475392ff1c1910261988eab1c224bfc774436f878e11ec00793ed000a128c00484970662017c32280cd0182190c005824b02fa00b412f924901e6040c391808701621a7c3b4871f0bfe17cc190926b02f2107c38d84010ae64e743518e5d1cd2091c0e68404849700142518009092e0cc4250847b00be393472c8e5b1cae0a740449434801f00140bc800b00be190c32285d10496394c9a98f21011a05f4989802f001e021c15285a11e2a47ac2328f1108f6124424d83311e2e3c7420f819f2485003e125800f055a3b02125c5d10016190c125840924c20abc1b7930b0a39102612580050016190c32284090cfa02448f584651cae00bc0be467d881217449c5824b0016190c2ff85f30c8219f4924836f064214dc1568645249200140bc864100121b6c35a86750d163a9c71a865505fe2e7c12382d115491ad63218645011a002c0be80f3249200140bc805f011212242d08e911c420bfc09586b50ebe1a8405880d3251e372a36dc0050012190c322808d001605f4079924900be3b547ae872b010e4e1435a875f0d42200c058467d800a002c72b851d00da510a204c24b0016190c32085370be617442fd83f90b164e2c12580050016017c32186410012102422b809108ca00bc1df83cb246e39547308e5f25ea106c2468655080623bc38f87690d3e02c406983310db236fa204c5f30ba217ec1fc858b2716092c0028179001617fc32086a5081219f4924836f06420ab42d180871096168497d8f471c6a195436d484b8c861914046800b02fa03cc92480050012390c9e68eb705fe04c4401c0d30d9119f62f985fb07f2162c002800b0c82396c7308e491cbe147407886550aee023c15688ed019d10262e883f90d4a0014004938b049605e4005805f0c8617fc2f9864501b6200c046924902fa0dbc19080f3055a168c33e808701621a7c3b4871f0d66102439584df2551200e06d83f90d4a00147308e491cb215dc003436f8c8619141b7451d800a4ef2125c5d1000a05e40058643019a092c3b380090a3a49849c68803253a3d642d0884b1e66124c7a14803819a031c2e892611006492432186450182002c0be802d01e61d9c23d83f926be0bec42693d106623d4471c8ecb09be021c098484d8bb61292401c00502f2002c72d8e6127a23c1228ec00504961d9c00480cd018217440bc800b0c8619149c5851d253a1ff4924817d005a03cc12f8f590b42200c425d1eb27a23cda401c73b0662124c79947fd9cb6124c72b4767819a030400281790016190c32284952806126c72d8f4302fa1684016825f1d9514762f985d10bf60fe42c5824b019a001400586410a3a4f447aa8e5b1d563d442bb92490caa38e436dc4df1a6d147600280090ba24e2c06680c102f2002c32185ff0be6191428e924902fa0c8401680f304be1cec06985a30d9216849478dde8b4717cc2fd83f90b163b442f585a28a3b11ec06680c1000a05e43228e611c92396478280891ada3a2412f8e471b7e075c06993fa849711ec06680c701821744002800b00be190c32280db0a3a092c004876724c24e3436d924902fa00b4079822f0ffa115c8f586751c62021c058935f0d3e0bec96047fd894e161c2524767800a147412580090ba24e2c3b3424b819a030400281790016501c973849b04961684799476781b611ec06680c10016017c32186450db649240be802d01e6097c39d845723d619d47518e31010e0bfc942473b88f600140bc805f0e46021c058869f0ed21acc39585a11d4e1b7c71a472b80be390c36f8eb68e4711ec06680c100be09247488e2101120bfc05892b126551b6e00281790c86395c73091eb1e0a3964744846b1b7d147606680c70182174400281790016190c322851d249205f4016810304be4e34009822f0ae61b6c24d86ed0e37107c06d847b019a030402f800704923834043803924851b6e2e886db0a39004e32280cd0182190c005817d005a097c0799249000a05e42ff85f306421b6c24d80130ddb06747218e350cf316847104013a71a036c23d800502f2017c33c85eb010e02c434f87690d66004c02f85771c861b7e17f812a8cf30fe42f985fb0b16036c23d80cd0182017c32080071e963a9c1248e3503ba021c33c46db87f219140608643001605f401784a708c61292364d28f1bd519f6002800907f217cc2fd858b271a017c3208f5d1da23acc71f80870aee077433cc2ff0cf22fd22f5ced50aee3a422d1c6411daa3a44710865505fe2fd228ec0db08f600140bc805f1cc20aac2d19261254e3c1424d80091cbe02c432a86a10ebe1cec28e45a3800a3984155841f01b611ec0bc8e490aee168c782849b08d1168e002805f1ada3a247238dbf04721c8a234c0051cc239242bb83f90be617ec2c582ab01b6129c23d805f0c8200242528e5f0caa) (q (ReplayFast.packedGroup 6 0x1a6c14d808900be1904058847b090e1af2003c00f000a002c3218641000e0034930867d27c6002432191eb0122001400586470c8a004c72b817d005e1baa009c6430122002c32280fd002650b40be4013800a002c02f86430c82393470b92a71cc2036424680b10d3e1da438f801328320efc1e58e550836100426f85371cbd03f6002805f249239349538e6101b21234058869b0eee1a1c00994190796395401e841b00e9004e32386cc801b190c0038005001619040068009a4f20022006c00f27da190c00391eb08ae001400680fd1cae3a8c06c924910050036007800727da00d43218091001617fc2f986410c8a0034924817d064200bc23280130922126c71c8eab1eaa3d4417f865509be2f4a006d3ed006a115c002805f1cc2393472492f5091a036411d824b28320f2c72a841b288a19ec006822284970014248849b08d2396a01ac64323d60014005805f093a4c04a0c802f079648dc72a8e4d1cae3924953803d0836036411d80770d0e1ddc34d80b108fe173c72d4007800a05e4003803524c2147492486ed000e00d4930851d0c861914046800b02fa040c079802f005a003c3919249271a092c02f864106623ccc71a8e0d1d9200e40438373016211ec9c285371e8d0dce035805f0d361a7c3bb87690d0e1acc03a812b082a0bec1b94331800e00d4930851d0c861914046800b02fa040c079802f005a003c3919249271a092c02f864101120cc4058847b090e12242174331800a05e4930806b00be1a6c34f87770ed21a1c35983310b423b1c6fe932b00720bec03a841506e708b4066840a86631a6c3bb868700d6017c70a8f3f007201d420a8587081d00d61258007001e001400586430c824e2c01a92490662067400492331c610cc6007800704964e2c01a872324920cc442580fc8663001c9c5800f049600d404692490e46190c322800b02fa00b4079833106e61024243848908fa19c47aa4409a676098404486430c8a0234005817d01e61c8c924805f01621a6c34f87770ed21a4c34386b3081211846fc80951b8e01cc13c924e88c3022428f440980be389436f8e9486e71ad496786da806b00140058e610a3a393472c8e571c920224244803525ce002201ac0d900be02c434d87770d0e1ba411d80d9011e191401a802d04ba0984164403580da023c002805f273201cc7238035007a078401983c91ca9092e003800f000a05e412592610a3a492439186ed0a3a190c322808d001605f4081938d07f21a9402f864106e610247648e0d010e00e4058869b0eee1a1c03a841f1e8a1d9c29944098c86002c3208537271a017c04480b10d361ddc343800502f2190c322808d001605f408184950ece102423585a10d910dce28e86430c8a0234005817d01e649241fc86a5000a05e402f8461011202c434f87690d66168c1b985a1279a04b21b9c05f06e63b422d1c6791c85118602f8ec91c6a3d1c04384df28410dbe7728ebb0b423bca125c007001e00149c5824b06de002439580130ecd0dbe00780072716092c3218645011a002c0be80f3005a49243918641066214dc003938b001e092c04692490e46190c322800b02fa00b4079833107f21a9402f85a301621a7c3b486b30e36001c007938b049649242d186430c8a0234005817d01e617fc2f983210e460fe4352836f08c24cec28fc2610a3d168e2f983f90bf6162c0448f4b1c6a3d1c97d84df1151147e11d805f2489118677292b31c4a3974044813086df092c04692490e46190c322800b02fa00b4079833107f21a9402f836f0b461b6c772808703ba4bec9ec43318c8a033412f873a84970fe42f985fb0b161a9400286430c82191c730851d1cb2392412592af0011092e2bb8089000a393411d80d90c824ff472f865514f1001e125940504961cac125800b0c86190429b800f0496001c198808d0016190c322817d004200bc2308ea30b06104a230c00f0496001c198808d2492002c39186430c8a05f401088c7057200bc9f684610476147c46484130d9e497c71a48c9a4be38c2367c1dd010e017c2b9940925aa121c3678e3f0e7a0bfc95d4461801e3b94770808908c2104a463d3ed0c82172c2c193ad1d461cac401c8031c61147e92f8e2088c33aec28f81dd28110cc69f680050016190c3208e591c9214dc0028e572722392c0bc80891c9a08ec06c805f0c86190432280091cbe374c2309245048e30da003c24b280a092c19892490e56003c39185ff0be64fb4190800705720dbc772884b9d4e38d4401c23b24bd1cae002800b0c86190429b80088e47002c9478dce86df0f1c242808927da190c322808d001605f4079924900be02c434d869d0d3e1ddc3bc87690d0e19bc35986cb01a20dbc38dce1f263604b21b7c6430c8a0234005817d020603cc924805f03ba005401c8dff1bde08ec17f924a81a3190c322808d001605f40818ebb1bfa4bfc74840078c861914046800b02fa008401692490c82172c067825f0ae603442e7853727da001400480071dca3a9c71a8f470476137c17f8a08800f017c0448485000e3b2c75593db1dd10cc612580051cb2501400780051c9a002c32186410a6e0014724823b06620ae472581dd090a022414e80d902f2017c32186410c8a0024058869b0d3e1ddc3b486e90d960b241668221048e4e6a198c0050c8619042e585950b9e) (ReplayFast.packedGroup 6 0x50da09fc2ff027e0cbc71040358c8a00d41978b9a80f7190c3228eb71c864ddc113400f8be617ec2c5800f00f6509c755407b84960b1c1b7400f9eaa11ac6f5400b834a001e0028645000e023c74482ad04be008c0058e591b0e36fc07480cf001e0fe423587fc801f002c2e88e611c92394c2ff85fb0be6162c72b8577001e0c8470b82ff06dd003e00580051b0e051c728400b8c8a001c04782ad04be00140058d9b01fa001c122800b285e35b473a80411d3a018c2e8933f1e423c54042938b0c8a023c156825f03ae3c441e38577001e38ac07d8197002a19bc3bc869d0e3a02c420380d7283e3c72007c005001e366a005c645000e023c156825f00463a24005807b049203f60748023003a03c6220807e80f703c424980ce801f001c0478645055a03f412f400b8ba21914003808f055a097c01186430bfe17ec2f9858b001e0c84005833100f63a9c71a8f4b25f60bfc5ec407b9d1217cc2fd858b048a01ec1cc837304970bfc12543999d1209141b782c706e750dc2358eaa86df190c5ec42c78aee3cdc2358dda80f73d54235940a80171914003808f055a097c0118e890ba2002c074884d019d002e0028da700160cc403d400f8be61914003808f055a097c01680231d1217fc1638331001e0922198c0f1059f125406742c78ba21914003808f055a097c07e807b8be617ec2c580050c8619046c78db71b4601ec6d9424b9c7211ac6dd4249800a07260058da681fb00b401185ff0be6003e0a38319026d002e0028dab08d635ea003c005000e174400680fd0016003c0dccd9b02ae3bda007c5ff0be60c8432186410c8a0cbc0078ea71c6a3d2c17f8b9f0caa48cc7a3400f865e17fc2f983210c8619140078c330b46168417f8eb682f33bf435192d107763c32007c32f0371002e07e85d1001e002c78a400f81fa17440068007001d059e49f836912ad04fe32282ff1c62390c2d18c48801f0cbc2ff85f30642003a07ec5d10bfe17cc00383210c8619047608e911c423b5417f80352466034632186411da202b632a8bde806b190c2fd85f31d8e162c2f58bd8801f1a8c0e98404801317fc2f98321000a190c3228d8f1b060b3c6cd4007800e17440068141001100369dd86ae80173c842d080fe8013001432186451b36369c70d8db6800f4bb4002c00724de00240028035000d00260038005001649840048331251e49f400680a9193e370a006c005000e0cc42c8800b0012023415d806b24d61914320839b073e072406784a306260034712819f1de1002600380050016190432282bb073e0c4c930800d255a03f428e4005800e002c3218645001e0244002924902fa00bc23280cd25f9001600780910012003405280ab000e001400586430c8219147248e4d015a392c15b839b073e097c1d082fb006204fc23240ad801200147268e490476190c00791eb1cae115c00680ad014a02ac003817900be17ec2f980d10732162c97a8a2113ca4b5493e867b0db2107c72d40d1801a0294055800700161904163400f800e002c3218645001e02340be802d258e190c322800f011a002c0be801b005a0024003800502f203441b7928f24fa02a41048dc280271d7c356400f8012003405280ab000e0014005805f0c8219147248e4d0476003c0479259056e097c130839b073e075c917400f800a003405280ab000e002c32086450a3a059c725400d800e0034009800f066200d69f185908027004c003400f801a024400586430c8a00d40be802f08ca03340074035801a002432191eb000e001402f85fb0be6392472b8e4d04760a6c01a83990b1612342bb93b10fd24972006c007001a004e009926f0e450036003800d0016190432282bb0736498412492b7000e0014725829926d50926003800d0016190432282bb073601ac02f864304960234935817d01e60724067847b06e602c4043808904910dce003800b0c82191415d839f05f6017c34f87690d6604ac003800b0c82191415d839f061600147144331a4de001a125c007001a002c320864505760e7c18580051ca1003600385ff0be6003400992490e461bcc60183af0639004e06c8007000a4daa006c007001a0a5c009924925f9004e32280070016190414b839b000a392414d93491c990036003800b0c861914006808d02fa00b496380130012001c002817900be01bc320864504960e641b7848d09124c942db85bb0cea08ec513824725c9092e00680d1800e492415f92fc80270034003800f056e004c04380891d91004e00281790012001c006800f056e0afc1b7839900be02c434d87770d0e03442d0866d1d4d003e92492fd000d003600480051c9a3964724800d090e11f472f94231cb5003611d80051cb20224003800b00be190432280b124ba1a7c28e8e4b0ed20afc36592f7073d00260038005001617fc2f986410c8a0ac41cd839f075e4d4418e4007800a002c3218645000e394c046817d005e00242318f148013001400393531ca6190c322808d001605f40798021005a003c39181790112002474e92611d8219f42d08f21057a004c006819f1e3a03f62519404801b017c00680b0802711ec24293791e21003602f869f0ed21acc9c7812a8013001400393531ca6002c004819f1e3a507c94793d28013003c0038edb000a394c3218645011a002c0be81031c0a1c8c97f86870eee))))) (q (q (q (ReplayFast.packedGroup 6 0x1d602f80748443018c1104165810a05920b4c08502d1100e0328402812b020c04a440180ca1002112c063044908a603182288447018c111412d80c204b2097c061025d04ae030812a88b3022422c46df8ee21d3a36dc7710dfd1b663b887448daf1dec37146738ed219ca355c7690d551b3e3bb93b68cd71ddc33546cd8eee1d72365c7770e511b2638c87168d8b1c6437c46c38e321b9a35ec7190dad1aee3b187588d6b1d8c3a846b38ec61c9a357c7630e8d179e3bf85e68d5b1dfc3a946a58efe1d2a351c70f0e7d1a8638787308d3f1cf43b0469d8ebe1cda337c7790cdd19de3bc86c48bcf1d942f340158cee0052339c673002919be33780148cd719ac00a469b80c639fa34cc0fb00c24a42127c493049d1a56035935e8d271904380468b811e47ca340c08f23dd19f603691ba8147022c051422d80d608b222fc09108bd118e0488462846b01ac11a423180d608c2117c06b045d08ce035823284bf023c12f4257811e095a12cc08f04b1096e047825a84bb023c12e46698c8219a2332c6410cc90d2e322834a8cc7190433146678c82199a266c60d0999144632185108a27190c28945158c861452287c6430a1d1036036840c826f01a409b409b8116026a050c08b014115c6305857089a7183426944cf8c1a133a265c60d0995134630684d080ff019c03f463f8c1218fa1a8c64506a10d36322834c869319141a4467b811a46b20bbc08d02ed05d6046817482f702340bd45178c86145a207c06d081d104603684108cf3115c09f4163811e058a33ac3d123a919c602691c88cdb03ac95c45eb80d646922ddc0051b65168e0028dae8b2300146d54533800a369a28fc0051b4514760028d9e88d300146ca4465800a3642230c0051b1d10be0028d8a882700146c1440b800a35ea204c0051b35101e2a683da880b1bdc1d7c7630dc90e7e06c92fe87330d6414643758dba1da435983738332018c17f876e86df14f48e9409d8116038404e42c780da104a0e4c1a90a6d06e629d817d835214d209fd26f000d02c63bb86ba815b0a6c06a924b04ca1a62003c007027e02b42ff85f324920c6c32483bd0d463bda056c13f000e00140ab8da71b3602240d1926b02fe4a3c92480050c8619046ca8d83264235ec6bf829d00c2067401f817d012a1a543bc869d015a02c46d58487238236ca0bec00504c2099499d8d90827f04fc157806b000e023400286430c8a068c94780ed02fa00b400d822f0bb64a7c0e44179805e0fd20b1c64526dd04fe00392490bfe17cc19080050372068c93581c50d4503f60028d988083040c019403583fa46da005c59d0655001e07e80071dee00d4003c163000e17fc2f98041027e055c0a0831b02f2002c7864179857a01ac2ff85f306361614119413f808205e409f404182c60cbc0bc800724c20b1c020422783be089a163c2c7000d010600286430c82191c6db92af00810b1e93080051b2a192432186470c8a089c0ef8d8b051a098c5554227857a01ac34541798bfe17cc2e8816306de05040ab831b1e1a05e4005c00b1e0105e600385d124c2058c1b78649044e191c0bc8293009203b404581c5013905e607682af00d617fc2f982db058e0eec00e817926bd0dbe19780050c8619146d386c31b6d089e0ab8226858f0eec07682af00d617fc2f9814106364a7c119424b834a033a124c03107e9089e03585ff0be61a040bcc1410635058e003800524c236440ab8ebe81ff04d40874007800e03f6728800502ae361a03dc08f2371001e003807a806b00140ab8d9a801b0ae42e5400980ce013403f4007801a001c32386430c824abc004400b8c8a0cbc01a40098012001c2ff85f3001602bc3514041800a36449688db28013001c0028649077a00240ab8da68013001c32483bd001a0014004931d01fa03fc1d080630082055c0028db30caa190c3208a65269a4c7a020c48901fe4fb40cc808502ae00146d993210caa02c4350875f0e160dd417d8143008103fe00281571b2903f60029254813f12542ee400d801a191c32480070012023c15c864504b6097c0f0829501c2008c2ff85f30c82032c0d285cb06424a840d280051b1e360c9ce9274801b191c32480070012023c15c864504b6097c0f0829501c2008c9f68199010a027c067849709424b6407f800d0c8a0ae4047825f03c2096c13080051b1e4a8c98f92448013001c07e800d001104fe32481570779002600380090286002a07fc005001a365207ec00b000a055c6c840d18d4202c2056c47d263100360ab800b8c9217fc2f98319077a1a8a003c645000e02f4064800b1cb202b40068e8904be36fc00e80051b0e11bc2358e552386396a056c2c32751002e005807b800a06e2005c0070352002a01ac5a11755003e0318162801717fc2f9800b0642174400783f9000e032405e8645006a097c07e8041800a190c3208d8f1b0636dc6d982ff015900d60bc8ed51d22388417f80d0801f021400392d90ba21a940078f151d3a3c8478891cb078e15dc0d28e2b01f600d42d08ec1285e35b473a8041002a19bc3bc871d080e4afa01ac5d101fd003e2ed85f3000e17442fd858b019202f42ff86410c8a003c7538f4b25f606941908e3505fe2e645fa832f06ca3b2445c8ba8801f17442f985fb0b16190c2ff864500160c8400780931d1201ec01a813f1c36) (ReplayFast.packedGroup 6 0x3cde134900a9e67024404685129e633cc47fb84671fe53cc6235846f20f93c96280863e9e433b6c3d648b39db622ca78ec52f0cd13c6e3b6921f26893c5e3b686369e2b0bd4788c6c50eea18d2787c08b0032023c014820f05253c3627884ca9e0b1574780c6af0ded3b561ac808b011e0b5476a4efd85be0bd277bc08b011a04740c9448989124f92779c239046e3eca778c76d1ddb487c9a04ee98a8e1572772c1c50f5a1e9e76d87a69dc3024404685230a253b6e048808d0976145276cc019005208226cdcd9b05253b562d782909da3091c19c85a70d761c22767c2931d970064014820e8d0718dc34187749d930ad40f3822e9d8f0abc75f4a3794960f8c51b4ec583da07bc3034ec18c0e07bc8f24ebf83be08ba75dc70f06ba496a75bc06303b219aa759c0ed07760b6a243c089090e1b3a757c0d901b642da755c1ad068e05d2753c6190cb13a8e0768e9d834e033a74ac0ed1d2306a40674e8d89421042744c2ad04b13a0e156827103c2095a114d12b229e069c15883b3072904c607d819700c24cdc97081310cde4cb41fe82289cff0e943898715243e4d5c8d4477d8efa1daa73dd1b50c6d39d62a385609cdb065c07d81689cd30ac41ca4e6585620b6a72fc0450229397604782b7019d396e213871a9cab16bc9814e538cde1a22728c061284139362b7820e8aa3154431786069c8f06ac08381369c8706b41a382b7072938fe2d38361048a0d22142c2851c73038c9814dcf8a7614426d9d1f90e2923ae1bc82e7069122ee10d90ec90af15142ae48258d4a1d023dbc10302e902063db808111751fe615b839c87ef12ec26540818102190c1fb4081810223ac0428083010e0d741ab87f9104a215c17083390e120ebc13681ff1b9d237627988e687ef020447586090ca216bc2d68db30ff223743ad86c307ed38d636c87569c63190c3284e2b8bc61582714c5ad0ca1389630487e986ba16bc32843f78106021c3f443ed87da007c1fb4e2180b60fda70fc5fb0ca1373e2cc88dc91cf12ec266408191ce1db404048e79b9e23743aa8dc311cd386e25d84d0866f0d9419b4dcf81021db42d687050c1622ec3db86431b9d23be1f484d28103020490288ee9c2f0b7c1b483049bb74d5c31b4dcf9bb602140438dce9c2b0f742654e1182da1442706c6110c69382e15b839a9c0b1db431a48cf919e0bd26f5c54f0a9a00ca467c5e10c69226625d850e907f0b44a1e478f86aa1942040c8bb119e37ac41f85f70cc617143c780810112020c04384c11132117c2894899898617dc33185c50b8e199c28681ad1bfe05d41a38da7201920fe41f88989bff171c2e281ca9bfb171c067483f907e1eda6eac6150c6a21be9b483a4907f233c6f5883f0cc617142e3878f0102072e0e581bb019d20fe31288eb0c5a20fc320886f0f6d36fe27a854090df183404180871bfa21bc32885ad0b5e36cc46e8dbf0ff121be1ad83571baa21bc1b188569bfb1c1c9ab86391bf3139c6f7c11d099937ae29188ba9bc71b0c1364ddb8ca20d5c42b4dd5810a021c1ab833710ad374e16a85dc9b9f20946e3c2e10671370e04480871b5d36fe3ad86c30fd309b40fd87e89b774d5c3ab4db78cbe0d2a6d9c089010e16b446e88e71b5f151c2d44dab856e0d1c99e4da7811603840674da3803608221bbc05524b50cbe19783769b3f015c107493f81de24fa167c1a901de0b3a6cdc60b041d366601e841b08060c3403a4d959b22450c213913a9b23106c210913e9b1f02342928523019e00840bb467b8a1219ea6c5c0e91b0f013c8e34d83833a0bfc0954d7f82ea49a4086850e9af71a1c03b4d6d80aa4c0a6a9c4950a691a6e11c869a9a3b0a0c32843d587aa0f4c3034c9f810e0a8c946437385fe0dcc931822099130ee43284c5189261032624c2852605309601f81149807135c0964bd98b8a198a5d5c2b101da0ecc16d41e383c6083a5d4c1d9273248c41104b9f880a09aa1dac3b50ca12e6e214807517331a4435084aa9707175c3284b3b81ea1c64358424b80d2092a530c5450ac1288606684b68bb31764328493f8a7a0752464c1b50729231e028925a9097038c029884a91730cbc0cc816891530e7417391e4909b0d742d7829286630ac40da833090970a049814803878210023fec101026d1dfe24f82c68ef7127c20847798792127c8ee4777838e0d7c328477185c20cca3b7c2fb07291da607591ce8ecf124c8ee476585e6487c38983a28ec703dc08a47618b060b1a00ac12d23b600523afc18f05111d7624984b685131754328428785120a1c328475987920fba3a9c03107e11d4630486508e9f04b494a86a68e6f1cdc1ca474b802600523a3c05324b51d168eb82108e7f00e408a473d81f6059239dc5e70de11cde15f8662851f012492d428b851e193c1454731879210d41f9472b80a603841438729831e026a393c661057e0e72391c0e1260506460c886508e3f15bc1f9471b80ea1a2438cc6a902291c5e02980e524b51c3e07293028e170f241f94703831e19421e7c3cf079a181a380c0530e010276029809c8e030a2498146ff8df61bc237cc0ef096d0c5e18b85f9063d1bce96d8402815b020c05646ed810e1c0a375c08316751ba68d18c908dcf019c94f40f180da03c2372c05704111b8e32291ec80ef017c03b407380be01ca03cc05f00f1)) (q (ReplayFast.packedGroup 6 0x411c945c025002e13d41f752898c6a179c3b54f799ef610747bc4f7d80ce3df40348f6f1ee6056c7bd841d09b23de429e88a2a5070f742a185650ab6232a938c4b71fd5497e0aa8fcca49315142ad5223854e497a6cfc56f1b3d485690a8239047a443c2ed90eaa42b429c86f823b0bb642e28cec4b72325465690f82f8a30f00dc94d5175a2c6452e20d915aa29308ec894471f804a005c38f5145a49e49728a1c4c90a0944562b7924ca223182c71447898f121b3a886c6110cad0bf6012801705f944061b29222a113031c012845ea0cb01ac0338fb100ba3fc483282a927c91f2e03580671f6201a47c7862d0cba18ac32f90650f963f6a83bc6d50ed9410e0fe93409e373c6c31d4fdd83fe158a17ec56b07e1049e09382fd0c7a41dc27d841500da019c01280171fba410c7e44fdd882a019c0128017083e105c7ee5083907a3f2283bc2fd0b3a13ec43c50618b3a21fa821c41f084a16641f991569fbb41847e3486380da218c20f84252085218e03680671eee105c7ba483d883e10948ab47cb85fe20f2281c5b10ca10c7e03680671fde107c8cb42fd8a06049c3e58fdd064e1f7c036806b002e008c18f82fd083e442c2cc8239041e436a17ec06b00ce005c0118fb10b32083c7d2859305f90c7e2cc806b002e008c107831f214e167440581fd11011f2e281812700da01ac033801700463fbc8899197083e218c11c924b21c1140e3ef92150b3a140a3b2c2df0ec9140e3e5812700da019c01280170b32140c20e842908460fc47ef50618b320fca7f6c4d920a536661e08d989e97201c0fe88688f9716743e5489780da01ac0338fad100b429411e90e88f97049c43f83fd80da01ac033841d08523eb2093d175064e049c3ef83fd018e02d42ce84b700da01ac03480671f5e4184941910887fb164c1fe431f8b26167492442fd85fa07f441c821b11b50bf6402821b1045049e8ba8327024e0c7c44b859d05f91f1e11b82391f85165e78082f285fb01ac03380170046166410782fd1f62443c85385db0b9e00ec3e390eb222a08f406c829f059201ca17ec01700461664107859300ce1f2c2cb823905fa3faa2cbc0671f4a437c11d85968f9701b43e587e7043e20cc2e790650bb63d2c7f69142a0cb01b40338ff10aee3f9a7f6c0170046083c03680d91e96436c3e3939905934e5c1644833818601b4034908723260bfc2bb91850e4e467217ec06b00ce3ec400b80230bb60bf22cbc0170046176c2cc820f21710ff641b821b11990bf67e1823724963e92093d17506520c7c0368833232e01ac88980692112466c17e881322ea0314061805d064e3fb43c487cb0252049c17f9065230e0e7431286630ba6165c222914b0fce464414d80d9043a0ffc1fe803d24e1419618f806d1066465c17e85930fa20fec3f34fed847622be2ed914a90670c7c17e881322ea01b40358069106641948418421064e16743e88503905e164c2814897865245d2419c06d05fa13648ca831f102620cc3ef48638b3a1f42419c06b00da443411d85db2289204e036806900ce3fbc7c884d91fd10bf68ba80c501863fb488082fd06520c9c1ce889710650bf68ba8fed22020bf419287d91066086c2c988a685fb01a47f688af22ea0314061886305fa0c9c1ce883306d241da17ec86322ea3fb488083270fb220cc409823b04720bfc17e8764a20322bc06280c300d60ca41938863073a20cc1b491009fdb01ac31286631fda173c8884fed8fb218947f686630476174431286630b9e45227f6c6250cc6019c2e78feca2eb0c7c0338fdd1fa20c7c7ee9174a507108426c887ca2eb01a4036917122ce41c421084d90b3a21f27eec0c7018618fc3128534912f01a40338f9105fe3f7218fc63d063e031c061806b0a6a43e418f88970186031c29a863d00da45bc2e791670aee45d244bc4fb0b26225a93cc369241a49d61d192738d921e1a937d21f05e949ae1fd87d8a4cb0d84900526380d601a41c582e70641497603580671f4e439c11e90a0a49f08ec11c90b0a49320bc281c21b11090c7e312850309f618f418f92489e971f641fd87d0863f493c31285930b321f549268f4b112e009400b83f304360c7c43c4f4b80da019c7e4823921810c7e2bb806d00d601a40338f4b07f6198418f8832a4ab01b40338fc924a308ec895524f80da01ac0338025002e43c487a8fa70bb6166487383f321de493420d90a1047a1f42926c0170046083a925c599041d492633185cf22dd490606380b5096d366e3268d9aa45f180430281f0a45b0d541a552178782106420051f383b247be1548222881b128420651ed8796505a8f3c62d0cc914262849234a3ab07a411651d380c2067c9aa51cf81c2060404d51cb87b2181a8e4c109026d471e0c287b6a38b037c03f51c3830e1eda8e0c49d07b2117a8dfc6ad0de123ae1a988ea8f8f1f1c3f181f9103d1f1e0ff81fb0f8d46ee035822f0052033a8dcc76d235b1d0c2ad51a98c8a0d4c32851a58b8618ac3315169899a134c25e83f0a27f3c0417a507d8a8e156a806c62d0702199a7fbc3e30ab53fce0d38e5c82f3006c0bc4f5d83f63d66162826e9eab0da41d24f5189ea239a051c05501453d2e8b08fd3083645a27a3cfa721de106c8784f458e921af411f4f43a1ca43cc2d090fa9e7f13ec31f4f3b88ce43ba349c62b0d25) (q (ReplayFast.packedGroup 6 0x15aa34bc08703ba19ba2b5c06d00ce40a4033806d0222030c01083b70ad63dac34b8f95030205da34bc06700da04441db856b1ed602d400b925b00ce01b40348f8b01ea065c09686b10d5215ac7b5811500863e8405a870100ce01b46d0851f0e0515ae033806d00d23e2c07a856b1f2a065c3a78c248ad700fc033806d00d23e2c07a806b1f5a03140618021246a045435386ab252a1a5c6c1812d1fae02941a380951f6e09841328eb31f7d0ede27388e7112109ee270806700da01a47c58fc9022210540128017204e40ac7f2902d1fce135c27484231fd23f7c2b583b71fae09ec7ca8f750d7f239c1f7427b80ce01b40348f8b01ea01ac7d68d830d621aa435f92eb054e02d400b8c251ed61cac04d827b1f4209847db81d90dd91afe033806d00d23e2c07a818f022a00fc7b543b7876e019c03680c5018640c47ca86bf072a0e6c291832711811afe033806d00d23e2c07a80b5002e0cb41aa93031ed600fc73681150d561afa818c0c30042060c19e81748ad701b40338da10a3e044400b86510f9615ac8b4502d80ce01b40ad8fc8a057409c033806d00d23e2c29e853f1fd2135c7f3502780ce01b47e480691f16409c814c15b1fcd409e26b8d1d89d2049c469441380d2019c321841309be2282372c5db22510ed606280b5076a347416d44e18dca056c2704f7f83b208827bdc18124b53dde12391a69eeb030c01092351ee30d5c0bb46e58dca10542708f6f8a7e4902372c4e10dca054481f46e58dca019c270841f02a23dca372c4e100da054481e46798cf23f2421391568cf3108420c8fc689c31384372814f251d13860348f6f1eea3dc421084e1029e40a2270c4e11ee2137c33c8f6f1eea10847bd814f1eee40e27bdc06b029e40d27b8cf7500da01ac7b8814f20613dc67ba806d00d23dc40a790269ee319e47ba806d1ee2053c81b4f719ede08ec2708f751ee201b40a7904a9eeb3dbc036867909c201ac0348f7522ca41bc87b91311ef3137c7bbc23b0fb13dd603684e100d601a4210906b21e249547b8c4d70fb13dbe270841500da019c7b78fc91f9e135420c8fc700d6019c7d3806d1f92009400b85cf07e23de47e94f6f829e138420a806d00d2019c7bb8f6f1ef6137c20c8f7500ce01ac7b8806d1eee009400b85cf07e23dfc7bcc58d2549218e1db86508cf319e42ed86e580da1b94431904b08524122431c421083e413a372c06d00ce3de47bb467989c2146401186790bb61504372902b10c640b426a88a2a05701ac034902b0842107c843921509be1f62815c06d20560ff2952c577114d4a3e036928f254a1084954c41f22d94a968b2928b8852458a33cc41500da19e48ce928b0bb64a92953cf39084e3c8a952d293083e106c210918ea5273cd4826c4251e4519e633c8b82a05b01a40338f8f09be228a431c06d00d2019c7f38f8b09ae228a270d04d2526108420f8863205a13840a7916c89c3218c270902d209a4a4c210853d029e45c2951cf010ac54a868ce8f2aa527218c816904d00da4a4c9508429029e458a950c06d029e459294fc2a125d11b9613f86e4a5271384431853d25254a7611c8ba8a5330b0c11d8896a52701b40a79166915f22bc8cd504da05a218c826814f251d4a463be9204a51f01b40338fc91f9e10747e6504d90c6138429e904ca51b0d540ba5045816a005c822528b80da019c6d68da108323672938d3071df9467601280170c1a182c1f9504d80ce053c7e8502d89c2218c033902d209a14e40aa8fd0a09b218c270902d209a46740aa84f5082e019c7e384150f95497e9e384648cf3031c0338025283214ce33c8532a33b218c816806724bd45260b682e706954136816904d10c5411e3169262a05b1384431902d083610941ee806d229214e4823514980da05548ba502d89c2218c20a806d205a14e40aa84f50f9620f48ad51439e224d12823c15522cd40b620a84f50f9605548af47cb804a005c1f744e1a05a138494588cc89c313840938863082a450c431902d09c21f2c0358067208e3e9c7e384171f9a176c2c68fbb0fbe08dc9268f9ca08f13840aa88628f97105401280170f9613242c683f29b3f08e486247cb8836107c036806b0fbe05548ba90ef0bb64522270d02d10c6138420f84211b3e4672270d02d024e234c06380c300d2019c8238fef1f1e49c494588cd114614d427087cb0c6a01b4035876d0e864a0c2e1858aa5170fec4515271882a031c05a80671fc6105c938519d8836107c035918f220e176c8198d90a05b218c0a8902ca09b01b403381551f9140b60368067205a411c7f3502da05a105406380b500da411c8c58425233940b609388d3205a218a6cfc06b0046367c90a87dea08f049c82388d2a05b40b4823c4e9114540b620a80c7016a12dc012801707de13241fe806d00ce008c7f38d9f205741447be43fd80da01ac88583fd22113df686d842921b1218e20a806d00d6019c01280171efa40c47bb902d2092218c82383f10ade414481550479efa01b4816904900da019c7bb84292096218c20a928aa05b01b47be904d0a7a40b2822cebb051140b67be806700da3ddc03590310bb640cc81b4f7d9efa10548239241205940ce11d87dea05b106c20f904520664454816503380d640cc828c2390fbd411e20a8f7d0836108420f90470a7a14ec8275047a0a2) (ReplayFast.packedGroup 6 0x19c0358f8f1f06107420c8f8d1f12176c7c2831f0a7a3e4426a91151f0208dc3ec431f9146135468e430184760a6c94d42fda50e49ac1114283a362195a098c50b02ed049e19d868081a308242b8405d8c1a18242824003800600160ad82828007138407a828302d2105403580030842106c20f92a100ba0344887918f03a6071c002914701b20e7c11d829b0d0e4a54943911521be2ea40ec82fb044608a4419919a800b0014062806b0bae1944759827f242a1e42068c0d100ba14f400181690836108403591072322176c7bc8d9081a31384088805d0a7a10540b480030842106c950800501ea1aac17e80d1033e122c26f82290d721a8c28d40d182d2107c2708039084201ac8899025233222bc04183c7073e1a1c75b911521c1017620a80c7016a12dc0b48003083e108420d918f00d6443c2708111082a031c06188a309be466c29788e70e3e414486f400382d2000c27084d902220edc4504003850605a42708067074e3fac23f873f024e04c4001819d01a23f6a001c0f500ba04ac94286b100061c62098c0671b5a168c06b80dd1eda0ed47e140d1850604c418780d100ce0e9c7f580c30042067c0cb8301063e3e5c931852324690c0620a806702d20e9c7f584171fc6138408880c70186067c18f87cb11ce14da098c12700ce05a41d38feb01a20a0c27080f508fe0ff406280c3016a1e2c1ca839d038e0c0432985411b1e3f0c3938f97032e04c2093c06702d20e9c7f580d10506138407a847f07fa01ac7d880c5018602d417d82ff1fb60e541ce86530a821c9c0938d8f1f2e0214180819702623f0a180c06702d20e9c7f5828309c203d423f83fd018a02d42eb82db06aa0c02098c0dd20c9049e0e380d1850605a41d3873f09c203d40338feb08fe0ff406380c5018602d402e81d50dca1ca47ed84a9024e0bec1ca832d0262034472886c109be204c73691d102da3e5a098c1270252228a093c28302d20e9c0338feb09c203d423f83fd09521ca406180b503aa1b94098873f1b5a01ac7d885a300ba4a140cf812710ca234c5c188190fbe3f0c11b8e7e8e7f01ac0338fb105360aa47e185d11fe11ca603380c3016a0ff40ea86e500d63ec402e82a705fe067425492848dcb020c0428f6d03023e5a1fec06b00ce3ec402e83bb07623f0c7ed829b01ba0bfc0ce928506461e2a1d3c169082a031c05a84b700ce14f47f784df038e1ea2180c0671b5a095e2d18650826311fc03580671f6203d406280c300ba008c0c7818306ba0d5c7b68f9704ae020c01f80d7032e3ee415081dd193e04c43b78fda8507019c141841509c201a47c380f5074e3f340b484171f8e0c0435886a9004a005c1f8856f1f3a010c08a43018506019c0b483a71f9a105c7e3928f09ce13840348f8701ea01ac7d3806d1b063f141148fd10a76049c469929111ae198432f8fd30aee23342c5860325060c7435788370ee60c0431a42fd85fa02d400b8ebb0ca10a0e1fe80d901a605a420f841b00ce03f420a8283225e44a443190108507176c1fe80d302d2107c03380fd016a005c781901d0bae1944141872887fb05a420f806d00d60ff4372917521ea4e6488a90c48dcb13841fe8169083601ac39f90ef073e1b9239fc4e100720ff403985db222a45121fec689074e13840b4841f00d241b407a873e874f105406380b52502019c270811104f701a40af4229833e137c0964169882a031c05a806d04f605a41fe8229107a4a048b1422987fa01b40b4827b00d643c420a801700463dbc8b180db04521a1c9cc8e4d218108a60b4827b09c201a4036906b01ea10541fe8f6f22c6036c1d3853b22ce067c24087db06c23bec033851f252a02c409582fb0f1208a419682fd0ca240c473690928f1301b403590f100ba08ec14d8788874f09ec0b4806d082a1384034906b07fa3dbc8b180db00d643c402e83a722ce067c2408b3b2256225c14d839f0f121a1a59dc16904f61384034806d20d603d420a83fd1ede458c06d83a722ce067c24087db1df6019c28f80c5018602d41d982fd03aa2cec09582fb072a300e1ab8650967709ec0b4806d09c200e40348b3b20d51f6e034806d20d601ac878805d062e453c15382ff0f164a121d3c16900da01a483583fd09ce01ac8788519024e234c3ed83a706c20bfc18b8836874f01b4895914f076621949b683a68fb709ec036816900d640cc87843fd89c201a40b480670222057a0b4c15b02d213841fe827a8d57009400b845d8d7e11721fec3fd082a0444012801707de0fc4473856f0d561f6a431d19d208905a613d84e100da05a40ad8c2482d3175403680670a3e300c43181689807056c953416987fa01b4033851f082a0314061806b00d2056c6ca92a71806420488580f5073e1a1c94a80b11b06460492086510a7a40c48cb909d03361a6417d8395065a05a2601c06d082a031c05a806b00d2109c83c910301ea0e7c3439295096e01b4034907900d6440c6c1917700ce147c328853d2062463484d819b18050ff608885db02b610540368025002e0ff461283ef07e2239c2b78f7d04721f6a612cc250852109c8c44c25a31610948c948c1833a488a1dac5d707691cfe354873e912f01b4035925521e11d3e1b292908e57030c05a8021002e0624946809a8d574a6403688970ad708e485a427b80da019c2708fc904f6)))) (q (q (ReplayFast.packedGroup 6 0x434426f90cea103182c45191a91cad41fe0ff907985be0bca409c357102541de1eb91ca89fb12c427e4e579066117a451c031003e395a419c0cd0176412a3adc5490b6a16920f7c34708ae091441981ef20ee116c3ad899488b720cc41b88a3074e0244432835702da0334065845b23b214440c991fb03da17dc09c814f038a41e23adc917132207fc6d787570eb61b643618e7508f209b283cc31d073941de1a3883303de20dc4518245204a115c5ab892d16a621941ab816d0a8e36bc22d849103261d5c1fa814d0db23fdc0a88455167d419e1a982e706f20d2a828c5f70a21412e16d8e48906700b4017883283df20dc0f780311caf0f641e580d083df117c8ec81ef03c239362b8859b07dd327e001882e868f0d543228c9f1c9a395c3c7838d0bde14441a39050993f327c32283550ea2115c833904b132a265c4b483551332263c3c785f10c160d244c883610a8e48143b687750eaa1b242d283a30b660b0c2ee828d052212d43a35067993e115c122864506aa1d444ca8997133218444c7878f0c1626442a38daf0eae4d5c36c86351fee139c4bc906589621502612c4e71849418e78082f6a0b70b0c14650518122392c22f8025107e369c148504f89221502825c2d51c920a34148845f00a600c492d80b901ca374c9e085caa09308dc1d149a78c2218544d350458ab646d47064f119e223bf281fce4908bd40e61e591d908bd39262488e48a06f130c0b98510a06b07f442b503386f20c8c1de50318c8a0dec726502d8bf216ea815c49108bd40a61c590278c5a199a2a8c64505ce1542812c3d10932117a800d1852302105c8bd49fd93f628044fe85b51d4d327e0b68c9e915305dc454476f8ede199a5decbbd06d233e27ffc60b0f1d3ff616f90769ff3056c18e4ff19cc218d27f7c5e30b51046e04891ab099613341e5811b00653fa6306878f8c8a1e3a07fc11901fd3f46065839c8083024426584cd079601027dbc3cb1f6d1c1e383861124393f0e1ac87509f731d5c36c907c9c2b139c70a4fb789f6132a693c4e91a4d3e5e001888e9f2b000c445485d800621727c8c3691849221e00188869f1f00b4017825f019a505a7b5c0c901963daa7c6c11105e93e2e16f82f69ef300947bc4e719ce218d27c4c61d06d219627c3c1b7019d3df61ee907c9ef3031ca0b4f758a92184c9d78f1683d707ac3b84f6f86ca48148ff87709edb127415c8f6b84be00c4a0b4ba997521e0a75dd2070cb106ae0d5810702ed3a8e83b863a9bb7376c3ab4e7f8de20bca730d1950ed939663128bd89c97392c5ec4e578c8a0e3c7264e55803e083a726c6671c9717a43284e49893a17726f1c023018a097a6e3cdc703d64d023bec77d0c69366e1fd85789b2b15242da85aa9b230d946224d8f8c2a2d9a68ec0c5006513f627e8540993f14442f786430f1d312636282f4984b21bc31c4ba9a6ae48125c1c1a3019d202e001880a967718448db47a380061e8a49fc00310f124760f382b504bd244e312866691f3040c09148d783460752457cc3b0b6a310244bc32b1e0d218e0cc8c9e815b018c05643738c96366a197c2a3065d0a9e15383728d2f018c34b47cb81ca39523e4c2b11d451bb615186ec8dd700dc3754131835e04c23cbc36924191e460728eba8e3f06a449f46e381ca3122078c0e901e116ee1a986e28b03021432180891cb247ac72b80871c96498472493011cc217ec2f987908a3f190c322817b005e49a40659417035a001a209c0c300ce01b428f8643018e190420985370b7504360d7810c85fb160417e4127856e049a372c049238919ee0d7867a841b1b9404180870b5e16b4239871f041a218a38fc64f106e228c44b849b2616117c285803107b20f443e444738106021c3dc87970e3e1eca106c5af114616b43728085010e1f2c10680bb01424c0c02981812115083637285af0b5a1f2c451808708be00c400f83cb041a1c3c85584732159228e402883726052286985845f09760f2c2684897810a020c1d38865019a127424c825904b600c40f7846302da14447fc8fff1ffa17dc3c84865a616117c01883d71c220972431c20b0f96400241bc01d003e20ce12c80cd08bd209e33186690bee0d1c288481b82da144a40ac64f102705b4288860523c91f2e3e581fd03f21fda406c085010e371a402c0b901760964018845e8fb7128c15c80ce8f971f940ff87c48f93021404183a704ba096405c82b705724c0c1a58fff1ffa3fe42fc87918aee162c040478b89761e2608e84d08edf17e41a4473f83fe09b2394c4f10a811c9e0b683b68e3f370c0ff8de30eb51c6617383188dcb209c2d688211b861d5c36c85470ab60f741f1880d1022206c40a86c189e20fda355c1fb0f911a8e1c091e68d1707ec42b4681855e08ca2b5c02d0036083a284c1df0461138607280a08953015c091440d8c3e185430d8d74821b043428443fd83b20a9c110428f81be0a3a1dbc4bb0a210a0e3088282876b160c20643a783ce1a2a1cfc805047615aa19dc33b073e244c0fe891c873f07e40fd8934867723e448581ff11f50c7e2d782da85fb17d42f685fb0c0207a4157822e8137015404d41698c2615148dc8636800b15dc8f74003800a000c0b484e100d201ac18f842120c6106c83f911520b6076420f90870bb6419c14d823b073e0bf4343431f80d2) (q (ReplayFast.packedGroup 6 0x1db2402c357099613442738111030a18d48f2876d05ba49ba286c611006a29721efc46300624c2c0668259005e032c05d88150c9e412a106c1ef0e4e083449d820d03de0f7c39389bb0c1a46a42d687271386151c2d7892303fe12ec2888171100a2744844903708ae2ef44c383e30ac226943a488650d8a2724286907912a5219630d85470b6a1d6c1fd87570dbe15e2106c20d07bd0b8e8da8634841b07bc25d851102e218348d488050b5a1c9c10689351266151c5de89cb09ce24ac822893c841b07bc25d851102e218348d488050b5a422410685af206e1c9c196845710ca2ef448f850d124a18444e584e718ca0b8c7024c6589ce253416f86350eda487c8c249cb8976132c47383cb00b20fc2492c9c5124a25542a381ff0c2e46da48fc72708ae272c6328547210e07fc48f89150eb638d47fb4c659bb626fa4e5c9c513964454492486583de12ec28881710c1a46a440285ad211216bc81b872708ae26d44de86110ce6143448d894b03fe2192339c91b136e07fc3394bbd89621ca2402c37b1009219616f82f3177a1bdc3b686af18ca18d2339c8650eb50f7e0f7867307bd2d562d690808dbb16345aa876d0c6a184436e4b558b1a487c3aa82f90f2a1d6c57f81f914d11e5658281f914dd1b763098d608ce716b484085ad1fd10f7e0f784bb0a221c9c1ef804113750f7e5aa81ef0e4e342c67042e38a8e12ec3a1921f0eaa2ef46d785a503ee07fc10082a50f2a245412686dd20fa0f741ef84d10ce6044417182f4a14715248a34bbd89762ef26e9c1f914cd342e25d8511008226d425d8cf90996239c1ee81110676434473a4cf9936a151c273891b03fe33e48db4bbd8e86487c73a8bbd05f133e62f08ea299c307bc25d85110e4e338267ac4e916bd33ce0fd89f899c301044994c6589ce12ec7be84ca80832f1c22f8031004a007c27a8040978f12446df4bbd87ba04442684a2f806a28ba5aac5af1fd207ba451c4f9099913f625d83a980b6015c26842118b5a228a0f7c1ef19ea0ea40f784572616118c248849d1cb200c400f85930b3213f42ce876504222d549858463005e0f5c1e5849d07b2164c5e380cd006208d4248859d0eca0d4c2cc8e590196024422b8c6519e62ef41b091fb02ee07346774c659a162b945e48cb11a2229441f181ff0436428a5dec5b50eb6494c75344fd83de4c2c06683a91cb2032c23183d707b22f1c1ce849d23d6164c67784fd19f231946798bbd19c232942da83fb230530962d7878e978f182432282e70c52181a5aacb5b16a62d5459f875b07c63ee24ebc5ad2616118c248849d1ba6228a1d4c3a913ae07bc8f5930b08c60334248849d006200bc1ec876504b233dc24e88eb019603341a98457178e40c42fc91e5038a05da5e3ccf91bb633ca3b2c5af1ba50ea61d481ef18c90ea61d4902922ea07bc61285ad2616118c24e8bd907b20f2c334860f0ae20d840f98e4905861d948c68bc6984b45d41d481ef20524694985849d17b219a4307836119de33dc248918d0b5e15046129168a31b3924161908ba43618da1d4c1ef075216b42318fff11450ea60f78c6503de33dc8cd81ef231a0f0c8f584572616118c066849d00620f5c1ec8cf90c22376c679854109ce18d43b687750eaa1b246d783a9074a091416183611c92192c32785512115376e3088ddb0eb5466e0f78cf0a3330b9c1a8519786d21d9273dce7b20f946360f78ceea08b0f8c822517583de2d3a4ebc1ef06f64b7c334482783fe07f44eb476f86a60dec334876f093a171c4139416a1170d242fc9031845a162a686c6d90e29341e2da86190cad2b8616f92889153392498548278062096240ac17711520d320f7c1ef0c9616bc2d68827234a40a48c6881515c2245c4968991132625144cb81ff0a8e422a570cae116ae341c6868bc51a2607fc3109316904f07bc2d79175132a209c0f785af22ea26648cb899708ae16b44c885af122e07fc81851978b5a26442a385af122e07fc59d519183f2292a432c7570db2215a413c1ef0b5e45d44964815902a219424e8826900b42242d7864f012219a43b7849d0b8e2014067518d8c8a18944898e590cc6117c8e083d70a220d14303518586760bca4f5c2e711d60de43148325074e0c6241bc1fd13d51a5600e86948a1b18bc322809120ce23ac28688371d8a1544019517588b620528a3c3fb09d2451a6ddcdbb0b4945a65e38a9b17822f0c88ac54703fe44528a3c6350ee61ad42bc51458a8a445630991b6a2270b7c31085e6a1d3086c1fd90e8a063151c2c9855d2062264a7f7d21f0eaa3fbc17a4d9b8a9216d46cd50e183fa276a868cf0105f1433e173862f063942b61ab8750a0631d04356875a9ffb3ff431c4813874e1c621a3c609235107be1a381ef234a40a481888132102245c4ca8993128a264449681ff0a924272855c6250cc542767829078a1370b7c849d0930dee0bca849c5470d5e1572845c621236d42064518e56902719141ab88131c962192818c35320614166309863683df0d1c84081ef10260d1c4cc892d122e265432289910a8e07fc82c88eb06a61d444a289970c3a46da82cc34703de204c48b892d132207fc4cc8995204a19144b49087132e18243a8883308be00c400f83d707b20844288898b067a0cfc303862920b22512843c54716754166723836920b2) (ReplayFast.packedGroup 6 0x34ea27bc45b0a1a0b7417384f716f2358c5808be503fe4c9a27bc50d0c0a45d46fc84f70dba1434173856115e207fc7fe8bd48ac315848da44f78ac21b7454784f716f915869538e150dba45d42a3850d05ce1814578856117a94a9e5b48e158a1a05b48ba86051c291b7622d8b7b16061b748ba51b5a36a14328a3c1ff20c639d270ace110a524a9a36ec50d0c0a0b740ff82f30dee1abc73a83dd0f11143628691751d8234f20f7c1ef0ab914369568e150dba45d4760850c8dbb4ab470a85470dba2b9c30a803513c11b768ba8ec11a8238540ff92ad0a8e1b748a391b6a55b116c8ba8ec11a7d49d60b6834a89ef184427b4fb787ba3eda70ad1751d822da23bec6110ef91b761ab86dc8ac307fc30b82df05e61bdc36286af0eea158470a8634a3f3165c73a46d98db247e417c82f30222178c95c84d08e7707fc16f873a9d8305b41ab834b0c1a12ec39392b70cbe3b028dac605256d467e36b8712a2eb45d47148cfa9f733ee43fc4cf399e618ea27bc4f71a2d2b8630b8ae0a2eb116c67f8d0115b62d44671854703fe18548db4d178c6a33ce8da8ee8945f18743118d2a93d71d2435e919e88b7116c7148d3b08b638a495d8cfa88b7116c69e845b257633fa27bc1ff19e5116e22d8357145e27ac8ba8d410a8e2da45788d1717aa07fc30d82df19de0bcc37b86f10d5e179c73a84b907ba49d427b84ca945f116c9568a2f06c22da463f8af103fe167452e9275058a39d468683a2a55b116c578845b0b3a2da45ea81ff20f21bdc3578e7524eb0f8c65e473b8c461cec83c509b92264ab4297445b838a4aec22d92bd24ea2efc90a909aa57b2d4495dc4bb1f1920de0ff8836924b07f44924837906e2a6295cc3dd0ac149563cb9207a40e41e27c6c11d09f61332561c5b515851fe62a385a68ce707f484d445b82da0d5c95b85f70c0a19cc8f2801d074e495422d8f8d0ff20c9c09c831c9d831914760867288b705b422d8512a56f05b41ab8e110a2a3e348cd52b58d861d22959c1ff21254ac66d982f4a55f086c2bd52ada402128c48952ab893614ba953c515023a2282952c3d5058d4a8606584b6a533033415c8f1ca4cb16cc932528f89364c2a946c6a90e394a268cd8514a507069c3fcd1e50ff20d2a940c619196949d61c58a2ea4df0b1493c526b817614d2934c49b08bd498e0fc8ea2a4c31dcc35a857a9d13078474452558e46064a929c01d00620fba920c5c50a5d488e28c8d06a43b185c3098bc2a4370b7c30b8302a42b29248fdc1f915b547be3098b86a3af0b141d14f8d817a3e328e5c2ef069147166718d0109d2329a068c031003e153406851b9823a070c6b68192a2eb18941bd90812402128c29780bd22e946c6985919d89361274855519b893614d28c6c34b069a023c1775185811a023c1a648138946474236ec38b0c5a1b741a4814310250bbe17682ef0065460e2a781f0a05b40b48405175835e3e328b4c2b90cc9451e30a861717991b76173838b0c5a1b741905115819a14ba840c37b0ccd412e1e5845ea08b182c32282ed0a9e181a71fc5490b6a38fc7534e2986ae182c3228e28a06f047427c84d29ef312e42f28f789fe316b43a84fefa4ea19627f4c1f905e53ede25c84ca9f1b03240da91fa9ef33e342684f11a3ae0822517c62905ce0d5c5174e4b85ce0e2c1a54ddb85ce0e2c1a44dbf83f241e2517c349074e28ba585c169161536be1e5846290cb4814106d1b70eda178c36a41ef8bc2165a020c1ef008221941064d0b8222139c730863a99f30d542d7860d0c8a1942106c20d008234f2670c11d09a501060f78ce1097601042884ce183de083439389b8978f3c0442b420d978e07bc106846307ae3eda632c1ff15e92f1e0f7820d0b32167427d89ca945f0c9c38c43df83fe07f44f0420d83de08341ef8865878636fa1efc20d07be34fa2a9c62f0aa6181a402c0e30bb91dbe0ff81fd13d10f7e106930b03de2f1c1ef820d08c60f2c1eb81ef0f1224ca36ec3a7069119ce8f2834b056e09621efc20d03de0f7c9858491093a1d940e9876f08c600c498580cd092212743b2825911d60f2c1eb801f13ae3de4339811b09a2139c08887650dba35043088ff10c6a07fc3b6921f05ea0b7c54f46dd9aba18447888be08ce7275c9858491093a1d942318031019a09641ec802f01960d4c8f5845702ee419c8f285f9206226d433989bc87bf08347bc81ef2616118c018801f07ae0f2c1ef8bc720522f6424e866906c2183c32284570dba0d5c08d8e4b09ce16bc63f84d1022218d47f888650eda1dd490f86c905ea0e8c16f826315411b764b6918d0b5e16b467c84ca87bf083498581ef178e083423183cb07ae007c018930b019603347bc81ef08ae0f7c36e811b09ce28bc26881110c1a31942d788050c223502632cd410c22376c7f88f9103fe2a842a88afe8dbb155c0178c65099633e4122835510290f7e10681ef07be118c0188f79003e046c27383cb07ae134408883d90c1a191422b86dd0b5e201430786110c26185c3038d5d05ce16345fa480589a204441ab88651fe209140f9880505251b7622b86dd1a750f7e23183cb07ae00bc98580cb019a07bc22b83df06aa20541228c65937a18444324a2f8a8e324c3088a2e924b07fc4ef450d8a8e143248fc6130c2a34da432c4cb09a2139c08886351fde))) (q (ReplayFast.packedGroup 6 0x30b41b288af23ae4d044fe5049955a0d9496892389f0f3e1c9654ac7838a16b4419c83320952ad61b28aac8f0f2ad45638a9713d22c3458883650c3215242da86590f021e0c3c3921f0dbe1b249a090490af5405661f8b7b03d6358a582cb051a01403e1b291d699c316b4670500588ca177279bd1171e6e42a2751d14d22be19548b04097a476025a6ffc1b50695324e649911b202a099c85c4c939926098c134900e9927401413290ae915f48e496288ae885f0d9419a409788d2001c04b842e960b071408d925f22aa324c58285051d4629bc6ff8b5aa2ab046c8aa4e498b5a392492c47958f2a4d02933c0b3017e0b6a751c1f31d45497e0e2811b1f0e119492c800720e616b43058cef0ca2060c29a8512a4b3084422f4465819a119289ec0b7254137fe0fc8dfea23f3e5c42e8f95000646cc1b4882ea0e703249334f8787363992232c0bb05b502a692c80a904ca1192726c1e104b938a605c80cd25ad387e1238dc69b4700b46d14ce1803a00c47264b1381ea04b250ac2d5052917f615b825e87632c0c53681f916f5034693f8164812f084c92f400f801e1b941ad85ad0c16194432180fd13ae0ec4003400f9c52071c0688097031e17f400786050f1117f62d6860b1c3e15c2007c0d1012e022c02985fd040a1e2c007818509a212fc8d580c32469003e04b80d10bfa1e2c140820500a6063c2c6808b0b5a182c007839719c204740ad84d1213246aa007ca15269a014c045800f1f2a28d2007c08b123e1dd4364800f1f2e28d68d58788801f047426891ab00d6003a50ac8a9158517f60c0860b012e034402985ad0b1a063c7c385fd0f1634fa2fec05304121e2c018911f03be4d3483980530412077c018934d03e61b94207891f0eda1dd490f87050d9228d489e85fd023a056c26884b90bee2c4c18c8b89142a289a2fec4cb0bfa1942839d2050eea1b24007c52d19c2056c0a29073001e19541d28c7ea23f174456186511c92506288ed11d1f6a106c88f52db8dea0bca7ffc5ad1ffd4b662da8884a5ab3f3c898823b21ed03460e380d0a5a32bdc2da8af49a6b103469a52c5a40a1dd436483a30ed646bc8eb82631ede27f250aca15223e3ed488e841b25a9052e18c814b064122e632880fd02b6168a0c4c2bb045d0346962818901a11c8e15f85ca8e1b475c4fe432f81ee22e4386832e8313014c39140d1812e33bc06885ad0c1615c43008189030214420c4c64324d20622967c321065506260c48514a2ab48143b6921f22a92ac65588b149c2f187470b52cd86ca0e928a0d1d71b664d0289ec76d0eea487c36483a3227a4d0451382c5156d44f650082c51531034696280970b5a03427e0cfc1227a106c8a0416b898605ac9668f59a4d21452751cf591d454b36287851108be05ac8ec52c5838e4b1237fd0790dfe385a962c60b0b5a0d747188cee9eb331041708b5a812f38a42c6809683d7091c0f54c058c5e0bac3034bf7807201d259ec6350eda1b5c90f8f59146b2cf49a08c04942b0d8c1238bf69427284c51383631469281650a93a31409448e8918f9d249e428295bcbfb242a28a2915c1f9047d48560fc9340a2ab2d4490a934118353e1e981839b817202dc1cd4e39a2a61772128cba91f0e0942558cd77048e314a04bc055012e38e45584189831219423a7c74f05050bae17482eaa13301ac06292b6958742643284ab1812e1c3c2d691550bb91c3e02a870e8e9f2b0c3a78ab10b6a2aca561cac31589455604b80552606454e05c80bb0b952c4e55b8b1516262a6458782e11ee9448e96892c4812f15bc04b42eb85d600ca84bc495096d003e89190f920e2425c0079152942b0da41b68a14a24b0af41175099a456001a839d099224a43ec8aa800f20e53a8e7518b7c812f0d742d6860b012e0f2c71884629bc712ec28a818511cd323609f8650812f0d742d68097051a1b9430585330ca1094664785b51919025e1ae85ad0c16025c06592cc812f378c04b805501164b6408e8251099a13d404b8275259e16b496b4f8785064a441b288ae84a346ac1288f86a5b301541ae85ad0c160fbc018825f056e4b2a96bc4b70bb922be4578c3ca5ab30548d38bb8a5a308f411b8fa6a59f0d742d692cf0ba20a32967c5ad0c160034065849d259b382c965c0070ca1064e0c981b724694b26611934116b54b1e3028318a58b439c9278fba879f0bc41e752c397f60db45d052c18db61e0a95fc1c31f0d4af6193831883d74d041b281eaa40f481c7c44ea39d46359a95dca6d0436357a95bc06901860e6c18b491f8c6e481448f4d378c2634da8f7c637240a47ba886c36523652ea65d4910c804b005c012806700da0fd422a52b58982117a956cad709d22b22631cc5509d2318a953d2a305e548962a38ff690cb07fc43251b980061fca8dac16d0a2945d60a684549a6b186469a50e3961a07fc5c250dda15e43742d090e2a2d3150429281ca8b4b151c2d250e185620e72760c1ff21c138562918e109bff0b1485c46dd838e046a137d2b504dd158628092248a1b0e342e3866489ef1494334445b9bfe198a176c38d22d20d2208dce2909ee232c22d84e722ea34ec25d816d1d82239c28a82ed0242046a22dc4f71c5234ec8ba850d0c0a38a427b845b1ab60b9c5f0861705ba2dd478a811109a20d5c0b691b88a1b38a427b91751d82) (q (ReplayFast.packedGroup 6 0x6bc6ff4b6784362d9a07fc4bb05ce05cc07f48658c222192923c1bd0702479c0e78a7e955f18347184331a1560cc49004a8389ea134a06fc04901bd27565578a8303fa275291ac059099547a613480d523d146fe2fb92c6a2e30ae412f516189261042388d1a706c61c428afca1b0ccd3d569398f548ecf1d9c8aac01f00fd450653989ff03fe27a288fc1f903f62dfa540ca81163a07e45514a8183fa07ec540511b807601d204ac037012942be07d812ca15313a430a863524423fa284cc4d909d5418e2189364a0c300dc03a504f8922412a824c4570a1d408e00d9022866b0b9419a4ffb810e02147fd5023805e0fc21e7c031005e0f3a7ffc0870532098c9234f87a0c63f7278ad0f105fe453a15ac94b1212086c4db41e783ce0ad41164ef789320f441634ebb85fa3b1c2b84307879649a2031c06100c60c1a1ccc5af07313a0e29185108bbf0af4119420d8a42413c28741ef841a177c0f7420d841a18da72dc0d9059201da32bc6130b6a195a6fec6010a2214541ec92688f0b1ad43c24db78d8a4d026bdc5af23511bfe30e86fe9acf068c0ba4d37834e49b20d8c05f036134d60f482309a3b122c90b4ce188fe136490b4ca1890a0f1c200457f8072396a1d6c3ad0ca113762bf84dd060d321e27d91cc98a743dc17f9150989b16bc8f04c4181b201da3efc2390fbd30de30a914289bb13742f34c2b88fe2b1a601c5f90bee05b470883571b6d087e10f857a97fb05b41ab834a8de712340ec86f2973f309408d48a3823a228a5c5c2e106692d9e172830296b713e487b4b3d89b2429a199c70506652c967c492c123e1234e036806b119b43c426f90f89197180c2fa831c90ff487c1708f790bcd20667d385771f911f7e01d8eb71af500d63ef803511a6000c8304035800621fc2cd88cb103223342a2861300692066001859510fd00d601a8818962b16248924b0f8c82444257dc629064e3c92244c08909112b1e03092848de715dc37980049587109401e8074957b189433182bf1225172631585c90cc92ade02c83ee85db199415c82ed069a042c0bb4ab589ea1332558c86f0c6d29fe2e28dfc94f307440674a358a4a2f62159c2b31d29286e1c28383019d27f604680910a291e568b884df22c9037e06f93028f0f0d945914463817e347212bc6111a69003e2c6800e812f12ec25f9234801f003c0e2809706ba095c2318a1b13fa1e1c10282071dee1e5484c8a34943704740ad84d28f2b07143ca8097001e0d744fe84630f0e081412b8ef7040e28d2231c09706ba095c00783e70b5a182c2b782950ca2362c32184630a651e563ca8f9684af071c12b478ba616001a12bc00f012e0d744fe8a1b040a16b43058505238a1e2c148867104ad1e2e741878a94371e1c2d68293011e182c2b28ce126e219424fecfff012d22e62a78ce08f2b000c88f92d9110d1e2e148825f0172033415c92d68f0f16b414982950ae20b442a7825e881b103469b470d85ae38e204bc58d012d11a61b28ebb268110ae123826a84a348141b2886e812f071c04b41878306144a04bc11b012e359c6b0878b0c264c1a04bc18704a2025c273839b823a239a128d1c5012d061e08d81c508d2071404b92050eea1b2437483a5259a1e5455a40978b1a182c2d6825114b60e6c0e287870e1a22e45ad81c50c1616b41288a5b07361e1c3868b55012e003c0c383dd085522e65138ae48f0f328458a8a7f1716314c55882c503f22e7c90a470d95f62dcc61b82e124c62992234c70d0f0d061e25d8515030e13421cdc1c504a211a430585ad14b60e6c3c38a270e191d3e1239215237e169a386cc87186a0d945318b0516e10e6e0e2825116aa11a430585ad14b61c345138e0d0eea1b243b591af0eda487c3a7839b1c1a1dd436487959712286a3a7ce0d0eda487c5fe8a2d242a2cd2386ce0d0eea1b243a7851911322af49668aaa88d307142d6860b14b61c343c38c6f18422d641b28b05149d02a623480a908150e6e1b291d7158e27f204bc60b0b5a296c0e28651012e001c45c839b00111c360e28b550c2218d43ba86c90ed646bc30585ad14b629e455b8b2515121e541b2870c956f184431a87750d921db490f8ab70f2a2b1c50c81f918812ade30886350eda1c143a78ab90a32144c0b08aa9085f0b842174a798c1616b452d8a78812f16b430586510bf6025c2b84a79969e184431a87750d921db490f8a790f2a2b1c60c4a798c2218d43ba86c915724b34554409794b62b0c7c38651012e177252dc6451805289e08e8f50885718ec3b986b307ce103c2158b871696408c5b3442b881e2adc31d87730d661db490f842b268207e453c8a452046296a215c63b0ee61acc6268c15144e184c0fc8b3d085630aa55bca99156e2c3c1708613202a3c525adcc230c761db490f8b5b242a2942215c4770855408e21583fb08ee13d4811501582223d42620d2050eea1b243b6921f26822e2450c4b0583f24502563c36526823dbc457c26307451e56706876d243e4adc598425184a2359c08d863b0eda487c3c5cc410f2a2df21d8c3e7097a1342128c58d023607141d8825102362c140e2878b115d094608d81c504a20ec63c38c9107624052128cb05038a2b1c82488990a32046c1285049823622be63f88af20911dc69a082630ee122be70687750d921dac8d7876d243e) (ReplayFast.packedGroup 6 0xfd2116c059024508961e583f48267119c73e411788363cd4812846f1e81043e305860d003a0922078c60b0c9a0b5c2d7883f1bce022c767400581e2053c00240f1800a03c416a82d70c1615ac737803b021e0084013883f08f6045c0a881d51e0e04ae25781791e05043e06580050202040c727860b0ad639bc0788021004e00b416887c9020f389c2f485f106363bd41168e970472076415340058266225c0a280f30c1615ac07888970042009c41f84ad173600bc00d860d000a3a046fa8e190072041c20a843f00ea39e4343929504523a1c24d83f51cfa119c73b410788f6182c30683f31cee1094055cb99158500162f885ef021e0b54079860b01e2225c1688021004e20fc2568b9b020e00bc00d802d0c1a0aa400283f308f6182c30482c30ba2167c1f080ab0d0e446c9cc8ac3083e3a7c2c38f2281571824305859f0ae611ec94a86cd044a121c05584990b0e3a942338e9e815715cc2f685e920620bec09580ab033e06742e0877d0cee107c82646778c1618246698a4303fa2d22243c5731e5e3ad46cc85871e79089694392950472360c11291f3253e0bec78f8e431da50f862b98e411c5a388c56185870d0e3874943823923e50016078803b08f603cc017801b005a182c30682d10586098420a843f00ea1a1c3449295250e0fd42e88595045e00147208e2f1c3a15dc7114005800a3a8474f822908ce3ac424d8ea4800b19dc01d805f0c1a08e40ec8203000a3c8c1f087d70cdd001611480051e5e3d6c233849b1e910aa6078803b01e6225c1688021004e20fc2568b9b005e006c0168e371b0a1a1c94a82a9087e3cd41148f4f093616547a0822f01120f1c75b8ea8855311ec02f860b0c1218341f98f290ba2167c7a985731b323cd424c849f0b0e3d047a78ea9033e0aa42434d8581e200bc00d860b0c12183488d9399082a3aa41f9859f0b0e3ca420d8f349737036c0ad8f02895b182430684ad095e141244bc10701e201bc305856b01e60b54742803b025e0bec09a815f1c761f7c09591db0d1a225c03a80db0bb63d3244bc0f1005e006c305860d082a0fcc2ed8f2b084a3d323efc2fb015602940ce929d1e320c2c756412f8c12225a083c0f10042009c16b82d105aa041c09780cf026717c42f781330346043a097c6090c1a12b425791c4820f139c305856b0042009c130812f0a823a5424f849b08f6041c0a184031bea383c01d8178880700e467581791e6a136471b417981b62e6a083c4e700de182c2b580f3005a057c09a8107045a393c7818e6f1df63bfc74b808501b610a41e387de825f182430691c5082a182c2b585f10bde04bc0878143080504be46b81810dd64bb46e040f18c1615ac00d802d05ae0b44097807f082a1744078859508a6362c1178157028205e2201d2ed1cdd05e63058e6f1df23c2c7838e271df63a5c1e084d90aee1bcc5b181fd1a5904be09785db1b5104be306860b02f23fe416a82d705a23674253932d026a36040108027005a17a42f885d11b6a120c0978595045e0c8418e87c902b611546d6849f19d6135c6d8412f894e4cb409a8d8105f603cc30586090b3e15cc9978da10782100c39091db08ea1a6409782291af2361426c8db10302235c29d8daca65f04d401080270bd217c4304860d0b0e0c8418e87c902b6127c6d6854123893fe616a801b265a04d4017860b0bd217c4304860d082a0fcc2cf8d9d082e108c6d08dad0b0e3fe2996c6090656365a0aac1551b2d4cae1f68f2886e700c400f8372a6530fb46eb52cb80aa4b2a993c60b0c1a0fb2992cdd71e4640942358f26a643036c88d8ac31ced4c7e0088400a63b042c0ba4c239792308c1b18c7093df27bc4138a30a503186c940531b81d24c66027807ea62f007401883f2a6270244047808d23ff0d4430285148c7318e48ff91a691df13c4477484d8116023c426519989e213327aacf550f2d3d8e1518ac69ec3023c04682e7069d3d7e7b091991ebe098c7b1519984ca099c7cd40bf817e02f477283949f67023c046838b2331172e05f80c10b953e66047808d1f310d36047808d06aa0d327ccc35306993d867b08f9904d23eca986c1fd1cc339849025305806200bc1784c498b5e1d422f0d07d1cf61d242f08c4885c70b8c83e530186aa4c0412a91caa60300cc0b9918ca5e7182c97952ff828a0c6a715c41f1e71388e7118e2f1c5a036c6cc46d59c561b5297ec0db01b23b9a967c5e90be218243e483bb28224b3a711ce370bb6388a97dce810bb639aa112c1d90472089297bc6090c1a471297ac617260e41e26e9c9f916ea07ec54743df87be374c57e52f38502082a978c5e305e533ae979860b0c1218346758ce525e207ba979c60d16994bc6305860d148e33940fe8b4ca5df49dc39a52ed8c16183467d8a4903fa2d42974c16d20cd4b9e02d92e58492083a186c30d19414b7e21384291e51088e14d8222a5b3036c56152c780564b1a96bc6091d863a7c7938f231e5e16842bb8d70a5a3185c558470b809e1c2a965c60b0c1a1c2a963c60b0c1a00641fa52c587da3672448c60d11214ade170824706714abe31092aea4574d74915502d8352068c816505b86c6469c1d1824520b54a86306835d0ca14a160fd8ee88a0f0f5c2839416a4db07fc0f752639f46108486c4753803a1d4a92fc1fd03dd0ace25182b29bff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f92125c7d50496108420e84191fc11f563ea8e41084e108c7f24e41a31210a47ef47d58faa462a715d08322c5388e15d82329c3b16bc9504e0f8db60c0a311c62307f61514704c21b0af92d9e3108b669c07170c3514e018a522f626fdc381077937de2a28ff6952b186c1b28a9524e6196a6f8c7430a86156a3fed1c90ffa13325bcc3f7209e22625b7c545255d140e305850296af125c15f469f8b5e477a2dfc69f0b7d24e649c8b6f16f2289c5ab4ded8722479a6f4c5450af11f563ea91928e8b13f43a247d786b21f5a6ecc08300be034c8c34dc5846e47a26dec5490b6a15ea6dcc29505160d548b84db38a7e1be217bc2e105ed366628c83b697372e6c3334d91a4120c0a6c2c37b17364202120c6d10481360e17293ae9a6f1b7c9574d1983fe1d0c90f8cd3a5e2157236cc4bb0db1311e17092a6988316142ef4c018c264c225cdc3bd056619920bdc17502f606bc2874b999e6241ea049c09304ca3cda5cbc2bb11911cde24584d508021bb697784ea86eb1cdc33340a78e3a1a2420080a700e90c0602f830083bb07741ba86ec8d6f0d6435b4b5d834605da53cc1fd14f20be2137c26f0ab92c560da869295872dac4fb8a8d0d162db244bc6150c26346c44b858d1a31225e30a889724be2d7253ccf010abd235e0fe8a6491a73dc41a448978c2a294a448c09109363a423efc64f07791f660d792aa863717dc302831a8faf0b541de47d5849610947f3477d86b60d4c0ba4767946a29e2391c4bb0c22239c26884e707ba0b8a366c5b10ae11a6e1ab8e110d3646d2363c35d0d6f16bc557469b9bfe466a301c60d0ca10c6630185f506310afe15f8e9c8d2f105433a46958cc21c8a0f4c1e9045d120e07584828cef03ac3b342c787920b1a2e0c49b0a16505a2c4c4950a7214ba1d3d22d074e0d42283c23b188112b620b880287fb0bfc1fe44999d8a097a0d8c0db0361120e21e91552379100e34a807e87e701041b9c49b0a0d0d3e21b9318858f10d41da42a3a3ae36cc7f442a1899a37bc3db409f819e29fc04f8bd88497092c7f1841f231d092e20b841b1fd506566c88c96825f2fc464c8363188d043e0878ba706da3002087c36906ca2e5a078ce811cee11d46e04005800a043c097815b028636b46c08ceb09b2135c6d08db100da03c2097c0051b2e043e16a810f032a0564097419585aa1824087832b0282389c0338ceb09b2135c77d8f0901e306a4078410f82ae043c08bc1591e0d043e0338ceb028217a42f88e270636136426b81a71df63c24078c49f01e1041e2508b150b1200c4163409981ea2b1a002c2d50c12041c19582fb021e09d40458099000a17a42f882d705a209840a7815b0286045c0df81c7032a092c1a782a10642504423d84af0a82127c2018e3b0fbe3c647a680f501b63b340438f62854317a4306830b1a6e0a843ea8a350f910a8601d82391d5a176c2e88ea91d6a120c0bc424b8be2193430685ef1ace05dc1a4820d06164b3c03687d5112208e470e8ea109b23ab20cac5f10c9a17bc7098dfb1bda06546f88d6702ee0d24106830b259e37dc03682391c1213643ec419583b60bec34c86b10d6e4bac92b86ed1c060c2c34d8df68027004c363412b9c563d32083c099020e071c9764107821e022c04c803b05ae0b4416a8107028a092c0d28f0708f604ac0ea41078c1a001408783f304ea3af4045809900de0b5c16882d502be065429f81d511ae069c7278107003a496a0cace011c4e01bc0af81db010e017c1308f0317360a840ea88d7032a06a40d38e4f1e123bd424082a326661bb2150c05f0a763c2424082a10d0e0dca150cf09033e03d404392950d9e2c4c11482a305420a944698efb1dea3c2c25087c887e7062c11243738c16183488d8ac3082a0fb477c4117a5da0262087c099007607cc002864d05ae0b542d78293021e0dcc06d80750d0e4a541f98dd125da071c304832b05f6050c08b8db90d3236f21f9c10f0551045e0478eab0346235c08b817686e7043c1f942a789b233aa08bc5e90be218242f7832b02b6050c190820d2821043e04c860b0c12183420a85db0ba2167c2b981171bc23d4c0878ea90b0e092679a841b2655043e069810e822f182430584150b3e174404c80db083e045c20f8425082a182c306846b07da3c9c33a8f22822f15cc6f48dd90b0e3714087c239273248c48f940998132045c253810f084a0a9a087c1170132043c13883730552182c306824901b6375c2338ac31bba1a443508487269637a2243c49d08bd045e24380990bb60a9c08b8de0890f02641f9c2a90bb637821f0c1750a21043e04c8dc1021e0aa613086ea826712040bc410f8c161834161841525f610941544099821e0fcc140860b0c1a0f8404c873102650f8608783f305020f8402a81339cee409409943e185ae496a087c5d1021d08960288122821f0fcc1408e79083e0f8413a8e6705ae0b4424382251cfa0f1c305860d07da043c1bb85950302062c1178e451bea398c01c80f700ea1a5c344422580aa182c3068224890f0a0413a8e671d160a941f98e79083e11fc25383e1010e022c1688e77007a119c73e9089090e126c74a44878bd2198c74384871ce61f2469b80410949121e02f81a124850fce14082c325f50f8614082c301b64bea154c3ed1ced0a9e20a93271e52107c992424980b6) (ReplayFast.packedGroup 6 0x12c422a83dd038e01a482c876d016a207c73d8938816b1d0c7a087b080d701a400b802100160c9c46d882311d223b430a8637208e1db44aa8854804b000c0108653006a12c40a78025018e030c47385370e5101a62cd800280470d7414640178b2a000e00187d11016005c0fe88810b1a002c01083271f2a000c3e880170f9a01ac03388850c2602d41848023211608f411b8fa880470084001800b016a0b9c4238309064e3e543e887cd110a41643b986b50c26202c00b81fd110207e43f985b103e60314034806700460d9444791e70b6617446dc888704be1524146857b0e5608dc11c8ef31f2607747c240b58016000c3e8880b002e07f4440860b03f21fcc2d887cd00d601a405a8361064218b444783650f1e211a05ac02100160c9c7ca80030f9a22144379058802f0084005880b064e3e5400187d1002e02d42c6925f110102d62d7880b00063e54209888520b21db490f9341108e0d543018878802f0084001800b064e3e543e6880b237249b444080b5018a0b6c0118017041201ac3e882c5213e01a482a80671f3601b485a878d05f6163444290590aee184c10c876d2176422c90f85cf033a0be485b8eaf01ea30aa005c00b000609ec445882f1016000c00b802310fa492c010863d00061f44036806b00d216642c98881110a07f410d90a5167a414a3ccc2df1e311e562a28a788e3f029403a402589fe12c42cd80248017002c010427b9dfe008601a81c70f52071c3cc87bb0c2a01a43d184ff038e09ec088806d00d600843ce882d062e1c7c41c88070f2920e6036806920d641bc26a90708e3f185403680670e3e11541ee83e9268e18dc2f182df0eda46b441c48078f9a21b4034806b062e1e8c0368067100e136426b88411f9243c48b3871f08aa458c1f480db10724c34460486d80da01a44678f5320d120b63e6836115611e763e6806b00d21e7418b862d06c20c741d282dd25611e76938879c8f771e8c416889d09f209ec08e87ba90d30364738486198a641ba3d1c93f0f9a20b4430806900d60c5c1b08f95000621f43d1827b09ce37523d1c11d0f4521864308003105e01a4033815f022220b47ca861724e2202a430c93f09ea00d2403c80700da01ac78a82ff09b243da403c069100e41a426c9150905b20b457d80349087210c860482d8f9a0314061859d105a0e74430859310d20da47cb4869800601ac44288bb0fa1201e036806b00d2201a430c59d193d2176313863e905b47342808034900f3c5483a47cd90ba1f342ca886c8f9b21cc036806b100e20b43e690c12142210e2bb90ca8f9b21742cd8f4b0f9920b600b80231ee22172403cc0100d221cc035880706c20c5c41685b30c2621742cd87cd10d2086c82c854524c1201e2d98c010c262174439806b00d2019c7f3882d062e201c43b90470cc2210c7f591430222057c27c88609fd721742739065006921de60091b310ed3f9e42e88730f9a086c2cd85d1249a4972600cff510b921ce42e8fe710ee16544368feb10e6166c3e6880706563d2c8238c0105c2210a7fac59d10e53ec611e8fb09fd7167442e4fe79fce1db43a1885d100e00d425884ff10ba01b403384550b3616541ee87cd10d23d044364fe790ba167490288729b0b0d4c1bd91851b0909ee033827a89330adc24c4fe585ca0b8458d4fe3a16218f485c4dd381ce056498c84d28b4b38d42d243df87be374a7f0c5a122592e0e0468b828d871b0c2154fdf84c6400a7bdc35506913dc62cd820e9ec713c42694f5b8c86181c798c4c3098200ca5cccf3117323fd423a90849ea713648a74f4f809a083a7a4c1a90a813cfe258917496af199c5ab854092cb0c9c3148f3e91a7014c107435191a60d423edc08f0fb5250626b8e42868b06b41a2931c82cf059c4a089649e8315140fe855e9de33bc431a4f3d86f60d4c1a44a9980822262500c837140207ec0fe8a989e5f128c2ee4299810e0a64970426f858a07ec1374f2783e64d024bac35d12ea265a78fc4f5099525d61ae83591e3e0d544b189b112ea24ec4d28f3d0de23cbc7934f3d927640549a24f2f86c6254c1b0836513a218b429186669e4f4c548d784bb1716058474183b713a2146430d865a9e3f0d744dd4d919b220e9278cc617268d3c2e07380089e1308ec51b42c98536037496c823b05913bb61178ec9055e0a2a4aac1fd1dd9048e017801f0245008600b802100ce255277fc63306551cc602d856f0e61059e4a0816692ab048c0af494192aa25dc1b68940919f0e943898715243e4d5c4674ed386c60cd24aac36506c62552767d1af1d4d155698e855502e93b3617081fd21253af617090929d6f193c75acdfd0ae11c1e383842e825f4704287410f821e04ba2ffc4510bb912662fc85f10bfe181424c4eab82f6145208cc119023e00ca5abc0ef16ad36f630c8dbc82d700b40b54a1581922852256c47f095909e613c920e880703a420140a9a4fa02a274ec0d320c10e6616a83989a3b135468e42578ca6095a206c6330819154e2d785529d23020c7fd4e8b81ca0dda176c38d05d905ae00d816a865f06641974a1587064a62206c6110819154e1ac8a1485d30ba42a94e7d81c20dda72ec4310eb939160708f7a8fb3142c3ec405780ae4842721c197215d025613280949c8301541e583f08fab06b472e4655875619420d0c1a10caa)) (q (ReplayFast.packedGroup 6 0x5aa149c3430931064e0c992e282c71924323829502c60a4a0c9c01b0a3e192432286430092012c0c94c4385363712437c05f25350c0606c830085db032417640938586024a150c09705410d361a6886e9567002c6214a3f86c62aca44ec63b0eda487c3a18547113a41f251dc5af0c051ede51d845f01961edc51f43458c0a0d147414d85996213a46764d7f89e20fdc25d820d180a0f9422f4cf3805e117a5f5c1111c352f3e30a8617179d2ac614d8e5a9083185c3098bea82e305c428a482d86b216bc558839882df0d54017801b108220b4129816f019d3356020851299a315247684cc38a562262293c5270cd132fe2d6860b23e9068624781a098a7314c6084c9f95620a32629ccd515a2314c62e412f8bea04ba62dcb0f001d314e12391a706c6482a615c7130749303e0708290980b28ec47343458a460d143334c0381ca0a42600c4e919c9043e1cb810f22a12ede1238638967b2ecc31688a70ecd15a63058569167904be3008523025e09ea5dac35d0a050cbe197912091133b244444bb38722171c8f3454b87ce152a3adc75b0a324122444c22f055e0a322a5c54b07d622225cdc7f31707046455a4b5787d240da59ec4c50c0d2b869348040959f44f490c4ab18e8e0a4254cc54f0231229e3168393114d1f8e32287e294ff16cc8f3431b863607a251fc3b7093628ee25d8a1b9d56040c28a4981924a27da476c0b724d514ce30686430976181a054c5330151222630687f310d9220e1c880ce870f0e1c1c480ce90f31304261845f1ace144a418c535035e1452407c00520e51f4e91a84cc87e312ec1f84797a01a128c35142bf83a20afa3a2c38b00cd1c461c0887887e31834321874486ff0dfc06743cf8ed646bc0b683570f2e14647088605250649d2199c02f1acd0c2619988ed245223b4199896506110e9e17381b3035e0e9c19041ab83560c82184c3f1079e1904199830907e223dc4c043f191da0c24312850d1106203c41888890ce61f4a1e7ca3d176633343398b44861323b419989650c820ccc4768625061238044ec84bb0c1a13ec1fb82a1079e117c28a430987e20c2451d8c0c861323b41998309038e25f21f8c3f1066623b462d8c0f159e28fc50d82c50e22091c66843f1866623b44b283f093b314ac48981ad076d0fc6320833311da2764312860d09f60fdc47383cf023e0fc24ecc64113b129e62978374947728ec5a18ecd1985286e4b28bb493d707ec8a249d99c3a25f249fc60d23e923b64768333199e0f0466248f79c3a046a286c1bf0a1923b649f88ed13b20ccc67c811b11ed276666488ed866627640e383c111da2d0a4ecc333078232fa286c50d0ecd24fe474893f12ab2d1492f8a3c927f0ccc0e384f503ba25f247bc92b11db497c48048e99302071c66448798c5a0c8c43c48e18e821ab43fc48db8fe613320eec4bb03b9233e88a83949177304c62f8363176d22be17092b2915722ac457846b08ce405a457d15908ea406a455d01d22d611bc8ad48a78a4e199a27bc4f713e1204e33388130cc922761ee88919ef22b82447c4bb1c29222e1e783f089ef07fc4ec431d85d60c720dbc15f036e04da16cccf31271070616c82d3038220e427b80ce8fcf20e433247d186f61f9c8404333994e0ccc43d89790fa232923edc1fb0d160b144f5400380061f6a443c003170522160018f5a9103000c798487d8006361202bc00300ad046600181188fab000c3ea487980062e6a43bc00311211d9e001876690e7000c94b42bf80060afa04fc003013d21be001930090db000c602485b800637aa42ac003248d211e001915e8663000c19848418006472a41fc003143520e60018a7e8567000c159482f80064afa22dc00308b50bae00182ea85df000c177482d80064632414c0031fe5208e0018de6903f000c74a47c980061f22405c003107d201e0018da68397000c0e542cf80060b3a402c00323ed033e00180ce8067000c01947f3800646aa3f5c62d071640a403387e7a48219923f1c7e90db91f4600185231806116a3e6c52320511eee00191688f5315746db874886670ccc4bc47a38a463a0c95a8512866732941998ca7000618942918ee108b50cce6038ca512f20ccc0e68ca6866725e46578c55195a329c43d86410a461e8c8d287a90fd232ac5d78ac905ca0d8c82c824706651ec6270880501410cce199876c8f53000c316845a8f47000c77085230bd2116a3cecd7f0a251e3e0fe854505be444c73f42b784be45c415b86648d871b0c774478d8d1607ec16286c38d861d22395c4e70e530c9c8e646f383ae394a209c51915310c2631284f306110f0629184f516f21502184c0030a463b845ab827b8a46198a0eece83037e0a82063c41b220903161e086f2818704449a340b5a2ca43dc2bb917280db0d642814035846e3632001c003006901ae3f493028007074c001406984724172033c357229100961b08bfc80434a1c3438506802f16c4950400b86c622bc8d340038016000c27f8034801700d4012802100160c9c3f580170fce01a43f190590eda1d0c2a2800300da019c258845507ba156a012c0250042002c19388ab00d6184c05a803480d7009400b88a6804b00d4012806900060084005832700da019c258845507ba01ac30f80b51052238447b8f41208e1d2442d86c5208502d6001806d00ce) (q (ReplayFast.packedGroup 6 0x252c08e8bcd0c2a2f544738e1b09ce0f741718be08017004c1b383c11272185c31b876d243e1dd4364876b0df61c1416f934702220d8c10f8633001603ec4ca400b8b5a182c52d800a878332144b98a2718d90d9e1b38013043e24e430b86370eda487c3ba86c90ed61bec382800b158a36fc51943678026087c1e04363843e004c49c8363038e2704936892086c7004c10f893906c60d9c1e0c11b13710d9e97a86170c6e1dd4364876d0e0a487c47b8b0086c7004c64a8013043e2b149368938843f004c10f899506c6185c31b876d243e004c49c8efd0222087c7a889ae86c7087c00989b8843f071c0098cff00260d8c30b8637112216bc3ba86c90eda1c141ae8939043e0d8c00986170c6e34f46b283cf18790d8e0e38013191d087e10f92f4860b07cc97a42e58a9216d495742938b5e3c3a10fc1f320b504a62fc917105261992031cb3f09d22d32009c1290026018c10f81dd038e0b9449784e912550b961f48abf11dd087e5a88cf5168a2d5c4994183980e13a460b41298306018c00981290b36080e4bc84e91315060e03180130252060c30b86370eda487c77e81110c6603ea0c1c6170c6e1db490f8efd0222263c27388e7135104a62db801300c604a40e385ad0c16296c2c686170c6e1db4382818315b63ddc60d41838b5a182c52d82df09ce37bc2cd84b91eea314c2748d24825318cc59040439f963f4c2d08fb48027004c02180630b1a166c30b86370ee61ad44c98903021e23fa009c1c70025045606d8074821f262c4c983fb12f1004e0098043131d004e009804316a1004e03180430b3616dc2ab863318b60d5c0098c1a8087018c08781c70b36010c30b86370ee61ad4495858d0229047e76d8f5109760fdc08f83e717361edc82283c10b1a18c208ac92f126e371447d410f808624cc02180630b6e18cc5ab800f18b622441ab85b88087018c30b86370eda487c3198efd0222010c07dc8ef06561d2a021c0fb0c2e16dc31b80630b3616344bf89b70a9215641ee899d0c2e18dc3b986b5043e152497a876d243e3bf402182df0ed61bec359812907f60ffc2be842d043621a43c9886e81f716dc031855700262d5c3198c5b06ae043c6164013a5ea185c31b876d243e3bf402182df0ed61bec3828bb706c63b4c31c8dd5060a03ec0ed820300260452087cb570c66316c30b86370eda487c77e81110762060c58b4063821e018c0eec92d038e2d42031c06319f6071c4c841b7980232a2094c36702520c12087c6170c6e1db490f810f036e07740e38649097e071c69141dd8c2e18dc3b6921f03ba2bf45338dbf16e9077630b854707be46da0dbc6330656185c31b876d243e06dc0e38cc9097e13d424c41b7821e16dc0db81dd07be4bd45ba41dd8c2e0cec68b41b7823628fc0db8a91176e2cb20dbc6170c6e1dac37d876d243e4bd40db8bb706c637544f141b793aa36fc50f410f8c660cac30686170c6e1db490f810f09ce06dc0ee8c2505ca126425fc111150912666f584d3089a1d2a172c4e70c2e18dc3b687430ed639ec03185e7164e0f7417284e909a62afc59141dd8c660cac0878ab5036f139c30b811d038e37bc26984bf07ba06dc73d844d1575043e319832b0c1a126427a81c7184a227408781dd1355227630b86370eda1d0c3b585e7113a0b9449344998b6e25b44da85b712da185c31b876d243e0b8c24c893292db22444b68f911ab925b608e896c8c9313d430b86370eda1d0c73d806307ba134c1fb8abf168613a43244d239ea226aa664c4f50c2e18dc3b6874305c622741ee84d307ee2afc9128b42964f185c31b876d0e861dac03185e705ca2c9a55dcd2309d2332255ac9b500c624ca51fc6170c6e1db42a382e3113a0f743c484b91b062caa4b6c617113a0b8c5b483dd1c3524a6321862b06870d0c30348ff8a9238223a5cdd31bd516de3a589690e9625b451f85b70c2e18dc3b6921f0c6613d42cd892912ce12f419588ff156a2ccc6df8aba956b13a42c6840f22ca0fec4b845b792d216dc30b86370eda163449484b91eea25c2494d21f156a04444944a3f947e1d2c4b44deb89ea13340af84bf037e04da51fc96d0e9628fa2f3c5470ab63edc2f345b78c1a30942db4abf89ea132c25e8f3f177a16543bf4a3f8c2e13d451f811109a60f7473d896e947f185c31b876d243e24a677e892892db25b43a5c1c718ce185c51f91a30e963c5a51fca3f0c2e18d408e863307621db43828c7f162e05840b68bff05ca0ce41238b21157d2c5e25d8f59076d28fe30b86350eda1d0c51f8c59244a322a51fce050e9740dc1ee874320fa2d5c64541f797822c5c92f8a0680c7185c31b876d243e3bf497a876b0df60b7c03180430c6e1db43aa85471b8639ec0fb93af01f20f143a58e5e8b6f0b7c2db400ba0f2002c6ea8dbf147d002e4f3800b1445379e0fe90789bab185c83c908b046e486a6e2c54904360fec2be4db78d02177c2ee4da78d0208cc2ef8e2896430d74559c59b18b52ac611d8ab0950b3bf449a4827904e27bc0fd8a848ff3091c2da87f891ef41fc55945b996562edc54745b785ca2c821ffc5490b6e0ffc2bc421f8a9216e410f48918c823872324d22516c115663b6921f0ed63de488944999ffa0f742ac889082df009c0b743a787120e9a1a2c64511ed02560698094868717e41a2416b805e) (ReplayFast.packedGroup 6 0x26e44db8d9b133905ce0b982e2841b16b42b880a11066060c2cd825507ce0fac79084f51736168c30180a106be060c031840d0c6a1dcc35a817103e30f3c4d7417185ce13d425d82e3041a05c41a081f1045607448dd43b9881a0f044b9418380c6060c101c3b9131d060e20682030142182c2fd86370eea1b2461285fd0d9a4b342cd81828d9b166c63145fd8b3636122fdc40d0c6a1dcc35a859b132a264c4cc89791b36262a101c98f0406018c1dcc3671319080e2cd80a10b5a080c05083b90b5a182c1b0898d106638c41af833d0a261464948899887730ee405085ad040715c4300854d1cae080c2fd43b98b5a0284031860b1066103410183b90c6a1dcc35a898d1c620d7c17385fb0bee052c10a8995133236f44c945fb969a26621dcc3b924a6028c764822f055e2e3a1dcc40d014216b412a89030e960b0c738896886330e7c55f8fa08143166c0e280a0815f0c8c3eb40a180c602840e980af0bf6215209fcc0511ce0fdc1e587b6815f0c64057860b0b5a0ee46448aaf13ae04fa057c633001e018c2fe858d015d195625d8c3c8bfb0284031831903a6139c6298e49180a26a22fdc8a50f490c6631980a103a64712050c1c501410bf6319800e8143018c05085fd0646182c2d686cd0ae217ec17e865506311b361dc8aaf1b5e32322fec1d3131d0ae628a83070a2102862c68633176e018c05085b106b20a3414a80af0d4640343cb82b90352201a057c0af064616c41ac828d0fae308c3e385fc815f16c41ac8295015e17d43668e8b1c720dda050cc1700c6028442a81d300522222050c0a11c9206f42d681d306b622644d4435b8a6a354c79740a18c66018c0508c1706b637ec00740a180c602842d88359051a0c8c45c87d704bb0de42fe40a18c66018c60b8719117209742d681d30a0a22240508b8f9926245a444c1bd17660e04806879710aa08bc29791bf13f91c661a983790779095691d8b8e815f23ac12a85b106a60de41738889015e1c62629c353206530f615088fe98470d6473e8294982f0c8c0314bb786b62aca08fc5b10c1647843198b9280c7018c08f835b176d300650a825a976f18cc5594063980225142c68c01117208c42d6800b0c16018c2a9828f1206264c8ef821b08c1018e5db80630b1a300490e8903187a245a031cc010b36018a5dbcc011172002c5db8553051e1634005890305aa08c43a5815b22452ede2c68c01243a18d43b6921f176e240a600c00b182e300435b89a8982f305c60089331236308c30b894a984718dc9108c22987b4c1c6df4c239b7e252a60bc9091803074c0054be5a18e3f3c11e913097b7182c8d44bcd835e033a5ded0bd21da08dc8934bb7925a245c6df8944974b0564891415f82be069409b41ab835648b25c9c59b001d2e3e6c58e392631028605091530f612d36706876b235e26344ca89932446143a2b4c5691c352cfe2e7824a965b216c4424b278c0e07c43f948838726220a562d1e30a5e0b6c060809e892f125c24a8668957f0e7c7d682371f7d09ae135919f23ad23864708ee89253190476282b68b930e0c2e448ef897604bc49445b79f8223bc2db4ab588220f6a550c947195d2a163278eb70ae2023442d421399e6359a03dc07b0426199251fc1a70729229627488a4944f15142bd49cb9396301211ac0cd0469287e0d287fc9243289c50f8920821f043c8a74a27a2ee3f54210917a943f109c20c8fd693c740044f19179083a45da4f1c419084645fa1eac3d523b24a924eac0cd1fa125c62a28579104a15721edc5f70bea0f6a32cc61d0cb2383c3c1496d904a37a24a3c3e31a11249e61192c306ca0da45c749219fb6106c8c048ffa51214423c5c6430f15010e0218f4291f715bc2cf48f7883643623c9c8f70f26106c212917e91ef45e47ea841f22ed23be212841f22752276985928f17b11f1e2d6854f0ae11e4e7eb84171fb116862d087c68cf31e4c7d3442d8cf210b2434d10b220e105c887483d803e103a3e3d16525523f3a3c9d0f1083e43d23a5c74b0f8e3e9411d90b88e9743ac7d890a68e0f3e9486f841f21b51ace1f6824a8c93430420f90c48c730e0c04f40438c7208ec0214639a22e3f848994073859a4e5c03945b9a25644a420d8fba818f031c2dc463184e23a222f3cfa11f46105c7cf45b98b723eba2d2c5a51dd116e67d584171f59031e0638425083e440a063c0c7221116de7de84171f7d12fe71584bf22963f322d0c5a11f9a10747e445a188424a2a2acc77b1d1a42aa216c42d22b912fe41e84171f8d1266066930e885b3f3c20d916487ff1b44121412187d6048470d43cf92fa225c4d9899b1b3626b21e0c97712ce25ac6cd89708763134c2588bbd1e7e3d249194367914e18b43e6852304f61e7424e845f0f4600bc0ba43638c5a09ea171c4bb162e0f2c28a421f8c2a428a009c3091695002e005801312a2047e08f801300162f6c5138bc4823f002c5f280138026047c00589448027071c00941f78c862ed208fc013001607dc0e3863309ea047c4a441f783ee002c5e081f70016004c4a68a2717ad07de009800b03ee13d40e3821f0c2a251a10fce7b07ba0fdc4a440fba6822e4a009c00b00262efc4a58bd516ae04741d88b1702c205b48d08bcd0c2a18d43b6870512962efc5d28b1b172a1c1c95b8be911222a82009c00b177e)))) (q (q (ReplayFast.packedGroup 6 0x49dc26f848b263e08a2034c069137a271c11b8abf09b23e0a4e3cfa109b23e024dec39f047a08ec7f64993834e06a448940699326136482a80691f0926de5028a1284d70b1413545d3a4022e5c85543318ba60cc24d3d1e3212d26760f3868105151fce05c8a20899f1fcc2674993957e42d24c5ce230bbe48024c0d0191eca106c80b4977a07a3dcc20d903a92e71dec746866292df103c8b243cf879e42fa4b0d30705f12576878848b21f123ce048808f0fde010c47946d39c161b4c148495ba2c21044746900484af146412b49578b623b241178ebb0172327a2a7c5b10a9e08142b84951981e327a49fc4f517361fcc1f384ca927b41cc232853692371dec77b840f07a6143a48cc61b1a0e1e146cd44fd8976190c30684fd1e21083625d83f70fa60f9c175820c863b01340a4831c905b077c416490983fa07ec54348ef8612318245cc981124a07ec54648b3927207fc4f3431b8c52182418d831684af095c32d48a58f2e14bc806488989e6484a1bcc2e706f24bfa41fc80705210e1e86990d5083e179a0b7c38702dd20be25d88fe904f155c413482da24a3b1c2ee47cd839e20b2115c22b14911ed64178f388f4f00c472a47a5838a04ba38cc55708db082c2fe44138c66167a1d8c7a50c6d0d0e1cc87a70aa5096e49281ee84ab13c412d420390ae3b3c3a0412f825e030c0f981ee825f04bc49e892d1266183406181f3228a24dc4778930825f184406181f3240a46dc3b685470e86487c49c89510ac63e2c1ee8111132a386c4d740c3818604844da80c30242080c444899113560d9c4e089c5240a04bc3b591af082626444d584bb0c8618343da8d07137e0ba42a88b82840717f409080c312dd04be3b591af0eda1c1449a8961085e44040b08d991355030e12a80c31112080c1c58645076218b4097889723ce26bc38c86370b66151c2368dba84ab030c4448203131e1f344c642039112030c17383c1040609541a18719935e225c73d434382d224fc4e789c7240a18bc3b68df10a65095693683dd07c633e448c891b0d822452101c93d126624c490284bb0eda1d0c10181690ab624dc2a1862f0a65080e1ee83e31e1a24aa061c889114a030c320862d04060d0c12a89a9137204fc273863b1e361db40888743107d09561b38897135e18dc73d85470e31080e06182031111030e45285fd116622e412a80c3121224fe4d38e7a921309444e7425592ba09544af48b98bfa2294459897712e6255c30880c31cf522ce4b4899904a2256a452c92d12660954498412f8c1a04ba1a1c60d12ba257c097c4bb025e0d0a061c3dd07c6030c4de89a917d64d6a061c2e1114a25f444b80c31ec5229625d83f71c363c342738111186e25ea444c5fd0015152e2a58b5090db0b9c299485b87c6311a41fcf7d1c3507b61f18caa825307b409448378c8224fa2aac51f0aa91d9e0df8766855737e48e241a185560682416c2d5105920ce0a68dd2905f106c79545fd838a17f20e1c1c3107d1f0e828866287730ee452e47a786f6094c81688070b8a125c3b245fd83a617f43d381d312651e9e92f89088f4b39ec38cc76d0ed60f7443f46cd9b5a3bac11e8e848bfb074c09089b48a6b37fc29a45fb86f202ba2d1cee912710ec61d889088a9b48143b68743250a24e21e0c3c11205152e81b893288b73c047ee43cf9f3a106c86043c1a4be24b21dcd25f16d10ec692f893285fb054c269425b87ee0ec2115ccfb24be2d4210fc8371695061e98290768307182c3218edb09760fdc174854a82d7190c76d84bb10d904862c680638b36018a07fc3e707d63b6c175816b10b614ca031c2fd0c8203fc5da80628143478c0014063830e060c07f806305fa18b43198ab3024202842d688b3176618b41158ac517b220ba090c16b1db6048442d8a850a660f9c1754187830633bc0c180ff023618cc17e80630c5a380492c91c516a2141430585ad1c622ecc12d821f030e198467f8a4923f6437210fc2fd00c6479c2d981830c66471431d876d0eaa03fc08d8cff19fa329c2a4821f0b4e309c1238ae685fb0bf407f4183838e03fa0b8cee10a46116a07fc183077222cc2d680ff0f8e15c42a683c081ff060c0318171077203fc45983410772060c09f89a88773018c0b883670f5a2cf21a0c3eb07ce131431686410c160bac2b286068457032c1c991d1204d083630586071532133207fc62d0c160b9c7d9838b2052479c1d384a30a5e12ec07f8533208a2cb42a683eb023105c60b8820d0b3625fc274899c83e3349c6664171841a139c0f8818302e204fc4d9417180c6060c1a087c302e226ca0f8c063240a1dcc35a81830b36083427381f10f4e04fc1fb81718c1616b471883eb07ce05cc5cd8ae110b605c2106c20d137a08340c1859b04560d0420686350ee61ad44e783cf07ce1edc7a8422b830608ac1a0c5ad0ae2180478f422b881a18d43b986b50b3607c40c183e715c20fac2d686450c06018c76d817310b605c4019420d841a103431a87730d6a166c115420d8306083420686350ee61ad42cd860b184a07c412ac4f5027d0836050840d0c6a1dcc35a81830b360ee4790820d0a9e153412a8341078326a408cc1191c350d0631a876d0e0a0fac42d89a9126637f40b98161085e257a12ac54d0a9e18047908b82841b166c20686350ee61ad4106822b92fe) (q (ReplayFast.packedGroup 6 0x107446482169147473424a817c90c7131c28287598b320fb2380c21708421c02275c4c700b21d62263c86321ea22cc87b84c709d60384211842921de3e9c02c807e89d704744bf44c7916643dc43190f5098e43bc1fb88a321e2115409d84ea9147119c8f590f289d722cc26390ef082a43dc43190f5114643c42208fa709d64b62451c4c721de105445990f710c643d437684ac898f105445990f701c2131c22684351f4e43c445d90071146231a45dc8bb119313643d448bb9d3a13ae346869d09d507560d4817d019e17240ea48b3899243bc43190f501c20474439c8c70f0d218e43190ef10e643cc070811d118e223e237900690e7038424884b716b6218c27383f70785218e22280e11cba43c426490f700b23a5c74c913d0fe6425c43990f921e613541448791200e0eb4380c07f1f4d0eb62108284861b108426c8285861a3a7213ec26104ca09a48728a13214106c61d08fa701b6021474b8e9904fa0eb464490ed21ce218c14e90e50362448c2b7827884fb01540708701214235b4142827d21ce448c7ff90e49103051482f487d88d60f2c879413b89b204ec82f482788ea43ba40dc47521e9038607790f501c2401c3c980ef21ea02ec23a904b21dd1ea609c905e8f2711ac879478788ea401a3b7c46721e51d6e2e790fa826304c4846474588de43ca1f9c62521562324332426b9a1a1a2a115c22b07e6319c5248261131e046c67f8c1b07b22d42033c35705ce05b403391e506c2091413543f387e62d4232bcf450d150fce4c78cef0c8632fc67d822b03fe09844c7811b19fe3af460d422b84562b6c6778643131e3894680876f0eda487c1f98c1b16a215ec9a043f399de263c97487a5177e33ec09081f325ea2d42115c98f0cae3404677875b04561d140338d0306c24a4428c8e1107e6206a115cc1b0cae1dbc115876c8edf340431b861519c508ae90f8d0116a24d040f9812104551d6e32b800b1a011c9e92f8a1c8db318a495e465795b6263c712864319dd149e3ad8656815348bc44040078152001a1c7c6451ed648da12bc9c91abe2e1412b8d4d06c2149c625876f19362ff4033860517e638541b48d7484af35341c7852718960d5c32291111ad2438c3c38d7504ae343c36c878284af149c6258d4d1a1e095c39347878a4e312c6a6888f1a1d149e1c78b0d170a1dbc64d8a7707b235c21c7c5af13920d746878aaf1a990a461c7852684a7094c148476f939207346af4129923a2ecc0948797201a0adc03d83210366078440385528e970d9413546b38d660c22034c0690e951cf668e87210d3a13ba011c5af00451c7693f873c8e0f4504342911f0ede2a5a342ca73223e2c1a303c6410c8a01fc05d86850f1510ae0f9812087c316348a943798c520c941bc92128607187418192c12419093610d8dbf058a48aa10bcb41042e315c215824d17621a8c2d983810c5a0f8465a8cb70a9228e430387d710fa2b2c3a78c088c0f085c62b824d06462ec2126c24d1972085c62b83050bf915ee0f985fc86db0db45b3449d8b5a2f6a10bc2171966127465d86410af62b2c651801712f515ee65b857b181228e41ecc2c507b115ee10b8cb30b5a182c52d897a893b194c215c21719660934007897a849b085c2cc8cb2842f085c0fe8a38842f085c60483e1196a15143d44217865a0f842ab830919764a0465a8545196e16d451c81fd0aba23842d289710e821d241228ca10d4a1af438e872505ca15ec97586911762086410b88eb049a315c162826f1d3a090a202c2e71ef50f8651c8b410b1a32cc65b854703fa0c2465d8b3b0b2632e21ecc1f90856101490a43d78e0e498c214841d1f410cbe7cd90b5084242e2164c0e71b0d09de3c38b2e8413081c102803282a7166c2d681530ae248ec6c585dc82a719b433885dc813b1a4c3208653012216b4305902504120f2c1ec83d70b3615c404e859903e6126c94792590a1614ac29181f704c2309458791e1101609dc1f08bb30c5a3afc30382dd05920cbc0a98e1b238a25d431d876d243e0bcc496432f85f60c5c0a4813b027e47148a89041065e4252164d1e70b9e1a4c5d98ebf093a0c5c0a2813f238a3f3c8b6913121ee0b248ae449d829e056c70d824b194d0f860058974813b16b42b88827040a166c10483d7005e409c33486670082173c24e91710ba2183c98581f7013a002405b83e0813b16b42cc87930656002c020859b204a027425f88ba8f270d644a8409d8b5a15c42c68509008207cc2cc859b204a1e4c04e8901116627bc11d8cd7168e304465a91372272135477849ef9166086c4a148b3a1fa43fc23a90ed20120cac0e787468413082422f4827a47a4964104d269093a19a204ecfd5003e00c42d68571104e19a410485cf093a3f64985847503ee0272413c5ad0b3215c42cd800f104e027604e8f66904f11e47ea4221853608dc7bf41d983b208dc621829b0441088e0ec8c43046e088a391c82713de2ce40fc8ac08ba731042e943b995ba46445a9417194c218bc08e81c702e21b1c0e383b882e305c427388e7077105c616c855711660f7c45c872302e22802459c93924be22ca16cc1ef05b129863d2800a89ef242427b4a219a9a2f7410d8a629427071c08d8e4c940b07fc53049e78a8a15f24ebc0b9016e0e522c1c5831d19273e6c28d14938f166418449bda52a) (ReplayFast.packedGroup 6 0x35b4722908d032e034406d80dd1f4e439c0ac8275050243dc87290a109b200040ed801481a3065c028902f01ea04cc06886b08267065c2538051205e03d400b90f321e212140328089162608a426c90f921ee06a40ac8fa70cf200e403a81b1044a1a1a098c0170edd048e3e587910ca1040622790f68163176c2e781d480d743bc00b806a812b20c42964017812a048c04a90f501620254440847f012a041400b90ef02023e9c96c8687252a4c4406d805f01c208a487c853b0fb221dc8468297010a065c970410580a240bc07a88808203056404a40b1a1e210fc33a40a58452137c35c87251005005e00b900701ae025424884431b65005e04a844900aa038492d8d6d07963a641f780171c8102560288095200e04cc02480b1014a43bc21b813a816302c487c90f721e213540998051205e04e484680f7020243bc08290f5026206ea099c0b121f2025480390f708ae3a5c74c8fa70266054406c90f521ce409442590f1084205940c785d882cb135474580c30e7a43ba058c30721de0296028902f0272423407b90f71cbe1a9c0588165014a065c2bf905f032305047d34139827243e40c5c50b251d04e604a9007030202548038457027243d414781519f4e036c0994139834604e402888e71d32038404a900702a2496c27087470036030c0ba899706aa31220a8c095029b06048034139832243e424890f723da47aca0b90ef21e20efc20c8736812b43dc04881511f4e04e487884211d3a02540a88457029a43e4285836f01ad04e622b8151029a43e47d383d10d2e04e20a8c15107a219f40a8817f103643ba0bfc0e1069d0546028815121de041406b4151a1e243dc0a0905f09b2106437680d7242e12343ad414d9f4e034c099d0f721e601448178fa70072053409990f4829b01448178fa700720384248814d096e105403a868724ee413c87b90ef1a3a4094878414d89223e9c82590f700a240bc01c90ef084e01d434392771a3a0544878413b87961afc8f54131883a1a5c87840d7a1ea209c87a879301ae0f2409890f721ea0144817803f027643e424081791f4e47ac02784370d7d04ee06b8697079203840a6813981223a742e08095812a423206bc13121ea035c028902f007e11ac87983cb24d243d4878847f21ee107487c817909563e9c39689bd0282417a098d0f5104e04c4070844b263104c687a80d71f4e11d487781311d3a1a4423586a121e604e4a1990f0827310cc33a4131a1ea19e434b8792812b014481780f70d0e1a2405892f9012a0592091c491089e36ca04ac0e10336066487c90ed093620a43e48094822b03843ae9097119904161e5804f088e1172080cd1d251a397a035c76f21e90146028813b21de041403590f1092604048ee806b21e204ec08a805107a6132c091410189620402082c86321e9040e23390f480d704ec877811521ee014420c806b0996041409c905f09b2426439a9277252a26f46508e4321f204c4879406b80d643d41fc81010272417c081853d12b9040e028811521ee04ec877841909b2200c39091db0d3a390c277908d0186040c254406b827601ac877413b827643d40c590f1022a43dc91d8fa7084204ec87a923b1f4e01447459007031643c474e868d0d3a045487b90990f5104ee0c590f102763e9c08a90f7083a05fc45d9006827743c408a90f7083a04ec0ddc44d042d062e0c5906321e9062e0bf900708d6062a0bfc0e100a2231a08ac11502fe43d403590ef099201ac877805101c20ddc55b887d200d05fe29f8100822b13fc080406b90c6014674c8e97022a401c070805100d505361a78fa6812b439404a90e6822b053408a90ef020205fc0dd81cd211a1ea40cb827d0a7a14fc87c90f712821c74358427d9f4e034c02f808321ea09f4112847f08fa43c487984350ce909f687a8fa70d0e11ac74e90f3082a19d433c4225832e4a5405886cf0d3239b414b836b05f60cb41ca90ec83ab43ec14f90e6822b040408a90f708ea14fc87a4115822a1ea20c8c50b0785045608a84d921e2040423a846f21ea43cc0a8c4b10ce9045608081510e420454878846f031740948794151a3b6390c0bf908c822b338468e90f50a7a43e2080c101022a13ac20a8151200e11442ed8fa721ce09f437541518202064408a4101822a131c0808123205504060a89007098e062c080811502a2401c0c8c0510f963a5c74c819082030404112415182a21d14877418ba1e60454275841501c2417c227843b08a243dc8788fa709b2062c142878683170544877846f0316401a0a8c4eb088a0452096c4a3019d04560ea90ef21ea13ac09c905f022a11fc096411583aa43bc0a890f709d6045426c812d886a43c208ac1d521de0164263812d21e204540cb908d02fe23e2096c1d521de10d4275411582a243dc87a84eb082a00040088687029a04547d34011a4ee4a5420080110259075687a81d521f212040a890f70272417c26b819f0a36053439c8fa726224b620eac14d01c2131c275815107ba43d422a8701093e224c09181d50efd218e07088728f0f231c803470183161e1a275c15121ee131c8e284eb21de473438088a321ea119c879849b02f91c0687c90f709d643bc0a681391f4e417c21384d7042d13ae070805909d643c443190f7116643e426a87009167218c26390f7238a13ac87888a321ea))) (q (ReplayFast.packedGroup 6 0xc5c208800b097e261a068c0030ade166c78585d11096034c888827f175603dc08280d10cc9041607b80030ade166c785884b01a6444413f893c81ef14ec001856f0b363c2c2c685990a46246c1fb8b93049625e2069c51d0b2211d420540d18bf218c413f90731756368c0e3835106bd000e2cc8002803718647f74003800604140e3854109ea04844cb400381ee074c0df81d1038e163429d80d10b96128c0088003019e0af4090801b24b21e2c888835f02123cb200dc58d0b960acc00185ad0c160a2c6128e7d24b615c400d8f2d02ea37f2068c1210b1a095c0e981050b5a166c2ee853b01ee06fc0e881c70c16034471885211046034c8fe8bab24ce0d7c1579259021347fc33d833f132e460c1fb83e71705034e0df81d10b5a0b444058887003200ac76d83ef1d69034616185190c1614dc2328c2501a2034c68f89191aa9034e0698d3881a3085c0688cde81ef04140e981bf03a216342d681090a76148c089859b0ef6048c33291e70bea002c6db832b02a6095c2d0800100f203dc5214123820a16b40e881bf0212148c08985dd0a4a071c3d687c8822720e409088c48213071c09081090cce198c5ec87bf057d04260e98121020a06fc0e8858d0b5a17d431685711b6e0cac16481090ba220e489187ee821316b430585dd0cd239946128e68820b071c090853d0a7e04145bc8996820b071c09089b0820714f42578cd510f21442080c90f01620c6207bc239108503d654089ed13a607fc50640f3940229d458481f9170103863838e6e81b719342f891e481af0c540f440d584360002069cd77193a2a5462740d198be2a5460940b1934a0fec4c340a78bae1d42052cfd3047644ca03cc8191fa501b6320806c80eb0b542d7835907021e5c806862d176606a4094883e80d710d491f4065884e10a48598531216d014e4fa81fb151501465368c911ac62c0c61f83d916f501264f48a7b144a1c1c70f89fe802f08cc31591d480030194877800100a610c487a801721e611ac803805500923e9c20a8051205e00e406d80750d121aa47228763211901960298001002e43cc233843b21e9014e03590f5000201948ee801f00a643bc00b90f31d2e3a642378123200d01ae00b90f300a63cea032c05321de000400b90f30926040a029c051205e01247d3803900020f2483191dd21ea11ec029817921ed014e00083c923ba0ed491f8105028a000424f90f900923e9c83190f501b643ec23d857300a240bc01c805f002e43cc044905f033e019402990e7053e0684244886f158e43b4329912305f612646d5856f00b6049c0f1406580923e9c06d90fb002e43cc04490e51e860a942df91d280a743ec000849f21f201247d380db0ae6017c00b90f30112038402981a121d9014e06580cd07662eac18f827304ea469436990cf13a90126000817f00d648ec877801721e6000421e86e5111d000600081411f4e01248788421014a43da024c051205e00e406880b10092005c87990f1078e01940448e971d320a1465080a7200e1c9435481810d22423403c8bf701ee0364337811321ce07d438190a100a61b8a068c0d10002050433c40d1a1ea000406880db0321034600b90f3009243c465087250d220004028902f17ee0642058c0490002005c87990f101c205047d3814521ee0eb4210900719421c8434e84ed0e8e030a024d0f100a2012405290f709aa43e406880b121ea0dbc473898e8163012405840d1a1e2029487b84d521f2012429e90f50163005c879846721de11ac73e9006814b05140004049800205140248fa721e2014487b842109aa43e4052801b02be071c06891bf0161034600c8001034a0344069900721ea015409890ee814b43c487b84d521f201247d380a5038e43c487b84210002069406a91c900020424028902f0072069400b90f321e20f1c0328089237e0344803808b0302034c84690f501ee036c098807521de1a1c1e6866b03ae00ca06ad0f705564734451852d01ae053447f40a5809243c400081a5002e03548e481371c8e03cc28a90f709aa43e47d3842100a240bc01c80a481ab00040d2804921e243dc26a90f9038e3e9c2108051205e00e400b90f3078e01940448135016246fc06890070116060484680f701a643d422a80db079a01d4379803281a7354c1c882ce81a300040d2801721e643c41e3848501c2035c74e84951aa61a1c41486610d963d0c22c40b1a1e243dc26a90f900020694058900701ae0dbc6a989fd17660b3a058c05121e243dc26a90f900923e9c210902f0072005c0c0908d0a2a03dc052c36f21ea036c38d404982820002008c4a30d290006028902f20be03d400b90f321e21214070800121ea02c4877846f200e00447d38f47014a43e408a804909b20402024c04510061c8439291db0d221c7c589401180a240bc07a801721e612140248e4502b2423487b81970832136472f80110d4d02c682f800121ea43c407080d1200e034c7d38447022a43e40cf80b101aa362c87341158a7a425a058c0d31f4e056487b84d900a240bc07a801721e6121404480b081a7005c87980d3061a43da069c0d300a240bc07a801721e6121404480e1088614fc84b811521f2067c058c0b11ca1034682f800121ea3a5c74c875f1d150006028902f01ea005c87990f1078e019404480e108d6119c80390ef00aa) (q (ReplayFast.packedGroup 6 0x7c6082813104190796082813109ce07940f88ce5041b030c4ca899903e6421a0f8c00302090796321860d1db6239c25d83f7027e01641ee83e507d2030c0b9803300ae0794307899f025e39ec0b581691a65041608289a9020a08ac27386431db6239c1fb811107ba09ec0f881230f3246842f08abb024208340f9860f12c109ee11583f707ba12ec4738edb0c8618341f283e9027e26e40618173136a015c3078e7a820b08ac273839b0456139c13d81f1023a134c1ee88971cf6041455d427b84562d5c81b8d3d112e0f7473d8d3a84eb4d1404c42739072033c33282b10bb909ae6cf8fcc84bb189453c42538ba2480415883f284530b7c92a836924f208dc18142258b5e082a110d341013108668ce845e842715146f381fd1e0907de0998ee883eb0b140fd865683c709ac8eb41db864a03f20ebc7a7081d07563a181fd0da907468688a04837f190c1c741bb8a1226720d8c49b008100fe01c803e822b03bc08a41ab8c8615a20b5c60d02d5069e2e789a70cc5069651e81c71201068e2cc88e8834324044f881a303e6068452141a39482290c090830911d229142a38611240a46dc73d876d0ed60f7451b860d13e213dc43f85af14b6285a0d0c1ef11d2000c51e402180760084110419b838e0d120bad2bb17cd047e2cc811f038a26ea08fc58d02ea184c091819b06c2047c4a582b50d06486a0cdc19b0fae07140ab82b506b2118428141979de202620bac12317c60c140904123831e2dec0bf819702461e940ba419793f2063c5bd8b77024605fc3d28b75026a17f410282071636086c0cb881d0ade056c0a784cf16a1048e0c78b7b026a05fc0e28123064617f43e68b750fae081412e418f93f216745a28593031e2dda0cdc5090bd60e620cbc7d71c4600020c7c599031d05fe115817f16ee05d40cb8b7b02fe2ddc0b88932832f05fc2c98b76832316d449c417f83222dec00581350ae606440bf8b7b23de1db43aa8b7d166e24e42a485b50b4e44348d9824501320d8420241918b3a2d142cc89f9031f2dd45af85451fee1d0435286230456259458d417f82fe08aa0c0c393101505fe09a8891126505e63248f9c82eb16345ba4135826a2ddc0bc859316f504d60bc8b7b0b3224e45ba813502ea026209aca8f048e155c2a4817916f627e41ef868b0f1a23843a08b370b6616d437d86a516fa04d43518b1a82f324cc0bf8b7702f20604320817f16ee184c54789390236152431b80990eda1dd412387550d92169c2d98cbf166e002c8f3836123ae27e20c0c9330c6605fc5bb8b9302f305e45ba417f8b1a2dd4530858d16ea2a3c4fc83df02fe380c3498b3707160b1404c86c3127105fe2c689f9151e2dd42a68b7c82eb046c49941238246380c5bb817507ba0f8c2a58b44824724e42a38b7b02462df20bcc3df228905d60b48b7a82cb0d54168825282a30fdc6858e1a826b4abc9328b668133026409a859b187104d604c859d187e1c9c595413383e6030a04cc22b026a059461f842b02ca30fc0bc813500c602644af889102ca003c09a40999656059461f8c0d143a0544099817918762ab46d18099058a2ffc0998851037a071442a8175105e30b204cc6130c6a1db490f8aad1fd217942f182f90ed61ccc3b986b526b20bec427823f048608640388c2707f6138c2bc84e5091e067c04c41798b1a04d2099c165187e054409a8b950c2e18d43b6921f026604820b2c5990269054609a81510b3230fa0a8cc0d09d2309a09dc1fd058a34641ff4135826a30fc09d814d92ca08aa09dcc0d18722cac5ca8a1d02730f8c0fe92a31bcd04d65958727187104ce0f990791655011690f8de6807f00fc0228f68826304c409a8362826304c4099813582623b842e282be8267069c0e9852304f617dc2878e8300820e540668041038e084a098cee10a46199c33485f70b8a171c2878e830396010410941298a261f0c2608486824f171441c852b108d048e2bd8b3a82272dbc4129248821316645c941058ade0482081c5b505ca1e147c440d38dca22aa068c2e70355027e123874a8007074c00140079826336c5698b49148615243a74003813e173c2ed853d0a7e12d425780030b363c2c2b7858d0b3216b430580d1000e296c91e8c510206034c216814f09a6265c20686370eea1b244b489171712240a069c59b01a62de44be4103852219a41c5867f071a0cac00588f3019d001e30585ad013e0414001859b1e16034408180070eed040e257925881a3027c082860b184a040c06841058006071c38b4103878640ac0fb83330205034630580030b363c2c00387e9013e16342cd91610c163094001853d0a7e3c2c2b781bf0f3a0344216814f09a62632068c59b12f9027e001859b1e1615bc2c685990b5a03442ee8105040e081404f85cb172624fc2c180f712f1027e2cc8003020a182c61285ad01a217742cd8f0b0ade19042e382870fd2160c08481130656053c453862d03a203dc0ad84d310f6027a089c0030ade22aa084c5ad115202741b38a3e820b16b406885dd020a171c2e281c703a206fc44388390f461eb2082c5ad01a21774001859b1e1615bc2cc8b93247a0ed407b80d309ea0fdc4be40f7967e056c25f40d39726166c4bc40d18006166c785856f0b1a16642d685d11d76212c069911104fe2eac23280d10a8219a45c9815b028a) (ReplayFast.packedGroup 6 0x3c7c0c2418f812e12ec45e418591a2025e044807b012e370a044c08911be000c468408980f6022404bc75726ae06fa044c07b01060e840058097030a020431780850112021c2c688e5240a1db42d487050a860cdc42988b505ce14cc44a41858112021c0c7409780f6020c1d0800b0112021c140876d0e0a1d5404b8081030a0e2c142818f8a9216a20c2c09701020a043b687550e0a01ec04183a1001606141428a7f031d06160c2809701020a043b6875500f6020c1d0800b0c5a000c81391e7074e16cc3f587b9031f02240438294830b025c04082810eda1d54382807b01060e840058089010e237c15a8549071629fc2d5409785021db4382807b01060e8400586930716163415a408380f6020c1368097055609e204bc07b0522020c0c287a5031e481404b88f4852309b403d81850522020c0c2807b240a0aac152809710550aae03d8083240a09b40c2809711c90a960f981fd03fe01ec0419205030a1fc43e2834300e909b6041826d00f50a463d2808304f320ec30b8278812f380c04b42798c6e01ea136c58d012f41640404083830a1db414882790dae020c04382a50d6e0aac41087f7012e09b2155c7550dae020c0438dc30ff61cfc355826c854b1d5438288951b860aac03d87a525d21ee213cc76d00f60a9415e82b304f21e9445a42798112020c475827904161e9c5708ddd1af50af63b6807b116a1e9415281f30eaa1c143a18dc30b460a1468c864520ce1fec2b58e1d16b90ad6410880d10a50ace38282ab9092203440842a58bfa01ea148c49d0522000c04c429180060a4214ac5490b550a463b68705101a048a142c939101a21620c2c285052221ac0c28808852307cc090807a850b21c40c7886b05021db438282a500f61e84319835715650a0603d81bf80ae18ea0c7cee91c6a370a0c2c1fd0f9d025e0fc87e480f701ec3cd807b012e063c0018472812f025c03d87aa812f025c03d87c102621eba04bc185012e01ec04480870f7206fc38486bb1b86365414287b2837f01ec1488085010e1e7c19b87a0830b0d5404b807b052a312204bc7bd00f701ec04b81850dc21ab40018280830b01ec0c287ff012e0a4443a80830006238c7ae87ec830b01ec44f807b1186190c4ba8a3a812f235403dc291038e06fc08d8087010a01ec0df808310ce236404c87f5066e1c241d7859907be09b203dc1bf0c1219043128097233a06141558913157a01ec159818708bd0ace1c988071d210aae0c28097037e18943048085010e0aac1598327211d0ace320818724d10aae312807a830b18940df807b012e06143ec8913157a06b41558394830b46740c288a10455025e15982b5035a08ac04b8f8c856b06fc31280850112021c15a42b3837e18940428089010e0acc15ac07b21210ace489810d1f1a08aa155c083010e0c9c80542a5908a203440441bf9c4a022404180870c8a190c2c082a51b9606fc6ef42a5a6461602148c18f05220a5e28080a6837f3e3c0df42958a3e1602148c7bd039a063e0c788b0850f029c27d822a850b163c040428191c6370c478418f91aa1ebc0c782810fea0214043811b0132371c0fc87e08503190c712427da4da048a111c577044509ee1be837e84eb0e1416a85af0c7108d613a8122845b4dd414a422588fa12aa106c32b115507de1d4820e83e30e1c2f3842511ed077e1798122836f08840bf4007800e095a0c9c4d3009e236a096c1a90259060e0ef88d282d7116c83f415fa1b6435c20b90de814315b411240538142014c5b040a183fa0282053c329014d04be0c98606814f05ac31f85f7014e074c0db40a78c7e17cc42e80a70b3a1664164923f11d2074c0b9820b025e17541ef83d6825f484c8e682c90b3a1664811815f038a08b40e980a70c1246a40de86551a75029e31f85f302e621742ce923f24260b240f881830a8a155c1ee812f0c7e183c2f98609041603d42af87410e921a9436282f703ee0d4c09f80a72246069414483d6814f484c31f860f030615140f8859d0592217491f8557041603d41ee855f0e821a9409787490d8a0bdc0fb83530be6029a0fbcb8d14062e441eb83fb0bb615f49278fa083e30b7c0c1854507ba04bc17a86f70d5e156a0f2c40f082200c411a41838c7e17dc0e98183036f132c115418383a605ac097885d24260f740c1859917c6355c57f82df03fe3e1a0c1c63f0be605ce304869e82d7074c0c7412f825e074c115412f822204ba09fce230d020ef2097c63f0bee1332082cecb167902860fc8ae880b318b41aa8e4b0716376c81481af0142199202bc057038e041202bc05900ae04bc30a86370eda1d0c0fb89ae825f0164497925f1209016602b899b00ae13a44be859b1355015e02b8059130a13a44d1405980ae01642a3812f02662cea097c1050262139c31989cf11ce0fdc08883dd0bc2363c73d405980ae04140988059000623a42748d3080b3139c02b805911ce044425d812f001648143b6876b243e1d548d78527027e060c106413f827e23a42748d2c827f04840f982f9126d04be0e9810480b3041400181b680af0414098864309ce079430a81f10c1a3b6c47384bb07ee04fc088805907ba0f941f480c302e6015c2fa812f02d639ec106c935018607cc730416b818607cc49c81ef138104be4e2812f1cf605ac0b48d7283e304140f880031321))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec090808b0aca000c04781530b6603540038cc505de14ca06ac257160629b40bf8c911a5207e4142408f8242095c0478ec9199e2c0c5368c931ebe1ba421082c52026446413390b4811f048404781a522460cac4c380ff1989023e0478b6515da296463d81f9058a0cba047c3fb063229b2045c25711f600a40478027011602cc44687ef100222b406a8d8707f60e7c7af41698c82040430584c50b32163447d8121002e0d0469a858d0193000c064410b8202005c2d680030ba22d54933846520e61994331852f056212ec5578515067a0d7c8e183950f120d0426641018b5a18ac00b859b0c5a002c31280031b4e0326195809d82ea000200bc21107d20fac2d6883700061904305858d0b32159447d8121002e17dc30284bb02d2032460087bf164e08cc0de88a4802f16342cc821107d223ec09085ad106e26c4108856507d216342cc88fb024248fc2d6883707ce182c5578b172352042c04e8899002e19740a9409d8b5a40fc1d5809c802f3b6c12b88991986063c32f80170201042e1f38b170a663804085904b02f508462d688370c160aac25d8e1b2352286c10887b6856712f420342ab8b5a20dc00189a88193032406683830b8e3c72152c35d18b50a5610580c280f7259c4c48983128608a437f84db0f1d005603d8014852301ec180428180f6491212ec07b0595090e8ad856f21890356231822e811331945b640658aae022410585931172019432981ad0112499c198907308ca01d431280d50486175c13980e902f1090e19886250bae18f413980e907ad03563298075082a1562032c1ad0112194c03a85570b26035459a8a8d041622e456189f70e920b1435e80650485035614080890ca622e412e807501aa215c3a486c50aae082c2c981ad082a156483f8ba314160a145e542818e560a02142c2c507f642d2140c65300ea10542c980891172097406a85590aae082c0d68fe3050a0a0486d42858112155c329820b11723f8c03a84150b26097406a8559035a18f4860828187f6294c1628c7281ab189406a87290c7a3c94643822a81ab194c04489df1172155c105825d0a8a01d42c9898b153e011406a86210482086c3a6863d0afa1084853425d8b262db40d680890ca601d42ab8c8315ea07fc1058a5f02760b14032c06f216218f47f18065065d094e0ff909c836b2c548d241ad8c4a06b4913822a835b18942b04113835a06bc48940fb8c7a12fa044c609184a06d432980fb0c1219043f482810b5e01d457d859304a617742d9890701122c645b683e3022506d6320817281f7264c0da408983fa022478080fa836b06d412e8817106a1f7433988be836b0c9c0da425da1361894304825d019a02ec2e28275184a0fca12ec25d0c7a06d212ec609014e309412e42818ca601d420a85cf022a42aa13cc4b7212e39620dad1cd04f2173c90090ab036a162213cd1b1190e194c03a84150aae0fb42c9855904b7034c25f408987c639d442b8d4a80eb099402cc05900ea0c242ce859516e2351c12b8a63206a1d243628cf71a7e354427c860d16e2298c0fe9341186a23146128af90a1a2dc42fb862d099613345ee83dd02220b7c8a340758b36271c662405980b201d40e289a880eb071c061800303e607bc04487a500ea082a0f7c00313550226001837b1f3202243d28bd725ea2daa02cc059050207bc12d826d96d6000c5b4425b83de096c61780031859096e0f7825b000612c445b800b176633c44d584f10f75096e0f7825b03e6048469d425b84f24d020f7c25b165249b40f78aab03e6030c4488c1884b70a1412d926d03de07cc061826d112208aa142c25b24da225c31b876d243e4d040f980c3001609b43168bb3109a28d40e5425b8aae225c31b876d169e24c43a1889102e22b0a02cc05904b60a0618480031979096e2cd800b07163ecc5d991e70b8a096c4d581cb1a75096e7d9825b151a2cf413e40598502016400583550c5a0e2c6ed85951d92071c06842818612000c02cc059001503ee83c80fa84db2bdc2a38ad9112e0ec2132c26d1aaa09942ce8cc684db09b45b94279912e4c1a136c27904da352213cc8d703dd099653282651aaa09e46a4925f16e509e61328415001e26ca120c21b008a07f4120426594ca09945ef826d1a9234842c98d4f0c461d340228b7284db000c6a0426595f635020e0c1c104ce09a475c41c19cce099473540939e6e024c13390b0832f08b47a740178c5a18ac1188017005a1df200bc62d01da18ac2f485f70c82005c2ef80cd0cd2074c8e8418f8a5214ac40240ed826203b40a7815b11ce08aa0c2c197024503b677285f7077a03b40c2818f05a602740e086690a2e171444341c18a52207a0c7c185026218ac316813f000218940ba81310c5a18ac3d2818e830b0ef477281c10309063e6ab8a6704362f820c2c62b0c5a04fc0008625144218ac316813f0fae18940c2818f14ba000410d87a517c22acc4a5418f8c4a18b431582570f4a2f8c09a8a690c56189412b82df15fe42a4665859b1aad061609f8d1b179603545294169a1021f441a98dfe812f12545e6408986a61c42043cd6f0262356a042ca131ced020e609900f18bd020626f821680f7025c140876d1136022404b807b01060e840058085010e1d0c382818507ba05a42ad80810a86178c3178339117a21b442c4185831e) (ReplayFast.packedGroup 6 0xb7c10f808111de001c3048cdd0a8e47e47bb8cb107ba305410b873b0972132c27987e312fd027e06d855700f60204477855706122b5466e8007034a0f6460a898915f6046a03dc1a501b613dc0408007013e04242c98217000e036c27b81a50aae0c240408965038e01ea084c081159225e40388ca5195a0b140f59197180e019c5d7409f959a333462c897f013e046c6064081800e164c00385990c8e05cc040820b034a029c194864f027e175c5d240818102036e32780070c8e3122040c007064a18a405386470c12164c2cc85d70baa069410588e90fbe24240ac837d218a448c0f4818906261d4c82b90bf08ce430c81283732182020486440859fe223a2003c00701b6042447481bf0eda1d0c04285a303e6071c0614085800e042404288e88213000c06dc0db11d20424152897e8213036c4748007037e1db490f8b4512fe046c0908f271819036e4aa8006810b497c0d04007800e3312041cb050349001e5a4810915a6261c00388e903fe020c0b6819b15420fb43f1808501b5020e667810915a6001c47481ff18264d0490f87130612337c4c381cd01060682003c9870212000c0078007045504262d78643130e0d743018cae81db010404540c9845603b405e81bf0eda04245d980c9146a000c1ae8293039504260018131169e33c468c8ad881db04c44c640d189fe1152064c22b0262189467b862d017b005c00540938c0a4c749828f58805b0dec8168f99039e1f9c1bd802d06a603b2016c37b1f32073c0e281d3205a024c2fc8f3d0b7628540bb80cf005a125c05e825881270dec7cc835321021994176812c80b33cdc0498fdf2021005e02c8003038a005c4d44059838a016205ec8390ec9016600b865300b2105403a409d87be040202cc4130d260dec77285c30b9218ac061846d24f60d642d782d50eca300c13a4017802e02740e280bd0d6e016432e80c787e2030a02cc057017a005c35187a5179e1adc02c813107be061205ec1310455027604e80bd0bd2313205ed00d0f4a005c09886670cc626d42e28f33038502760988017201a1e9402c80bd02c2469442080c70b660272063c017201a016405e81610f4a04c4334805706c218d461c876d0e0a2e2c19a8b1c817b04a4288409d9aae2bf46ac80991fca3342036c4bb045501661a9837b262603b433281cf024d005e098822b00da005a020c60b184a02bc06381f30006010404e81be8083010405e80a300b102f60018599137501060208003015e166408480c70b1a26ec0f9891f013b1db490f81b68083031c2b78567040a081c2cd858d000616c43058355013a02f47b082e7110a0104064830f069a3dec1ed827122c2032e2c185dc8193000c0638355017a0b9c02085b10b1a166c08480af0ade0322020c1b10a6a0102064cacf0e1a1d1c45540bd8b32031c057800b0b1a15bc102810906aa255c064409d8c8a182c1aa8289013a0b5c08c409d8b1a031c2b7820502120d544ab859b0b3202bc0018747013a02f4065913d261608341c4816f01a22ad4104409d818e04242c6856f040a0d544ab8599015e000c085832b00160272085c5b1018e04243a3816502160d542cd858d015e000c7b080cf0a5a010408f82710bb62054252802f081d047e322860b06aa0a2408cc5b10bba042e1aa86450c161732080c221024503fe295902681ef479c0c085dc818f166459085990242000c4dd40af9daa031c07f80f704f602ba07bc5b105aa03dc2ee806d07c103fe2d882d501ee177406385fb00da04241ac80bb193e45c400e925b045903de063859b0bf601b408482d506b2000c2d880f70a9e1fcc07f80bb04be327a07fc59b00061be207bc06d021215bc745855281bf1b942a940c78006047a051c891000d018e0318ce713421b1c68d406380c634b45b180a314ae167410b8d2515f6037a051cb630146018e575859900c6095a051cd2d018e095c0518d2d037e1db43a180f680c7018c5b140f79dd234ca06fc13917a1031e0fe8a5680c709844d081bf00061db490f806303e64d0408d8c288147000c692407184560116514800318d201140fe8b30808b011463781bf0eda1d0c0018c69018e215c6354045808a167462a4045800631a451480c701be2bec6358ba104362cc40fe862104c2151442f80a30482011463880710da21bf43a6823f24064abc14f83710b7a097206fc00318d22ae459880df18de031c6358a290d161d243628dbf15f62e8206fcc691572031c63589eb145103563b681be818f2cc406a858d0d2631a406f838b17f6164c63781bf0eda487c063934081bf16346348a610b2631ba06acc6d18e22cc42c68c690a8e164c0638b3b18dd031e0fe8a288147151431080450dfa1d349019265255d023e10d861f05be41e437b86f10d6a1bec26e408b800e0166001822a800f166c08585990202005c2d680030b1a256c5aa80070566022c27e81a70bba20b402c808f04960bf412580df1155023e76c80f701be057418e820c811716b42c6801712b62d5400382b3021616640808003024215c43e386010f12022c05181a7011e3312051cedb0231023e2ee9125011e037c0a4815d11960832047c1f10b6e031c11b890e811718042654007802e2d542d6858d12b61664085810100060fac1f388fb0242022c0b480070146378c69f40078b1a16b44ad83eb07ce)) (q (ReplayFast.packedGroup 6 0x252041c00700a6182c30683ed010602ac212841b1e6a14e411540ab800e182c30683ed0106014c3048109013714e428240538c16183404d80d9000e02ac02983ed01071ed421384211e45014e04180ab01b2026c02986090bde047c0928675038e143c02b89b0824b182c30683ed1e56093c7848eac823f014c24980d90c1a17bc8ee83d10a1e33ba041c0ab01b2001c002860b0c1a3bac1f680828157056c05540d98232014a055c0530232001476b809b00a6182c306800707da3be420d8efb049e3c24000407381b201ca04dcdb1013636040558dad09ae33aa08cc60d021712c411540ab9b62026c6c0819f00a602ac20a8439088636846ce84df0916200c39091db162605546be40ab8c12183429f85048137050c6cb405380a6026c002810b082a046497e811f1c6e38f471d8481089202ac716411f828a001408c92fd0216105404d8f4d1e0e3d5c240813d1c2612ac3978bf68233014c04d81188217014c04d80050c9617742c1810b023336040a28dac8217001c09581451c6e107c71741099e463ca420f8d9c81e3001477380c588ce3b8a029c09b000a192c2ee85b300a607cc06280f10c12182c69785ef1a72169422b850f1a3d03c6305860d19ca183407886111a2e33a2078c60d019233b2062c0050c96177430580530f4e03741058261044e16cc304860d018a36c47778eb10476293c30680c917522942062c061033e137c06240dd89421d82062c0051e6a3b7c6d08ea1018a120414d823b0501014e04d80050c9617742d9860b0c9a1824306805301ba00d42c28ec9020e0a340788707019203cc14184df1dbe08f46d040f19d0e137c73c40dd8c12183452780050c9617742d9812501ba03c430680c9081a18d43b986b5149a29442a2828309be15e2078c60b0c1a292a06ec0050c9617742d9860b0c1a170c2c28a4b0c12183452785e90be21834530832106c248e45284053800a192c2ee860d00a6161401a8a4680a7183452380050c12182c2cf80610136192c2ee864d006a3b24083828d01ba11240298d891d023a1c7358e671cf239dc97e819f09020a6496e84ac80a7182c02940dd800a1b32062c00525fa03746c9409b89ce18342a0822a806b026c01a8d890476398a01ac23d0069026e0028d931cd608e47494085800a07046e68dc104c63722041c0051b26109c76e407b9b3a36846c480c51b19011e04d8d9d008e362202dc05b0c16183497240058ba201ec30586090b3e0214041807b0c1617b42f486090c1a176c002820b0212162c0788d890e0e4ab46d6815b1b2d03c6305820b00f61824074931b0dca01fc00f91dd01e211942368706821301ec30580050bb60abc2c3810901d2100c16d846d06460202084c60b010a01ec003860d1b52368420b92c4810b176c03d860b0c121834002820b010a0fb407887070186071c11540838c1609841058082813700f401d8e768107020c03d80070bb6026c6c586e51bae378421181591bc9026e13080830bb6026c03d860b0c1217442cf85ed0bd235e46c487070212162c157846d1be504266d4807b0cea4b2c6d280e388ce367204dc07b000e182c30680851bc21094994408580f6182c30485d10b3e18340428e810136161c9658ea91e5208e451b409b80f6001c305860d04910216071807b000e1824306841f084a10a408492931e72021404d410980f61824306864b25963cac3d88085838e1412041c5db0106098404284771e0502161568eb2810701ec305860d07da11e473b82671d8501ee042808305620abc03d80e18bd217c49f340858776036c0428d9681b7050422084531c4e3bec1538f06810b0eec20a860b010a39bc979820b05523742042c1d325d9020e00291fc8103182c304820b01c101ee002880f0c120cac305860d041639bc383872301ea032487080f306d23bd2009c9210ed2278a003c00701020a5c042807b18ba32ac003807b0026046406d8c1101062b4403d80132542190c660408382160d940418108823301ec4c1410b80f6001c04289c719b1042603d8085168d027e25d869a8103001c2c98ccb00f701ec0408075013e004c00386430ea20d744c4409f938e001a040c08101160c22040c09f00f62b545a582fb0101036e32290ac813f01ec003809f138e2ee204fc1a500f6001c4e380071696084c0d1407b81b601ec0098007150e027c7e186431685027e06d807b034a001c5978599013e23a413b81910c323a9c1018fef0f0608dc36f8a2681b701ec06d8109021625640038e250c86302a085c0070b3223a417081a5206a07f42cb4109800e16644748aa705c2069427b85972069036e03d809f8c8a004c0038609184a1d441ab891480f701ec00980070102027c322875106ae24aa04fc07b0102001c2cc88e9034a1a2c3a086ad000e16644748b230ff224e2040c0070b3223a40d2868b0e921b1490a809f171a18a40408bf90ac20532040c68b0e921b147f482dd0102001a04fc0070b3223a434587490d8a3fa416e80130c8a0d1c3a883571286259c040c1e303ea0d8410a86d880f7069400381a30026001c34582130fb61d0437d836d165e0d1c591401380f6001c2cc8013127202145a385b50a92020459785af150e23a40d284f70b4a11c413740858b26001a03dc64f0c8e001c04280db0aae0c2403d8ad5013e2ee483f86f1262a) (q (ReplayFast.packedGroup 6 0xe403a80530042184c31b876d0e8637da010c0470072099402980c9112200840b88af524da2db2010c021008e00e4132805301922244051805516d632045eb8af31a8606fc349876d0eea0d841c5921f0e0a1b241d18771185d00860298055004100e602a80530016014c02381bf0eda1dac3a18755235e016c01c826100be3ba4432805d16520d5c1738e3f169e05c4044405f8ca6011c5c9803900b6017c123805300aa32047b78b6a80bf00e41308047038e046c6164039808e00e402e81c718590176023805500ba071c63f405d84a2014a01cc039000a011c2d78a5a8073014c578800300722bca02dc05b000a1f8c023405b80b6014c1288c3280b7321402ac1c5008d00e60df876d0e86155c45c8ee90072168a029c047038e34fa024c3690de9011e4d48003135624c448380471362164c4d689a915f6084c4a44047931a26a402381bf0eda030c0f98931243e1d0c8ca82f30222178c95c8a82808f07bc4d4403b800a309201ccaf710ca351201bc0a70a020a1a01ac0c900160e2c81391e70c5a0e9c2e280c3006a14bc0028c2507e100d67d98b3c80430bec005401187da28dc89a4005802200840028037000e00e400880351e0600ec77d841924763be201dc011006a19dc7814035800e00e420e84231df600d477c4005800a192c2ff40398022055c08b80108043008401bc157002100d6008860b0c1a1c2a010c5cf002205647818f07006a008477d403580220b1c2208ef9005f108c003402180223c0c20e80db000d004604185ef002200bc28a8053000a192c2ee84a300ba00842f491d1039214ec2e38455258e1d9a017c053000a192c2ee84a3012200bc01a85c70cc214ac0678807000a004402f80210c1203840e7932d06563c0c76b8ef51c9e000477d8dd1053a066411d847f1bb100d601a8053000a192c2ee84a302f900d6017805d004200442f782b901a100be02980050c96177425181c908ae014c002864b0bba128c2d9801100be182c2f8864d0c1218340648661282e0d2c3d38f6d006a0a345398a7b0e0e1692008c0530316017c010805d000a192c01b80390022011c01785dd08aa01cc1308053094618340dc80c902b60202017c05d005e014c0d785e90075004602e802f0072014c0d785e9002200ee24a84b30962173c3ea86651aa50046029805d004211540a280050c961774251934d03c217a402f85950be21824008800d22e20c84016820c8073182c30692e700be00d41ee802f048a01742ca8053000a183432584450bba16cc25180390192003201bc02f00be091402e859500a60014305860d0c9600dc1ee84450bba16cc251800d019200e497380348073182c3048a7b1f7229ca01bc05d0042017c6d284151b3a00dc01a807b1b6a173c2338da8806f4d3404a402f812e16cc0178da5006e173c02d80e31b5100de0298519000a19343258d89051a01da017c02f0c9a01742ca80530c96025c00885b30a32001402d828d006e01dc735403780a606bc32685f1069200dc02a8048806f00e401b803b1b82471c6fa4055800a1934325828d00ba1054558808500aa473a024c05f006a017420a8e9b1d1e0a74731803b04c6396a017c64d0be20174010805f0b2a014c04b8011069206bc0b08005013602ac97e8455018a01240178e9e8093017c02e84150c1617a42f8860904760a6c558850704c21a3c37782cd074201240a5800a818b001477380c51db902ae02981af00ba025c04684b3096220e46a9409b807200f401b8e07238e375a04bc053035e023402e802100be165420a80050c12183432585dd088a12cc04b82c1013603246f6838325ae4cb4195803d01023b5c00082611561026e02e80050c9617742588d5300a502562378d7880bf183402e810b00bd020e08c805c80bf008402e841500a61464002860b0c9a183432585dd0b2a089c2d991251b6e3b24146801d006201dc6c48e811cd639e47578e671cde017c23f831106163864739819d05324c441fa932080ef182c304860d00ed008602e80530a320014305864d0c12183432580210b2a10ec2ee85b30106089c7648d89051a01de38380c900ed020e002864b00ba10ec2ee859500a6004407080530352008402e843b093e00142f4864b265a3b940e981cf04e60d6a010c05d0876008203bcba901e501ce02e8415000a01cc76e8ab11d3d01ce02e841501e22ac4017cea508ce3aa2010c05d000a10d42ca864b0bba00bc029849f0c16183406e81071dee00ac3d380351492001497e805d082a011c01a80770d221a8432585dd010600841128f288043017420a800525fa00d403b8687250e182c30480f108ce3aa47408e3705362ac41fe802100e609849688706810738cc75288c1057e3c4a017c053093e0014305860d0c9606cc04185dd01ba041c3d3802b005e00d409b8a49057e0382041c43b00bb025402e80070106109c055409581360174003808300a614f4002864b0129026e97b805c812b177416392de81070174003860b0c1218349938d9d00ae251a02ec0831b5a014c306860900ba368400393271b3a105c04d8da88107014c041809500ba1de4795405d80a60014325805d0a72032a04ac08300a60014304860d01b2025404d8eea812b020c04a80d9800a192c06540958c1a182c3048007128e03240298083024a127c2f786750a72) (ReplayFast.packedGroup 6 0xe477487490d8a026c04e402b8b1a00ac05ec593011b026c320822b1c3a04a2028c0dd227500ae2ca80510b26082c09a800700560b24419812f217d00ae2c98135041600ac8d2809b022a001c2c981790232161c89140518b260cac349838b01360142015c595058606d48d2800700561634010818f0a52202c2c9800b026a1a4c1b0809b00720f8c73a87490d920e8c093402b8042030404d80b3096e00ac8ee858d011a2c5c00c85930dce141435940af825628ea012c359015e16bc01280de80ef3fdc0034047808e016e0958108808f011c082805b0dba03ca02dc07701a2002c02d811d007202f449c836505c207fc96d406781e20082005c00b00cd014600580508163002c05841378016095a09ac00b0e0d04ce00589b0825f002c4a3412d8016265a095c00b12e904a600589ba824f002c64841258016243a090c00b1245047e0058b58823b002c64e4119801629b208bc00b15c5042e0058b02820b002c588410180163452079c00b189d033e0058b9c8193002c61040c78016258a061c00b13a102f60058d76813f002c49d40858016254a041c00b149d016e02d804680ef002c689405b839a002c6b140478016273201cc00b0136358a01ac0210262020a012c6e50ce2065a005c633006a002c01280d10455009601a800b024207cc11589a9004a24ca01ac003001500962b78150801700940058294804b00ec2d7800b006a030c01c827f0ad61e9c012903f09763aaa01cc039132100d62d780850016009601c89aa802f0094010400b838e005c02380350b5e016c01c800b05ce08ac04f8d3a808f011c00b80391aba0264902876d0ed61c148d785fd191608ac0638122808f07cc0df876d243e040201ac11b008d005e06481bf0eda487c0768017112200d408d809c806b071c00bc0ed017a005c08280c2802f03b400b8035037e1db490f81330201015e44180ff019d00e601c805700cb12ec0104057807201dc061811d00ae00e403b80c300ca06fc3b6874309a213341ee907d127207f45198a6b004203cc098816d14fa0944511407783e6015e02b82d880cb00e42fe81bf0eda1d0c0f9856307ba0f8c0038f0d0aba178c90f81de807306fc3b68743021607cc774803900ca16bc90f80c900e20f0403b92c904a2307a085c02100ca030c078c35d01e100e601c8064821316bc081c0850041019638c806481ab143c01040c7885e44040b08519076e0082032c0c7022e03540818aa901aa019408b807104a22b9206ac17101aa487c3a1811702160f740108e1b0222046408493450269046606a874302e2045c083810a822f071c13e410ba0fa2c2a032c0d5243e040c2ab8633004204c403282348213040c04c4047808e06fa083c3dd07c6001c360802082071b74063c5570529021e2cc8d5680cb04c409a80650236026408880c7019206fc70d876d07ba1d0c90f87052682040c57e8d59256e0584043410383fe41f458040c78236026409a8d63160622bc0334065826226ec03280c9017a18b406340658222040c06480bd1c363b6c473862d00ca06ac0904103826226ea043c2e31c35019e01089c3010e040c0338c96820707346ad40f38976373a033ca7316fe03cc01d8b070d0a0b148cb8bef00ce270a079cb7f188a0e840ca8b05160e190c04089c281e316bc04240e391ce0082070c3e3000d037686982692041036e0af80db21aa106486c40db883a108c86940d98496115400340cb90d2032c88284192211032e20e8423220502ae3208080814731d459980cb0156164c05140d783fe0742065c599014725ac06c876d00e2035c63e80cb014631da065cb33019628aa06bc0d701b21db43a1800701b631dc9128c7881b7194c06b800e81b306fc63d40d798f6035406b8071206e0f742cd8c770e8641f463c40d798f6166c63b81bf0eda487c3a18b33018607cc66940d181462e4a055c0ab1455032e0fe87431dd231e2055cc7700c602ac63d81bf0eda1d0c81a40ab80c631dc01080ab00e213cc1fb80c587ba1e52055c11111ba01c204dc131004100160028186812f00144454095800a035a048c0051251022600283d4810b00147184083800a2e7a040c0050fd101ee002855480ef001452d4075800a1542039c00505d1016e00291a880ab001414440478eda487c04e4039800a0d642d78e31004300842cc805500b6320402d8055145a01c401c805b00aa2e8c01080471f1a2cd42c984b90f1e320a02ec4bf000d00e6010859900ee2d3c02e800700ee2dac01c8021008e01cc03a8df70e921b141bc88891c3a027203bc02100e60de403b8c19111230b203bc07719e201cc01088891a7501de010805d00e601d400383e3188e05cc4924039804201cc01c837900ba001c2c98d4316da30c452f81fd10b501d6053815903b501ce02d802115f631fa02ec59d0041016e02e805b04d901961f383eb05d5017602e802100b62c6457d805b0245017602e802100ca0994039810300b624e2039c07300b62db2039c593004101764fb805b80e60174010805b00ca099445c805280e7008402d806504ca01741b482fb0742011c0028e25184a0e5c2ce812f08110176010805d00bf2bec0a6405d808e071c5ea405b8042166402d80468093012483f405385be0da496d40398b32008602380530072099406480a30042016e0e38d3a8043)))) (q (q (ReplayFast.packedGroup 6 0x13ec71087a723ba056402e4093828a41b2048c00300ea164c050882c80eb000c2cc8003218a022c280807507bd02364fa8a5503fe277203dc005010d01d6862808b00ea44bc03d81591f9901ee11e807a80eb000c045859305a20564001808b09f601ec1358001045e00c498b807480f7000c04584fb00f5022e001859322da0234048808b1f990246046805b081e02ec8aa408da2c645b401f8fcd005a0b248ad408b806a48fc8ad408989f6000a043c003122229440328f8c810b14040014083800616646ae80e1000608ac69581230b3235744b2859314de2fa46b081d5145e009410d874d13cd02060018599149501f60058a54806f00dc00140118022000a031c6190c36018a03dc3ed146e456a03ac40f00b901ce7e29151007e00d48a7923f229901863ac800280b7000c2c98410808f164c001400f8b3a000a005c5990007000c007804700c20194039805b00061e241ee800a80e7071c001406d9f9e4574021916480c301841154047808e000a030c003039a01c40028003008e0324080811f05c20d9403381170546020a02bc21b0cb1003e2cd800e80a30b7c30e8d90809700ac7e44029a2b63f3402191628017042c0058123013207fc1708028808f1b743228080800f105c0034045883a001a021c41b000d010620f8006807f10840034039884a001a01ac427000d00b620c8006805710a4003402587f6001a010c5110041006600c8e22802b018400a401985760252007c005001d004e1b48c2a800704cc321812d025202bc0908003001612ec76d8019024a07ec012809f020e00ac042801300e62e0a015c00300160b7c014d1f9008d00960998643025a04a405781210006002c0fd80c71afe001c1f18c47013d00660948003025204cc098812d0976009412a919907ba04440058019026e048406b809e804b04dc0058025005216d40234029800e04dc01286191bee02c44b64025825204cc09880c2803304cc32180af0259004e2608074802348ec3b4804b0026134c91d805f0022164c24185db08a219b43b4801d0026029c11886e5000e16640378019005200ac2cc802500e100ae053802d00e20b14015402d87f643a454090b480572a6c56e8241151100a60038a4d07f6276c51b80508033017c0088593003229342cc89db140e292c2a2825313e500662cc805f0022164c2ed923b08a219b4009822b014e011400c802595be34140fd82c503da42ca00ccce515ae1f6c5dd401389f61404115401180be166400285930b9e176c22887690cda1b94012801d0032012c77681630076389400981932476120c49383970dca00440ab8bbc802328dc008917d219a43f48bb8223203d004e228863d09f6120c1cb8167021d0016014801301560012014c02901360532014c035005a022c01581370136002c09a8028806b00d4009402d8b5e004c1ae81028053215c3a486c501390016009809b02360012009c09b005a010401f85991916010401c8013005200ac04d859902462534043824d15f901060208007013600a401c89330272252a020c09b0b3a04a201cc09b024600e401fc09b025100e601c80290026026c2cc88fd1216151412989e0807300a4009802b026e16642ce89e5141e29c44fd800707c605aa016c029005a0012014c09b029a04a2009c0130c5a00a2009c013005300ec0024027929a242c10d89be8027026c09480410056026c2ce800712e6259419391cd07da004c0d3889d0111004e2ce896500820fb419391cd005625cc003809b1c02004c00c80b3096e01fc07d40138b3a259402083ed064e47340158973000e009c00980e5051e03ea009c027002638042ce803b0052259402083ed064e00ac4b9800717660bec01c80eb0b9e16e44c08057205601b475f927b0ad612a4000911d008625dc01f80ac80db26042dc828b079e24740ec800080af00c43d382b7051500e601380b7002616744b2804107da0c9c8e6800700762ecc2d7802b0c8203ec07b8149063619843ce845f00621e9c6dc40298136053402340278c5a38045d9805680270b5c3168e01110603fc40540058026001401c86250136204c4c988cf06e9004e0d68038800b00e42ce8039000a00a401c8625011a029c2e9863f005600142ac807b0b32024490085cf00da01f401386b3002620e203ecf8d1395004e10580070c821b9403e8147012e004c06d80cb01ea0bfc5cc406d8072023404892010b9e01ec2cc820b014e174c015855900da130c26084bb245e009c359803300fa20e2048c0390c4a0234053837500f6166410585d30c7e00ac0028559000e01b4700809b017e275c13c82730c9e024425d810d01520fb435980db25a60cea048c5150542055c359408d807202349008091012606b44eb4093813600ac01c80050b320fb431e8559000e09e412d409189f600e2046c03909f600e42cc802b000a0fb42ac80070b9e18f4044c0d301f500a6089852b0a2500163128641000a0862013c0390b320fb4312802b013619040148019004e02cc178808904f2001c03f808c80f7024401c86250b3200ac44884bb13b201ec6fe8511012614ca048c09b0455023607d80d880db00e4312809b00da024201cc0ed0072023409a4039801600ac09b8bc70136048c00580bd1bce00e205ec09b023100e69a080ce8057164c05e858d026a002c349802b06f6) (q (ReplayFast.packedGroup 5 0xc40194023a18e011401790c1247e42fa00fc5190a8100762a084cd0996146408883dd1eaa27b44e98a0f01ae2832006c03f001e011c00e80110052003400f80e9263601140178038801b002c01180a7001a001a011c009009a00c4107400d802216bc2ee854109461b94006828a803b011c00e80a7005600a48b0802d0016176c04585f707da1d4c01d81f7012e448c01b401d803a00fc02f81e70016003c02385af030607943728db700463a2c016401d807e00740dd40358dca00b40568034805b00b40364001801e0104000808b013a007a020c0010082176c0144041808e00040178045005603a498d803980fe20f48ab40018002007604e808a8003002c0538001170e021c6b5808b013e2fd43398d728003029c04380010072033405c80a7010e002c007805b0116027c11885090ea6007403f802d17c900e601c8233007f027c0454039814e021c000c001043600e403780a7010e002c00780110116027c5e98b1f17e2017401281fd02762a942d785dd0b063c2c86040398072003c2e7802b005100e60538087224600e4005800f03ad00e600080a500f215dc9284007814e00fc0038011005201046c388ed009e022c2fb800b0ea6408c01c4041808a00bc045809f014e455c02d80ab008100fe00380a70016011c045802b0bee00a48b0802d00c244f43a990230fa6354c01cd03901a9006601e80fd014e448c7648019037601640398a9d06d22bba003c047001e007c01c85cf0b0600a48b2802b000e0b248ae401f801e176c014802b01d24c6c03f915d003e001c4b74039801e00fc015802922c201b42ea808b013e00e40538da70fe6018489e80b50ffa02544308a0e807f002c00885dd0b5e02841ef90c680734b542848be4805700ac01f806b00964592015c039005e00ac7e34039a2ba00e47e74041808a455c250849f1d46020a01fc04500823f3a01ac70f005100b60168fc9006a455a016c02d007e3f1a056c02b008a3f22018c0310176477400580ef01ce1d4c06c4037806e01ca02fc0470d01000e02f8002806f00dc4db40ab806e2752054c0370e45029e8e6800281473e34001409f8c52000a04ec6270005026e01b8c94813300dc5184071806e01c204bc037072d025601b839c812700dc5194091806e2e9a045c63f000501d601b8ac080bb00dc5d64043806e326201ec037014500a6001859d007a00a48b1403d806e000c04586750122000403a84fb00ba033405d847b093e00248b78fcd0e62456c01e8043052244bc99c88aa8087022c0cf80928053000c03a805d017600247e681f3011613ec1fc80430052090c710405d8006166400180750116) (ReplayFast.packedGroup 4 0x24e45f6806501c6132c08880c48013064430c82df0012151400783690019003e004800f0f1e16d4049400f800e002416f85b5097201c426684cb02220f7489f8f41012500360068e171eaa0e9438993af09b6003a004c5b50022086c004800b01350046008800b0131004603e836905be186400691f11c2e15d47aa84db275e004a007c03d0c320da4004800d1c2e3d540cf82df074a1c4c90f82f50a8a4ebc07c80530e86080410e8015078a156a006c6db0e2a0e92004c36900a100060a78000800f0214044822a80030004044822b010a00060078007003a003400485db011617cc2fb804722c200fc00f8001004a002c008820b005a0fb43a98055099a287c118818d00d22432000c001007a003400485db011617dc0239161007e002c008820b005a1c3c00c8a0913ba27d40248a54803f003400485db011617dc0239161007e459401a801f001600441058019011a430200fc009008e45848b39165011617dc01f84d720d6391c010401d8a7a0026023800b0052003c0158007011617dc00680090046007c01f8001014e03d40548369003a28dc1f6914d22ba02ac022841122ad007e00780070052003c006802b0012008c01f800100c6002c07a80a906d2007c32d926f04521e045488a930e86151403b400980123b6491e8da3009a))) (q (ReplayFast.packedGroup 3 0x26a00bc003002e01ec00a8013001600145848043049a2fc200bc0010012004c0388019002e0b7c1b480568033000400a8080802f005400980170002005400583b8802f000403880090c3211a40058add1782307416282e7002e006a00ac00100e2006400f8011003a071c00a401f800200640098903003e019c760401f8002240c03880090c32481c2348a0714320b9c004801704050076001894480330004009807b000a084c0018bc8802b0004115401380020772008c00904360da47c486590f06178c69b400780e20006003800101c5003e0fe8052801b2f0c03280a3129d002600585b50012000c0038a11178a) (q (ReplayFast.packedGroup 2 0x4526401180023442004c00100e2002c0018013002a15cc0088027129a0b7c0048005138900260048b248023019c000801712060054005800500322c2403a801100062a8a00cc015002e002c00980030032253416281f9001600148cb89c48033000c00981f9002a002c0028043012200f4004808f0a92) (ReplayFast.packedGroup 0 0x2c0238013000e002400080050022000c00a800f001900060008d04802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37176 : (runProg 6 (evenMask 217) (s37176,get4 s37176 0) p37176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h80 h84 h90 h102 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s37176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4248,Z6947,(R u1 Z3 1)⟩,⟨Z884,(R (R Z5087 u84 84) u90 90),Z884,Z884⟩,⟨Z1787,Z5515,Z1787,Z1787⟩,⟨(R u121 Z2961 121),(R Z6130 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z194,Z4490,Z7274,Z194⟩,⟨Z1114,(R Z5193 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5626 u45 45),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3335,Z6382,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4909 u14 14) u84 84),Z7602,(R u65 Z415 65)⟩,⟨Z1361,(R (R Z5294 u48 48) u117 117),Z1361,Z1361⟩,⟨(R u76 Z2287 76),(R (R Z5772 u42 42) u48 48),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3579,(R Z6548 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u80 Z680 80),(R Z4996 u14 14),Z7778,(R u80 Z680 80)⟩,⟨Z1586,(R Z5407 u90 90),Z1586,Z1586⟩,⟨(R u116 Z2643 116),Z5962,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3882,Z6750,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4291 u90 90),Z7009,(R u65 Z25 65)⟩,⟨Z938,(R Z5110 u84 84),Z938,Z938⟩,⟨Z1827,(R Z5549 u42 42),Z1827,Z1827⟩,⟨(R u57 Z3033 57),Z6188,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4590 u45 45) u107 107),(R Z7491 u28 28),(R Z297 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5215 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5652,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3386,Z6422,Z3386,Z3386⟩⟩,⟨⟨Z484,(R (R Z4933 u14 14) u117 117),(R Z7648 u28 28),Z484⟩,⟨Z1393,(R Z5327 u90 90),Z1393,Z1393⟩,⟨Z2429,(R (R Z5795 u45 45) u107 107),Z2429,Z2429⟩,⟨Z3647,Z6600,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5024 u14 14) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R Z5433 u42 42),Z1606,Z1606⟩,⟨Z2735,Z6002,Z2735,Z2735⟩,⟨(R Z4071 u14 14),Z6799,(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4366,(R Z7133 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5134 u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u116 Z1854 116),(R Z5571 u48 48),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6230,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4642 u45 45),(R Z7524 u28 28),(R u71 Z326 71)⟩,⟨Z1177,Z5241,Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z5682 u45 45),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,Z6460,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4953 u14 14),Z7713,(R u80 (R u76 Z577 76) 80)⟩,⟨Z1481,(R (R Z5354 u90 90) u107 107),Z1481,Z1481⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5822 u45 45) u48 48),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3775,Z6654,Z3775,Z3775⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5043 u14 14) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u1 Z1663 1),(R Z5467 u42 42),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2850 u56 56),Z6046,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4119 u14 14),Z6834,(R Z4119 u14 14),(R Z4119 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4430 u42 42),Z7222,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R (R Z5168 u45 45) u84 84) u117 117),Z1076,Z1076⟩,⟨(R (R Z1921 u102 102) u117 117),Z5597,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3257,Z6292,Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4686,Z7561,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1242 57),(R (R Z5273 u42 42) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,(R (R (R Z5753 u42 42) u45 45) u107 107),Z2209,Z2209⟩,⟨Z3527,Z6508,Z3527,Z3527⟩⟩,⟨⟨Z599,(R Z4973 u14 14),(R Z7747 u28 28),Z599⟩,⟨Z1553,(R (R Z5384 u90 90) u107 107),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5846 u48 48),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3824,Z6719,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5066 u48 48) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1718 38),(R Z5488 u48 48),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u57 Z2941 57),Z6082,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4163 u48 48) u84 84),Z6858,(R (R Z4163 u48 48) u84 84),(R (R Z4163 u48 48) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4263 u90 90),Z6962,(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5093 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1797,(R Z5523 u107 107),Z1797,Z1797⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6142,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4500 u117 117),Z7287,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z5198 u42 42) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z5631 u45 45),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,Z6392,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4914 u14 14) u48 48) u84 84),Z7613,(R u65 Z428 65)⟩,⟨Z1368,Z5302,Z1368,Z1368⟩,⟨Z2334,(R Z5777 u42 42),Z2334,Z2334⟩,⟨Z3594,(R Z6558 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z686,(R Z5001 u14 14),Z7798,Z686⟩,⟨Z1591,(R (R Z5414 u90 90) u117 117),Z1591,Z1591⟩,⟨Z2658,Z5974,Z2658,Z2658⟩,⟨(R Z3903 u84 84),Z6756,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4306 u90 90),Z7049,(R u65 Z29 65)⟩,⟨Z943,(R (R Z5117 u42 42) u84 84),Z943,Z943⟩,⟨Z1836,(R Z5554 u107 107),Z1836,Z1836⟩,⟨(R u121 Z3048 121),(R Z6196 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4603 u107 107),(R Z7502 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R Z5225 u42 42),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u38 Z2043 38),(R Z5666 u42 42),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3413,Z6430,Z3413,Z3413⟩⟩,⟨⟨Z512,(R (R Z4939 u14 14) u90 90),(R Z7689 u28 28),Z512⟩,⟨(R u76 Z1439 76),(R (R Z5332 u45 45) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2441,(R (R Z5800 u48 48) u107 107),Z2441,Z2441⟩,⟨Z3661,Z6610,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5438,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6010,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4086 u14 14) u107 107),Z6809,(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4383 u42 42),Z7153,(R u65 Z62 65)⟩,⟨Z1038,(R (R (R Z5150 u42 42) u48 48) u84 84),Z1038,Z1038⟩,⟨(R u116 Z1858 116),(R Z5577 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 Z3199 126),Z6244,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4648 u45 45),(R Z7528 u28 28),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),(R Z5248 u42 42),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2177,(R Z5687 u48 48),Z2177,Z2177⟩,⟨Z3498,Z6472,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4958 u14 14) u45 45),Z7724,(R u76 Z581 76)⟩,⟨Z1495,(R Z5361 u90 90),Z1495,Z1495⟩,⟨(R u57 Z2518 57),(R Z5827 u45 45),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3783,Z6670,Z3783,Z3783⟩⟩,⟨⟨(R u80 Z798 80),(R Z5049 u14 14),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1689 65),(R Z5472 u42 42),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2869,Z6054,Z2869,Z2869⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z6841 u28 28),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4446,(R Z7248 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z5173 u48 48) u84 84),Z1088,Z1088⟩,⟨(R u46 (R u38 Z1926 38) 46),(R Z5611 u42 42),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R Z3261 u128 128),Z6356,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4702,Z7581,(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5279 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,(R (R (R Z5757 u42 42) u107 107) u117 117),Z2250,Z2250⟩,⟨Z3545,Z6516,Z3545,Z3545⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4981 u14 14) u42 42),(R Z7753 u28 28),(R Z625 u45 45)⟩,⟨Z1560,(R (R (R Z5390 u45 45) u48 48) u90 90),Z1560,Z1560⟩,⟨Z2596,Z5855,Z2596,Z2596⟩,⟨Z3854,Z6723,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z851 65),(R Z5071 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,(R Z5493 u48 48),Z1752,Z1752⟩,⟨(R u121 Z2949 121),Z6098,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4171 u84 84),Z6866,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4275 u42 42) u90 90),(R Z6982 u28 28),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R Z5098 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1816 u107 107),Z5527,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3019 57),Z6152,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4554 u42 42) u107 107),Z7337,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,(R Z5202 u90 90),Z1126,Z1126⟩,⟨(R u71 Z2007 71),(R Z5636 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3359,Z6404,Z3359,Z3359⟩⟩,⟨⟨Z440,(R (R Z4920 u14 14) u84 84),Z7624,Z440⟩,⟨Z1375,(R Z5308 u117 117),Z1375,Z1375⟩,⟨(R Z2344 u110 110),(R Z5782 u42 42),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3614,Z6576,Z3614,Z3614⟩⟩,⟨⟨Z695,(R (R Z5015 u14 14) u42 42),Z7812,Z695⟩,⟨Z1597,(R Z5422 u107 107),Z1597,Z1597⟩,⟨(R u116 Z2695 116),Z5984,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R (R Z4050 u14 14) u84 84),Z6761,(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4324,Z7100,(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z5121 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1845,(R Z5561 u45 45),Z1845,Z1845⟩,⟨(R Z3069 u107 107),Z6208,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4623 u45 45) u48 48),(R Z7512 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5230,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2073 120),(R Z5671 u42 42),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3424,Z6438,Z3424,Z3424⟩⟩,⟨⟨Z519,(R (R (R Z4944 u14 14) u45 45) u90 90),(R Z7693 u28 28),Z519⟩,⟨Z1464,(R (R Z5342 u42 42) u90 90),Z1464,Z1464⟩,⟨(R Z2450 u107 107),(R Z5806 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3696,Z6628,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5034 u14 14) u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1638 80),(R Z5445 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 Z2816 126),Z6018,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4098 u14 14),Z6814,(R Z4098 u14 14),(R Z4098 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4396 u48 48),Z7167,(R u65 Z66 65)⟩,⟨Z1050,(R (R Z5156 u42 42) u84 84),Z1050,Z1050⟩,⟨(R u116 Z1863 116),(R Z5583 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z6256 u28 28),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4659 u48 48) u117 117),Z7536,Z334⟩,⟨(R u120 Z1212 120),Z5253,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2187 u110 110),(R Z5694 u117 117),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3509,Z6484,Z3509,Z3509⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4962 u14 14) u117 117),(R Z7737 u28 28),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1499,(R (R (R Z5375 u42 42) u48 48) u90 90),Z1499,Z1499⟩,⟨(R u121 Z2547 121),(R (R Z5833 u45 45) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,Z6680,Z3789,Z3789⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5056 u14 14),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u65 Z1698 65),(R Z5476 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6062 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4142 u84 84),(R Z6845 u28 28),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R Z4455 u117 117),(R Z7254 u28 28),Z160⟩,⟨Z1103,(R Z5178 u84 84),Z1103,Z1103⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5616 u42 42),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3320,(R Z6364 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z370 71),(R Z4715 u117 117),(R Z7590 u28 28),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),(R (R Z5285 u45 45) u48 48),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2279,(R (R Z5762 u42 42) u45 45),Z2279,Z2279⟩,⟨Z3563,Z6524,Z3563,Z3563⟩⟩,⟨⟨Z641,(R Z4986 u14 14),(R Z7763 u28 28),Z641⟩,⟨Z1572,(R (R Z5395 u45 45) u90 90),Z1572,Z1572⟩,⟨Z2611,(R Z5864 u117 117),Z2611,Z2611⟩,⟨Z3861,Z6735,Z3861,Z3861⟩⟩,⟨⟨Z859,(R (R Z5076 u84 84) u90 90),Z859,Z859⟩,⟨(R Z1761 u102 102),Z5498,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2953 121),Z6106,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4187 u84 84),Z6880,(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4286 u48 48) u90 90),(R Z6994 u28 28),(R u65 Z20 65)⟩,⟨Z924,(R (R Z5105 u42 42) u84 84),Z924,Z924⟩,⟨Z1820,(R (R Z5543 u42 42) u45 45),Z1820,Z1820⟩,⟨(R u57 Z3029 57),Z6178,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z290,(R Z4571 u42 42),(R Z7361 u28 28),Z290⟩,⟨(R u7 Z1132 7),(R Z5207 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5642,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3378,(R Z6412 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4929 u14 14) u45 45),Z7636,(R u76 Z470 76)⟩,⟨Z1389,(R (R Z5319 u45 45) u90 90),Z1389,Z1389⟩,⟨Z2401,(R (R Z5790 u45 45) u107 107),Z2401,Z2401⟩,⟨Z3620,Z6586,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5020 u14 14) u42 42),Z7837,(R u7 Z719 7)⟩,⟨Z1602,Z5426,Z1602,Z1602⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z5992 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨(R (R Z4058 u14 14) u90 90),Z6794,(R (R Z4058 u14 14) u90 90),(R (R Z4058 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4346,Z7124,(R u1 Z37 1)⟩,⟨Z973,(R (R Z5129 u84 84) u107 107),Z973,Z973⟩,⟨Z1849,(R Z5566 u48 48),Z1849,Z1849⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6216,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4630 u45 45),Z7518,(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5237 u42 42),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5678 u107 107),Z2083,Z2083⟩,⟨Z3430,Z6450,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z4948 u14 14) u90 90) u117 117),Z7702,(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5346 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2485,(R (R Z5812 u107 107) u117 117),Z2485,Z2485⟩,⟨Z3753,Z6638,Z3753,Z3753⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5038 u14 14) u48 48) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1646 80),Z5453,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2838,Z6034,Z2838,Z2838⟩,⟨(R (R Z4107 u14 14) u117 117),Z6825,(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4407 u117 117),Z7206,(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R (R Z5163 u84 84) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1897 u45 45),(R Z5591 u48 48),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6272,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4671 u48 48),Z7547,(R u7 Z340 7)⟩,⟨(R u120 Z1228 120),(R (R Z5269 u42 42) u45 45),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2198,Z5701,Z2198,Z2198⟩,⟨Z3517,(R Z6496 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4967 u14 14),(R Z7742 u28 28),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u126 Z1541 126),(R (R Z5380 u42 42) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2570,(R (R Z5839 u48 48) u117 117),Z2570,Z2570⟩,⟨Z3806,Z6700,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z814 1),(R Z5061 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5483 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2920 120),Z6074,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨(R (R Z4154 u84 84) u107 107),Z6851,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4474 u42 42),Z7265,(R Z165 u12 12)⟩,⟨Z1108,(R Z5186 u84 84),Z1108,Z1108⟩,⟨(R u46 (R u38 Z1942 38) 46),(R (R Z5621 u107 107) u117 117),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z3324,Z6374,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4904 u14 14) u84 84),(R Z7594 u28 28),(R u1 Z396 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5290 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2283 76),(R (R Z5767 u42 42) u45 45),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3570,(R Z6538 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z649,(R (R Z4992 u14 14) u42 42),Z7771,Z649⟩,⟨Z1580,(R (R (R Z5399 u48 48) u90 90) u117 117),Z1580,Z1580⟩,⟨(R Z2634 u52 52),Z5954,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3868,Z6743,Z3868,Z3868⟩⟩,⟨⟨Z875,(R (R (R Z5081 u48 48) u84 84) u90 90),Z875,Z875⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨(R u121 Z2957 121),Z6120,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4235,Z6919,Z4235,Z4235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4250,(R Z6949 u28 28),(R u1 Z4 1)⟩,⟨Z887,(R Z5088 u84 84),Z887,Z887⟩,⟨Z1788,(R Z5517 u117 117),Z1788,Z1788⟩,⟨(R u121 Z2962 121),Z6134,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4492,Z7275,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R Z5194 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1987 7),(R Z5627 u45 45),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3339,Z6384,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4911 u14 14) u42 42) u84 84),Z7605,(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5296 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2288 76),(R (R Z5773 u42 42) u48 48),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3589,(R Z6550 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z681 80),(R Z4997 u14 14),Z7781,(R u80 Z681 80)⟩,⟨Z1588,(R (R Z5408 u90 90) u117 117),Z1588,Z1588⟩,⟨(R u116 Z2645 116),Z5964,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3883,Z6751,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4294 u90 90),Z7018,(R u65 Z26 65)⟩,⟨Z940,(R (R Z5111 u84 84) u117 117),Z940,Z940⟩,⟨Z1829,(R Z5550 u42 42),Z1829,Z1829⟩,⟨(R u57 Z3034 57),Z6190,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4594 u48 48) u107 107),Z7493,(R Z298 u102 102)⟩,⟨(R u7 Z1143 7),Z5216,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R (R Z5663 u42 42) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3388,Z6424,Z3388,Z3388⟩⟩,⟨⟨(R Z491 u90 90),(R Z4935 u14 14),(R Z7649 u28 28),(R Z491 u90 90)⟩,⟨(R u76 Z1426 76),(R Z5328 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2430,(R (R Z5796 u48 48) u107 107),Z2430,Z2430⟩,⟨Z3649,Z6602,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5025 u14 14) u107 107) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5435 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2738,Z6004,Z2738,Z2738⟩,⟨(R Z4074 u14 14),Z6801,(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4370,Z7145,(R u1 Z43 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5136 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1855,(R Z5573 u117 117),Z1855,Z1855⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6232,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4643 u45 45),(R Z7525 u28 28),(R u71 Z327 71)⟩,⟨Z1182,Z5242,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z5683 u45 45) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,Z6462,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4954 u14 14),Z7714,(R u80 (R u76 Z578 76) 80)⟩,⟨Z1484,(R (R Z5355 u45 45) u90 90),Z1484,Z1484⟩,⟨Z2507,(R Z5823 u45 45),Z2507,Z2507⟩,⟨Z3776,Z6656,Z3776,Z3776⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5045 u14 14),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5468 u42 42),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2856 120),Z6048,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z4120 u14 14),Z6835,(R Z4120 u14 14),(R Z4120 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4434 u107 107),Z7223,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5170 u45 45) u84 84),Z1077,Z1077⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5608 u42 42) u107 107),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R Z3258 u128 128),Z6350,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4687,Z7563,(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R Z5275 u42 42),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2210,(R (R (R Z5754 u42 42) u48 48) u107 107),Z2210,Z2210⟩,⟨Z3528,Z6510,Z3528,Z3528⟩⟩,⟨⟨(R Z620 u14 14),(R Z4977 u14 14),(R Z7749 u28 28),(R Z620 u14 14)⟩,⟨Z1554,(R (R Z5385 u90 90) u107 107),Z1554,Z1554⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5848 u48 48) u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3830,Z6720,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z845 65),(R Z5067 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1724 38),(R Z5489 u48 48),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2946 57),Z6084,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4166 u84 84),Z6859,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4266 u90 90),(R Z6972 u28 28),(R u1 Z10 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5094 u45 45) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),(R Z5524 u45 45),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6144,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,Z7308,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,(R (R Z5199 u90 90) u107 107),Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R Z5632 u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z6398,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4915 u14 14) u84 84),Z7614,(R u65 Z430 65)⟩,⟨Z1372,(R Z5303 u117 117),Z1372,Z1372⟩,⟨Z2336,(R Z5778 u42 42),Z2336,Z2336⟩,⟨Z3610,(R Z6566 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5012 u14 14) u42 42) u107 107),Z7799,(R u80 Z689 80)⟩,⟨Z1592,(R Z5417 u90 90),Z1592,Z1592⟩,⟨Z2665,Z5976,Z2665,Z2665⟩,⟨Z3915,Z6757,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4311 u90 90),Z7088,(R u65 Z30 65)⟩,⟨Z954,(R (R Z5118 u84 84) u107 107),Z954,Z954⟩,⟨(R Z1839 u52 52),(R Z5558 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z3055 121),Z6200,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4614 u107 107),Z7504,(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5227 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5667 u42 42),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3415,Z6432,Z3415,Z3415⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4940 u14 14) u90 90),(R Z7690 u28 28),(R Z514 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5333 u48 48) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2443,(R (R Z5801 u48 48) u107 107),Z2443,Z2443⟩,⟨Z3663,Z6614,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5030 u14 14) u45 45),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1634,(R Z5439 u117 117),Z1634,Z1634⟩,⟨(R Z2745 u61 61),Z6012,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R (R Z4091 u14 14) u45 45),Z6810,(R (R Z4091 u14 14) u45 45),(R (R Z4091 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4390 u45 45),Z7154,(R u65 Z63 65)⟩,⟨Z1044,(R (R Z5151 u42 42) u84 84),Z1044,Z1044⟩,⟨Z1859,Z5579,Z1859,Z1859⟩,⟨(R u126 Z3204 126),Z6248,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4650 u48 48),(R Z7530 u28 28),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),(R Z5249 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u110 110),(R Z5688 u48 48),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3501,Z6476,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4959 u14 14) u48 48),Z7727,(R u76 Z582 76)⟩,⟨Z1496,(R Z5362 u90 90),Z1496,Z1496⟩,⟨(R u121 Z2535 121),(R (R Z5828 u45 45) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3784,Z6672,Z3784,Z3784⟩⟩,⟨⟨(R u80 Z799 80),(R Z5050 u14 14),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1692 65),(R (R Z5473 u45 45) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2877 u117 117),Z6056,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R Z4130 u84 84),(R Z6842 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4447,(R Z7250 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5174 u48 48) u84 84) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u38 Z1928 38),(R Z5612 u42 42),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3317,Z6358,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z367 71),Z4703,Z7584,(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z5280 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R Z5759 u42 42) u107 107),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3546,Z6518,Z3546,Z3546⟩⟩,⟨⟨Z632,(R (R Z4982 u14 14) u107 107),(R Z7754 u28 28),Z632⟩,⟨Z1564,(R (R Z5391 u45 45) u90 90),Z1564,Z1564⟩,⟨(R u116 Z2598 116),Z5856,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3858,Z6724,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z853 65),(R Z5072 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5494,Z1758,Z1758⟩,⟨(R u121 Z2950 121),Z6100,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4182 u84 84),Z6874,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4278 u90 90) u107 107),Z6985,(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5101 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z5530,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3020 57),Z6154,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,(R (R Z4564 u42 42) u48 48),(R Z7355 u28 28),Z247⟩,⟨Z1127,(R Z5203 u90 90),Z1127,Z1127⟩,⟨(R u71 Z2010 71),(R Z5637 u48 48),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3372,Z6406,Z3372,Z3372⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4921 u14 14) u90 90),Z7627,(R (R Z461 u12 12) u14 14)⟩,⟨Z1384,(R Z5309 u117 117),Z1384,Z1384⟩,⟨(R Z2345 u110 110),(R (R Z5784 u42 42) u117 117),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3615,Z6578,Z3615,Z3615⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5016 u14 14) u42 42),Z7823,(R Z703 u110 110)⟩,⟨Z1598,(R Z5423 u45 45),Z1598,Z1598⟩,⟨(R u120 (R u116 Z2697 116) 120),Z5986,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨(R (R Z4051 u14 14) u84 84),Z6768,(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4334 u107 107),Z7102,(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R Z5123 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,(R (R Z5562 u45 45) u117 117),Z1846,Z1846⟩,⟨Z3071,Z6210,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4624 u45 45) u48 48),Z7514,(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5231 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2075 120),(R Z5674 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3425,Z6440,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z4945 u14 14) u48 48) u90 90),(R Z7696 u28 28),(R u76 Z520 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5343 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2451,(R (R Z5807 u107 107) u117 117),Z2451,Z2451⟩,⟨Z3716,Z6632,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5035 u14 14) u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1640 80),(R Z5447 u48 48),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2825,Z6020,Z2825,Z2825⟩,⟨(R Z4099 u14 14),Z6818,(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4399,Z7202,(R u65 Z67 65)⟩,⟨Z1051,(R (R (R Z5157 u45 45) u84 84) u107 107),Z1051,Z1051⟩,⟨(R u116 Z1864 116),Z5586,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3211,Z6260,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z335 7),(R Z4666 u48 48),Z7539,(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),Z5256,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2188 u110 110),Z5696,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3510,Z6490,Z3510,Z3510⟩⟩,⟨⟨(R u76 Z586 76),(R Z4964 u14 14),(R Z7738 u28 28),(R u76 Z586 76)⟩,⟨(R u126 Z1530 126),(R (R Z5376 u42 42) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2548 121),(R (R Z5834 u45 45) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3801,Z6686,Z3801,Z3801⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5058 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u65 Z1700 65),(R Z5480 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2914 120),(R Z6064 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R Z4144 u84 84),(R Z6847 u28 28),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4462,(R Z7256 u28 28),(R Z162 u12 12)⟩,⟨Z1104,(R Z5181 u84 84),Z1104,Z1104⟩,⟨(R u46 (R u38 Z1935 38) 46),(R (R Z5617 u45 45) u107 107),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨Z3321,Z6366,Z3321,Z3321⟩⟩,⟨⟨Z387,(R Z4716 u117 117),(R Z7591 u28 28),Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5286 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2280,(R (R Z5763 u42 42) u45 45),Z2280,Z2280⟩,⟨Z3564,Z6532,Z3564,Z3564⟩⟩,⟨⟨Z644,(R (R Z4987 u14 14) u117 117),(R Z7765 u28 28),Z644⟩,⟨Z1574,(R (R Z5396 u45 45) u90 90),Z1574,Z1574⟩,⟨Z2613,(R Z5865 u117 117),Z2613,Z2613⟩,⟨Z3862,(R Z6738 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z864,(R (R (R Z5078 u42 42) u84 84) u90 90),Z864,Z864⟩,⟨Z1762,Z5501,Z1762,Z1762⟩,⟨(R u121 Z2954 121),Z6108,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4206,Z6909,Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4287 u48 48) u90 90),(R Z6995 u28 28),(R u65 Z21 65)⟩,⟨Z926,(R (R Z5107 u45 45) u84 84),Z926,Z926⟩,⟨Z1822,(R (R Z5544 u42 42) u48 48),Z1822,Z1822⟩,⟨(R u57 Z3030 57),Z6180,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z294,(R (R Z4575 u42 42) u117 117),Z7370,Z294⟩,⟨(R u7 Z1135 7),(R Z5212 u42 42),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5645,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3382,Z6414,Z3382,Z3382⟩⟩,⟨⟨Z473,(R (R Z4930 u14 14) u48 48),Z7639,Z473⟩,⟨Z1390,(R (R Z5320 u48 48) u90 90),Z1390,Z1390⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z5791 u45 45) u107 107),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3642,Z6588,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5021 u14 14) u45 45) u107 107),Z7843,(R u7 Z720 7)⟩,⟨Z1603,(R Z5427 u117 117),Z1603,Z1603⟩,⟨(R u120 (R u116 Z2704 116) 120),Z5996,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨(R (R Z4059 u14 14) u90 90),Z6795,(R (R Z4059 u14 14) u90 90),(R (R Z4059 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4347,(R Z7129 u28 28),(R u1 Z38 1)⟩,⟨Z976,(R (R Z5130 u45 45) u84 84),Z976,Z976⟩,⟨(R u116 Z1850 116),(R Z5567 u48 48),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6218,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4631 u45 45),Z7521,(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5238 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5679 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z6452,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4950 u14 14) u90 90),Z7705,(R u76 Z574 76)⟩,⟨Z1475,(R (R Z5348 u90 90) u117 117),Z1475,Z1475⟩,⟨(R u80 Z2487 80),(R (R Z5817 u45 45) u48 48),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3754,Z6644,Z3754,Z3754⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5040 u14 14) u48 48),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u80 Z1649 80),(R (R Z5464 u42 42) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2839,Z6036,Z2839,Z2839⟩,⟨(R Z4114 u14 14),(R Z6829 u28 28),(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4414,Z7211,(R u65 Z71 65)⟩,⟨(R Z1073 u117 117),(R (R Z5164 u84 84) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1908,Z5592,Z1908,Z1908⟩,⟨(R (R Z3234 u61 61) u64 64),Z6276,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4674,Z7548,(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R (R Z5270 u42 42) u48 48),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2202,(R Z5703 u117 117),Z2202,Z2202⟩,⟨Z3519,Z6500,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z4969 u14 14) u42 42),(R Z7743 u28 28),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u126 Z1542 126),(R (R Z5381 u42 42) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5841 u48 48),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3809,Z6706,Z3809,Z3809⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5063 u42 42) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R (R Z5484 u45 45) u117 117),Z1706,Z1706⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6076,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R (R Z4158 u45 45) u84 84),Z6852,(R (R Z4158 u45 45) u84 84),(R (R Z4158 u45 45) u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4476 u42 42),Z7266,(R Z166 u12 12)⟩,⟨Z1110,(R (R Z5188 u84 84) u117 117),Z1110,Z1110⟩,⟨Z1977,(R Z5623 u107 107),Z1977,Z1977⟩,⟨Z3326,Z6376,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4905 u14 14) u84 84) u90 90),(R Z7596 u28 28),(R u1 Z398 1)⟩,⟨Z1341,(R Z5291 u45 45),Z1341,Z1341⟩,⟨(R u76 Z2284 76),(R (R Z5768 u42 42) u48 48),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3572,(R Z6542 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z650,(R (R Z4993 u14 14) u107 107),Z7772,Z650⟩,⟨Z1583,(R (R Z5401 u48 48) u90 90),Z1583,Z1583⟩,⟨(R Z2635 u52 52),Z5956,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3875,Z6744,Z3875,Z3875⟩⟩,⟨⟨Z877,(R (R Z5083 u84 84) u90 90),Z877,Z877⟩,⟨Z1773,(R Z5511 u42 42),Z1773,Z1773⟩,⟨(R u121 Z2958 121),Z6122,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4239 u117 117),Z6920,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4254 u90 90),Z6955,(R u1 Z5 1)⟩,⟨Z897,(R Z5089 u84 84),Z897,Z897⟩,⟨Z1790,Z5520,Z1790,Z1790⟩,⟨(R u121 Z2963 121),Z6136,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4494,Z7278,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5195 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5628 u45 45) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,Z6386,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4912 u14 14) u84 84) u107 107),Z7607,(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5297 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2289 u107 107),(R Z5774 u42 42),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3591,(R Z6552 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z683,(R (R Z4998 u14 14) u117 117),Z7787,Z683⟩,⟨Z1589,(R Z5410 u90 90),Z1589,Z1589⟩,⟨(R u116 Z2646 116),Z5966,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3884,Z6753,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4295 u90 90),Z7031,(R u65 Z27 65)⟩,⟨Z941,(R Z5113 u84 84),Z941,Z941⟩,⟨Z1831,(R (R Z5551 u45 45) u107 107),Z1831,Z1831⟩,⟨(R u121 Z3045 121),Z6192,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4596 u48 48) u107 107),Z7494,(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5221,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,(R (R Z5664 u42 42) u45 45),Z2024,Z2024⟩,⟨Z3390,Z6426,Z3390,Z3390⟩⟩,⟨⟨Z493,(R Z4936 u14 14),(R Z7651 u28 28),Z493⟩,⟨Z1427,(R (R Z5330 u42 42) u90 90),Z1427,Z1427⟩,⟨Z2435,(R (R Z5797 u48 48) u107 107),Z2435,Z2435⟩,⟨Z3651,Z6604,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5027 u14 14) u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5436 u48 48),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6006,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4076 u14 14),Z6802,(R Z4076 u14 14),(R Z4076 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4371,Z7147,(R u1 Z44 1)⟩,⟨Z1023,(R Z5137 u84 84),Z1023,Z1023⟩,⟨(R u116 Z1856 116),Z5575,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6238,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4644 u45 45),(R Z7526 u28 28),(R u71 Z328 71)⟩,⟨Z1193,(R Z5243 u117 117),Z1193,Z1193⟩,⟨Z2164,(R Z5685 u45 45),Z2164,Z2164⟩,⟨Z3489,Z6464,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4956 u14 14) u42 42),Z7715,(R u80 (R u76 Z579 76) 80)⟩,⟨Z1485,(R (R Z5356 u48 48) u90 90),Z1485,Z1485⟩,⟨(R u57 Z2509 57),(R (R Z5824 u45 45) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,Z6660,Z3778,Z3778⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5046 u14 14),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u1 Z1668 1),(R (R Z5469 u42 42) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2859 120),Z6050,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z4123 u84 84),(R Z6839 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4442 u48 48),Z7224,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z5171 u45 45) u84 84),Z1079,Z1079⟩,⟨(R Z1923 u117 117),(R (R Z5609 u42 42) u45 45),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z3259 u128 128),Z6352,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4691,(R Z7568 u28 28),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z5276 u42 42),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,(R (R Z5755 u42 42) u107 107),Z2213,Z2213⟩,⟨Z3531,Z6512,Z3531,Z3531⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4978 u14 14),(R Z7750 u28 28),(R (R Z621 u14 14) u45 45)⟩,⟨Z1557,(R (R Z5388 u90 90) u107 107),Z1557,Z1557⟩,⟨(R u116 Z2589 116),(R (R Z5849 u48 48) u117 117),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3833,(R Z6721 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),(R Z5068 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1740,(R (R Z5490 u48 48) u117 117),Z1740,Z1740⟩,⟨(R u57 Z2947 57),Z6086,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4167 u84 84),Z6864,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4267 u90 90),Z6976,(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R Z5096 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1814,(R Z5525 u48 48),Z1814,Z1814⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6148,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4508,(R Z7322 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R (R Z5200 u45 45) u90 90),Z1124,Z1124⟩,⟨(R u7 Z1996 7),(R Z5633 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,Z6400,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4916 u14 14) u84 84),Z7615,(R u65 Z431 65)⟩,⟨Z1373,Z5305,Z1373,Z1373⟩,⟨Z2339,(R (R Z5779 u42 42) u117 117),Z2339,Z2339⟩,⟨Z3611,(R Z6568 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5013 u14 14) u42 42) u45 45),Z7800,(R u80 Z690 80)⟩,⟨Z1594,Z5419,Z1594,Z1594⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5978,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3927,Z6759,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4318,Z7090,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z5119 u45 45) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1842 u52 52),(R (R Z5559 u45 45) u48 48),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z3057 121),Z6202,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4616 u107 107),Z7507,(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5228 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2062 120),(R (R Z5668 u42 42) u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3417,Z6434,Z3417,Z3417⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4942 u14 14) u42 42) u90 90),(R Z7691 u28 28),(R Z515 u12 12)⟩,⟨Z1447,(R Z5334 u90 90),Z1447,Z1447⟩,⟨(R Z2448 u107 107),(R Z5802 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3689,Z6620,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5031 u14 14) u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1635 80),Z5442,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6014,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R (R Z4092 u14 14) u45 45),Z6811,(R (R Z4092 u14 14) u45 45),(R (R Z4092 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4392 u45 45),Z7155,(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5152 u42 42) u84 84),Z1046,Z1046⟩,⟨(R u116 Z1860 116),Z5580,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z3206 126),Z6252,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4654 u48 48),Z7531,(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R Z5251 u48 48),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2185 u110 110),(R (R Z5689 u48 48) u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3503,Z6478,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4960 u14 14),(R Z7733 u28 28),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1497,(R (R (R Z5373 u42 42) u90 90) u107 107),Z1497,Z1497⟩,⟨(R u121 Z2541 121),(R Z5830 u45 45),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3786,Z6674,Z3786,Z3786⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5052 u14 14) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1694 65),(R (R Z5474 u48 48) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6058,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨(R Z4138 u84 84),(R Z6843 u28 28),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4450,(R Z7252 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5176 u48 48) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R (R Z5613 u42 42) u117 117),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z3318,Z6360,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4706,(R Z7588 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1279 121),(R Z5283 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z5760 u42 42) u107 107),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3547,Z6520,Z3547,Z3547⟩⟩,⟨⟨Z635,(R (R Z4984 u14 14) u48 48),(R Z7759 u28 28),Z635⟩,⟨Z1566,(R (R Z5392 u45 45) u90 90),Z1566,Z1566⟩,⟨(R u116 Z2599 116),(R Z5859 u117 117),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3859,Z6727,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5073 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u102 102),(R Z5495 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2951 121),Z6102,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4183 u84 84),Z6875,(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4283 u45 45) u90 90),Z6988,(R u1 Z18 1)⟩,⟨Z917,(R Z5102 u84 84),Z917,Z917⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R u57 Z3021 57),Z6168,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4567 u42 42),(R Z7358 u28 28),(R Z268 u14 14)⟩,⟨Z1128,(R (R Z5204 u90 90) u117 117),Z1128,Z1128⟩,⟨(R u71 Z2012 71),(R Z5639 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3373,Z6408,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R Z4925 u14 14),Z7629,(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1385,Z5312,Z1385,Z1385⟩,⟨(R Z2346 u110 110),(R Z5788 u42 42),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3616,Z6580,Z3616,Z3616⟩⟩,⟨⟨Z705,(R (R (R Z5017 u14 14) u42 42) u117 117),Z7824,Z705⟩,⟨Z1600,(R Z5424 u48 48),Z1600,Z1600⟩,⟨(R u120 (R u116 Z2698 116) 120),Z5988,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨(R Z4053 u14 14),Z6772,(R Z4053 u14 14),(R Z4053 u14 14)⟩⟩⟩,⟨⟨⟨Z35,(R Z4340 u45 45),Z7103,Z35⟩,⟨Z969,(R Z5126 u84 84),Z969,Z969⟩,⟨(R u116 Z1847 116),(R Z5564 u45 45),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6212,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4627 u45 45),Z7515,(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2076 120),(R Z5675 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3427,Z6446,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4946 u14 14) u90 90),Z7697,(R u76 Z522 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5344 u45 45) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2452 u107 107),(R Z5809 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3725,Z6634,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5036 u14 14) u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,Z5448,Z1643,Z1643⟩,⟨Z2836,Z6026,Z2836,Z2836⟩,⟨(R Z4100 u14 14),(R Z6819 u28 28),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4402,Z7204,(R u65 Z68 65)⟩,⟨Z1054,(R (R Z5159 u84 84) u107 107),Z1054,Z1054⟩,⟨Z1866,(R Z5588 u42 42),Z1866,Z1866⟩,⟨Z3231,Z6264,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z337 7),(R Z4667 u48 48),Z7541,(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),Z5257,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2194,(R Z5698 u117 117),Z2194,Z2194⟩,⟨Z3512,Z6492,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z588 76),(R Z4965 u14 14),(R Z7740 u28 28),(R u76 Z588 76)⟩,⟨(R u126 Z1535 126),(R (R Z5377 u42 42) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2556 u117 117),(R Z5837 u45 45),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3803,Z6688,Z3803,Z3803⟩⟩,⟨⟨(R u80 Z808 80),(R Z5059 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1701 65),(R (R Z5481 u45 45) u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6068,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R (R Z4150 u42 42) u84 84),Z6848,(R (R Z4150 u42 42) u84 84),(R (R Z4150 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4463,Z7258,(R Z163 u12 12)⟩,⟨Z1105,(R Z5182 u84 84),Z1105,Z1105⟩,⟨(R u38 Z1937 38),(R (R Z5618 u48 48) u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3322,Z6368,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),(R Z4719 u117 117),(R Z7592 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5287 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2281 76),(R (R (R Z5764 u42 42) u45 45) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3566,(R Z6534 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z646,(R Z4989 u14 14),(R Z7767 u28 28),Z646⟩,⟨Z1578,(R (R Z5397 u48 48) u90 90),Z1578,Z1578⟩,⟨Z2626,Z5868,Z2626,Z2626⟩,⟨Z3864,Z6740,Z3864,Z3864⟩⟩,⟨⟨Z866,(R (R (R Z5079 u84 84) u90 90) u107 107),Z866,Z866⟩,⟨(R Z1763 u102 102),Z5502,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2955 121),Z6114,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4227 u48 48),Z6911,(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4288 u48 48) u90 90),(R Z6996 u28 28),(R u65 Z22 65)⟩,⟨Z932,(R (R Z5108 u48 48) u84 84),Z932,Z932⟩,⟨Z1823,(R Z5545 u42 42),Z1823,Z1823⟩,⟨(R u57 Z3031 57),Z6182,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4582 u42 42),Z7379,(R Z295 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5213 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z5648 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3384,Z6416,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z479 76),(R Z4931 u14 14),(R Z7644 u28 28),(R u76 Z479 76)⟩,⟨Z1391,(R Z5321 u90 90),Z1391,Z1391⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R (R Z5792 u45 45) u107 107) u117 117),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3644,Z6592,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5022 u14 14) u48 48) u107 107),Z7845,(R u7 Z722 7)⟩,⟨Z1604,Z5429,Z1604,Z1604⟩,⟨(R u120 (R u116 Z2709 116) 120),Z5998,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨(R Z4062 u14 14),(R Z6796 u28 28),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4350,(R Z7130 u28 28),(R u1 Z39 1)⟩,⟨Z982,(R (R Z5131 u48 48) u84 84),Z982,Z982⟩,⟨Z1851,(R (R Z5568 u48 48) u117 117),Z1851,Z1851⟩,⟨(R u116 Z3117 116),Z6222,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4635 u45 45) u117 117),(R Z7522 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5239 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R (R Z5680 u45 45) u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,(R Z6454 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4951 u14 14) u90 90),Z7707,(R u76 Z575 76)⟩,⟨Z1476,(R Z5351 u90 90),Z1476,Z1476⟩,⟨(R u80 Z2489 80),(R (R (R Z5819 u45 45) u48 48) u117 117),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3756,Z6650,Z3756,Z3756⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5041 u14 14) u48 48),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R Z1654 u128 128),(R (R Z5465 u42 42) u45 45),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2842,Z6038,Z2842,Z2842⟩,⟨(R Z4115 u14 14),Z6831,(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩⟩,⟨⟨⟨Z88,Z4422,Z7216,Z88⟩,⟨(R Z1074 u117 117),(R (R (R Z5165 u45 45) u48 48) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1919 u102 102),Z5593,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3254,Z6280,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z344 7),Z4675,Z7553,(R u7 Z344 7)⟩,⟨Z1235,(R Z5271 u42 42),Z1235,Z1235⟩,⟨Z2204,(R Z5704 u117 117),Z2204,Z2204⟩,⟨Z3521,Z6502,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4971 u14 14) u45 45),(R Z7744 u28 28),(R u76 Z592 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5842 u48 48),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3818,Z6708,Z3818,Z3818⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5064 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5486 u45 45),Z1712,Z1712⟩,⟨(R (R u120 Z2928 120) u128 128),Z6078,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨(R (R Z4160 u45 45) u84 84),Z6853,(R (R Z4160 u45 45) u84 84),(R (R Z4160 u45 45) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4478 u107 107),Z7267,(R u76 Z178 76)⟩,⟨Z1112,(R (R Z5189 u84 84) u117 117),Z1112,Z1112⟩,⟨(R u7 Z1981 7),(R Z5624 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3328,Z6378,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4906 u14 14) u84 84),Z7597,(R u1 Z404 1)⟩,⟨Z1355,(R Z5292 u48 48),Z1355,Z1355⟩,⟨Z2285,(R (R Z5769 u42 42) u48 48),Z2285,Z2285⟩,⟨Z3574,(R Z6544 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z651,(R (R Z4994 u14 14) u45 45),Z7775,Z651⟩,⟨Z1584,(R (R Z5402 u48 48) u90 90),Z1584,Z1584⟩,⟨(R Z2637 u52 52),Z5958,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3880,Z6745,Z3880,Z3880⟩⟩,⟨⟨Z879,(R (R (R Z5084 u84 84) u90 90) u117 117),Z879,Z879⟩,⟨Z1779,(R Z5513 u45 45),Z1779,Z1779⟩,⟨(R u121 Z2959 121),Z6124,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4240 u117 117),Z6925,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4262 u90 90),(R Z6961 u28 28),(R u1 Z6 1)⟩,⟨Z909,(R (R Z5092 u42 42) u84 84),Z909,Z909⟩,⟨Z1791,(R Z5522 u42 42),Z1791,Z1791⟩,⟨(R u121 Z2964 121),Z6138,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4498 u117 117),Z7283,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R Z5196 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R Z5630 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z6390,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4913 u14 14) u45 45) u84 84),Z7608,(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5301,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,(R (R Z5775 u42 42) u117 117),Z2332,Z2332⟩,⟨Z3593,(R Z6554 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z684,(R Z5000 u14 14),Z7791,Z684⟩,⟨Z1590,(R Z5411 u90 90),Z1590,Z1590⟩,⟨(R u116 Z2649 116),Z5968,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3886,(R Z6754 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4299 u90 90) u117 117),Z7046,(R u65 Z28 65)⟩,⟨Z942,(R Z5114 u84 84),Z942,Z942⟩,⟨Z1833,(R (R Z5552 u48 48) u107 107),Z1833,Z1833⟩,⟨(R u121 Z3046 121),(R Z6194 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4602 u107 107),Z7497,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5223,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R (R Z5665 u42 42) u48 48),Z2030,Z2030⟩,⟨Z3412,Z6428,Z3412,Z3412⟩⟩,⟨⟨Z509,(R (R Z4938 u14 14) u90 90),(R Z7688 u28 28),Z509⟩,⟨(R u76 Z1430 76),(R (R Z5331 u90 90) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2437,(R (R (R Z5798 u48 48) u107 107) u117 117),Z2437,Z2437⟩,⟨Z3656,Z6606,Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5028 u14 14) u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5437,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6008,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4084 u14 14) u42 42),(R Z6808 u28 28),(R (R Z4084 u14 14) u42 42),(R (R Z4084 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4374,Z7149,(R u1 Z45 1)⟩,⟨Z1032,(R (R (R Z5148 u42 42) u84 84) u107 107),Z1032,Z1032⟩,⟨Z1857,Z5576,Z1857,Z1857⟩,⟨(R u126 Z3197 126),Z6240,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4646 u45 45),(R Z7527 u28 28),(R u71 Z329 71)⟩,⟨Z1203,Z5245,Z1203,Z1203⟩,⟨Z2171,(R Z5686 u45 45),Z2171,Z2171⟩,⟨Z3493,Z6468,Z3493,Z3493⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4957 u14 14) u107 107),Z7723,(R u76 Z580 76)⟩,⟨Z1487,(R Z5358 u90 90),Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R Z5826 u45 45),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,Z6664,Z3780,Z3780⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5047 u14 14) u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u1 Z1672 1),(R Z5471 u42 42),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2860 120),Z6052,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z6840 u28 28),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4443 u48 48),Z7244,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z5172 u48 48) u84 84),Z1082,Z1082⟩,⟨(R u38 Z1925 38),(R (R Z5610 u42 42) u48 48),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z3260 u128 128),Z6354,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4695 u117 117),(R Z7578 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1274 121),(R (R Z5278 u48 48) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,(R (R Z5756 u42 42) u107 107),Z2242,Z2242⟩,⟨Z3534,Z6514,Z3534,Z3534⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z4979 u14 14),(R Z7751 u28 28),(R (R Z623 u14 14) u45 45)⟩,⟨Z1559,(R (R Z5389 u90 90) u107 107),Z1559,Z1559⟩,⟨(R u116 Z2590 116),(R Z5852 u48 48),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3835,Z6722,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5069 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R Z5492 u48 48),Z1746,Z1746⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6092,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4170 u84 84),Z6865,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4268 u90 90),Z6978,(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5097 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z5526,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3018,Z6150,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4510,(R Z7333 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R Z5201 u48 48) u90 90),Z1125,Z1125⟩,⟨(R u7 Z1997 7),(R (R Z5634 u48 48) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,Z6402,Z3357,Z3357⟩⟩,⟨⟨Z436,(R (R Z4919 u14 14) u84 84),Z7623,Z436⟩,⟨Z1374,Z5306,Z1374,Z1374⟩,⟨(R Z2342 u110 110),(R Z5781 u42 42),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3613,Z6572,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5014 u14 14) u42 42) u48 48),Z7808,(R u80 Z692 80)⟩,⟨Z1595,(R Z5421 u42 42),Z1595,Z1595⟩,⟨(R u116 Z2694 116),Z5980,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3955,Z6760,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4322,(R Z7097 u28 28),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z5120 u48 48) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1844 u52 52),(R Z5560 u45 45),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z3059 121),Z6206,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4618 u107 107),Z7508,(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5229,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2064 120),(R Z5670 u42 42),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3422,Z6436,Z3422,Z3422⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4943 u14 14) u90 90) u107 107),(R Z7692 u28 28),(R Z517 u12 12)⟩,⟨Z1461,(R Z5340 u90 90),Z1461,Z1461⟩,⟨(R Z2449 u107 107),(R Z5805 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3691,Z6626,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5032 u14 14) u45 45) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R Z5444 u42 42),Z1637,Z1637⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6016,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R Z4095 u14 14) u48 48),Z6813,(R (R Z4095 u14 14) u48 48),(R (R Z4095 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4395 u48 48),Z7163,(R u65 Z65 65)⟩,⟨Z1049,(R (R Z5155 u42 42) u84 84),Z1049,Z1049⟩,⟨(R u116 Z1861 116),(R Z5582 u117 117),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u126 Z3208 126),(R Z6254 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4655 u48 48),Z7532,(R u71 Z333 71)⟩,⟨(R Z1208 u56 56),Z5252,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2186,(R Z5691 u48 48),Z2186,Z2186⟩,⟨Z3505,Z6480,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4961 u14 14),(R Z7734 u28 28),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1498,(R (R (R Z5374 u42 42) u45 45) u90 90),Z1498,Z1498⟩,⟨(R u121 Z2542 121),(R Z5831 u45 45),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3787,Z6678,Z3787,Z3787⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5053 u14 14) u117 117),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5475 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6060,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R Z4139 u84 84),(R Z6844 u28 28),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4451,(R Z7253 u28 28),Z141⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5177 u48 48) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u38 Z1931 38),(R Z5615 u42 42),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3319,(R Z6362 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4707,(R Z7589 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1280 121),(R Z5284 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R (R Z5761 u42 42) u45 45) u48 48),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3550,Z6522,Z3550,Z3550⟩⟩,⟨⟨Z637,(R Z4985 u14 14),(R Z7760 u28 28),Z637⟩,⟨Z1568,(R (R (R Z5393 u45 45) u90 90) u117 117),Z1568,Z1568⟩,⟨(R u116 Z2602 116),Z5862,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3860,Z6731,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5075 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u102 102),Z5497,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2952 121),Z6104,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4184 u84 84),Z6878,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4284 u45 45) u90 90),(R Z6993 u28 28),(R u65 Z19 65)⟩,⟨Z921,(R Z5103 u84 84),Z921,Z921⟩,⟨Z1819,(R (R Z5542 u42 42) u107 107),Z1819,Z1819⟩,⟨(R u57 Z3022 57),Z6172,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z287,(R Z4570 u42 42),(R Z7359 u28 28),Z287⟩,⟨Z1129,(R Z5206 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z5641,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3375,(R Z6410 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4927 u14 14) u42 42),(R Z7633 u28 28),(R u76 Z467 76)⟩,⟨Z1388,(R (R Z5317 u42 42) u90 90),Z1388,Z1388⟩,⟨Z2347,(R (R (R Z5789 u45 45) u48 48) u107 107),Z2347,Z2347⟩,⟨Z3619,Z6584,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5019 u14 14) u42 42),Z7827,(R u7 Z716 7)⟩,⟨Z1601,Z5425,Z1601,Z1601⟩,⟨(R u116 Z2700 116),(R Z5990 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R Z4055 u14 14),Z6775,(R Z4055 u14 14),(R Z4055 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4342 u48 48),Z7121,(R u1 Z36 1)⟩,⟨Z971,(R (R Z5128 u42 42) u84 84),Z971,Z971⟩,⟨Z1848,(R Z5565 u45 45),Z1848,Z1848⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6214,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4628 u45 45),Z7517,(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5234,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u102 102),(R (R Z5676 u107 107) u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3428,Z6448,Z3428,Z3428⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4947 u14 14) u90 90),Z7698,(R Z545 u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5345 u48 48) u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2453 u107 107),(R Z5810 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3729,Z6636,Z3729,Z3729⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5037 u14 14) u48 48),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u80 Z1644 80),Z5452,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2837,Z6028,Z2837,Z2837⟩,⟨(R Z4103 u14 14),Z6822,(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4403,(R Z7205 u28 28),(R u65 Z69 65)⟩,⟨Z1070,(R (R Z5160 u84 84) u107 107),Z1070,Z1070⟩,⟨Z1871,(R Z5589 u107 107),Z1871,Z1871⟩,⟨(R (R Z3232 u61 61) u64 64),Z6268,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4670 u48 48),Z7542,(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),(R (R Z5268 u42 42) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2196,Z5700,Z2196,Z2196⟩,⟨Z3515,(R Z6494 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4966 u14 14),(R Z7741 u28 28),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u126 Z1536 126),(R (R (R Z5378 u42 42) u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2560,(R Z5838 u48 48),Z2560,Z2560⟩,⟨Z3805,Z6690,Z3805,Z3805⟩⟩,⟨⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5482 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6070,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R (R Z4151 u42 42) u84 84),Z6849,(R (R Z4151 u42 42) u84 84),(R (R Z4151 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4466,Z7262,Z164⟩,⟨Z1107,(R Z5185 u84 84),Z1107,Z1107⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z5619 u107 107),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z3323,Z6370,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z392 1),Z4730,(R Z7593 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5288 u45 45) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2282,(R (R Z5766 u42 42) u45 45),Z2282,Z2282⟩,⟨Z3568,(R Z6536 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z647,(R Z4990 u14 14),Z7769,Z647⟩,⟨Z1579,(R (R Z5398 u48 48) u90 90),Z1579,Z1579⟩,⟨Z2632,(R Z5871 u117 117),Z2632,Z2632⟩,⟨Z3866,Z6741,Z3866,Z3866⟩⟩,⟨⟨Z873,(R (R (R Z5080 u45 45) u84 84) u90 90),Z873,Z873⟩,⟨(R Z1764 u102 102),(R Z5505 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2956 121),Z6118,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4231,Z6912,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4290 u90 90),Z7001,(R u65 Z23 65)⟩,⟨Z935,(R Z5109 u84 84),Z935,Z935⟩,⟨Z1825,(R (R Z5547 u42 42) u117 117),Z1825,Z1825⟩,⟨(R u57 Z3032 57),Z6184,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4583 u42 42),Z7490,(R Z296 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5214 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z5649 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3385,Z6418,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z481 76),(R Z4932 u14 14),(R Z7645 u28 28),(R u76 Z481 76)⟩,⟨Z1392,(R Z5326 u90 90),Z1392,Z1392⟩,⟨(R Z2427 u45 45),(R (R Z5794 u45 45) u107 107),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3645,Z6598,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5023 u14 14) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1605,Z5430,Z1605,Z1605⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6000,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨(R Z4067 u14 14),Z6798,(R Z4067 u14 14),(R Z4067 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4351,(R Z7132 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5132 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u116 Z1852 116),(R Z5570 u48 48),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z3120 u128 128),Z6224,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4636 u45 45) u117 117),(R Z7523 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5240 u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5681 u45 45),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,(R Z6456 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z576 76),(R Z4952 u14 14),Z7708,(R u76 Z576 76)⟩,⟨Z1479,(R (R Z5353 u42 42) u90 90),Z1479,Z1479⟩,⟨(R u80 Z2498 80),(R (R Z5821 u45 45) u48 48),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3757,Z6652,Z3757,Z3757⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5042 u14 14),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1659,(R (R Z5466 u42 42) u48 48),Z1659,Z1659⟩,⟨(R Z2848 u56 56),Z6040,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4116 u14 14),Z6832,(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4429 u42 42),(R Z7217 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5167 u45 45) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5596,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3256,Z6284,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z361 71),(R Z4679 u117 117),Z7557,(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5272 u42 42),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z5707,Z2207,Z2207⟩,⟨Z3522,Z6506,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4972 u14 14) u48 48),(R Z7745 u28 28),(R u76 Z596 76)⟩,⟨(R Z1547 u90 90),(R (R (R Z5383 u48 48) u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5845 u48 48),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3823,Z6717,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5065 u45 45) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,(R Z5487 u45 45),Z1715,Z1715⟩,⟨(R u57 Z2939 57),Z6080,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4162 u48 48) u84 84),Z6856,(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4486 u48 48),Z7268,(R Z190 u84 84)⟩,⟨Z1113,(R Z5192 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1984 7),(R (R Z5625 u45 45) u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3333,Z6380,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4908 u14 14) u84 84),Z7600,(R u1 Z405 1)⟩,⟨Z1358,(R Z5293 u48 48),Z1358,Z1358⟩,⟨(R u76 Z2286 76),(R (R (R Z5770 u42 42) u48 48) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3575,(R Z6546 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4995 u14 14) u48 48),Z7777,(R u80 Z679 80)⟩,⟨Z1585,(R Z5406 u90 90),Z1585,Z1585⟩,⟨Z2639,Z5960,Z2639,Z2639⟩,⟨Z3881,Z6747,Z3881,Z3881⟩⟩,⟨⟨Z882,(R (R Z5086 u84 84) u90 90),Z882,Z882⟩,⟨Z1782,(R Z5514 u48 48),Z1782,Z1782⟩,⟨(R u121 Z2960 121),Z6128,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4247,Z6931,Z4247,Z4247⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37176 ok37176)
